module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
set_option autoImplicit false

/-!
# Theorem A: The Arithmetic Half-Gates Barrier and Uniqueness of F_2

We formalize the exact algebraic obstruction to beating the `2(q - 1)λ` Half-Gates
threshold via diced sliced linear garbling over any finite field `F` with `|F| ≥ 3`
(covering both odd characteristic and characteristic-2 extension fields `F_4, F_8, ...`).

## Main Results
- `dim_W_clean_ge`: For any `|F| ≥ 3` and any slice configuration `V : Dir F → Submodule F (Fin r → F)`
  with total slice count `K = ∑ d, finrank F (V d)`, we have `2 * r ≤ finrank F (WClean V) + K`.
- `exists_nonzero_W_clean`: If `|F| ≥ 3` and `K < 2 * r`, there exists a nonzero `(wA, wB) ∈ WClean V`.
- `sliced_differential_identity_clean`: For every `(wA, wB) ∈ WClean V` and every valid sliced
  linear decomposition of a gate polynomial `F_poly` of total degree `≤ q - 1` along target `e`,
  the constant discrepancy vanishes identically:
  `wA ⬝ᵥ a (x, y) + wB ⬝ᵥ b (x, y) = (wA ⬝ᵥ e) * (∂_x F_poly)(x, y) + (wB ⬝ᵥ e) * (∂_y F_poly)(x, y)`.
- `arithmetic_half_gates_barrier`: For any `|F| ≥ 3`, `r ≥ 1`, `K < 2 * r`, and any gate `F_poly`
  of total degree `≤ q - 1` whose partial derivatives are linearly independent modulo constants,
  every valid full-gate sliced decomposition for any secret input masks `(pA, pB)` deterministically
  leaks a non-constant function of the unmasked inputs `(x̂ - pA, ŷ - pB)`.
- `multiplication_half_gates_barrier`: Concrete instantiation for multiplication `f(x, y) = x * y`
  over every finite field `F` with `|F| ≥ 3`.
-/

namespace ArithmeticHalfGatesBarrier

section LinearAlgebraCore

/-- Projective directions in `P¹(F)`: `none` represents `(0, 1)` and `some c` represents `(1, c)`. -/
abbrev Dir (F : Type*) := Option F

/-- Direction vector `(u₁, u₂) ∈ F × F` associated with a projective direction `d : Dir F`. -/
def dirVec {F : Type*} [Zero F] [One F] (d : Dir F) : F × F :=
  match d with
  | none => (0, 1)
  | some c => (1, c)

/-- Linear evaluation `u₁ * x + u₂ * y` of direction `d` on `(x, y) : F × F`. -/
def dirEval {F : Type*} [Semiring F] (d : Dir F) (xy : F × F) : F :=
  (dirVec d).1 * xy.1 + (dirVec d).2 * xy.2

@[simp] lemma dirVec_none {F : Type*} [Zero F] [One F] : dirVec (none : Dir F) = (0, 1) := rfl
@[simp] lemma dirVec_some {F : Type*} [Zero F] [One F] (c : F) :
    dirVec (some c : Dir F) = (1, c) := rfl

@[simp] lemma dirEval_none {F : Type*} [Semiring F] (xy : F × F) :
    dirEval (none : Dir F) xy = xy.2 := by
  simp [dirEval]

@[simp] lemma dirEval_some {F : Type*} [Semiring F] (c : F) (xy : F × F) :
    dirEval (some c : Dir F) xy = xy.1 + c * xy.2 := by
  simp [dirEval]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

/-- Total slice count `K = ∑ d ∈ P¹(F), dim(V d)` of a sliced linear configuration. -/
noncomputable def totalSlices (V : Dir F → Submodule F (Fin r → F)) : ℕ :=
  ∑ d : Dir F, Module.finrank F (V d)

/-- The direction-assembly map `Ψ : (∀ d, V d) →ₗ[F] (Fin r → F) × (Fin r → F)` sending
`v` to `(∑ d, u_{d,1} • v_d, ∑ d, u_{d,2} • v_d)`. -/
def psiMap (V : Dir F → Submodule F (Fin r → F)) :
    (∀ d : Dir F, V d) →ₗ[F] (Fin r → F) × (Fin r → F) where
  toFun v := (∑ d : Dir F, (dirVec d).1 • (v d).1, ∑ d : Dir F, (dirVec d).2 • (v d).1)
  map_add' u v := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp [Finset.sum_add_distrib]
  map_smul' c v := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp [Finset.mul_sum, mul_left_comm]

/-- The dual annihilator subspace `W = im(Ψ)⊥`: pairs `(wA, wB)` such that
`(u_{d,1} • wA + u_{d,2} • wB) ⊥ V d` for all `d ∈ P¹(F)`. -/
def WSub (V : Dir F → Submodule F (Fin r → F)) :
    Submodule F ((Fin r → F) × (Fin r → F)) where
  carrier := {w | ∀ d : Dir F, ∀ v ∈ V d, ((dirVec d).1 • w.1 + (dirVec d).2 • w.2) ⬝ᵥ v = 0}
  zero_mem' d v _ := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ d v hv := by
    have h1 := hw₁ d v hv
    have h2 := hw₂ d v hv
    have hEq :
        (dirVec d).1 • (w₁ + w₂).1 + (dirVec d).2 • (w₁ + w₂).2 =
        ((dirVec d).1 • w₁.1 + (dirVec d).2 • w₁.2) +
        ((dirVec d).1 • w₂.1 + (dirVec d).2 • w₂.2) := by
      ext i; simp; ring
    rw [hEq, add_dotProduct, h1, h2, add_zero]
  smul_mem' c {w} hw d v hv := by
    have h1 := hw d v hv
    have hEq :
        (dirVec d).1 • (c • w).1 + (dirVec d).2 • (c • w).2 =
        c • ((dirVec d).1 • w.1 + (dirVec d).2 • w.2) := by
      ext i; simp; ring
    rw [hEq, smul_dotProduct, h1, smul_zero]

/-- The exceptional obstruction subspace
`U_bad = {(u, v) ∈ V(0,1) × V(1,0) | ∀ c ≠ 0, c • u - v ∈ V(1, c)}`. -/
def UBad (V : Dir F → Submodule F (Fin r → F)) :
    Submodule F ((Fin r → F) × (Fin r → F)) where
  carrier := {uv | uv.1 ∈ V none ∧ uv.2 ∈ V (some 0) ∧
    ∀ c : F, c ≠ 0 → c • uv.1 - uv.2 ∈ V (some c)}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, Submodule.zero_mem _, fun c _ => ?_⟩
    simp
  add_mem' {x y} hx hy := by
    refine ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2.1 hy.2.1, fun c hc => ?_⟩
    have hEq : c • (x + y).1 - (x + y).2 = (c • x.1 - x.2) + (c • y.1 - y.2) := by
      ext i; simp; ring
    rw [hEq]
    exact Submodule.add_mem _ (hx.2.2 c hc) (hy.2.2 c hc)
  smul_mem' a {x} hx := by
    refine ⟨Submodule.smul_mem _ a hx.1, Submodule.smul_mem _ a hx.2.1, fun c hc => ?_⟩
    have hEq : c • (a • x).1 - (a • x).2 = a • (c • x.1 - x.2) := by
      ext i; simp; ring
    rw [hEq]
    exact Submodule.smul_mem _ a (hx.2.2 c hc)

/-- The clean dual subspace `W_clean = {(wA, wB) ∈ W | ∀ (u, v) ∈ U_bad, wB ⬝ᵥ v = 0}`. -/
def WClean (V : Dir F → Submodule F (Fin r → F)) :
    Submodule F ((Fin r → F) × (Fin r → F)) where
  carrier := {w | w ∈ WSub V ∧ ∀ uv ∈ UBad V, w.2 ⬝ᵥ uv.2 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => by simp⟩
  add_mem' {w₁ w₂} hw₁ hw₂ :=
    ⟨Submodule.add_mem _ hw₁.1 hw₂.1, fun uv huv => by
      simp [add_dotProduct, hw₁.2 uv huv, hw₂.2 uv huv]⟩
  smul_mem' c {w} hw :=
    ⟨Submodule.smul_mem _ c hw.1, fun uv huv => by
      simp [smul_dotProduct, hw.2 uv huv]⟩

/-- Pairing a vector `(wA, wB)` against `im(Ψ)` via dot product. -/
def pairPsiRange (V : Dir F → Submodule F (Fin r → F)) :
    ((Fin r → F) × (Fin r → F)) →ₗ[F] Module.Dual F (LinearMap.range (psiMap V)) where
  toFun w :=
    { toFun := fun y => w.1 ⬝ᵥ y.1.1 + w.2 ⬝ᵥ y.1.2
      map_add' := fun y₁ y₂ => by
        simp [dotProduct_add]; ring
      map_smul' := fun c y => by
        simp [dotProduct_smul, mul_add] }
  map_add' w₁ w₂ := by
    ext y; simp [add_dotProduct]; ring
  map_smul' c w := by
    ext y; simp [smul_dotProduct, mul_add]

lemma ker_pairPsiRange (V : Dir F → Submodule F (Fin r → F)) :
    LinearMap.ker (pairPsiRange V) = WSub V := by
  ext w
  rw [LinearMap.mem_ker]
  constructor
  · intro hw d v hv
    let x : ∀ d' : Dir F, V d' := fun d' =>
      if h : d' = d then ⟨v, h ▸ hv⟩ else 0
    have h0 : (pairPsiRange V w) ⟨psiMap V x, ⟨x, rfl⟩⟩ = 0 := by
      rw [hw]; rfl
    have hpsi1 : (psiMap V x).1 = (dirVec d).1 • v := by
      change ∑ d' : Dir F, (dirVec d').1 • (x d').1 = (dirVec d).1 • v
      rw [Finset.sum_eq_single d]
      · simp [x]
      · intro d' _ hd'
        simp [x, hd']
      · intro hd; exact absurd (Finset.mem_univ d) hd
    have hpsi2 : (psiMap V x).2 = (dirVec d).2 • v := by
      change ∑ d' : Dir F, (dirVec d').2 • (x d').1 = (dirVec d).2 • v
      rw [Finset.sum_eq_single d]
      · simp [x]
      · intro d' _ hd'
        simp [x, hd']
      · intro hd; exact absurd (Finset.mem_univ d) hd
    change w.1 ⬝ᵥ (psiMap V x).1 + w.2 ⬝ᵥ (psiMap V x).2 = 0 at h0
    rw [hpsi1, hpsi2] at h0
    calc ((dirVec d).1 • w.1 + (dirVec d).2 • w.2) ⬝ᵥ v
        = (dirVec d).1 * (w.1 ⬝ᵥ v) + (dirVec d).2 * (w.2 ⬝ᵥ v) := by
            simp [add_dotProduct, smul_dotProduct]
      _ = w.1 ⬝ᵥ ((dirVec d).1 • v) + w.2 ⬝ᵥ ((dirVec d).2 • v) := by
            simp [dotProduct_smul]
      _ = 0 := h0
  · intro hw
    ext ⟨y, x, rfl⟩
    change w.1 ⬝ᵥ (∑ d : Dir F, (dirVec d).1 • (x d).1) +
           w.2 ⬝ᵥ (∑ d : Dir F, (dirVec d).2 • (x d).1) = 0
    rw [dotProduct_sum, dotProduct_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h1 := hw d (x d).1 (x d).2
    calc w.1 ⬝ᵥ ((dirVec d).1 • (x d).1) + w.2 ⬝ᵥ ((dirVec d).2 • (x d).1)
        = ((dirVec d).1 • w.1 + (dirVec d).2 • w.2) ⬝ᵥ (x d).1 := by
            simp [dotProduct_smul, add_dotProduct, smul_dotProduct]
      _ = 0 := h1

lemma finrank_WSub_add_totalSlices (V : Dir F → Submodule F (Fin r → F)) :
    2 * r + Module.finrank F (LinearMap.ker (psiMap V)) ≤
      Module.finrank F (WSub V) + totalSlices V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (pairPsiRange V)
  rw [ker_pairPsiRange] at h1
  have hprod : Module.finrank F ((Fin r → F) × (Fin r → F)) = 2 * r := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  rw [hprod] at h1
  have h2 : Module.finrank F (LinearMap.range (pairPsiRange V)) ≤
      Module.finrank F (LinearMap.range (psiMap V)) := by
    calc Module.finrank F (LinearMap.range (pairPsiRange V))
        ≤ Module.finrank F (Module.Dual F (LinearMap.range (psiMap V))) :=
          Submodule.finrank_le _
      _ = Module.finrank F (LinearMap.range (psiMap V)) :=
          Subspace.dual_finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker (psiMap V)
  have hpi : Module.finrank F (∀ d : Dir F, V d) = totalSlices V := by
    simp [totalSlices, Module.finrank_pi_fintype]
  rw [hpi] at h3
  omega

/-- Restricting `w ∈ W` to the linear functional `uv ↦ w.2 ⬝ᵥ uv.2` on `U_bad`. -/
def pairWUBad (V : Dir F → Submodule F (Fin r → F)) :
    WSub V →ₗ[F] Module.Dual F (UBad V) where
  toFun w :=
    { toFun := fun uv => w.1.2 ⬝ᵥ uv.1.2
      map_add' := fun u₁ u₂ => by simp [dotProduct_add]
      map_smul' := fun c u => by simp [dotProduct_smul] }
  map_add' w₁ w₂ := by ext uv; simp [add_dotProduct]
  map_smul' c w := by ext uv; simp [smul_dotProduct]

omit [Fintype F] [DecidableEq F] in
lemma finrank_WClean_add_UBad (V : Dir F → Submodule F (Fin r → F)) :
    Module.finrank F (WSub V) ≤
      Module.finrank F (WClean V) + Module.finrank F (UBad V) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (pairWUBad V)
  have hrange : Module.finrank F (LinearMap.range (pairWUBad V)) ≤
      Module.finrank F (UBad V) := by
    calc Module.finrank F (LinearMap.range (pairWUBad V))
        ≤ Module.finrank F (Module.Dual F (UBad V)) := Submodule.finrank_le _
      _ = Module.finrank F (UBad V) := Subspace.dual_finrank_eq
  have hker : Module.finrank F (LinearMap.ker (pairWUBad V)) = Module.finrank F (WClean V) := by
    refine LinearEquiv.finrank_eq ?_
    exact
      { toFun := fun w => ⟨w.1.1, w.1.2, fun uv huv => by
          have hw := w.2
          rw [LinearMap.mem_ker] at hw
          have h0 : pairWUBad V w.1 ⟨uv, huv⟩ = 0 := by rw [hw]; rfl
          exact h0⟩
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, by
          rw [LinearMap.mem_ker]
          ext ⟨uv, huv⟩
          exact w.2.2 uv huv⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  omega

/-- Existence of two distinct nonzero elements in any finite field of cardinality `≥ 3`. -/
lemma exists_two_distinct_nonzero (hq : 3 ≤ Fintype.card F) :
    ∃ c₁ c₂ : F, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ ≠ c₂ := by
  have hcard : 2 ≤ (Finset.univ.erase (0 : F)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase (0 : F)).card)
  exact ⟨c₁, c₂, (Finset.mem_erase.mp hc₁).1, (Finset.mem_erase.mp hc₂).1, hne⟩

/-- Explicit injective syzygy embedding `ι : U_bad →ₗ[F] ker(Ψ)` for any two distinct nonzero
scalars `c₁, c₂ ∈ Fˣ` (Lemma 1). -/
def iotaMap (V : Dir F → Submodule F (Fin r → F)) (c₁ c₂ : F)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    UBad V →ₗ[F] (∀ d : Dir F, V d) where
  toFun uv d :=
    if h0 : d = some 0 then
      ⟨(c₂ - c₁) • uv.1.2, h0 ▸ Submodule.smul_mem _ _ uv.2.2.1⟩
    else if h1 : d = none then
      ⟨(c₁ * c₂ * (c₂ - c₁)) • uv.1.1, h1 ▸ Submodule.smul_mem _ _ uv.2.1⟩
    else if h2 : d = some c₁ then
      ⟨c₂ • (c₁ • uv.1.1 - uv.1.2), h2 ▸ Submodule.smul_mem _ _ (uv.2.2.2 c₁ hc₁)⟩
    else if h3 : d = some c₂ then
      ⟨(-c₁) • (c₂ • uv.1.1 - uv.1.2), h3 ▸ Submodule.smul_mem _ _ (uv.2.2.2 c₂ hc₂)⟩
    else 0
  map_add' x y := by
    funext d
    apply Subtype.ext
    ext i
    by_cases h0 : d = some 0
    · subst h0; simp
    · by_cases h1 : d = none
      · subst h1; simp
      · by_cases h2 : d = some c₁
        · subst h2; simp [h0, h1]; ring
        · by_cases h3 : d = some c₂
          · subst h3; simp [h0, h1, h2]; ring
          · simp [h0, h1, h2, h3]
  map_smul' a x := by
    funext d
    apply Subtype.ext
    ext i
    by_cases h0 : d = some 0
    · subst h0; simp; ring
    · by_cases h1 : d = none
      · subst h1; simp; ring
      · by_cases h2 : d = some c₁
        · subst h2; simp [h0, h1]; ring
        · by_cases h3 : d = some c₂
          · subst h3; simp [h0, h1, h2]; ring
          · simp [h0, h1, h2, h3]

lemma psiMap_comp_iotaMap (V : Dir F → Submodule F (Fin r → F)) (c₁ c₂ : F)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hne : c₁ ≠ c₂) (uv : UBad V) :
    psiMap V (iotaMap V c₁ c₂ hc₁ hc₂ uv) = 0 := by
  let S : Finset (Dir F) := {some 0, none, some c₁, some c₂}
  have hsupp : ∀ d : Dir F, d ∉ S → iotaMap V c₁ c₂ hc₁ hc₂ uv d = 0 := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rcases hd with ⟨h0, h1, h2, h3⟩
    simp [iotaMap, h0, h1, h2, h3]
  have h10 : (some 0 : Dir F) ≠ none := by simp
  have h20 : (some c₁ : Dir F) ≠ some 0 := by simp [hc₁]
  have h30 : (some c₂ : Dir F) ≠ some 0 := by simp [hc₂]
  have h21 : (some c₁ : Dir F) ≠ none := by simp
  have h31 : (some c₂ : Dir F) ≠ none := by simp
  have h32 : (some c₂ : Dir F) ≠ some c₁ := by simp [hne.symm]
  have hsum1 : ∑ d : Dir F, (dirVec d).1 • (iotaMap V c₁ c₂ hc₁ hc₂ uv d).1 =
      ∑ d ∈ S, (dirVec d).1 • (iotaMap V c₁ c₂ hc₁ hc₂ uv d).1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd => ?_
    simp [hsupp d hd]
  have hsum2 : ∑ d : Dir F, (dirVec d).2 • (iotaMap V c₁ c₂ hc₁ hc₂ uv d).1 =
      ∑ d ∈ S, (dirVec d).2 • (iotaMap V c₁ c₂ hc₁ hc₂ uv d).1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd => ?_
    simp [hsupp d hd]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change (∑ d : Dir F, (dirVec d).1 • (iotaMap V c₁ c₂ hc₁ hc₂ uv d).1) i = 0
    rw [hsum1]
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, h10, h20.symm, h30.symm, h21.symm, h31.symm, h32.symm,
      or_self, not_false_eq_true]
    simp only [iotaMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, h10.symm, h20, h21,
      h30, h31, h32, dirVec_some, dirVec_none, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    ring
  · change (∑ d : Dir F, (dirVec d).2 • (iotaMap V c₁ c₂ hc₁ hc₂ uv d).1) i = 0
    rw [hsum2]
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, h10, h20.symm, h30.symm, h21.symm, h31.symm, h32.symm,
      or_self, not_false_eq_true]
    simp only [iotaMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, h10.symm, h20, h21,
      h30, h31, h32, dirVec_some, dirVec_none, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    ring

omit [Fintype F] in
lemma iotaMap_injective (V : Dir F → Submodule F (Fin r → F)) (c₁ c₂ : F)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hne : c₁ ≠ c₂) :
    Function.Injective (iotaMap V c₁ c₂ hc₁ hc₂) := by
  rw [injective_iff_map_eq_zero]
  intro uv huv
  have hsub : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hprod : c₁ * c₂ * (c₂ - c₁) ≠ 0 := mul_ne_zero (mul_ne_zero hc₁ hc₂) hsub
  have hv0 : (c₂ - c₁) • uv.1.2 = 0 := by
    have h := congr_arg (fun f => (f (some 0)).1) huv
    simpa [iotaMap] using h
  have hu0 : (c₁ * c₂ * (c₂ - c₁)) • uv.1.1 = 0 := by
    have h := congr_arg (fun f => (f none).1) huv
    simpa [iotaMap] using h
  have hv : uv.1.2 = 0 := (smul_eq_zero.mp hv0).resolve_left hsub
  have hu : uv.1.1 = 0 := (smul_eq_zero.mp hu0).resolve_left hprod
  apply Subtype.ext
  exact Prod.ext hu hv

/-- **Lemma 1 (`dim_W_clean_ge`):** Over any finite field `F` with `|F| ≥ 3`,
`2 * r ≤ finrank F (WClean V) + totalSlices V`. -/
theorem dim_W_clean_ge (hq : 3 ≤ Fintype.card F) (V : Dir F → Submodule F (Fin r → F)) :
    2 * r ≤ Module.finrank F (WClean V) + totalSlices V := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := exists_two_distinct_nonzero hq
  let ι : UBad V →ₗ[F] LinearMap.ker (psiMap V) :=
    LinearMap.codRestrict (LinearMap.ker (psiMap V)) (iotaMap V c₁ c₂ hc₁ hc₂)
      (fun uv => by rw [LinearMap.mem_ker]; exact psiMap_comp_iotaMap V c₁ c₂ hc₁ hc₂ hne uv)
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    exact iotaMap_injective V c₁ c₂ hc₁ hc₂ hne (congr_arg Subtype.val hxy)
  have hker_ge : Module.finrank F (UBad V) ≤ Module.finrank F (LinearMap.ker (psiMap V)) :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  have hW := finrank_WSub_add_totalSlices V
  have hC := finrank_WClean_add_UBad V
  omega

/-- If `|F| ≥ 3` and `K < 2 * r`, then `W_clean` contains a nonzero dual vector `(wA, wB)`. -/
theorem exists_nonzero_W_clean (hq : 3 ≤ Fintype.card F)
    (V : Dir F → Submodule F (Fin r → F)) (hK : totalSlices V < 2 * r) :
    ∃ w ∈ WClean V, w ≠ 0 := by
  have hdim : 0 < Module.finrank F (WClean V) := by
    have h := dim_W_clean_ge hq V
    omega
  have hnt : Nontrivial (WClean V) := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨⟨w, hw⟩, hne⟩ := exists_ne (0 : WClean V)
  exact ⟨w, hw, fun h0 => hne (Subtype.ext h0)⟩

end LinearAlgebraCore

section PolynomialAlgebra

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
lemma card_field_ge_two : 2 ≤ Fintype.card F := Fintype.one_lt_card

omit [DecidableEq F] in
lemma card_cast_eq_zero : ((Fintype.card F : ℕ) : F) = 0 := by
  have hsum : ∑ _ : F, (1 : F) = ((Fintype.card F : ℕ) : F) := by simp
  have hshift : ∑ x : F, (x + 1) = ∑ x : F, x := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : F)) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, hsum] at hshift
  linear_combination hshift

omit [DecidableEq F] in
lemma card_sub_one_cast_eq_neg_one : (((Fintype.card F - 1 : ℕ) : F)) = -1 := by
  have h2 := card_field_ge_two (F := F)
  have h1 : 1 ≤ Fintype.card F := by omega
  rw [Nat.cast_sub h1, card_cast_eq_zero, Nat.cast_one, zero_sub]

lemma mvPoly_totalDegree_neg {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree ≤ p.totalDegree := by
  have hneg : -p = MvPolynomial.C (-1 : R) * p := by simp
  rw [hneg]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

lemma poly_natDegree_sum_le {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ m) :
    (∑ i ∈ s, f i).natDegree ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (h a (Finset.mem_insert_self a s))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma mvPoly_totalDegree_sub {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max le_rfl (mvPoly_totalDegree_neg q))

lemma mvPoly_totalDegree_prod {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

lemma mvPoly_totalDegree_sum {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

/-- Explicit Lagrange interpolation polynomial over a finite field `F` of degree `≤ q - 1`:
`interpPoly g = ∑ t : F, g(t) * (1 - (X - t)^(q - 1))`. -/
noncomputable def interpPoly (g : F → F) : Polynomial F :=
  ∑ t : F, Polynomial.C (g t) * (1 - (Polynomial.X - Polynomial.C t) ^ (Fintype.card F - 1))

omit [DecidableEq F] in
lemma eval_interpPoly (g : F → F) (x : F) : (interpPoly g).eval x = g x := by
  have hev : (interpPoly g).eval x = Polynomial.evalRingHom x (interpPoly g) := rfl
  rw [hev, interpPoly, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_eq_single x]
  · have hpos : Fintype.card F - 1 ≠ 0 := by
      have := card_field_ge_two (F := F); omega
    simp [zero_pow hpos]
  · intro t _ htx
    have hne : x - t ≠ 0 := sub_ne_zero.mpr (Ne.symm htx)
    rw [FiniteField.pow_card_sub_one_eq_one _ hne, sub_self, mul_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

omit [DecidableEq F] in
lemma natDegree_interpPoly_le (g : F → F) : (interpPoly g).natDegree ≤ Fintype.card F - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine (Polynomial.natDegree_pow_le).trans ?_
  have hlin : (Polynomial.X - Polynomial.C t).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left _ hlin).trans (by simp)

omit [DecidableEq F] in
lemma coeff_interpPoly_mem {r : ℕ} (S : Submodule F (Fin r → F))
    (g : F → S) (m : ℕ) :
    (fun k => (interpPoly (fun t => (g t).1 k)).coeff m) ∈ S := by
  have hEq :
      (fun k => (interpPoly (fun t => (g t).1 k)).coeff m) =
      ∑ t : F, ((1 - (Polynomial.X - Polynomial.C t) ^ (Fintype.card F - 1)).coeff m) • (g t).1 := by
    ext k
    have hc : (interpPoly (fun t => (g t).1 k)).coeff m =
        Polynomial.lcoeff F m (interpPoly (fun t => (g t).1 k)) := rfl
    rw [hc, interpPoly, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hEq]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (g t).2

/-- Linear form `u₁ * X₀ + u₂ * X₁ ∈ F[X₀, X₁]` for direction `d : Dir F`. -/
noncomputable def dirLinearForm (d : Dir F) : MvPolynomial (Fin 2) F :=
  MvPolynomial.C (dirVec d).1 * MvPolynomial.X 0 + MvPolynomial.C (dirVec d).2 * MvPolynomial.X 1

/-- Substitution of `dirLinearForm d` into a univariate polynomial `P : Polynomial F`. -/
noncomputable def substDir (d : Dir F) (P : Polynomial F) : MvPolynomial (Fin 2) F :=
  Polynomial.aeval (dirLinearForm d) P

omit [Fintype F] [DecidableEq F] in
lemma eval_dirLinearForm (d : Dir F) (x y : F) :
    MvPolynomial.eval ![x, y] (dirLinearForm d) = dirEval d (x, y) := by
  simp [dirLinearForm, dirEval]

omit [Fintype F] [DecidableEq F] in
lemma eval_substDir (d : Dir F) (P : Polynomial F) (x y : F) :
    MvPolynomial.eval ![x, y] (substDir d P) = P.eval (dirEval d (x, y)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [substDir, map_add, Polynomial.eval_add]
      rw [← substDir, ← substDir, hp, hq]
  | monomial n a =>
      simp only [substDir, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul,
        MvPolynomial.eval_C, map_pow, eval_dirLinearForm, Polynomial.eval_monomial]

omit [Fintype F] [DecidableEq F] in
lemma totalDegree_dirLinearForm_le (d : Dir F) :
    (dirLinearForm d).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

omit [Fintype F] [DecidableEq F] in
lemma totalDegree_substDir_le (d : Dir F) (P : Polynomial F) :
    (substDir d P).totalDegree ≤ P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [substDir, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  refine (mvPoly_totalDegree_sum _ _).trans ?_
  refine Finset.sup_le fun i hi => ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (MvPolynomial.C (P.coeff i) : MvPolynomial (Fin 2) F).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [hC, zero_add]
  have hpow : ((dirLinearForm d) ^ i).totalDegree ≤ i * (dirLinearForm d).totalDegree :=
    MvPolynomial.totalDegree_pow _ _
  have hlin := totalDegree_dirLinearForm_le d
  have hmul : i * (dirLinearForm d).totalDegree ≤ i * 1 := Nat.mul_le_mul_left i hlin
  rw [mul_one] at hmul
  omega

omit [Fintype F] [DecidableEq F] in
lemma pderiv_zero_dirLinearForm (d : Dir F) :
    MvPolynomial.pderiv 0 (dirLinearForm d) = MvPolynomial.C (dirVec d).1 := by
  simp [dirLinearForm, MvPolynomial.pderiv_X]

omit [Fintype F] [DecidableEq F] in
lemma pderiv_one_dirLinearForm (d : Dir F) :
    MvPolynomial.pderiv 1 (dirLinearForm d) = MvPolynomial.C (dirVec d).2 := by
  simp [dirLinearForm, MvPolynomial.pderiv_X]

omit [Fintype F] [DecidableEq F] in
lemma pderiv_zero_substDir (d : Dir F) (P : Polynomial F) :
    MvPolynomial.pderiv 0 (substDir d P) =
      MvPolynomial.C (dirVec d).1 * substDir d P.derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [substDir, map_add]
      rw [← substDir, ← substDir, hp, hq]
      simp [substDir, mul_add]
  | monomial n a =>
      cases n with
      | zero =>
          simp [substDir]
      | succ k =>
          have hcast : MvPolynomial.C (a * ((k : F) + 1)) =
              MvPolynomial.C a * ((k : MvPolynomial (Fin 2) F) + 1) := by
            simp only [map_mul, map_add, map_natCast, map_one]
          simp only [substDir, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
            MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
            zero_mul, zero_add, Derivation.leibniz_pow, pderiv_zero_dirLinearForm,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hcast]
          ring

omit [Fintype F] [DecidableEq F] in
lemma pderiv_one_substDir (d : Dir F) (P : Polynomial F) :
    MvPolynomial.pderiv 1 (substDir d P) =
      MvPolynomial.C (dirVec d).2 * substDir d P.derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [substDir, map_add]
      rw [← substDir, ← substDir, hp, hq]
      simp [substDir, mul_add]
  | monomial n a =>
      cases n with
      | zero =>
          simp [substDir]
      | succ k =>
          have hcast : MvPolynomial.C (a * ((k : F) + 1)) =
              MvPolynomial.C a * ((k : MvPolynomial (Fin 2) F) + 1) := by
            simp only [map_mul, map_add, map_natCast, map_one]
          simp only [substDir, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
            MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
            zero_mul, zero_add, Derivation.leibniz_pow, pderiv_one_dirLinearForm,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hcast]
          ring

omit [Fintype F] [DecidableEq F] in
lemma isHomogeneous_dirLinearForm (d : Dir F) :
    (dirLinearForm d).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.add ?_ ?_
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (dirVec d).1).mul
      (MvPolynomial.isHomogeneous_X F (0 : Fin 2))
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (dirVec d).2).mul
      (MvPolynomial.isHomogeneous_X F (1 : Fin 2))

omit [Fintype F] [DecidableEq F] in
lemma weight_one_eq_degree (s : Fin 2 →₀ ℕ) : Finsupp.weight 1 s = Finsupp.degree s := by
  simp only [Finsupp.weight_apply, Finsupp.degree_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rfl

omit [Fintype F] [DecidableEq F] in
lemma homogeneousComponent_of_isHomogeneous_same {P : MvPolynomial (Fin 2) F} {m : ℕ}
    (h : P.IsHomogeneous m) :
    MvPolynomial.homogeneousComponent m P = P := by
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hs
  · rfl
  · by_contra hne
    have hw := h (Ne.symm hne)
    rw [weight_one_eq_degree] at hw
    exact hs hw

omit [Fintype F] [DecidableEq F] in
lemma homogeneousComponent_of_isHomogeneous_ne {P : MvPolynomial (Fin 2) F} {m k : ℕ}
    (h : P.IsHomogeneous k) (hne : m ≠ k) :
    MvPolynomial.homogeneousComponent m P = 0 := by
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hs
  · by_contra hc
    have hw := h hc
    rw [weight_one_eq_degree] at hw
    exact hne (hs.symm.trans hw)
  · rfl

omit [Fintype F] [DecidableEq F] in
lemma homogeneousComponent_substDir_of_natDegree_le (d : Dir F) (P : Polynomial F) (m : ℕ)
    (hm : P.natDegree ≤ m) :
    MvPolynomial.homogeneousComponent m (substDir d P) =
      MvPolynomial.C (P.coeff m) * (dirLinearForm d) ^ m := by
  have hP : P = ∑ i ∈ Finset.range (m + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hm)
  conv_lhs => rw [hP]
  simp only [substDir, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  rw [Finset.sum_eq_single m]
  · have hhom : (MvPolynomial.C (P.coeff m) * (dirLinearForm d) ^ m).IsHomogeneous m := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (P.coeff m)).mul
        ((isHomogeneous_dirLinearForm d).pow m)
    exact homogeneousComponent_of_isHomogeneous_same hhom
  · intro i _ him
    have hhom : (MvPolynomial.C (P.coeff i) * (dirLinearForm d) ^ i).IsHomogeneous i := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (P.coeff i)).mul
        ((isHomogeneous_dirLinearForm d).pow i)
    exact homogeneousComponent_of_isHomogeneous_ne hhom him.symm
  · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm'

omit [Fintype F] [DecidableEq F] in
lemma homogeneousComponent_X_mul (i : Fin 2) (P : MvPolynomial (Fin 2) F) (n : ℕ) :
    MvPolynomial.homogeneousComponent (n + 1) (MvPolynomial.X i * P) =
      MvPolynomial.X i * MvPolynomial.homogeneousComponent n P := by
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hle : Finsupp.single i 1 ≤ s
  · have hs : s = Finsupp.single i 1 + (s - Finsupp.single i 1) := by
      ext j
      have hj : Finsupp.single i 1 j ≤ s j := hle j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    have hdeg : Finsupp.degree s = Finsupp.degree (s - Finsupp.single i 1) + 1 := by
      have hdeg_eq : ∀ t : Fin 2 →₀ ℕ, Finsupp.degree t = t 0 + t 1 := fun t => by
        rw [Finsupp.degree_apply, ← Fin.sum_univ_two]
        exact Finsupp.sum_fintype t (fun _ e => e) (fun _ => rfl)
      let t : Fin 2 →₀ ℕ := s - Finsupp.single i 1
      change Finsupp.degree s = Finsupp.degree t + 1
      rw [hdeg_eq s, hdeg_eq t]
      have h0 : s 0 = Finsupp.single i 1 0 + t 0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hs
      have h1 : s 1 = Finsupp.single i 1 1 + t 1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hs
      fin_cases i
      · have hs0 : Finsupp.single (0 : Fin 2) 1 0 = 1 := by simp
        have hs1 : Finsupp.single (0 : Fin 2) 1 1 = 0 := by simp
        change s 0 = Finsupp.single (0 : Fin 2) 1 0 + t 0 at h0
        change s 1 = Finsupp.single (0 : Fin 2) 1 1 + t 1 at h1
        omega
      · have hs0 : Finsupp.single (1 : Fin 2) 1 0 = 0 := by simp
        have hs1 : Finsupp.single (1 : Fin 2) 1 1 = 1 := by simp
        change s 0 = Finsupp.single (1 : Fin 2) 1 0 + t 0 at h0
        change s 1 = Finsupp.single (1 : Fin 2) 1 1 + t 1 at h1
        omega
    conv_lhs => rw [hs, MvPolynomial.coeff_X_mul]
    conv_rhs => rw [hs, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_homogeneousComponent]
    rw [← hs, hdeg]
    simp
  · have hzero : ∀ Q : MvPolynomial (Fin 2) F, (MvPolynomial.X i * Q).coeff s = 0 := by
      intro Q
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      rw [ite_eq_right_iff]
      intro h; exact absurd h hle
    rw [hzero, hzero]
    simp

omit [Fintype F] [DecidableEq F] in
lemma homogeneousComponent_eq_zero_of_totalDegree_lt {P : MvPolynomial (Fin 2) F} {m : ℕ}
    (h : P.totalDegree < m) :
    MvPolynomial.homogeneousComponent m P = 0 :=
  MvPolynomial.homogeneousComponent_eq_zero m P h

/-- Any reduced bivariate polynomial over `F` (individual degrees `< |F|`) that vanishes at all
points of `F × F` is the zero polynomial. -/
lemma mvPoly_eq_zero_of_deg_lt_card_of_eval_eq_zero (N : MvPolynomial (Fin 2) F)
    (hdeg : ∀ s ∈ N.support, s 0 < Fintype.card F ∧ s 1 < Fintype.card F)
    (heval : ∀ x y : F, MvPolynomial.eval ![x, y] N = 0) :
    N = 0 := by
  let q := Fintype.card F
  -- Rewrite `N` by fixing `y` to get a univariate polynomial in `X` of degree `< q`.
  have hcoeff_y : ∀ (a : ℕ) (y : F),
      (∑ b ∈ Finset.range q, N.coeff (Finsupp.single 0 a + Finsupp.single 1 b) * y ^ b) = 0 := by
    intro a y
    let P_y : Polynomial F :=
      ∑ i ∈ Finset.range q,
        Polynomial.C (∑ j ∈ Finset.range q,
          N.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * y ^ j) * Polynomial.X ^ i
    have hPy_eval : ∀ x : F, P_y.eval x = MvPolynomial.eval ![x, y] N := by
      intro x
      have hev : P_y.eval x = Polynomial.evalRingHom x P_y := rfl
      rw [hev]
      simp only [P_y, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      rw [MvPolynomial.eval_eq']
      have hsupp : N.support ⊆ Finset.image
          (fun p : ℕ × ℕ => Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
          (Finset.range q ×ˢ Finset.range q) := by
        intro s hs
        rw [Finset.mem_image]
        refine ⟨(s 0, s 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hdeg s hs).1,
          Finset.mem_range.mpr (hdeg s hs).2⟩, ?_⟩
        ext j; fin_cases j <;> simp
      symm
      rw [Finset.sum_subset hsupp (fun s _ hs => by simp [MvPolynomial.notMem_support_iff.mp hs])]
      rw [Finset.sum_image]
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.prod_univ_two]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc, mul_comm, mul_left_comm]
      · intro p₁ _ p₂ _ hp
        have h0 := congr_arg (fun f => f 0) hp
        have h1 := congr_arg (fun f => f 1) hp
        simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
        exact Prod.ext (by simpa using h0) (by simpa using h1)
    have hPy_zero : P_y = 0 := by
      by_contra hne
      have hdegP : P_y.natDegree < q := by
        refine (poly_natDegree_sum_le (Finset.range q) _ (q - 1) fun i hi => ?_).trans_lt ?_
        · refine (Polynomial.natDegree_mul_le).trans ?_
          simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
          have := Finset.mem_range.mp hi
          omega
        · have := card_field_ge_two (F := F); omega
      have hcard_roots : q ≤ P_y.roots.card := by
        have hsub : (Finset.univ : Finset F).val ≤ P_y.roots := by
          rw [Multiset.le_iff_subset (Finset.univ.nodup)]
          intro x _
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, hPy_eval, heval]
        simpa [q] using Multiset.card_le_card hsub
      have hlt := Polynomial.card_roots' P_y
      omega
    have hca : Polynomial.lcoeff F a P_y = 0 := by rw [hPy_zero, map_zero]
    by_cases ha : a < q
    · have hca' : (∑ i ∈ Finset.range q,
          (Polynomial.C (∑ j ∈ Finset.range q,
            N.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * y ^ j) * Polynomial.X ^ i).coeff a) = 0 := by
        simpa only [P_y, map_sum, Polynomial.lcoeff_apply] using hca
      rw [Finset.sum_eq_single a] at hca'
      · simpa only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] using hca'
      · intro i _ hia
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h => absurd h.symm hia)]
      · intro ha'; exact absurd (Finset.mem_range.mpr ha) ha'
    · refine Finset.sum_eq_zero fun b _ => ?_
      have h0 : N.coeff (Finsupp.single 0 a + Finsupp.single 1 b) = 0 := by
        by_contra hne
        have hlt := (hdeg _ (MvPolynomial.mem_support_iff.mpr hne)).1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hlt
        omega
      simp [h0]
  -- Now for each `a`, the polynomial in `y` has degree `< q` and vanishes on all of `F`.
  have hcoeff_all : ∀ a b : ℕ, N.coeff (Finsupp.single 0 a + Finsupp.single 1 b) = 0 := by
    intro a b
    let Q_a : Polynomial F :=
      ∑ j ∈ Finset.range q,
        Polynomial.C (N.coeff (Finsupp.single 0 a + Finsupp.single 1 j)) * Polynomial.X ^ j
    have hQa_zero : Q_a = 0 := by
      by_contra hne
      have hdegQ : Q_a.natDegree < q := by
        refine (poly_natDegree_sum_le (Finset.range q) _ (q - 1) fun j hj => ?_).trans_lt ?_
        · refine (Polynomial.natDegree_mul_le).trans ?_
          simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
          have := Finset.mem_range.mp hj
          omega
        · have := card_field_ge_two (F := F); omega
      have hcard_roots : q ≤ Q_a.roots.card := by
        have hsub : (Finset.univ : Finset F).val ≤ Q_a.roots := by
          rw [Multiset.le_iff_subset (Finset.univ.nodup)]
          intro y _
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
          have hev : Q_a.eval y = Polynomial.evalRingHom y Q_a := rfl
          rw [hev]
          simpa [Q_a, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X] using hcoeff_y a y
        simpa [q] using Multiset.card_le_card hsub
      have hlt := Polynomial.card_roots' Q_a
      omega
    by_cases hb : b < q
    · have hcb : Polynomial.lcoeff F b Q_a = 0 := by rw [hQa_zero, map_zero]
      simp only [Q_a, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcb
      rw [Finset.sum_eq_single b] at hcb
      · simpa using hcb
      · intro j _ hjb; simp [hjb.symm]
      · intro hb'; exact absurd (Finset.mem_range.mpr hb) hb'
    · by_contra hne
      have hlt := (hdeg _ (MvPolynomial.mem_support_iff.mpr hne)).2
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hlt
      omega
  ext s
  have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext j; fin_cases j <;> simp
  rw [AddMonoidAlgebra.coeff_zero]
  conv_lhs => rw [hs]
  exact hcoeff_all (s 0) (s 1)

/-- **Exact vanishing characterization for degree-`≤ q` polynomials over `F × F`:**
Every `M ∈ F[X₀, X₁]` of total degree `≤ q` vanishing on all of `F × F` equals
`cX * (X₀^q - X₀) + cY * (X₁^q - X₁)`. -/
lemma mvPoly_vanishing_of_totalDegree_le_card (M : MvPolynomial (Fin 2) F)
    (hdeg : M.totalDegree ≤ Fintype.card F)
    (heval : ∀ x y : F, MvPolynomial.eval ![x, y] M = 0) :
    ∃ cX cY : F,
      M = MvPolynomial.C cX * (MvPolynomial.X 0 ^ Fintype.card F - MvPolynomial.X 0) +
          MvPolynomial.C cY * (MvPolynomial.X 1 ^ Fintype.card F - MvPolynomial.X 1) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := card_field_ge_two
  let cX := M.coeff (Finsupp.single 0 q)
  let cY := M.coeff (Finsupp.single 1 q)
  let N := M - MvPolynomial.C cX * (MvPolynomial.X 0 ^ q - MvPolynomial.X 0) -
      MvPolynomial.C cY * (MvPolynomial.X 1 ^ q - MvPolynomial.X 1)
  have hNeval : ∀ x y : F, MvPolynomial.eval ![x, y] N = 0 := by
    intro x y
    simp only [N, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, heval x y]
    rw [FiniteField.pow_card, FiniteField.pow_card]
    ring
  have hNdeg : ∀ s ∈ N.support, s 0 < q ∧ s 1 < q := by
    intro s hs
    have hNcoeff : N.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hsum_le : s 0 + s 1 ≤ q := by
      have htotN : N.totalDegree ≤ q := by
        refine (mvPoly_totalDegree_sub _ _).trans (max_le ?_ ?_)
        · refine (mvPoly_totalDegree_sub _ _).trans (max_le hdeg ?_)
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine (mvPoly_totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [MvPolynomial.totalDegree_X_pow]
          · rw [MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine (mvPoly_totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [MvPolynomial.totalDegree_X_pow]
          · rw [MvPolynomial.totalDegree_X]; omega
      have hle := MvPolynomial.le_totalDegree hs
      have hsum : s.sum (fun _ e => e) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have hne0 : s ≠ Finsupp.single 0 q := by
      intro hEq
      subst hEq
      apply hNcoeff
      have h10 : Finsupp.single (0 : Fin 2) q ≠ Finsupp.single 1 q := by
        intro h; have := congr_arg (fun f => f 0) h; simp at this; omega
      have h11 : Finsupp.single (0 : Fin 2) q ≠ Finsupp.single 0 1 := by
        intro h; have := congr_arg (fun f => f 0) h; simp at this; omega
      have h12 : Finsupp.single (0 : Fin 2) q ≠ Finsupp.single 1 1 := by
        intro h; have := congr_arg (fun f => f 0) h; simp at this; omega
      simp [N, cX, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X,
        h10.symm, h11.symm, h12.symm]
    have hne1 : s ≠ Finsupp.single 1 q := by
      intro hEq
      subst hEq
      apply hNcoeff
      have h10 : Finsupp.single (1 : Fin 2) q ≠ Finsupp.single 0 q := by
        intro h; have := congr_arg (fun f => f 1) h; simp at this; omega
      have h11 : Finsupp.single (1 : Fin 2) q ≠ Finsupp.single 0 1 := by
        intro h; have := congr_arg (fun f => f 1) h; simp at this; omega
      have h12 : Finsupp.single (1 : Fin 2) q ≠ Finsupp.single 1 1 := by
        intro h; have := congr_arg (fun f => f 1) h; simp at this; omega
      simp [N, cY, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X,
        h10.symm, h11.symm, h12.symm]
    constructor
    · by_contra hge
      have h0 : s 0 = q := by omega
      have h1 : s 1 = 0 := by omega
      apply hne0
      ext j; fin_cases j <;> simp [h0, h1]
    · by_contra hge
      have h1 : s 1 = q := by omega
      have h0 : s 0 = 0 := by omega
      apply hne1
      ext j; fin_cases j <;> simp [h0, h1]
  have hNzero := mvPoly_eq_zero_of_deg_lt_card_of_eval_eq_zero N hNdeg hNeval
  refine ⟨cX, cY, ?_⟩
  have hsub : M - (MvPolynomial.C cX * (MvPolynomial.X 0 ^ q - MvPolynomial.X 0) +
      MvPolynomial.C cY * (MvPolynomial.X 1 ^ q - MvPolynomial.X 1)) = 0 := by
    simpa [N, sub_sub] using hNzero
  exact sub_eq_zero.mp hsub

end PolynomialAlgebra

section SlicedGarblingModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

/-- A sliced linear garbling decomposition for a single output slice target `e : Fin r → F`
and gate function `f : F × F → F`, relative to direction subspaces `V : Dir F → Submodule F (Fin r → F)`. -/
structure SlicedDecomp (V : Dir F → Submodule F (Fin r → F))
    (f : F × F → F) (e : Fin r → F) where
  a : F × F → (Fin r → F)
  b : F × F → (Fin r → F)
  cA : Fin r → F
  cB : Fin r → F
  cD : Fin r → F
  p : (d : Dir F) → F → V d
  q : (d : Dir F) → F → V d
  s : (d : Dir F) → F → V d
  ha : ∀ xy : F × F, a xy = cA + ∑ d : Dir F, (p d (dirEval d xy)).1
  hb : ∀ xy : F × F, b xy = cB + ∑ d : Dir F, (q d (dirEval d xy)).1
  hDelta : ∀ xy : F × F,
    xy.1 • a xy + xy.2 • b xy - f xy • e = cD + ∑ d : Dir F, (s d (dirEval d xy)).1

/-- **Main Differential & Vanishing-Constant Identity (Lemmas 2 & 3):**
For ANY finite field `F` (any characteristic), ANY slice subspaces `V`, ANY gate polynomial
`F_poly ∈ F[X₀, X₁]` of total degree `≤ |F| - 1`, ANY target vector `e : Fin r → F`,
and ANY valid sliced linear decomposition `D` of `(x, y) ↦ eval ![x, y] F_poly`:
for every `(wA, wB) ∈ WClean V` and every `(x, y) ∈ F × F`,
`wA ⬝ᵥ D.a (x, y) + wB ⬝ᵥ D.b (x, y) = (wA ⬝ᵥ e) * (∂_x F_poly)(x, y) + (wB ⬝ᵥ e) * (∂_y F_poly)(x, y)`
with **EXACT ZERO** constant discrepancy! -/
theorem sliced_differential_identity_clean
    (V : Dir F → Submodule F (Fin r → F))
    (F_poly : MvPolynomial (Fin 2) F)
    (hFdeg : F_poly.totalDegree ≤ Fintype.card F - 1)
    (e : Fin r → F)
    (D : SlicedDecomp V (fun xy => MvPolynomial.eval ![xy.1, xy.2] F_poly) e)
    (w : (Fin r → F) × (Fin r → F)) (hw : w ∈ WClean V) :
    ∀ x y : F,
      w.1 ⬝ᵥ D.a (x, y) + w.2 ⬝ᵥ D.b (x, y) =
        (w.1 ⬝ᵥ e) * MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 F_poly) +
        (w.2 ⬝ᵥ e) * MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 F_poly) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := card_field_ge_two
  have hqm1_pos : q - 1 ≠ 0 := by omega
  let P : Dir F → Fin r → Polynomial F := fun d k => interpPoly (fun t => (D.p d t).1 k)
  let Q : Dir F → Fin r → Polynomial F := fun d k => interpPoly (fun t => (D.q d t).1 k)
  let S : Dir F → Fin r → Polynomial F := fun d k => interpPoly (fun t => (D.s d t).1 k)
  let A : Fin r → MvPolynomial (Fin 2) F := fun k =>
    MvPolynomial.C (D.cA k) + ∑ d : Dir F, substDir d (P d k)
  let B : Fin r → MvPolynomial (Fin 2) F := fun k =>
    MvPolynomial.C (D.cB k) + ∑ d : Dir F, substDir d (Q d k)
  let R_dir : Fin r → MvPolynomial (Fin 2) F := fun k =>
    MvPolynomial.C (D.cD k) + ∑ d : Dir F, substDir d (S d k)
  let M : Fin r → MvPolynomial (Fin 2) F := fun k =>
    MvPolynomial.X 0 * A k + MvPolynomial.X 1 * B k - F_poly * MvPolynomial.C (e k) - R_dir k
  have hA_eval : ∀ k x y, MvPolynomial.eval ![x, y] (A k) = D.a (x, y) k := by
    intro k x y
    have ha := congr_fun (D.ha (x, y)) k
    simp only [A, map_add, MvPolynomial.eval_C, map_sum, eval_substDir, P, eval_interpPoly]
    simpa [Pi.add_apply, Finset.sum_apply] using ha.symm
  have hB_eval : ∀ k x y, MvPolynomial.eval ![x, y] (B k) = D.b (x, y) k := by
    intro k x y
    have hb := congr_fun (D.hb (x, y)) k
    simp only [B, map_add, MvPolynomial.eval_C, map_sum, eval_substDir, Q, eval_interpPoly]
    simpa [Pi.add_apply, Finset.sum_apply] using hb.symm
  have hR_eval : ∀ k x y, MvPolynomial.eval ![x, y] (R_dir k) =
      D.cD k + ∑ d : Dir F, (D.s d (dirEval d (x, y))).1 k := by
    intro k x y
    simp only [R_dir, map_add, MvPolynomial.eval_C, map_sum, eval_substDir, S, eval_interpPoly]
  have hM_eval : ∀ k x y, MvPolynomial.eval ![x, y] (M k) = 0 := by
    intro k x y
    have hD := congr_fun (D.hDelta (x, y)) k
    simp only [M, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, hA_eval, hB_eval, hR_eval]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hD
    rw [hD, sub_self]
  have hA_deg : ∀ k, (A k).totalDegree ≤ q - 1 := fun k => by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (mvPoly_totalDegree_sum _ _).trans (Finset.sup_le fun d _ => ?_)
    exact (totalDegree_substDir_le d (P d k)).trans (natDegree_interpPoly_le _)
  have hB_deg : ∀ k, (B k).totalDegree ≤ q - 1 := fun k => by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (mvPoly_totalDegree_sum _ _).trans (Finset.sup_le fun d _ => ?_)
    exact (totalDegree_substDir_le d (Q d k)).trans (natDegree_interpPoly_le _)
  have hR_deg : ∀ k, (R_dir k).totalDegree ≤ q - 1 := fun k => by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (mvPoly_totalDegree_sum _ _).trans (Finset.sup_le fun d _ => ?_)
    exact (totalDegree_substDir_le d (S d k)).trans (natDegree_interpPoly_le _)
  have hM_deg : ∀ k, (M k).totalDegree ≤ q := fun k => by
    refine (mvPoly_totalDegree_sub _ _).trans (max_le ?_ ((hR_deg k).trans (by omega)))
    refine (mvPoly_totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]; have := hA_deg k; omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]; have := hB_deg k; omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, add_zero]; omega
  have hM_form : ∀ k : Fin r, ∃ cx cy : F,
      M k = MvPolynomial.C cx * (MvPolynomial.X 0 ^ q - MvPolynomial.X 0) +
            MvPolynomial.C cy * (MvPolynomial.X 1 ^ q - MvPolynomial.X 1) :=
    fun k => mvPoly_vanishing_of_totalDegree_le_card (M k) (hM_deg k) (hM_eval k)
  choose cX cY hcXY using hM_form
  let α : Dir F → Fin r → F := fun d k => (P d k).coeff (q - 1)
  let β : Dir F → Fin r → F := fun d k => (Q d k).coeff (q - 1)
  have hα_mem : ∀ d, α d ∈ V d := fun d => coeff_interpPoly_mem (V d) (D.p d) (q - 1)
  have hβ_mem : ∀ d, β d ∈ V d := fun d => coeff_interpPoly_mem (V d) (D.q d) (q - 1)
  -- STEP 1 (Homogeneous degree-`q` identity):
  have hhom_eq : ∀ k : Fin r,
      MvPolynomial.X 0 * (∑ d : Dir F, MvPolynomial.C (α d k) * (dirLinearForm d) ^ (q - 1)) +
      MvPolynomial.X 1 * (∑ d : Dir F, MvPolynomial.C (β d k) * (dirLinearForm d) ^ (q - 1)) =
      MvPolynomial.C (cX k) * MvPolynomial.X 0 ^ q + MvPolynomial.C (cY k) * MvPolynomial.X 1 ^ q := by
    intro k
    have hcomp := congr_arg (MvPolynomial.homogeneousComponent q) (hcXY k)
    have hq_succ : q = (q - 1) + 1 := by omega
    have hA_hom : MvPolynomial.homogeneousComponent (q - 1) (A k) =
        ∑ d : Dir F, MvPolynomial.C (α d k) * (dirLinearForm d) ^ (q - 1) := by
      simp only [A, map_add, map_sum]
      have hc0 : MvPolynomial.homogeneousComponent (q - 1) (MvPolynomial.C (D.cA k)) = 0 :=
        homogeneousComponent_of_isHomogeneous_ne (MvPolynomial.isHomogeneous_C (Fin 2) (D.cA k)) hqm1_pos
      rw [hc0, zero_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact homogeneousComponent_substDir_of_natDegree_le d (P d k) (q - 1) (natDegree_interpPoly_le _)
    have hB_hom : MvPolynomial.homogeneousComponent (q - 1) (B k) =
        ∑ d : Dir F, MvPolynomial.C (β d k) * (dirLinearForm d) ^ (q - 1) := by
      simp only [B, map_add, map_sum]
      have hc0 : MvPolynomial.homogeneousComponent (q - 1) (MvPolynomial.C (D.cB k)) = 0 :=
        homogeneousComponent_of_isHomogeneous_ne (MvPolynomial.isHomogeneous_C (Fin 2) (D.cB k)) hqm1_pos
      rw [hc0, zero_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact homogeneousComponent_substDir_of_natDegree_le d (Q d k) (q - 1) (natDegree_interpPoly_le _)
    have hFe_zero : MvPolynomial.homogeneousComponent q (F_poly * MvPolynomial.C (e k)) = 0 := by
      refine homogeneousComponent_eq_zero_of_totalDegree_lt ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
      rw [MvPolynomial.totalDegree_C, add_zero]; omega
    have hR_zero : MvPolynomial.homogeneousComponent q (R_dir k) = 0 :=
      homogeneousComponent_eq_zero_of_totalDegree_lt (by have := hR_deg k; omega)
    have hLHS : MvPolynomial.homogeneousComponent q (M k) =
        MvPolynomial.X 0 * (∑ d : Dir F, MvPolynomial.C (α d k) * (dirLinearForm d) ^ (q - 1)) +
        MvPolynomial.X 1 * (∑ d : Dir F, MvPolynomial.C (β d k) * (dirLinearForm d) ^ (q - 1)) := by
      simp only [M, map_sub, map_add, hFe_zero, hR_zero, sub_zero]
      conv_lhs => rw [hq_succ]
      rw [homogeneousComponent_X_mul, homogeneousComponent_X_mul, hA_hom, hB_hom]
    have hX_pow_hom : ∀ (i : Fin 2),
        MvPolynomial.homogeneousComponent q (MvPolynomial.X i ^ q : MvPolynomial (Fin 2) F) =
          MvPolynomial.X i ^ q := by
      intro i
      ext s
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · rfl
      · subst h2
        exfalso; apply h1
        rw [Finsupp.degree_apply]
        have hsf : ∑ j ∈ (Finsupp.single i q).support, (Finsupp.single i q) j =
            ∑ j : Fin 2, (Finsupp.single i q) j :=
          Finsupp.sum_fintype (Finsupp.single i q) (fun _ e => e) (fun _ => rfl)
        rw [hsf, Fin.sum_univ_two]
        fin_cases i <;> simp
      · rfl
    have hX_lin_zero : ∀ (i : Fin 2),
        MvPolynomial.homogeneousComponent q (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 0 := by
      intro i
      refine homogeneousComponent_eq_zero_of_totalDegree_lt ?_
      rw [MvPolynomial.totalDegree_X]
      omega
    have hX0_hom : MvPolynomial.homogeneousComponent q
        (MvPolynomial.C (cX k) * ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ^ q -
          MvPolynomial.X (0 : Fin 2))) =
        MvPolynomial.C (cX k) * (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ^ q := by
      rw [MvPolynomial.homogeneousComponent_C_mul, map_sub, hX_pow_hom 0, hX_lin_zero 0, sub_zero]
    have hX1_hom : MvPolynomial.homogeneousComponent q
        (MvPolynomial.C (cY k) * ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ^ q -
          MvPolynomial.X (1 : Fin 2))) =
        MvPolynomial.C (cY k) * (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ^ q := by
      rw [MvPolynomial.homogeneousComponent_C_mul, map_sub, hX_pow_hom 1, hX_lin_zero 1, sub_zero]
    rw [hLHS, map_add, hX0_hom, hX1_hom] at hcomp
    exact hcomp
  have hcX_eq : cX = ∑ c : F, α (some c) := by
    ext k
    have h := congr_arg (MvPolynomial.eval ![(1 : F), 0]) (hhom_eq k)
    simp only [map_add, map_mul, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, eval_dirLinearForm, one_mul, zero_mul, add_zero,
      one_pow, zero_pow (by omega : q ≠ 0), mul_one, mul_zero] at h
    rw [Fintype.sum_option] at h
    simp only [dirEval_none, zero_pow hqm1_pos, mul_zero, zero_add, dirEval_some, mul_zero,
      add_zero, one_pow, mul_one] at h
    simpa [Finset.sum_apply] using h.symm
  have hcY_eq : cY = β none + ∑ c ∈ Finset.univ.erase (0 : F), β (some c) := by
    ext k
    have h := congr_arg (MvPolynomial.eval ![(0 : F), 1]) (hhom_eq k)
    simp only [map_add, map_mul, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, eval_dirLinearForm, one_mul, zero_mul, zero_add,
      one_pow, zero_pow (by omega : q ≠ 0), mul_one, mul_zero] at h
    rw [Fintype.sum_option] at h
    simp only [dirEval_none, one_pow, mul_one, dirEval_some, zero_add] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at h
    simp only [zero_pow hqm1_pos, mul_zero, zero_add] at h
    have hsum : ∑ c ∈ Finset.univ.erase (0 : F), β (some c) k * c ^ (q - 1) =
        ∑ c ∈ Finset.univ.erase (0 : F), β (some c) k := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [FiniteField.pow_card_sub_one_eq_one c (Finset.mem_erase.mp hc).1, mul_one]
    rw [hsum] at h
    simpa [Pi.add_apply, Finset.sum_apply] using h.symm
  have hrel : ∀ c : F, c ≠ 0 →
      c • α none - β (some 0) = c • α (some c) - β (some c) := by
    intro c hc
    ext k
    have h := congr_arg (MvPolynomial.eval ![c, (-1 : F)]) (hhom_eq k)
    simp only [map_add, map_mul, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, eval_dirLinearForm] at h
    have hsum_α : ∑ d : Dir F, α d k * dirEval d (c, -1) ^ (q - 1) =
        α none k + cX k - α (some c) k := by
      rw [Fintype.sum_option]
      have hnone : dirEval (none : Dir F) (c, -1) ^ (q - 1) = 1 := by
        simpa using FiniteField.pow_card_sub_one_eq_one (-1 : F) (neg_ne_zero.mpr one_ne_zero)
      rw [hnone, mul_one]
      have hsome : ∑ c' : F, α (some c') k * dirEval (some c') (c, -1) ^ (q - 1) =
          (∑ c' : F, α (some c') k) - α (some c) k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        have hzero : dirEval (some c) (c, -1) ^ (q - 1) = 0 := by
          simp [dirEval_some, zero_pow hqm1_pos]
        rw [hzero, mul_zero, zero_add]
        have hrest : ∑ c' ∈ Finset.univ.erase c, α (some c') k * dirEval (some c') (c, -1) ^ (q - 1) =
            ∑ c' ∈ Finset.univ.erase c, α (some c') k := by
          refine Finset.sum_congr rfl fun c' hc' => ?_
          have hne : c + c' * (-1) ≠ 0 := by
            intro h0
            apply (Finset.mem_erase.mp hc').1
            linear_combination -h0
          rw [dirEval_some, FiniteField.pow_card_sub_one_eq_one _ hne, mul_one]
        rw [hrest, Finset.sum_erase_eq_sub (Finset.mem_univ c)]
      rw [hsome, hcX_eq]
      simp only [Finset.sum_apply]
      ring
    have hsum_β : ∑ d : Dir F, β d k * dirEval d (c, -1) ^ (q - 1) =
        cY k + β (some 0) k - β (some c) k := by
      rw [Fintype.sum_option]
      have hnone : dirEval (none : Dir F) (c, -1) ^ (q - 1) = 1 := by
        simpa using FiniteField.pow_card_sub_one_eq_one (-1 : F) (neg_ne_zero.mpr one_ne_zero)
      rw [hnone, mul_one]
      have hsome : ∑ c' : F, β (some c') k * dirEval (some c') (c, -1) ^ (q - 1) =
          (∑ c' : F, β (some c') k) - β (some c) k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        have hzero : dirEval (some c) (c, -1) ^ (q - 1) = 0 := by
          simp [dirEval_some, zero_pow hqm1_pos]
        rw [hzero, mul_zero, zero_add]
        have hrest : ∑ c' ∈ Finset.univ.erase c, β (some c') k * dirEval (some c') (c, -1) ^ (q - 1) =
            ∑ c' ∈ Finset.univ.erase c, β (some c') k := by
          refine Finset.sum_congr rfl fun c' hc' => ?_
          have hne : c + c' * (-1) ≠ 0 := by
            intro h0
            apply (Finset.mem_erase.mp hc').1
            linear_combination -h0
          rw [dirEval_some, FiniteField.pow_card_sub_one_eq_one _ hne, mul_one]
        rw [hrest, Finset.sum_erase_eq_sub (Finset.mem_univ c)]
      rw [hsome]
      have hcY_k : cY k = β none k + ∑ c' ∈ Finset.univ.erase (0 : F), β (some c') k := by
        have := congr_fun hcY_eq k
        simpa [Pi.add_apply, Finset.sum_apply] using this
      have hsplit : ∑ c' : F, β (some c') k =
          β (some 0) k + ∑ c' ∈ Finset.univ.erase (0 : F), β (some c') k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))).symm
      rw [hsplit, hcY_k]
      ring
    rw [hsum_α, hsum_β] at h
    have hcq : c ^ q = c := FiniteField.pow_card c
    have hm1q : (-1 : F) ^ q = -1 := FiniteField.pow_card (-1 : F)
    rw [hcq, hm1q] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h
  have hUbad : (α none, β (some 0)) ∈ UBad V := by
    refine ⟨hα_mem none, hβ_mem (some 0), fun c hc => ?_⟩
    rw [hrel c hc]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ c (hα_mem (some c))) (hβ_mem (some c))
  have hconst_zero : w.1 ⬝ᵥ cX + w.2 ⬝ᵥ cY = 0 := by
    have hwW := hw.1
    have hwB_none : ∀ v ∈ V none, w.2 ⬝ᵥ v = 0 := fun v hv => by
      simpa using hwW none v hv
    have hwA_zero : ∀ v ∈ V (some 0), w.1 ⬝ᵥ v = 0 := fun v hv => by
      simpa using hwW (some 0) v hv
    have hw_some : ∀ (c : F), ∀ v ∈ V (some c), w.1 ⬝ᵥ v + c * (w.2 ⬝ᵥ v) = 0 := fun c v hv => by
      have h := hwW (some c) v hv
      simpa [add_dotProduct, smul_dotProduct] using h
    have hterm : ∀ c : F, c ≠ 0 →
        w.1 ⬝ᵥ α (some c) + w.2 ⬝ᵥ β (some c) = w.2 ⬝ᵥ β (some 0) := by
      intro c hc
      have hdot := congr_arg (fun v => w.2 ⬝ᵥ v) (hrel c hc)
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot
      have h1 : w.2 ⬝ᵥ α none = 0 := hwB_none _ (hα_mem none)
      have h2 : w.1 ⬝ᵥ α (some c) + c * (w.2 ⬝ᵥ α (some c)) = 0 :=
        hw_some c _ (hα_mem (some c))
      rw [h1, mul_zero, zero_sub] at hdot
      linear_combination h2 + hdot
    have hsum_terms :
        ∑ c ∈ Finset.univ.erase (0 : F), (w.1 ⬝ᵥ α (some c) + w.2 ⬝ᵥ β (some c)) =
        w.1 ⬝ᵥ cX + w.2 ⬝ᵥ cY := by
      rw [Finset.sum_add_distrib, ← dotProduct_sum, ← dotProduct_sum]
      have hX_split : cX = α (some 0) + ∑ c ∈ Finset.univ.erase (0 : F), α (some c) := by
        rw [hcX_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      rw [hX_split, hcY_eq, dotProduct_add, dotProduct_add,
        hwA_zero _ (hα_mem (some 0)), hwB_none _ (hβ_mem none), zero_add, zero_add]
    have hsum_rhs :
        ∑ c ∈ Finset.univ.erase (0 : F), (w.1 ⬝ᵥ α (some c) + w.2 ⬝ᵥ β (some c)) =
        -(w.2 ⬝ᵥ β (some 0)) := by
      rw [Finset.sum_congr rfl fun c hc => hterm c (Finset.mem_erase.mp hc).1]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        nsmul_eq_mul, card_sub_one_cast_eq_neg_one, neg_one_mul]
    have hclean : w.2 ⬝ᵥ β (some 0) = 0 := hw.2 _ hUbad
    rw [← hsum_terms, hsum_rhs, hclean, neg_zero]
  -- STEP 2 (Formal differential identity via `D_w = w.1 ⬝ ∂_0 + w.2 ⬝ ∂_1`):
  have hDw_kill : ∀ (c0 : Fin r → F) (g : (d : Dir F) → F → V d),
      (∑ k : Fin r, MvPolynomial.C (w.1 k) *
        MvPolynomial.pderiv 0 (MvPolynomial.C (c0 k) +
          ∑ d : Dir F, substDir d (interpPoly (fun t => (g d t).1 k)))) +
      (∑ k : Fin r, MvPolynomial.C (w.2 k) *
        MvPolynomial.pderiv 1 (MvPolynomial.C (c0 k) +
          ∑ d : Dir F, substDir d (interpPoly (fun t => (g d t).1 k)))) = 0 := by
    intro c0 g
    simp only [map_add, MvPolynomial.pderiv_C, zero_add, map_sum,
      pderiv_zero_substDir, pderiv_one_substDir, Finset.mul_sum]
    conv_lhs =>
      arg 1; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    have hrewrite :
        ∑ k : Fin r,
          (MvPolynomial.C (w.1 k) * (MvPolynomial.C (dirVec d).1 *
            substDir d (interpPoly (fun t => (g d t).1 k)).derivative) +
           MvPolynomial.C (w.2 k) * (MvPolynomial.C (dirVec d).2 *
            substDir d (interpPoly (fun t => (g d t).1 k)).derivative)) =
        substDir d (∑ k : Fin r,
          Polynomial.C ((dirVec d).1 * w.1 k + (dirVec d).2 * w.2 k) *
            (interpPoly (fun t => (g d t).1 k)).derivative) := by
      simp only [substDir, map_sum, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
        map_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hrewrite]
    have hpoly_zero :
        (∑ k : Fin r,
          Polynomial.C ((dirVec d).1 * w.1 k + (dirVec d).2 * w.2 k) *
            (interpPoly (fun t => (g d t).1 k)).derivative) = 0 := by
      ext m
      have hlc : (∑ k : Fin r,
          Polynomial.C ((dirVec d).1 * w.1 k + (dirVec d).2 * w.2 k) *
            (interpPoly (fun t => (g d t).1 k)).derivative).coeff m =
          Polynomial.lcoeff F m (∑ k : Fin r,
          Polynomial.C ((dirVec d).1 * w.1 k + (dirVec d).2 * w.2 k) *
            (interpPoly (fun t => (g d t).1 k)).derivative) := rfl
      rw [hlc, map_sum, Polynomial.coeff_zero]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
      have hvec := coeff_interpPoly_mem (V d) (g d) (m + 1)
      have hdot := hw.1 d _ hvec
      calc ∑ k : Fin r,
            ((dirVec d).1 * w.1 k + (dirVec d).2 * w.2 k) *
              ((interpPoly (fun t => (g d t).1 k)).coeff (m + 1) * (m + 1 : F))
          = (∑ k : Fin r, ((dirVec d).1 * w.1 k + (dirVec d).2 * w.2 k) *
              (interpPoly (fun t => (g d t).1 k)).coeff (m + 1)) * (m + 1 : F) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = (((dirVec d).1 • w.1 + (dirVec d).2 • w.2) ⬝ᵥ
              (fun k => (interpPoly (fun t => (g d t).1 k)).coeff (m + 1))) * (m + 1 : F) := by
              simp [dotProduct]
        _ = 0 := by rw [hdot, zero_mul]
    rw [hpoly_zero]
    simp [substDir]
  have hDwA : (∑ k : Fin r, MvPolynomial.C (w.1 k) * MvPolynomial.pderiv 0 (A k)) +
      (∑ k : Fin r, MvPolynomial.C (w.2 k) * MvPolynomial.pderiv 1 (A k)) = 0 :=
    hDw_kill D.cA D.p
  have hDwB : (∑ k : Fin r, MvPolynomial.C (w.1 k) * MvPolynomial.pderiv 0 (B k)) +
      (∑ k : Fin r, MvPolynomial.C (w.2 k) * MvPolynomial.pderiv 1 (B k)) = 0 :=
    hDw_kill D.cB D.q
  have hDwR : (∑ k : Fin r, MvPolynomial.C (w.1 k) * MvPolynomial.pderiv 0 (R_dir k)) +
      (∑ k : Fin r, MvPolynomial.C (w.2 k) * MvPolynomial.pderiv 1 (R_dir k)) = 0 :=
    hDw_kill D.cD D.s
  have hDwM_rhs :
      (∑ k : Fin r, MvPolynomial.C (w.1 k) * MvPolynomial.pderiv 0 (M k)) +
      (∑ k : Fin r, MvPolynomial.C (w.2 k) * MvPolynomial.pderiv 1 (M k)) = 0 := by
    have hq_mv : (q : MvPolynomial (Fin 2) F) = 0 := by
      have h1 : (q : MvPolynomial (Fin 2) F) = MvPolynomial.C (q : F) := (map_natCast MvPolynomial.C q).symm
      rw [h1, card_cast_eq_zero, map_zero]
    have hp0 : ∀ k : Fin r, MvPolynomial.pderiv 0 (M k) = -MvPolynomial.C (cX k) := by
      intro k
      rw [hcXY k]
      simp only [map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
        zero_add, Derivation.leibniz_pow, MvPolynomial.pderiv_X, nsmul_eq_mul, hq_mv]
      simp
    have hp1 : ∀ k : Fin r, MvPolynomial.pderiv 1 (M k) = -MvPolynomial.C (cY k) := by
      intro k
      rw [hcXY k]
      simp only [map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
        zero_add, Derivation.leibniz_pow, MvPolynomial.pderiv_X, nsmul_eq_mul, hq_mv]
      simp
    simp only [hp0, hp1, mul_neg, Finset.sum_neg_distrib, ← map_mul, ← map_sum]
    have hsum : (∑ k : Fin r, w.1 k * cX k) + (∑ k : Fin r, w.2 k * cY k) = 0 := by
      simpa [dotProduct] using hconst_zero
    calc -(MvPolynomial.C (∑ k : Fin r, w.1 k * cX k)) +
          -(MvPolynomial.C (∑ k : Fin r, w.2 k * cY k))
        = -MvPolynomial.C ((∑ k : Fin r, w.1 k * cX k) + (∑ k : Fin r, w.2 k * cY k)) := by
            rw [map_add]; ring
      _ = 0 := by rw [hsum, map_zero, neg_zero]
  have hDwM_lhs :
      (∑ k : Fin r, MvPolynomial.C (w.1 k) * MvPolynomial.pderiv 0 (M k)) +
      (∑ k : Fin r, MvPolynomial.C (w.2 k) * MvPolynomial.pderiv 1 (M k)) =
      (∑ k : Fin r, MvPolynomial.C (w.1 k) * A k) +
      (∑ k : Fin r, MvPolynomial.C (w.2 k) * B k) -
      MvPolynomial.C (w.1 ⬝ᵥ e) * MvPolynomial.pderiv 0 F_poly -
      MvPolynomial.C (w.2 ⬝ᵥ e) * MvPolynomial.pderiv 1 F_poly := by
    have h0 : ∀ k : Fin r, MvPolynomial.pderiv 0 (M k) =
        A k + MvPolynomial.X 0 * MvPolynomial.pderiv 0 (A k) +
        MvPolynomial.X 1 * MvPolynomial.pderiv 0 (B k) -
        MvPolynomial.C (e k) * MvPolynomial.pderiv 0 F_poly -
        MvPolynomial.pderiv 0 (R_dir k) := by
      intro k
      simp only [M, map_sub, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        MvPolynomial.pderiv_C]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        mul_zero, zero_mul, add_zero, zero_add]
      ring
    have h1 : ∀ k : Fin r, MvPolynomial.pderiv 1 (M k) =
        MvPolynomial.X 0 * MvPolynomial.pderiv 1 (A k) +
        B k + MvPolynomial.X 1 * MvPolynomial.pderiv 1 (B k) -
        MvPolynomial.C (e k) * MvPolynomial.pderiv 1 F_poly -
        MvPolynomial.pderiv 1 (R_dir k) := by
      intro k
      simp only [M, map_sub, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        MvPolynomial.pderiv_C]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        mul_zero, zero_mul, add_zero, zero_add]
      ring
    have hA_term :
        (∑ k : Fin r, MvPolynomial.C (w.1 k) * (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (A k))) +
        (∑ k : Fin r, MvPolynomial.C (w.2 k) * (MvPolynomial.X 0 * MvPolynomial.pderiv 1 (A k))) = 0 := by
      calc (∑ k : Fin r, MvPolynomial.C (w.1 k) * (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (A k))) +
            (∑ k : Fin r, MvPolynomial.C (w.2 k) * (MvPolynomial.X 0 * MvPolynomial.pderiv 1 (A k)))
          = MvPolynomial.X 0 * ((∑ k : Fin r, MvPolynomial.C (w.1 k) * MvPolynomial.pderiv 0 (A k)) +
              (∑ k : Fin r, MvPolynomial.C (w.2 k) * MvPolynomial.pderiv 1 (A k))) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hDwA, mul_zero]
    have hB_term :
        (∑ k : Fin r, MvPolynomial.C (w.1 k) * (MvPolynomial.X 1 * MvPolynomial.pderiv 0 (B k))) +
        (∑ k : Fin r, MvPolynomial.C (w.2 k) * (MvPolynomial.X 1 * MvPolynomial.pderiv 1 (B k))) = 0 := by
      calc (∑ k : Fin r, MvPolynomial.C (w.1 k) * (MvPolynomial.X 1 * MvPolynomial.pderiv 0 (B k))) +
            (∑ k : Fin r, MvPolynomial.C (w.2 k) * (MvPolynomial.X 1 * MvPolynomial.pderiv 1 (B k)))
          = MvPolynomial.X 1 * ((∑ k : Fin r, MvPolynomial.C (w.1 k) * MvPolynomial.pderiv 0 (B k)) +
              (∑ k : Fin r, MvPolynomial.C (w.2 k) * MvPolynomial.pderiv 1 (B k))) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hDwB, mul_zero]
    have hF0_term :
        (∑ k : Fin r, MvPolynomial.C (w.1 k) * (MvPolynomial.C (e k) * MvPolynomial.pderiv 0 F_poly)) =
        MvPolynomial.C (w.1 ⬝ᵥ e) * MvPolynomial.pderiv 0 F_poly := by
      simp only [dotProduct, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hF1_term :
        (∑ k : Fin r, MvPolynomial.C (w.2 k) * (MvPolynomial.C (e k) * MvPolynomial.pderiv 1 F_poly)) =
        MvPolynomial.C (w.2 ⬝ᵥ e) * MvPolynomial.pderiv 1 F_poly := by
      simp only [dotProduct, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => by ring
    simp only [h0, h1, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linear_combination hA_term + hB_term - hDwR - hF0_term - hF1_term
  have hpoly_id :
      (∑ k : Fin r, MvPolynomial.C (w.1 k) * A k) +
      (∑ k : Fin r, MvPolynomial.C (w.2 k) * B k) =
      MvPolynomial.C (w.1 ⬝ᵥ e) * MvPolynomial.pderiv 0 F_poly +
      MvPolynomial.C (w.2 ⬝ᵥ e) * MvPolynomial.pderiv 1 F_poly := by
    have h := hDwM_lhs.symm.trans hDwM_rhs
    linear_combination h
  intro x y
  have hev := congr_arg (MvPolynomial.eval ![x, y]) hpoly_id
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, hA_eval, hB_eval] at hev
  simpa [dotProduct] using hev

/-- Shift a bivariate gate polynomial by secret input masks `(pA, pB)`:
`shiftPoly pA pB F_poly (X̂, Ŷ) = F_poly (X̂ - pA, Ŷ - pB)`. -/
noncomputable def shiftPoly (pA pB : F) (F_poly : MvPolynomial (Fin 2) F) :
    MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C pA,
                       MvPolynomial.X 1 - MvPolynomial.C pB] F_poly

omit [Fintype F] [DecidableEq F] in
lemma eval_shiftPoly (pA pB : F) (F_poly : MvPolynomial (Fin 2) F) (x y : F) :
    MvPolynomial.eval ![x, y] (shiftPoly pA pB F_poly) =
      MvPolynomial.eval ![x - pA, y - pB] F_poly := by
  induction F_poly using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add p q hp hq =>
      simp only [shiftPoly, map_add]
      rw [← shiftPoly, ← shiftPoly, hp, hq]
  | mul_X p i hp =>
      fin_cases i
      · simp only [Fin.zero_eta, shiftPoly, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        exact congr_arg (· * (x - pA)) hp
      · simp only [Fin.mk_one, shiftPoly, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        exact congr_arg (· * (y - pB)) hp

omit [Fintype F] [DecidableEq F] in
lemma totalDegree_shiftPoly_le (pA pB : F) (F_poly : MvPolynomial (Fin 2) F) :
    (shiftPoly pA pB F_poly).totalDegree ≤ F_poly.totalDegree := by
  have hlin : ∀ i : Fin 2,
      (![MvPolynomial.X (0 : Fin 2) - MvPolynomial.C pA,
         MvPolynomial.X (1 : Fin 2) - MvPolynomial.C pB] i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · refine (mvPoly_totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simp [MvPolynomial.totalDegree_X]
      · simp
    · refine (mvPoly_totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simp [MvPolynomial.totalDegree_X]
      · simp
  conv_lhs => rw [shiftPoly, F_poly.as_sum]
  simp only [map_sum, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (mvPoly_totalDegree_sum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (mvPoly_totalDegree_prod _ _).trans ?_
  have hstep : ∑ i ∈ s.support,
      ((![MvPolynomial.X (0 : Fin 2) - MvPolynomial.C pA,
          MvPolynomial.X (1 : Fin 2) - MvPolynomial.C pB] i) ^ s i).totalDegree ≤ s.sum (fun _ e => e) := by
    calc ∑ i ∈ s.support,
          ((![MvPolynomial.X (0 : Fin 2) - MvPolynomial.C pA,
              MvPolynomial.X (1 : Fin 2) - MvPolynomial.C pB] i) ^ s i).totalDegree
        ≤ ∑ i ∈ s.support, s i * 1 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hlin i))
      _ = s.sum (fun _ e => e) := by simp [Finsupp.sum]
  exact (show ∑ i ∈ s.support,
      ((fun i k => ![MvPolynomial.X (0 : Fin 2) - MvPolynomial.C pA,
        MvPolynomial.X (1 : Fin 2) - MvPolynomial.C pB] i ^ k) i (s i)).totalDegree ≤ s.sum (fun _ e => e)
      from hstep).trans (MvPolynomial.le_totalDegree hs)

omit [Fintype F] [DecidableEq F] in
lemma pderiv_zero_shiftPoly (pA pB : F) (F_poly : MvPolynomial (Fin 2) F) :
    MvPolynomial.pderiv 0 (shiftPoly pA pB F_poly) =
      shiftPoly pA pB (MvPolynomial.pderiv 0 F_poly) := by
  induction F_poly using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add p q hp hq =>
      simp only [shiftPoly, map_add]
      exact congr_arg₂ (· + ·) hp hq
  | mul_X p i hp =>
      fin_cases i
      · simp only [Fin.zero_eta, shiftPoly, map_mul, map_add, MvPolynomial.aeval_X,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same, map_one,
          Matrix.cons_val_zero]
        have h1 : MvPolynomial.pderiv 0 (MvPolynomial.X 0 - MvPolynomial.C pA : MvPolynomial (Fin 2) F) = 1 := by
          simp [MvPolynomial.pderiv_X]
        rw [h1]
        exact congr_arg (fun t => t * (MvPolynomial.X 0 - MvPolynomial.C pA) +
          shiftPoly pA pB p * 1) hp
      · simp only [Fin.mk_one, shiftPoly, map_mul, map_add, MvPolynomial.aeval_X,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
          Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), map_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        have h1 : MvPolynomial.pderiv 0 (MvPolynomial.X 1 - MvPolynomial.C pB : MvPolynomial (Fin 2) F) = 0 := by
          simp [MvPolynomial.pderiv_X]
        rw [h1]
        exact congr_arg (fun t => t * (MvPolynomial.X 1 - MvPolynomial.C pB) +
          shiftPoly pA pB p * 0) hp

omit [Fintype F] [DecidableEq F] in
lemma pderiv_one_shiftPoly (pA pB : F) (F_poly : MvPolynomial (Fin 2) F) :
    MvPolynomial.pderiv 1 (shiftPoly pA pB F_poly) =
      shiftPoly pA pB (MvPolynomial.pderiv 1 F_poly) := by
  induction F_poly using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add p q hp hq =>
      simp only [shiftPoly, map_add]
      exact congr_arg₂ (· + ·) hp hq
  | mul_X p i hp =>
      fin_cases i
      · simp only [Fin.zero_eta, shiftPoly, map_mul, map_add, MvPolynomial.aeval_X,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
          Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), map_zero, Matrix.cons_val_zero]
        have h1 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 - MvPolynomial.C pA : MvPolynomial (Fin 2) F) = 0 := by
          simp [MvPolynomial.pderiv_X]
        rw [h1]
        exact congr_arg (fun t => t * (MvPolynomial.X 0 - MvPolynomial.C pA) +
          shiftPoly pA pB p * 0) hp
      · simp only [Fin.mk_one, shiftPoly, map_mul, map_add, MvPolynomial.aeval_X,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same, map_one,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        have h1 : MvPolynomial.pderiv 1 (MvPolynomial.X 1 - MvPolynomial.C pB : MvPolynomial (Fin 2) F) = 1 := by
          simp [MvPolynomial.pderiv_X]
        rw [h1]
        exact congr_arg (fun t => t * (MvPolynomial.X 1 - MvPolynomial.C pB) +
          shiftPoly pA pB p * 1) hp

/-- Linear independence of the partial derivatives `(∂_x F_poly, ∂_y F_poly)` modulo constants
as functions on `F × F`. -/
def PartialsLinIndepModConst (F_poly : MvPolynomial (Fin 2) F) : Prop :=
  ∀ α β : F, (α ≠ 0 ∨ β ≠ 0) →
    ¬ ∃ c : F, ∀ x y : F,
      α * MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 F_poly) +
      β * MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 F_poly) = c

/-- **Theorem A (`arithmetic_half_gates_barrier`):**
For ANY finite field `F` with `|F| ≥ 3`, ANY slice count `r ≥ 1`, ANY subspace configuration
`V` with `K = ∑ d, dim(V d) < 2 * r`, and ANY 2-input gate polynomial `F_poly` of total
degree `≤ |F| - 1` whose partial derivatives are linearly independent modulo constants:
there exist a nonzero clean dual vector `w = (wA, wB) ∈ WClean V` and an output slice index
`j : Fin r` such that for EVERY secret mask pair `(pA, pB) ∈ F × F` and EVERY valid sliced
linear decomposition `D` of the shifted gate `(x̂, ŷ) ↦ F_poly(x̂ - pA, ŷ - pB)` along `e_j`:
1. Exact zero-constant leakage identity:
   `wA ⬝ᵥ D.a (x̂, ŷ) + wB ⬝ᵥ D.b (x̂, ŷ) = wA j * (∂_x F_poly)(x̂ - pA, ŷ - pB) + wB j * (∂_y F_poly)(x̂ - pA, ŷ - pB)`
   for ALL `(x̂, ŷ) ∈ F × F`.
2. Non-constancy in the unmasked inputs `(x, y) = (x̂ - pA, ŷ - pB)` (and therefore deterministic
   privacy leakage on a single evaluation, independent of the masks `(pA, pB)`!). -/
theorem arithmetic_half_gates_barrier
    (hq : 3 ≤ Fintype.card F)
    (V : Dir F → Submodule F (Fin r → F))
    (hK : totalSlices V < 2 * r)
    (F_poly : MvPolynomial (Fin 2) F)
    (hFdeg : F_poly.totalDegree ≤ Fintype.card F - 1)
    (hIndep : PartialsLinIndepModConst F_poly) :
    ∃ w ∈ WClean V, ∃ j : Fin r,
      (w.1 j ≠ 0 ∨ w.2 j ≠ 0) ∧
      ∀ (pA pB : F)
        (D : SlicedDecomp V (fun xy => MvPolynomial.eval ![xy.1 - pA, xy.2 - pB] F_poly)
          (Pi.single j 1)),
        (∀ xh yh : F,
          w.1 ⬝ᵥ D.a (xh, yh) + w.2 ⬝ᵥ D.b (xh, yh) =
            w.1 j * MvPolynomial.eval ![xh - pA, yh - pB] (MvPolynomial.pderiv 0 F_poly) +
            w.2 j * MvPolynomial.eval ![xh - pA, yh - pB] (MvPolynomial.pderiv 1 F_poly)) ∧
        (¬ ∃ c : F, ∀ xh yh : F, w.1 ⬝ᵥ D.a (xh, yh) + w.2 ⬝ᵥ D.b (xh, yh) = c) := by
  obtain ⟨w, hw, hw_ne⟩ := exists_nonzero_W_clean hq V hK
  have hex_j : ∃ j : Fin r, w.1 j ≠ 0 ∨ w.2 j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw_ne
    exact Prod.ext (funext fun j => (hall j).1) (funext fun j => (hall j).2)
  obtain ⟨j, hj⟩ := hex_j
  refine ⟨w, hw, j, hj, fun pA pB D => ?_⟩
  let F_sh := shiftPoly pA pB F_poly
  have hFsh_deg : F_sh.totalDegree ≤ Fintype.card F - 1 :=
    (totalDegree_shiftPoly_le pA pB F_poly).trans hFdeg
  let D' : SlicedDecomp V (fun xy => MvPolynomial.eval ![xy.1, xy.2] F_sh) (Pi.single j 1) :=
    { a := D.a, b := D.b, cA := D.cA, cB := D.cB, cD := D.cD, p := D.p, q := D.q, s := D.s,
      ha := D.ha, hb := D.hb,
      hDelta := fun xy => by
        rw [eval_shiftPoly pA pB F_poly xy.1 xy.2]
        exact D.hDelta xy }
  have hid : ∀ xh yh : F,
      w.1 ⬝ᵥ D.a (xh, yh) + w.2 ⬝ᵥ D.b (xh, yh) =
        w.1 j * MvPolynomial.eval ![xh - pA, yh - pB] (MvPolynomial.pderiv 0 F_poly) +
        w.2 j * MvPolynomial.eval ![xh - pA, yh - pB] (MvPolynomial.pderiv 1 F_poly) := by
    intro xh yh
    have h := sliced_differential_identity_clean V F_sh hFsh_deg (Pi.single j 1) D' w hw xh yh
    simp only [D', F_sh, dotProduct_single, mul_one,
      pderiv_zero_shiftPoly, pderiv_one_shiftPoly, eval_shiftPoly] at h
    exact h
  refine ⟨hid, ?_⟩
  rintro ⟨c, hc⟩
  apply hIndep (w.1 j) (w.2 j) hj
  refine ⟨c, fun x y => ?_⟩
  have hxy := hc (x + pA) (y + pB)
  rw [hid] at hxy
  simpa [add_sub_cancel_right] using hxy

/-- The multiplication gate polynomial `F_mul(X, Y) = X * Y`. -/
noncomputable def mulGatePoly (F : Type*) [Field F] : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 0 * MvPolynomial.X 1

omit [DecidableEq F] in
lemma totalDegree_mulGatePoly_le (hq : 3 ≤ Fintype.card F) :
    (mulGatePoly F).totalDegree ≤ Fintype.card F - 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  omega

omit [Fintype F] [DecidableEq F] in
lemma partialsLinIndep_mulGatePoly : PartialsLinIndepModConst (mulGatePoly F) := by
  intro α β hαβ
  rintro ⟨c, hc⟩
  have hp0 : MvPolynomial.pderiv 0 (mulGatePoly F) = MvPolynomial.X 1 := by
    simp [mulGatePoly, MvPolynomial.pderiv_X]
  have hp1 : MvPolynomial.pderiv 1 (mulGatePoly F) = MvPolynomial.X 0 := by
    simp [mulGatePoly, MvPolynomial.pderiv_X]
  simp only [hp0, hp1, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have h00 := hc 0 0
  have h01 := hc 0 1
  have h10 := hc 1 0
  rcases hαβ with hα | hβ
  · apply hα; linear_combination h01 - h00
  · apply hβ; linear_combination h10 - h00

/-- **Corollary (`multiplication_half_gates_barrier`):**
Over ANY finite field `F` with `|F| ≥ 3` (including `F_3, F_4, F_5, F_7, F_8, ...`),
for ANY `r ≥ 1` and ANY sliced linear configuration with `K < 2 * r`, EVERY shifted
multiplication gate `(x̂, ŷ) ↦ (x̂ - pA) * (ŷ - pB)` leaks a non-trivial linear combination
`wA j * (ŷ - pB) + wB j * (x̂ - pA)` of the unmasked secret inputs `(x, y)` (and equivalently
leaks `wA j * pB + wB j * pA` from the evaluator's known `(x̂, ŷ)` and `(D.a, D.b)`!).
Thus every private diced sliced linear garbling scheme for multiplication over `F` (`|F| ≥ 3`)
requires `K ≥ 2 * r` (matching BMR16's `2(q - 1)λ` ciphertexts!). -/
theorem multiplication_half_gates_barrier
    (hq : 3 ≤ Fintype.card F)
    (V : Dir F → Submodule F (Fin r → F))
    (hK : totalSlices V < 2 * r) :
    ∃ w ∈ WClean V, ∃ j : Fin r,
      (w.1 j ≠ 0 ∨ w.2 j ≠ 0) ∧
      ∀ (pA pB : F)
        (D : SlicedDecomp V (fun xy => (xy.1 - pA) * (xy.2 - pB)) (Pi.single j 1)),
        (∀ xh yh : F,
          w.1 ⬝ᵥ D.a (xh, yh) + w.2 ⬝ᵥ D.b (xh, yh) =
            w.1 j * (yh - pB) + w.2 j * (xh - pA)) ∧
        (∀ xh yh : F,
          w.1 j * yh + w.2 j * xh - (w.1 ⬝ᵥ D.a (xh, yh) + w.2 ⬝ᵥ D.b (xh, yh)) =
            w.1 j * pB + w.2 j * pA) := by
  obtain ⟨w, hw, j, hj, hbar⟩ := arithmetic_half_gates_barrier hq V hK (mulGatePoly F)
    (totalDegree_mulGatePoly_le hq) partialsLinIndep_mulGatePoly
  refine ⟨w, hw, j, hj, fun pA pB D => ?_⟩
  let D0 : SlicedDecomp V (fun xy => MvPolynomial.eval ![xy.1 - pA, xy.2 - pB] (mulGatePoly F))
      (Pi.single j 1) :=
    { a := D.a, b := D.b, cA := D.cA, cB := D.cB, cD := D.cD, p := D.p, q := D.q, s := D.s,
      ha := D.ha, hb := D.hb,
      hDelta := fun xy => by
        simpa [mulGatePoly] using D.hDelta xy }
  have hp0 : MvPolynomial.pderiv 0 (mulGatePoly F) = MvPolynomial.X 1 := by
    simp [mulGatePoly, MvPolynomial.pderiv_X]
  have hp1 : MvPolynomial.pderiv 1 (mulGatePoly F) = MvPolynomial.X 0 := by
    simp [mulGatePoly, MvPolynomial.pderiv_X]
  have hid := (hbar pA pB D0).1
  have hid' : ∀ xh yh : F,
      w.1 ⬝ᵥ D.a (xh, yh) + w.2 ⬝ᵥ D.b (xh, yh) =
        w.1 j * (yh - pB) + w.2 j * (xh - pA) := by
    intro xh yh
    have h := hid xh yh
    simpa [D0, hp0, hp1] using h
  refine ⟨hid', fun xh yh => ?_⟩
  rw [hid']
  ring

end SlicedGarblingModel

end ArithmeticHalfGatesBarrier
