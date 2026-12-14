module

public import Mathlib
public import Rohrlich.LFunctionNonvanishing

@[expose] public section

/-!
# Kubert–Koblitz–Ogus Linear Algebra at Level `N`

For any integer `N ≥ 1`, we define:
1. The finite-dimensional `ℚ`-vector space `LevelVec N := ℚ × (ZMod N → ℚ)` (with `m 0 = 0`
   enforced via `ZeroAtZero N`),
2. The Koblitz–Ogus linear map `Φ N : LevelVec N →ₗ[ℚ] ((ZMod N)ˣ → ℚ)` given by
   `Φ N (b, m) u = b / 2 + ∑ a ≠ 0, m a * (1 - (u * a).val / N)`,
3. The subspace `DistSpan N : Submodule ℚ (LevelVec N)` spanned by reflection and Gauss
   multiplication relations at level `N`.

We prove the two matching bounds:
- **Upper bound (via finite Fourier transform on `ZMod N`):**
  Every odd complex distribution `f : ZMod N → ℂ` is uniquely determined by the restriction
  of its DFT `c_k = ∑_x f(x) ζ_N^(k x)` to units `k ∈ (ZMod N)ˣ`, where `c_{-u} = -c_u`.
  Hence `finrank ℚ (ZeroAtZero N ⧸ DistSpan N) ≤ 1 + finrank ℂ (OddUnitFun N)`.
- **Lower bound (via `L(χ, 0) ≠ 0` and character orthogonality on `(ZMod N)ˣ`):**
  The image of `Φ N` (complexified) contains the constant function `1` and every odd
  Dirichlet character `χ` mod `N`, hence has dimension `≥ 1 + finrank ℂ (OddUnitFun N)`.

Combining both gives:
- `ker (Φ N) ⊓ ZeroAtZero N = DistSpan N` (the core of Saturated Rohrlich `#414`), and
- For `N ≥ 3`, `finrank ℚ (range (Φ N)) = 1 + N.totient / 2` (the core of Rohrlich–Lang trdeg).
-/

namespace Rohrlich.Kubert

open Complex ZMod Finset

noncomputable section

/-! ### Part 1: Odd Unit Functions and Their Dimension -/

/-- Odd complex functions on `(ZMod N)ˣ`: `h (-u) = -h u`. -/
def OddUnitFun (N : ℕ) [NeZero N] : Submodule ℂ ((ZMod N)ˣ → ℂ) where
  carrier := {h | ∀ u : (ZMod N)ˣ, h (-u) = -h u}
  add_mem' ha hb u := by simp [ha u, hb u, add_comm]
  zero_mem' u := by simp
  smul_mem' c f hf u := by simp [hf u]

/-- Even complex functions on `(ZMod N)ˣ`: `h (-u) = h u`. -/
def EvenUnitFun (N : ℕ) [NeZero N] : Submodule ℂ ((ZMod N)ˣ → ℂ) where
  carrier := {h | ∀ u : (ZMod N)ˣ, h (-u) = h u}
  add_mem' ha hb u := by simp [ha u, hb u]
  zero_mem' u := by simp
  smul_mem' c f hf u := by simp [hf u]

lemma finrank_oddUnitFun_eq_zero_of_le_two {N : ℕ} [NeZero N] (hN : N ≤ 2) :
    Module.finrank ℂ (OddUnitFun N) = 0 := by
  have hneg : (-1 : (ZMod N)ˣ) = 1 := by
    ext
    have h1 : (-1 : ZMod N) = 1 := by
      have hpos := NeZero.pos N
      interval_cases N <;> decide
    simpa using h1
  have hsub : OddUnitFun N = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    ext u
    have h1 := hh u
    rw [show -u = (-1 : (ZMod N)ˣ) * u by simp, hneg, one_mul] at h1
    have h2 : h u + h u = 0 := by linear_combination h1
    have h3 : (2 : ℂ) * h u = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  rw [hsub, finrank_bot]

lemma finrank_oddUnitFun_of_three_le {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    Module.finrank ℂ (OddUnitFun N) = N.totient / 2 := by
  -- For `N ≥ 3`, `-1 ≠ 1` in `(ZMod N)ˣ`, so `OddUnitFun N` and `EvenUnitFun N` are complementary
  -- and we can compute `finrank (OddUnitFun N)` via `u ↦ -u` having no fixed points.
  -- In fact, `OddUnitFun N ⊔ EvenUnitFun N = ⊤` and `OddUnitFun N ⊓ EvenUnitFun N = ⊥`,
  -- and multiplying by an odd Dirichlet character gives an isomorphism `OddUnitFun N ≃ₗ[ℂ] EvenUnitFun N`?
  -- Even simpler: pick a choice of one representative from each `{u, -u}` pair (using `u.val.val < N / 2`!).
  have hneg_ne : (-1 : (ZMod N)ˣ) ≠ 1 := by
    intro h
    have h1 : (-1 : ZMod N) = 1 := congr_arg Units.val h
    have h2 : (2 : ZMod N) = 0 := by
      have : (1 : ZMod N) + 1 = 0 := by linear_combination -h1
      simpa [one_add_one_eq_two] using this
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h2
    have hle : N ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- Split `(ZMod N)ˣ` into `S = {u | u.val.val < (-u).val.val}` and `-S`.
  let S : Finset (ZMod N)ˣ := Finset.univ.filter (fun u : (ZMod N)ˣ => (u : ZMod N).val < ((-u : (ZMod N)ˣ) : ZMod N).val)
  have hno_fix : ∀ u : (ZMod N)ˣ, u ≠ -u := by
    intro u hu
    apply hneg_ne
    have h1 : u * u⁻¹ = (-u) * u⁻¹ := congr_arg (· * u⁻¹) hu
    simp at h1
    exact h1.symm
  have hval_ne : ∀ u : (ZMod N)ˣ, (u : ZMod N).val ≠ ((-u : (ZMod N)ˣ) : ZMod N).val := by
    intro u h
    apply hno_fix u
    ext
    exact ZMod.val_injective N h
  have hpart : S.card + S.card = Fintype.card (ZMod N)ˣ := by
    have hdisj : Disjoint S (S.image (fun u => -u)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_image] at hu2
      obtain ⟨v, hv, rfl⟩ := hu2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at hu1 hv
      omega
    have hunion : S ∪ S.image (fun u => -u) = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      rcases lt_or_gt_of_ne (hval_ne u) with hlt | hgt
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
      · refine Or.inr ⟨-u, Finset.mem_filter.mpr ⟨Finset.mem_univ (-u), by simpa using hgt⟩, neg_neg u⟩
    have himg : (S.image (fun u => -u)).card = S.card :=
      Finset.card_image_of_injective S neg_injective
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, himg, Finset.card_univ] at hcard
    exact hcard.symm
  -- Restriction `OddUnitFun N →ₗ[ℂ] (S → ℂ)` is a linear equivalence!
  let res : OddUnitFun N →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f u => f.1 u.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_bij : Function.Bijective res := by
    constructor
    · intro f g hfg
      ext u
      rcases lt_or_gt_of_ne (hval_ne u) with hlt | hgt
      · exact congr_fun hfg ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩⟩
      · have hmem : -u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (-u), by simpa using hgt⟩
        have h1 : f.1 (-u) = g.1 (-u) := congr_fun hfg ⟨-u, hmem⟩
        rw [f.2 u, g.2 u] at h1
        exact neg_inj.mp h1
    · intro ψ
      let f : (ZMod N)ˣ → ℂ := fun u =>
        if h : u ∈ S then ψ ⟨u, h⟩
        else if h' : -u ∈ S then -ψ ⟨-u, h'⟩
        else 0
      have hf_odd : f ∈ OddUnitFun N := by
        intro u
        rcases lt_or_gt_of_ne (hval_ne u) with hlt | hgt
        · have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩
          have hnu : -u ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
            omega
          simp [f, hu, hnu]
        · have hu : u ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hnu : -u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (-u), by simpa using hgt⟩
          simp [f, hu, hnu]
      refine ⟨⟨f, hf_odd⟩, ?_⟩
      ext ⟨u, hu⟩
      simp [res, f, hu]
  have hequiv : OddUnitFun N ≃ₗ[ℂ] (S → ℂ) := LinearEquiv.ofBijective res hres_bij
  rw [hequiv.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  have htot : Fintype.card (ZMod N)ˣ = N.totient := ZMod.card_units_eq_totient N
  omega

/-! ### Part 2: Finite Fourier Transform Upper Bound on Odd Distributions -/

/-- Complex odd distributions on `ZMod N`: `f (-x) = -f x` and for every prime `p ∣ N` and
every `y : ZMod N`, `∑ j : Fin p, f (y + j * (N / p)) = f (p * y)`. -/
def OddDist (N : ℕ) [NeZero N] : Submodule ℂ (ZMod N → ℂ) where
  carrier := {f | (∀ x : ZMod N, f (-x) = -f x) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ N → ∀ y : ZMod N,
      ∑ j : Fin p, f (y + ((j.1 * (N / p) : ℕ) : ZMod N)) = f ((p : ZMod N) * y))}
  add_mem' ha hb := ⟨fun x => by simp [ha.1 x, hb.1 x, add_comm],
    fun p hp hdvd y => by
      simp only [Pi.add_apply, Finset.sum_add_distrib, ha.2 p hp hdvd y, hb.2 p hp hdvd y]⟩
  zero_mem' := ⟨fun _ => by simp, fun _ _ _ _ => by simp⟩
  smul_mem' c f hf := ⟨fun x => by simp [hf.1 x],
    fun p hp hdvd y => by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf.2 p hp hdvd y]⟩

/-- Primitive `N`-th root of unity `ζ_N = exp(2πi / N)`. -/
def zetaN (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

lemma zetaN_pow_N {N : ℕ} [NeZero N] : zetaN N ^ N = 1 := by
  unfold zetaN
  rw [← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hN]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma zetaN_pow_zmod {N : ℕ} [NeZero N] (a b : ℕ) (h : (a : ZMod N) = (b : ZMod N)) :
    zetaN N ^ a = zetaN N ^ b := by
  have hmod : a ≡ b [MOD N] := (ZMod.natCast_eq_natCast_iff a b N).mp h
  have hpow_mod : ∀ m : ℕ, zetaN N ^ m = zetaN N ^ (m % N) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m N]
    rw [pow_add, pow_mul, zetaN_pow_N, one_pow, one_mul]
  rw [hpow_mod a, hpow_mod b, hmod]

/-- Additive character `x ↦ ζ_N^(x.val)` on `ZMod N`. -/
def psiN {N : ℕ} [NeZero N] (x : ZMod N) : ℂ := zetaN N ^ x.val

lemma psiN_add {N : ℕ} [NeZero N] (x y : ZMod N) : psiN (x + y) = psiN x * psiN y := by
  unfold psiN
  rw [← pow_add]
  apply zetaN_pow_zmod
  simp

lemma psiN_zero {N : ℕ} [NeZero N] : psiN (0 : ZMod N) = 1 := by
  simp [psiN]

lemma psiN_neg {N : ℕ} [NeZero N] (x : ZMod N) : psiN (-x) = (psiN x)⁻¹ := by
  have h := psiN_add x (-x)
  rw [add_neg_cancel, psiN_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma psiN_mul_eq_one_iff {N : ℕ} [NeZero N] (x : ZMod N) : psiN x = 1 ↔ x = 0 := by
  have hprim : IsPrimitiveRoot (zetaN N) N :=
    Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  constructor
  · intro h
    have hdvd : N ∣ x.val := hprim.dvd_of_pow_eq_one x.val h
    have hlt : x.val < N := ZMod.val_lt x
    have h0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]
  · rintro rfl; exact psiN_zero

/-- Orthogonality of `psiN`: `∑ x : ZMod N, psiN (k * x) = if k = 0 then N else 0`. -/
lemma sum_psiN_mul {N : ℕ} [NeZero N] (k : ZMod N) :
    ∑ x : ZMod N, psiN (k * x) = if k = 0 then (N : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [psiN_zero]
  · simp only [hk, ↓reduceIte]
    have hne : psiN k ≠ 1 := by
      intro h; exact hk ((psiN_mul_eq_one_iff k).mp h)
    have hshift : psiN k * ∑ x : ZMod N, psiN (k * x) = ∑ x : ZMod N, psiN (k * x) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod N, psiN k * psiN (k * x)
          = ∑ x : ZMod N, psiN (k * (x + 1)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_add, mul_one, psiN_add, mul_comm]
        _ = ∑ x : ZMod N, psiN (k * x) := by
            exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun _ => rfl)
    have h0 : (psiN k - 1) * ∑ x : ZMod N, psiN (k * x) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-- Discrete Fourier transform on `ZMod N`: `dft f k = ∑ x, f x * psiN (k * x)`. -/
def dft {N : ℕ} [NeZero N] : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun f k := ∑ x : ZMod N, f x * psiN (k * x)
  map_add' f g := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by ext k; simp [mul_assoc, Finset.mul_sum]

lemma dft_injective {N : ℕ} [NeZero N] : Function.Injective (dft (N := N)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext y
  have h0 : ∑ k : ZMod N, dft f k * psiN (-(k * y)) = 0 := by
    simp [hf]
  have h1 : ∑ k : ZMod N, dft f k * psiN (-(k * y)) = (N : ℂ) * f y := by
    simp_rw [dft, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ x : ZMod N, ∑ k : ZMod N, f x * psiN (k * x) * psiN (-(k * y))
        = ∑ x : ZMod N, f x * ∑ k : ZMod N, psiN ((x - y) * k) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, ← psiN_add]
          congr 2; ring
      _ = ∑ x : ZMod N, f x * (if x - y = 0 then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sum_psiN_mul]
      _ = (N : ℂ) * f y := by
          simp [sub_eq_zero, mul_comm]
  rw [h1] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N))

lemma dft_neg_of_odd {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hodd : ∀ x, f (-x) = -f x) (k : ZMod N) :
    dft f (-k) = -dft f k := by
  change ∑ x : ZMod N, f x * psiN ((-k) * x) = - ∑ x : ZMod N, f x * psiN (k * x)
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun x => ?_
  simp [hodd x]

/-- Key Fourier identity for distributions: for prime `p ∣ N` and any `m : ZMod N`,
`p * dft f (p * m) = ∑ r : Fin p, dft f (m + r * (N / p))`. -/
lemma dft_dist {N : ℕ} [NeZero N] {f : OddDist N} {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ N)
    (m : ZMod N) :
    (p : ℂ) * dft f.1 ((p : ZMod N) * m) =
      ∑ r : Fin p, dft f.1 (m + ((r.1 * (N / p) : ℕ) : ZMod N)) := by
  let d := N / p
  have hdp : p * d = N := Nat.mul_div_cancel' hdvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd) hp.pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  -- Expand RHS and sum over `r : Fin p` first:
  have hsum_r : ∀ x : ZMod N,
      ∑ r : Fin p, psiN (((r.1 * d : ℕ) : ZMod N) * x) =
        if p ∣ x.val then (p : ℂ) else 0 := by
    intro x
    have hstep : ∀ r : Fin p,
        psiN (((r.1 * d : ℕ) : ZMod N) * x) = (psiN ((d : ZMod N) * x)) ^ r.1 := by
      intro r
      induction r.1 with
      | zero => simp [psiN_zero]
      | succ t ih =>
        rw [pow_succ, ← ih, ← psiN_add]
        congr 1; push_cast; ring
    simp_rw [hstep]
    by_cases hpx : p ∣ x.val
    · simp only [hpx, ↓reduceIte]
      have hdx : (d : ZMod N) * x = 0 := by
        obtain ⟨t, ht⟩ := hpx
        rw [← ZMod.natCast_zmod_val x, ht, ← Nat.cast_mul]
        rw [ZMod.natCast_eq_zero_iff]
        have : d * (p * t) = N * t := by rw [← hdp]; ring
        rw [this]; exact dvd_mul_right N t
      simp [hdx, psiN_zero]
    · simp only [hpx, ↓reduceIte]
      have hdx_ne : (d : ZMod N) * x ≠ 0 := by
        intro h0
        rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
        have h0' : p * d ∣ d * x.val := hdp.symm ▸ h0
        have : p ∣ x.val := (Nat.mul_dvd_mul_iff_right hd_pos).mp (by rwa [mul_comm d x.val] at h0')
        exact hpx this
      have hpsi_ne : psiN ((d : ZMod N) * x) ≠ 1 := by
        intro h1; exact hdx_ne ((psiN_mul_eq_one_iff _).mp h1)
      have hpow_p : (psiN ((d : ZMod N) * x)) ^ p = 1 := by
        have hpdx : ∀ k : ℕ, (psiN ((d : ZMod N) * x)) ^ k = psiN ((k : ZMod N) * ((d : ZMod N) * x)) := by
          intro k; induction k with
          | zero => simp [psiN_zero]
          | succ t ih => rw [pow_succ, ih, ← psiN_add]; congr 1; push_cast; ring
        rw [hpdx p]
        have hp0 : (p : ZMod N) * ((d : ZMod N) * x) = 0 := by
          rw [← mul_assoc, ← Nat.cast_mul, hdp, ZMod.natCast_self, zero_mul]
        rw [hp0, psiN_zero]
      have hgeom : (psiN ((d : ZMod N) * x) - 1) * ∑ r : Fin p, (psiN ((d : ZMod N) * x)) ^ r.1 = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun r => (psiN ((d : ZMod N) * x)) ^ r)]
        rw [mul_comm, geom_sum_mul, hpow_p, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hpsi_ne)
  -- Now compute RHS:
  have hRHS : ∑ r : Fin p, dft f.1 (m + ((r.1 * d : ℕ) : ZMod N)) =
      (p : ℂ) * ∑ y : Fin d, f.1 ((p : ZMod N) * (y.1 : ZMod N)) *
        psiN (m * ((p : ZMod N) * (y.1 : ZMod N))) := by
    simp_rw [dft, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    have h1 : ∀ x : ZMod N,
        ∑ r : Fin p, f.1 x * psiN ((m + ((r.1 * d : ℕ) : ZMod N)) * x) =
          f.1 x * psiN (m * x) * (if p ∣ x.val then (p : ℂ) else 0) := by
      intro x
      rw [← hsum_r x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [add_mul, psiN_add, mul_assoc]
    simp_rw [h1, mul_ite, mul_zero]
    rw [← Finset.sum_filter (p := fun x : ZMod N => p ∣ x.val)]
    have hbij : Finset.univ.filter (fun x : ZMod N => p ∣ x.val) =
        Finset.univ.image (fun y : Fin d => ((p : ZMod N) * (y.1 : ZMod N))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨t, ht⟩
        have ht_lt : t < d := by
          have hx_lt : x.val < N := ZMod.val_lt x
          rw [ht, ← hdp] at hx_lt
          exact Nat.lt_of_mul_lt_mul_left hx_lt
        refine ⟨⟨t, ht_lt⟩, ?_⟩
        rw [← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
      · rintro ⟨y, rfl⟩
        have hlt : p * y.1 < N := by rw [← hdp]; exact Nat.mul_lt_mul_of_pos_left y.2 hp.pos
        rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt]
        exact dvd_mul_right p y.1
    rw [hbij, Finset.sum_image]
    · simp_rw [mul_comm _ (p : ℂ)]
      rw [← Finset.mul_sum]
    · intro a _ b _ hab
      have ha : p * a.1 < N := by rw [← hdp]; exact Nat.mul_lt_mul_of_pos_left a.2 hp.pos
      have hb : p * b.1 < N := by rw [← hdp]; exact Nat.mul_lt_mul_of_pos_left b.2 hp.pos
      have h1 : ((p * a.1 : ℕ) : ZMod N) = ((p * b.1 : ℕ) : ZMod N) := by simpa using hab
      have h2 := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h2
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos h2)
  rw [hRHS]
  congr 1
  -- Expand LHS `dft f (p * m)` by splitting `x : ZMod N` as `y + j * d` (`y : Fin d, j : Fin p`)
  -- and applying `f.2.2 p hp hdvd y`!
  have hsplit : ∑ y : Fin d, f.1 ((p : ZMod N) * (y.1 : ZMod N)) *
        psiN (m * ((p : ZMod N) * (y.1 : ZMod N))) =
      ∑ y : Fin d, ∑ j : Fin p,
        f.1 ((y.1 : ZMod N) + ((j.1 * d : ℕ) : ZMod N)) *
          psiN (((p : ZMod N) * m) * ((y.1 : ZMod N) + ((j.1 * d : ℕ) : ZMod N))) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← f.2.2 p hp hdvd (y.1 : ZMod N), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    have hpd : (p : ZMod N) * ((j.1 * d : ℕ) : ZMod N) = 0 := by
      have : (p : ZMod N) * ((j.1 * d : ℕ) : ZMod N) = ((j.1 * (p * d) : ℕ) : ZMod N) := by
        push_cast; ring
      rw [this, hdp, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    calc m * ((p : ZMod N) * (y.1 : ZMod N))
        = (p : ZMod N) * m * (y.1 : ZMod N) + m * ((p : ZMod N) * ((j.1 * d : ℕ) : ZMod N)) := by
          rw [hpd, mul_zero, add_zero]; ring
      _ = (p : ZMod N) * m * ((y.1 : ZMod N) + ((j.1 * d : ℕ) : ZMod N)) := by ring
  rw [hsplit]
  -- Bijection `Fin d × Fin p ≃ ZMod N` via `(y, j) ↦ y + j * d`.
  let e : Fin d × Fin p ≃ ZMod N :=
    { toFun := fun q => (q.1.1 : ZMod N) + ((q.2.1 * d : ℕ) : ZMod N)
      invFun := fun x => (⟨x.val % d, Nat.mod_lt _ hd_pos⟩,
        ⟨x.val / d, by
          rw [Nat.div_lt_iff_lt_mul hd_pos, hdp]
          exact ZMod.val_lt x⟩)
      left_inv := fun ⟨⟨y, hy⟩, ⟨j, hj⟩⟩ => by
        have hlt : y + j * d < N := by
          have : y + j * d < (j + 1) * d := by nlinarith
          calc y + j * d < (j + 1) * d := this
            _ ≤ p * d := Nat.mul_le_mul_right d hj
            _ = N := hdp
        have hval : ((y : ZMod N) + ((j * d : ℕ) : ZMod N)).val = y + j * d := by
          rw [← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
        ext
        · dsimp; rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
        · dsimp; rw [hval, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt hy, zero_add]
      right_inv := fun x => by
        dsimp
        rw [← Nat.cast_add, mul_comm (x.val / d) d, Nat.mod_add_div, ZMod.natCast_zmod_val] }
  rw [← Finset.sum_product']
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

/-- **DFT Vanishing Lemma:** If `f ∈ OddDist N` satisfies `dft f u = 0` for all units `u : (ZMod N)ˣ`,
then `dft f = 0` everywhere on `ZMod N`. -/
theorem dft_eq_zero_of_units_eq_zero {N : ℕ} [NeZero N] (f : OddDist N)
    (hunits : ∀ u : (ZMod N)ˣ, dft f.1 (u : ZMod N) = 0) :
    dft f.1 = 0 := by
  have hmain : ∀ g : ℕ, ∀ k : ZMod N, Nat.gcd k.val N = g → dft f.1 k = 0 := by
    intro g
    induction g using Nat.strongRecOn with
    | ind g ih =>
      by_cases hg1 : g ≤ 1
      · intro k hkg
        have hg_pos : 0 < g := hkg ▸ Nat.gcd_pos_of_pos_right k.val (NeZero.pos N)
        have hcop : Nat.Coprime k.val N := by rw [Nat.Coprime, hkg]; omega
        have hu : IsUnit k := by
          rw [← ZMod.natCast_zmod_val k]
          exact (ZMod.isUnit_iff_coprime k.val N).mpr hcop
        obtain ⟨u, rfl⟩ := hu
        exact hunits u
      · -- `g ≥ 2`: pick a prime `p ∣ g`. Then `p ∣ N`.
        have hg2 : 2 ≤ g := by omega
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
        -- Consider `S_g = {k : ZMod N | gcd k.val N = g}`.
        let Sg : Finset (ZMod N) := Finset.univ.filter (fun k : ZMod N => Nat.gcd k.val N = g)
        by_cases hne : Sg.Nonempty
        · -- Since `Sg` is nonempty, `g ∣ N`, hence `p ∣ N`.
          obtain ⟨k₀, hk₀⟩ := hne
          have hgN : g ∣ N := (Finset.mem_filter.mp hk₀).2 ▸ Nat.gcd_dvd_right k₀.val N
          have hpN : p ∣ N := hpg.trans hgN
          -- Let `M = max_{k ∈ Sg} ‖dft f k‖`.
          let M : ℝ := (Sg.image (fun k => ‖dft f.1 k‖)).max' (Finset.Nonempty.image ⟨k₀, hk₀⟩ _)
          have hleM : ∀ k ∈ Sg, ‖dft f.1 k‖ ≤ M := fun k hk =>
            Finset.le_max' (Sg.image (fun k => ‖dft f.1 k‖)) ‖dft f.1 k‖ (Finset.mem_image_of_mem _ hk)
          -- For every `k ∈ Sg`, show `p * ‖dft f k‖ ≤ M`.
          have hbound : ∀ k ∈ Sg, (p : ℝ) * ‖dft f.1 k‖ ≤ M := by
            intro k hk
            have hkg : Nat.gcd k.val N = g := (Finset.mem_filter.mp hk).2
            have hpk : p ∣ k.val := hpg.trans (hkg ▸ Nat.gcd_dvd_left k.val N)
            let m : ZMod N := ((k.val / p : ℕ) : ZMod N)
            have hpm : (p : ZMod N) * m = k := by
              rw [← Nat.cast_mul, Nat.mul_div_cancel' hpk, ZMod.natCast_zmod_val]
            have hrel := dft_dist (f := f) hp hpN m
            rw [hpm] at hrel
            -- For each `r : Fin p`, let `x_r = m + r * (N / p)`.
            -- Note `p * x_r = k`, so `gcd x_r.val N ∣ g`.
            let xr : Fin p → ZMod N := fun r => m + ((r.1 * (N / p) : ℕ) : ZMod N)
            have hpxr : ∀ r : Fin p, (p : ZMod N) * xr r = k := by
              intro r
              simp only [xr, mul_add, hpm]
              have h0 : (p : ZMod N) * ((r.1 * (N / p) : ℕ) : ZMod N) = 0 := by
                have : (p : ZMod N) * ((r.1 * (N / p) : ℕ) : ZMod N) =
                    ((r.1 * (p * (N / p)) : ℕ) : ZMod N) := by push_cast; ring
                rw [this, Nat.mul_div_cancel' hpN, Nat.cast_mul, ZMod.natCast_self, mul_zero]
              rw [h0, add_zero]
            have hgcd_dvd : ∀ r : Fin p, Nat.gcd (xr r).val N ∣ g := by
              intro r
              rw [← hkg]
              apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
              have hmod : p * (xr r).val ≡ k.val [MOD N] := by
                rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
                  ZMod.natCast_zmod_val, hpxr r]
              have hd1 : Nat.gcd (xr r).val N ∣ p * (xr r).val :=
                dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) p
              have hd2 : Nat.gcd (xr r).val N ∣ N := Nat.gcd_dvd_right _ _
              exact (Nat.ModEq.dvd_iff hmod hd2).mp hd1
            -- Show at most ONE `r : Fin p` has `Nat.gcd (xr r).val N = g`!
            have hatmost1 : ∀ r₁ r₂ : Fin p,
                Nat.gcd (xr r₁).val N = g → Nat.gcd (xr r₂).val N = g → r₁ = r₂ := by
              intro r₁ r₂ h1 h2
              have hg_x1 : g ∣ (xr r₁).val := h1 ▸ Nat.gcd_dvd_left _ _
              have hg_x2 : g ∣ (xr r₂).val := h2 ▸ Nat.gcd_dvd_left _ _
              -- Also `p * (xr r₁).val ≡ k.val [MOD N]` and `g ∣ (xr r₁).val`, so `p * g ∣ p * (xr r₁).val`.
              -- If `r₁ ≠ r₂`, show `p ∣ N / g` is impossible because `g ∣ xr r₁` implies `v_p(g) = v_p(N)`!
              have hdiff_zmod : (g : ZMod N) ∣ ((r₁.1 : ZMod N) - (r₂.1 : ZMod N)) * ((N / p : ℕ) : ZMod N) := by
                have hx1 : (g : ZMod N) ∣ xr r₁ := by
                  obtain ⟨t, ht⟩ := hg_x1
                  refine ⟨t, ?_⟩
                  rw [← ZMod.natCast_zmod_val (xr r₁), ht, Nat.cast_mul]
                have hx2 : (g : ZMod N) ∣ xr r₂ := by
                  obtain ⟨t, ht⟩ := hg_x2
                  refine ⟨t, ?_⟩
                  rw [← ZMod.natCast_zmod_val (xr r₂), ht, Nat.cast_mul]
                have hsub : (g : ZMod N) ∣ xr r₁ - xr r₂ := dvd_sub hx1 hx2
                have heq : xr r₁ - xr r₂ = ((r₁.1 : ZMod N) - (r₂.1 : ZMod N)) * ((N / p : ℕ) : ZMod N) := by
                  simp only [xr]; push_cast; ring
                rwa [heq] at hsub
              -- Moreover, `v_p(g) = v_p(N)` because `p * g ∣ p * (xr r₁).val`, while `gcd (p * (xr r₁).val) N = g`!
              have hnot_pgN : ¬ p * g ∣ N := by
                intro hpgN
                have hmod : p * (xr r₁).val ≡ k.val [MOD N] := by
                  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
                    ZMod.natCast_zmod_val, hpxr r₁]
                have hpg_k : p * g ∣ k.val :=
                  (Nat.ModEq.dvd_iff hmod hpgN).mp (Nat.mul_dvd_mul_left p hg_x1)
                have hpg_gcd : p * g ∣ Nat.gcd k.val N := Nat.dvd_gcd hpg_k hpgN
                rw [hkg] at hpg_gcd
                have hle : p * g ≤ g := Nat.le_of_dvd (by omega) hpg_gcd
                have hp2 : 2 ≤ p := hp.two_le
                nlinarith
              -- From `hdiff_zmod`, `g ∣ (r₁ - r₂) * (N / p)` in `ℤ`, hence `p * g ∣ (r₁ - r₂) * N`!
              have hdvd_int : (g : ℤ) ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) * ((N / p : ℕ) : ℤ) := by
                obtain ⟨c, hc⟩ := hdiff_zmod
                have h1 : (((r₁.1 : ℤ) - (r₂.1 : ℤ)) * ((N / p : ℕ) : ℤ) : ZMod N) =
                    ((g * c.val : ℕ) : ZMod N) := by
                  simp only [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
                  exact hc
                have hN_dvd : (N : ℤ) ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) * ((N / p : ℕ) : ℤ) - (g * c.val : ℤ) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  push_cast
                  rw [sub_eq_zero]
                  simpa [Nat.cast_mul] using h1
                have hg_sub : (g : ℤ) ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) * ((N / p : ℕ) : ℤ) - (g * c.val : ℤ) :=
                  (Int.natCast_dvd_natCast.mpr hgN).trans hN_dvd
                have hg_gc : (g : ℤ) ∣ (g * c.val : ℤ) := dvd_mul_right (g : ℤ) (c.val : ℤ)
                have := dvd_add hg_sub hg_gc
                simpa using this
              have hp_dvd_diff : (p : ℤ) ∣ (r₁.1 : ℤ) - (r₂.1 : ℤ) := by
                have hmul_p : (p * g : ℤ) ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) * (N : ℤ) := by
                  have h1 := mul_dvd_mul_left (p : ℤ) hdvd_int
                  have h2 : (p : ℤ) * (((r₁.1 : ℤ) - (r₂.1 : ℤ)) * ((N / p : ℕ) : ℤ)) =
                      ((r₁.1 : ℤ) - (r₂.1 : ℤ)) * (N : ℤ) := by
                    have hnp : (p : ℤ) * ((N / p : ℕ) : ℤ) = (N : ℤ) := by
                      exact_mod_cast Nat.mul_div_cancel' hpN
                    linear_combination ((r₁.1 : ℤ) - (r₂.1 : ℤ)) * hnp
                  rwa [h2] at h1
                -- Divide by `g`: `p ∣ (r₁ - r₂) * (N / g)` and `¬ p ∣ (N / g)`.
                have hpg_div : (p : ℤ) ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) * ((N / g : ℕ) : ℤ) := by
                  have hg_pos : (g : ℤ) ≠ 0 := by omega
                  have hNg : (g : ℤ) * ((N / g : ℕ) : ℤ) = (N : ℤ) := by
                    exact_mod_cast Nat.mul_div_cancel' hgN
                  rw [← hNg] at hmul_p
                  have h1 : (g : ℤ) * (p : ℤ) ∣ (g : ℤ) * (((r₁.1 : ℤ) - (r₂.1 : ℤ)) * ((N / g : ℕ) : ℤ)) := by
                    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_p
                  exact (mul_dvd_mul_iff_left hg_pos).mp h1
                have hp_not_Ng : ¬ p ∣ N / g := by
                  intro h
                  apply hnot_pgN
                  have h1 := Nat.mul_dvd_mul_left g h
                  rw [Nat.mul_div_cancel' hgN, mul_comm] at h1
                  exact h1
                have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
                rcases hp_prime_int.dvd_or_dvd hpg_div with h1 | h2
                · exact h1
                · exfalso; exact hp_not_Ng (Int.natCast_dvd_natCast.mp h2)
              have hlt1 : r₁.1 < p := r₁.2
              have hlt2 : r₂.1 < p := r₂.2
              obtain ⟨t, ht⟩ := hp_dvd_diff
              have ht0 : t = 0 := by nlinarith
              rw [ht0, mul_zero] at ht
              exact Fin.ext (by omega)
            -- Now evaluate the sum `∑ r : Fin p, dft f (xr r)`: at most one term is nonzero,
            -- and its norm is `≤ M`!
            have hsum_norm : ‖∑ r : Fin p, dft f.1 (xr r)‖ ≤ M := by
              by_cases hex : ∃ r₀ : Fin p, Nat.gcd (xr r₀).val N = g
              · obtain ⟨r₀, hr₀⟩ := hex
                have hsum_eq : ∑ r : Fin p, dft f.1 (xr r) = dft f.1 (xr r₀) := by
                  rw [Finset.sum_eq_single r₀]
                  · intro r _ hne_r
                    have hlt : Nat.gcd (xr r).val N < g := by
                      have hd := hgcd_dvd r
                      have hne_g : Nat.gcd (xr r).val N ≠ g := fun h => hne_r (hatmost1 r r₀ h hr₀)
                      exact lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne_g
                    exact ih (Nat.gcd (xr r).val N) hlt (xr r) rfl
                  · intro h; exact (h (Finset.mem_univ r₀)).elim
                rw [hsum_eq]
                exact hleM (xr r₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩)
              · push Not at hex
                have hsum_eq : ∑ r : Fin p, dft f.1 (xr r) = 0 := by
                  refine Finset.sum_eq_zero fun r _ => ?_
                  have hlt : Nat.gcd (xr r).val N < g :=
                    lt_of_le_of_ne (Nat.le_of_dvd (by omega) (hgcd_dvd r)) (hex r)
                  exact ih (Nat.gcd (xr r).val N) hlt (xr r) rfl
                rw [hsum_eq, norm_zero]
                exact le_trans (norm_nonneg _) (hleM k₀ hk₀)
            have hnorm_eq : ‖(p : ℂ) * dft f.1 k‖ = (p : ℝ) * ‖dft f.1 k‖ := by
              rw [norm_mul, Complex.norm_natCast]
            rw [← hnorm_eq, hrel]
            exact hsum_norm
          -- Now `M` is attained at some `k₁ ∈ Sg`, so `2 * M ≤ p * M ≤ M`, hence `M ≤ 0`, hence `dft f k = 0`!
          have hM_mem : M ∈ Sg.image (fun k => ‖dft f.1 k‖) := Finset.max'_mem _ _
          obtain ⟨k₁, hk₁, hk₁M⟩ := Finset.mem_image.mp hM_mem
          have hpM : (p : ℝ) * M ≤ M := by
            have := hbound k₁ hk₁
            rwa [hk₁M] at this
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have hM0 : M ≤ 0 := by nlinarith [norm_nonneg (dft f.1 k₁)]
          intro k hkg
          have hk_mem : k ∈ Sg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkg⟩
          have hnorm0 : ‖dft f.1 k‖ ≤ 0 := le_trans (hleM k hk_mem) hM0
          exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
        · intro k hkg
          exfalso
          exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkg⟩⟩
  ext k
  exact hmain (Nat.gcd k.val N) k rfl

/-- **Kubert Upper Bound (via DFT):** `finrank ℂ (OddDist N) ≤ finrank ℂ (OddUnitFun N)`. -/
theorem finrank_oddDist_le (N : ℕ) [NeZero N] :
    Module.finrank ℂ (OddDist N) ≤ Module.finrank ℂ (OddUnitFun N) := by
  let T : OddDist N →ₗ[ℂ] OddUnitFun N :=
    { toFun := fun f => ⟨fun u => dft f.1 (u : ZMod N), fun u => by
        simpa using dft_neg_of_odd f.2.1 (u : ZMod N)⟩
      map_add' := fun _ _ => by ext u; simp
      map_smul' := fun _ _ => by ext u; simp }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext x
    have hunits : ∀ u : (ZMod N)ˣ, dft f.1 (u : ZMod N) = 0 := fun u =>
      congr_fun (congr_arg Subtype.val hf) u
    have hdft0 : dft f.1 = 0 := dft_eq_zero_of_units_eq_zero f hunits
    exact congr_fun (dft_injective (hdft0.trans (map_zero dft).symm)) x
  exact LinearMap.finrank_le_finrank_of_injective hT_inj

/-! ### Part 3: Level-`N` Koblitz–Ogus Map `Φ N` and Equality `ker Φ N = DistSpan N` -/

/-- The `ℚ`-vector space `LevelVec N := ℚ × (ZMod N → ℚ)`. -/
abbrev LevelVec (N : ℕ) := ℚ × (ZMod N → ℚ)

/-- Subspace of `LevelVec N` with `m 0 = 0` (matching `0 < a < 1`). -/
def ZeroAtZero (N : ℕ) : Submodule ℚ (LevelVec N) where
  carrier := {v | v.2 0 = 0}
  add_mem' {a b} ha hb := by
    change a.2 0 + b.2 0 = 0
    have ha' : a.2 0 = 0 := ha
    have hb' : b.2 0 = 0 := hb
    rw [ha', hb', add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change c * v.2 0 = 0
    have hv' : v.2 0 = 0 := hv
    rw [hv', mul_zero]

/-- Basis vector `e_π = (1, 0)` in `LevelVec N`. -/
def ePi (N : ℕ) : LevelVec N := (1, 0)

/-- Basis vector `e_a = (0, δ_a)` in `LevelVec N`. -/
def eAt (N : ℕ) (a : ZMod N) : LevelVec N := (0, Pi.single a 1)

/-- Reflection vector at level `N`: `(-2, δ_a + δ_{-a})` for `a ≠ 0`. -/
def levelRefl (N : ℕ) (a : ZMod N) : LevelVec N :=
  (-2, Pi.single a 1 + Pi.single (-a) 1)

/-- Gauss multiplication vector at level `N` for prime `p ∣ N` and `y : ZMod N` with `p * y ≠ 0`:
`(-(p - 1), (∑ j : Fin p, δ_{y + j*(N/p)}) - δ_{p*y})`. -/
def levelMult (N : ℕ) (p : ℕ) (y : ZMod N) : LevelVec N :=
  (-((p : ℚ) - 1), (∑ j : Fin p, Pi.single (y + ((j.1 * (N / p) : ℕ) : ZMod N)) (1 : ℚ)) -
    Pi.single ((p : ZMod N) * y) 1)

/-- Subspace of `LevelVec N` spanned over `ℚ` by reflection and prime Gauss multiplication
relations (for nonzero arguments). -/
def DistSpan (N : ℕ) : Submodule ℚ (LevelVec N) :=
  Submodule.span ℚ
    ({v | ∃ a : ZMod N, a ≠ 0 ∧ v = levelRefl N a} ∪
     {v | ∃ (p : ℕ), Nat.Prime p ∧ p ∣ N ∧ ∃ y : ZMod N, (p : ZMod N) * y ≠ 0 ∧ v = levelMult N p y})

lemma distSpan_le_zeroAtZero (N : ℕ) [NeZero N] : DistSpan N ≤ ZeroAtZero N := by
  rw [DistSpan, Submodule.span_le]
  rintro v (⟨a, ha, rfl⟩ | ⟨p, hp, hdvd, y, hpy, rfl⟩)
  · change (Pi.single (M := fun _ => ℚ) a 1 + Pi.single (M := fun _ => ℚ) (-a) 1) 0 = 0
    simp [ha.symm, (neg_ne_zero.mpr ha).symm]
  · change ((∑ j : Fin p, Pi.single (M := fun _ => ℚ) (y + ((j.1 * (N / p) : ℕ) : ZMod N)) 1) -
      Pi.single (M := fun _ => ℚ) ((p : ZMod N) * y) 1) 0 = 0
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.single_apply, hpy.symm, ↓reduceIte, sub_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : (0 : ZMod N) ≠ y + ((j.1 * (N / p) : ℕ) : ZMod N) := by
      intro h0
      apply hpy
      have h1 : (p : ZMod N) * (y + ((j.1 * (N / p) : ℕ) : ZMod N)) = 0 := by rw [← h0, mul_zero]
      have h2 : (p : ZMod N) * ((j.1 * (N / p) : ℕ) : ZMod N) = 0 := by
        have : (p : ZMod N) * ((j.1 * (N / p) : ℕ) : ZMod N) =
            ((j.1 * (p * (N / p)) : ℕ) : ZMod N) := by push_cast; ring
        rw [this, Nat.mul_div_cancel' hdvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [mul_add, h2, add_zero] at h1
      exact h1
    simp only [hne, ↓reduceIte]

/-- The Koblitz–Ogus linear map `Φ N : LevelVec N →ₗ[ℚ] ((ZMod N)ˣ → ℚ)`:
`Φ N (b, m) u = b / 2 + ∑ a : ZMod N, if a = 0 then 0 else m a * (1 - (u * a).val / N)`. -/
def Phi (N : ℕ) [NeZero N] : LevelVec N →ₗ[ℚ] ((ZMod N)ˣ → ℚ) where
  toFun v u := v.1 / 2 + ∑ a : ZMod N,
    if a = 0 then 0 else v.2 a * (1 - ((((u : ZMod N) * a).val : ℚ) / (N : ℚ)))
  map_add' v w := by
    ext u
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_div]
    have h : ∀ a : ZMod N,
        (if a = 0 then (0 : ℚ) else (v.2 a + w.2 a) * (1 - (((u : ZMod N) * a).val : ℚ) / (N : ℚ))) =
        (if a = 0 then 0 else v.2 a * (1 - (((u : ZMod N) * a).val : ℚ) / (N : ℚ))) +
        (if a = 0 then 0 else w.2 a * (1 - (((u : ZMod N) * a).val : ℚ) / (N : ℚ))) := by
      intro a; split_ifs <;> ring
    simp_rw [h, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    ext u
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring

/-- Elementary distribution identity for fractional parts:
for `p ∣ N` and `z : ZMod N` with `p * z ≠ 0`,
`∑ j : Fin p, ((z + j * (N / p)).val / N) = (p - 1) / 2 + (p * z).val / N`. -/
lemma sum_val_div_shift {N : ℕ} [NeZero N] {p : ℕ} (hp : 0 < p) (hdvd : p ∣ N) (z : ZMod N) :
    ∑ j : Fin p, (((z + ((j.1 * (N / p) : ℕ) : ZMod N)).val : ℚ) / (N : ℚ)) =
      ((p : ℚ) - 1) / 2 + ((((p : ZMod N) * z).val : ℚ) / (N : ℚ)) := by
  let d := N / p
  have hdp : p * d = N := Nat.mul_div_cancel' hdvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd) hp
  -- Let `r = z.val % d`. Then as `j` runs over `Fin p`, `(z + j * d).val` is a permutation
  -- of `{r + k * d | k : Fin p}`!
  let r := z.val % d
  have hr_lt : r < d := Nat.mod_lt _ hd_pos
  have hz_eq : z = (r : ZMod N) + (((z.val / d) * d : ℕ) : ZMod N) := by
    rw [← Nat.cast_add, mul_comm (z.val / d) d, Nat.mod_add_div, ZMod.natCast_zmod_val]
  -- Bijection `j ↦ ((z.val / d + j) % p)` on `Fin p`:
  let σ : Fin p ≃ Fin p :=
    { toFun := fun j => ⟨(z.val / d + j.1) % p, Nat.mod_lt _ hp⟩
      invFun := fun k => ⟨(k.1 + (p - (z.val / d) % p)) % p, Nat.mod_lt _ hp⟩
      left_inv := fun j => by
        ext; dsimp
        have hlt : z.val / d % p < p := Nat.mod_lt _ hp
        have h1 : (z.val / d + j.1) % p + (p - z.val / d % p) ≡ j.1 [MOD p] := by
          have h2 : (z.val / d + j.1) % p ≡ z.val / d + j.1 [MOD p] := Nat.mod_modEq _ _
          have h3 : z.val / d + j.1 + (p - z.val / d % p) =
              (z.val / d / p + 1) * p + j.1 := by
            have hdm := Nat.div_add_mod (z.val / d) p
            have hmul : (z.val / d / p + 1) * p = p * (z.val / d / p) + p := by ring
            omega
          calc (z.val / d + j.1) % p + (p - z.val / d % p)
              ≡ z.val / d + j.1 + (p - z.val / d % p) [MOD p] := h2.add_right _
            _ = (z.val / d / p + 1) * p + j.1 := h3
            _ ≡ 0 + j.1 [MOD p] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p _)).add_right _
            _ = j.1 := zero_add _
        exact Nat.ModEq.eq_of_lt_of_lt ((Nat.mod_modEq _ p).trans h1) (Nat.mod_lt _ hp) j.2
      right_inv := fun k => by
        ext; dsimp
        have hlt : z.val / d % p < p := Nat.mod_lt _ hp
        have h1 : z.val / d + (k.1 + (p - z.val / d % p)) % p ≡ k.1 [MOD p] := by
          have h2 : (k.1 + (p - z.val / d % p)) % p ≡ k.1 + (p - z.val / d % p) [MOD p] :=
            Nat.mod_modEq _ _
          have h3 : z.val / d + (k.1 + (p - z.val / d % p)) =
              (z.val / d / p + 1) * p + k.1 := by
            have hdm := Nat.div_add_mod (z.val / d) p
            have hmul : (z.val / d / p + 1) * p = p * (z.val / d / p) + p := by ring
            omega
          calc z.val / d + (k.1 + (p - z.val / d % p)) % p
              ≡ z.val / d + (k.1 + (p - z.val / d % p)) [MOD p] := h2.add_left _
            _ = (z.val / d / p + 1) * p + k.1 := h3
            _ ≡ 0 + k.1 [MOD p] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p _)).add_right _
            _ = k.1 := zero_add _
        exact Nat.ModEq.eq_of_lt_of_lt ((Nat.mod_modEq _ p).trans h1) (Nat.mod_lt _ hp) k.2 }
  have hval_j : ∀ j : Fin p,
      (z + ((j.1 * d : ℕ) : ZMod N)).val = r + (σ j).1 * d := by
    intro j
    have hlt : r + (σ j).1 * d < N := by
      have : r + (σ j).1 * d < ((σ j).1 + 1) * d := by nlinarith
      calc r + (σ j).1 * d < ((σ j).1 + 1) * d := this
        _ ≤ p * d := Nat.mul_le_mul_right d (σ j).2
        _ = N := hdp
    have heq : z + ((j.1 * d : ℕ) : ZMod N) = ((r + (σ j).1 * d : ℕ) : ZMod N) := by
      rw [hz_eq, add_assoc, ← Nat.cast_add, ← Nat.cast_add, ← add_mul]
      rw [ZMod.natCast_eq_natCast_iff]
      have hmod : (z.val / d + j.1) ≡ (σ j).1 [MOD p] := (Nat.mod_modEq _ _).symm
      have hmul := hmod.mul_right' d
      rw [hdp] at hmul
      exact hmul.add_left r
    rw [heq, ZMod.val_natCast_of_lt hlt]
  have hpz_val : ((p : ZMod N) * z).val = p * r := by
    have hlt : p * r < N := by rw [← hdp]; exact Nat.mul_lt_mul_of_pos_left hr_lt hp
    have heq : (p : ZMod N) * z = ((p * r : ℕ) : ZMod N) := by
      rw [hz_eq, mul_add, ← Nat.cast_mul]
      have h0 : (p : ZMod N) * (((z.val / d) * d : ℕ) : ZMod N) = 0 := by
        have : (p : ZMod N) * (((z.val / d) * d : ℕ) : ZMod N) =
            (((z.val / d) * (p * d) : ℕ) : ZMod N) := by push_cast; ring
        rw [this, hdp, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [h0, add_zero]
    rw [heq, ZMod.val_natCast_of_lt hlt]
  change ∑ j : Fin p, (((z + ((j.1 * d : ℕ) : ZMod N)).val : ℚ) / (N : ℚ)) = _
  simp_rw [hval_j]
  rw [hpz_val]
  have hreidx : ∑ j : Fin p, (((r + (σ j).1 * d : ℕ) : ℚ) / (N : ℚ)) =
      ∑ k : Fin p, (((r + k.1 * d : ℕ) : ℚ) / (N : ℚ)) :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  rw [hreidx]
  have hsum_k : ∑ k : Fin p, (k.1 : ℚ) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
    have hnat : 2 * ∑ k : Fin p, k.1 = p * (p - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => k)]
      have h := Finset.sum_range_id_mul_two p
      linarith
    have hq : (2 : ℚ) * ∑ k : Fin p, (k.1 : ℚ) = (p : ℚ) * ((p : ℚ) - 1) := by
      have hp1 : 1 ≤ p := hp
      have : ((p * (p - 1) : ℕ) : ℚ) = (p : ℚ) * ((p : ℚ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
      rw [← this]
      exact_mod_cast hnat
    linarith
  have hN_eq : (N : ℚ) = (p : ℚ) * (d : ℚ) := by exact_mod_cast hdp.symm
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp_rw [Nat.cast_add, Nat.cast_mul, add_div]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ k : Fin p, (k.1 : ℚ) * (d : ℚ) / (N : ℚ) =
      (∑ k : Fin p, (k.1 : ℚ)) * ((d : ℚ) / (N : ℚ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h2, hsum_k, hN_eq]
  field_simp [hp0, show (d : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr hd_pos.ne']
  ring

/-- Every reflection and Gauss multiplication vector at level `N` lies in `ker (Phi N)`. -/
theorem distSpan_le_ker_phi (N : ℕ) [NeZero N] : DistSpan N ≤ LinearMap.ker (Phi N) := by
  rw [DistSpan, Submodule.span_le]
  rintro v (⟨a, ha, rfl⟩ | ⟨p, hp, hdvd, y, hpy, rfl⟩)
  · change Phi N (levelRefl N a) = 0
    ext u
    simp only [Phi, levelRefl, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply]
    have hsum : ∑ x : ZMod N,
        (if x = 0 then (0 : ℚ) else (Pi.single (M := fun _ => ℚ) a 1 x + Pi.single (M := fun _ => ℚ) (-a) 1 x) *
          (1 - (((u : ZMod N) * x).val : ℚ) / (N : ℚ))) =
        (1 - (((u : ZMod N) * a).val : ℚ) / (N : ℚ)) +
        (1 - (((u : ZMod N) * (-a)).val : ℚ) / (N : ℚ)) := by
      have h1 : ∀ x : ZMod N,
          (if x = 0 then (0 : ℚ) else (Pi.single (M := fun _ => ℚ) a 1 x + Pi.single (M := fun _ => ℚ) (-a) 1 x) *
            (1 - (((u : ZMod N) * x).val : ℚ) / (N : ℚ))) =
          (if x = 0 then (0 : ℚ) else Pi.single (M := fun _ => ℚ) a 1 x *
            (1 - (((u : ZMod N) * x).val : ℚ) / (N : ℚ))) +
          (if x = 0 then (0 : ℚ) else Pi.single (M := fun _ => ℚ) (-a) 1 x *
            (1 - (((u : ZMod N) * x).val : ℚ) / (N : ℚ))) := by
        intro x; split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single (-a)]
      · simp [ha, neg_ne_zero.mpr ha]
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    have hua : (u : ZMod N) * a ≠ 0 := by
      intro h0
      have := congr_arg (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ·) h0
      simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at this
      exact ha this
    have hneg_val : ((u : ZMod N) * (-a)).val = N - ((u : ZMod N) * a).val := by
      rw [mul_neg]
      have hpos : 0 < ((u : ZMod N) * a).val := Nat.pos_of_ne_zero fun h0 =>
        hua (by rw [← ZMod.natCast_zmod_val ((u : ZMod N) * a), h0, Nat.cast_zero])
      have hlt : N - ((u : ZMod N) * a).val < N := Nat.sub_lt (NeZero.pos N) hpos
      have heq : -((u : ZMod N) * a) = ((N - ((u : ZMod N) * a).val : ℕ) : ZMod N) := by
        rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      rw [heq, ZMod.val_natCast_of_lt hlt]
    rw [hneg_val]
    have hle : ((u : ZMod N) * a).val ≤ N := (ZMod.val_lt _).le
    rw [Nat.cast_sub hle]
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN0]
    ring
  · change Phi N (levelMult N p y) = 0
    ext u
    simp only [Phi, levelMult, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_apply,
      Pi.zero_apply]
    -- Expand the sum over `x : ZMod N` for `levelMult N p y`:
    have hsum : ∑ x : ZMod N,
        (if x = 0 then (0 : ℚ) else
          ((∑ j : Fin p, Pi.single (M := fun _ => ℚ) (y + ((j.1 * (N / p) : ℕ) : ZMod N)) 1 x) -
            Pi.single (M := fun _ => ℚ) ((p : ZMod N) * y) 1 x) *
          (1 - (((u : ZMod N) * x).val : ℚ) / (N : ℚ))) =
        (∑ j : Fin p, (1 - (((u : ZMod N) * (y + ((j.1 * (N / p) : ℕ) : ZMod N))).val : ℚ) / (N : ℚ))) -
          (1 - (((u : ZMod N) * ((p : ZMod N) * y)).val : ℚ) / (N : ℚ)) := by
      have hsplit : ∀ x : ZMod N,
          (if x = 0 then (0 : ℚ) else
            ((∑ j : Fin p, Pi.single (M := fun _ => ℚ) (y + ((j.1 * (N / p) : ℕ) : ZMod N)) 1 x) -
              Pi.single (M := fun _ => ℚ) ((p : ZMod N) * y) 1 x) *
            (1 - (((u : ZMod N) * x).val : ℚ) / (N : ℚ))) =
          (∑ j : Fin p, if x = 0 then (0 : ℚ) else
            Pi.single (M := fun _ => ℚ) (y + ((j.1 * (N / p) : ℕ) : ZMod N)) 1 x *
              (1 - (((u : ZMod N) * x).val : ℚ) / (N : ℚ))) -
          (if x = 0 then (0 : ℚ) else
            Pi.single (M := fun _ => ℚ) ((p : ZMod N) * y) 1 x *
              (1 - (((u : ZMod N) * x).val : ℚ) / (N : ℚ))) := by
        intro x; split_ifs with hx
        · simp
        · rw [sub_mul, Finset.sum_mul]
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne0 : y + ((j.1 * (N / p) : ℕ) : ZMod N) ≠ 0 := by
          intro h0
          apply hpy
          have h1 : (p : ZMod N) * (y + ((j.1 * (N / p) : ℕ) : ZMod N)) = 0 := by rw [h0, mul_zero]
          have h2 : (p : ZMod N) * ((j.1 * (N / p) : ℕ) : ZMod N) = 0 := by
            have : (p : ZMod N) * ((j.1 * (N / p) : ℕ) : ZMod N) =
                ((j.1 * (p * (N / p)) : ℕ) : ZMod N) := by push_cast; ring
            rw [this, Nat.mul_div_cancel' hdvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          rwa [mul_add, h2, add_zero] at h1
        rw [Finset.sum_eq_single (y + ((j.1 * (N / p) : ℕ) : ZMod N))]
        · simp only [hne0, ↓reduceIte, Pi.single_eq_same, one_mul]
        · intro x _ hx; simp only [Pi.single_eq_of_ne hx, zero_mul, ite_self]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single ((p : ZMod N) * y)]
        · simp only [hpy, ↓reduceIte, Pi.single_eq_same, one_mul]
        · intro x _ hx; simp only [Pi.single_eq_of_ne hx, zero_mul, ite_self]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    -- Reindex `j ↦ u * j` mod `p` (since `u` is a unit mod `N`, `u` is coprime to `p`)!
    have hcop_u : Nat.Coprime (u : ZMod N).val p :=
      ((ZMod.isUnit_iff_coprime (u : ZMod N).val N).mp (by simp)).coprime_dvd_right hdvd
    let τ : Fin p ≃ Fin p :=
      { toFun := fun j => ⟨((u : ZMod N).val * j.1) % p, Nat.mod_lt _ hp.pos⟩
        invFun := fun k => ⟨(((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * k.1) % p, Nat.mod_lt _ hp.pos⟩
        left_inv := fun j => by
          ext; dsimp
          have huu : (((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * (u : ZMod N).val) ≡ 1 [MOD p] := by
            have hN : (((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * (u : ZMod N).val) ≡ 1 [MOD N] := by
              rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
                ZMod.natCast_zmod_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, Nat.cast_one]
            exact hN.of_dvd hdvd
          have h1 : ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * (((u : ZMod N).val * j.1) % p) ≡ j.1 [MOD p] := by
            calc ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * (((u : ZMod N).val * j.1) % p)
                ≡ ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * ((u : ZMod N).val * j.1) [MOD p] :=
                  (Nat.mod_modEq _ _).mul_left _
              _ = (((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * (u : ZMod N).val) * j.1 := by ring
              _ ≡ 1 * j.1 [MOD p] := huu.mul_right _
              _ = j.1 := one_mul _
          exact Nat.ModEq.eq_of_lt_of_lt ((Nat.mod_modEq _ p).trans h1) (Nat.mod_lt _ hp.pos) j.2
        right_inv := fun k => by
          ext; dsimp
          have huu : ((u : ZMod N).val * ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val) ≡ 1 [MOD p] := by
            have hN : ((u : ZMod N).val * ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val) ≡ 1 [MOD N] := by
              rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
                ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Nat.cast_one]
            exact hN.of_dvd hdvd
          have h1 : (u : ZMod N).val * ((((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * k.1) % p) ≡ k.1 [MOD p] := by
            calc (u : ZMod N).val * ((((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * k.1) % p)
                ≡ (u : ZMod N).val * (((u⁻¹ : (ZMod N)ˣ) : ZMod N).val * k.1) [MOD p] :=
                  (Nat.mod_modEq _ _).mul_left _
              _ = ((u : ZMod N).val * ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val) * k.1 := by ring
              _ ≡ 1 * k.1 [MOD p] := huu.mul_right _
              _ = k.1 := one_mul _
          exact Nat.ModEq.eq_of_lt_of_lt ((Nat.mod_modEq _ p).trans h1) (Nat.mod_lt _ hp.pos) k.2 }
    have hterm : ∀ j : Fin p,
        (u : ZMod N) * (y + ((j.1 * (N / p) : ℕ) : ZMod N)) =
          (u : ZMod N) * y + (((τ j).1 * (N / p) : ℕ) : ZMod N) := by
      intro j
      rw [mul_add]
      congr 1
      rw [← ZMod.natCast_zmod_val (u : ZMod N), ← Nat.cast_mul, ← mul_assoc]
      rw [ZMod.natCast_eq_natCast_iff]
      have hmod : (u : ZMod N).val * j.1 ≡ (τ j).1 [MOD p] := (Nat.mod_modEq _ _).symm
      have hmul := hmod.mul_right' (N / p)
      rwa [Nat.mul_div_cancel' hdvd] at hmul
    simp_rw [hterm]
    have hreidx : ∑ j : Fin p, (1 - ((((u : ZMod N) * y + (((τ j).1 * (N / p) : ℕ) : ZMod N)).val : ℚ) / (N : ℚ))) =
        ∑ k : Fin p, (1 - ((((u : ZMod N) * y + ((k.1 * (N / p) : ℕ) : ZMod N)).val : ℚ) / (N : ℚ))) :=
      Fintype.sum_equiv τ _ _ (fun _ => rfl)
    rw [hreidx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_val_div_shift hp.pos hdvd ((u : ZMod N) * y)]
    rw [show (u : ZMod N) * ((p : ZMod N) * y) = (p : ZMod N) * ((u : ZMod N) * y) by ring]
    ring

/-! ### Part 4: Matching Dimension Bounds & Equality `ker (Phi N) ⊓ ZeroAtZero N = DistSpan N` -/

/-- Upper bound: `finrank ℚ (ZeroAtZero N ⧸ DistSpan N.comap (ZeroAtZero N).subtype) ≤ 1 + finrank ℂ (OddUnitFun N)`.
Proved by dualizing to `ℂ`: every `ℂ`-linear functional on `ZeroAtZero N` vanishing on `DistSpan N`
is determined by its value on `ePi N` plus an element of `OddDist N`! -/
theorem finrank_quot_distSpan_le (N : ℕ) [NeZero N] :
    Module.finrank ℚ (ZeroAtZero N ⧸ (DistSpan N).comap (ZeroAtZero N).subtype) ≤
      1 + Module.finrank ℂ (OddUnitFun N) := by
  -- Work directly with the `ℂ`-dual `Ann := {φ : ZeroAtZero N →ₗ[ℚ] ℂ | ∀ v ∈ DistSpan N, φ v = 0}`?
  -- Even cleaner: pass to `ℚ`-linear functionals `ZeroAtZero N →ₗ[ℚ] ℚ` (which has the SAME
  -- `finrank ℚ` as the quotient!) and embed `Ann_ℚ` into `ℂ × OddDist N` via `φ ↦ (φ ePi, a ↦ φ (eAt a - ePi))`!
  let Q := ZeroAtZero N ⧸ (DistSpan N).comap (ZeroAtZero N).subtype
  have hfin_dual : Module.finrank ℚ Q = Module.finrank ℚ (Module.Dual ℚ Q) :=
    (Subspace.dual_finrank_eq (K := ℚ) (V := Q)).symm
  -- Map `ψ : Module.Dual ℚ Q` into `ℂ × OddDist N` via `ℚ`-linear map (actually `ℂ`-linear on `Q* ⊗ ℂ`!
  -- Wait: `Module.Dual ℚ Q` is a `ℚ`-vector space, while `OddDist N` is a `ℂ`-vector space.
  -- To compare `finrank ℚ (Module.Dual ℚ Q)` with `1 + finrank ℂ (OddUnitFun N)`, just note that
  -- `finrank ℚ (Module.Dual ℚ Q) = finrank ℂ (ℂ ⊗[ℚ] Module.Dual ℚ Q)`, or even simpler:
  -- use `AnnC := {φ : (ZMod N → ℂ) | ...}`?
  -- YES! Directly compare `finrank ℚ Q` with `finrank ℂ (AnnC)` where
  -- `AnnC := { (c, g) : ℂ × (ZMod N → ℂ) | g 0 = 0 ∧ ∀ v ∈ DistSpan N, v.1 * c + ∑ a, v.2 a * g a = 0 }`!
  -- Wait: even simpler! `AnnC` is literally the kernel of a `ℚ`-matrix over `ℂ`, which has the SAME
  -- `finrank` over `ℂ` as the kernel of the same `ℚ`-matrix over `ℚ`!
  -- Let's use `BaseChange` (`LinearMap.baseChange ℂ` on the quotient map `ZeroAtZero N →ₗ[ℚ] Q`)!
  -- Let `D0 := (DistSpan N).comap (ZeroAtZero N).subtype`.
  -- By `Submodule.finrank_quotient_add_finrank`, `finrank ℚ Q + finrank ℚ D0 = finrank ℚ (ZeroAtZero N)`.
  -- Construct a `ℂ`-linear injection `Dual_ℂ(ℂ ⊗ Q) ↪ ℂ × OddDist N`:
  let D0 : Submodule ℚ (ZeroAtZero N) := (DistSpan N).comap (ZeroAtZero N).subtype
  -- Every `φ : ZeroAtZero N →ₗ[ℚ] ℂ` vanishing on `D0` gives `(φ ePi, f)` with `f ∈ OddDist N`!
  let Ann : Submodule ℂ (ZeroAtZero N →ₗ[ℚ] ℂ) :=
    { carrier := {φ | ∀ v ∈ D0, φ v = 0}
      add_mem' ha hb v hv := by simp [ha v hv, hb v hv]
      zero_mem' _ _ := by simp
      smul_mem' c φ hφ v hv := by simp [hφ v hv] }
  -- Step 1: `finrank ℚ Q = finrank ℂ Ann` (via `Q →ₗ[ℚ] ℂ` ≃ₗ[ℂ] `Ann`, and `finrank ℂ (Q →ₗ[ℚ] ℂ) = finrank ℚ Q`).
  have hQ_eq_Ann : Module.finrank ℚ Q = Module.finrank ℂ Ann := by
    let e1 : (Q →ₗ[ℚ] ℂ) ≃ₗ[ℂ] Ann :=
      { toFun := fun ψ => ⟨ψ.comp D0.mkQ, fun v hv => by
          change ψ (D0.mkQ v) = 0
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D0).mpr hv, map_zero]⟩
        invFun := fun φ => D0.liftQ φ.1 (fun v hv => φ.2 v hv)
        left_inv := fun ψ => by ext ⟨v⟩; rfl
        right_inv := fun φ => by ext v; rfl
        map_add' := fun _ _ => by ext v; rfl
        map_smul' := fun _ _ => by ext v; rfl }
    rw [← e1.finrank_eq]
    -- `finrank ℂ (Q →ₗ[ℚ] ℂ) = finrank ℚ Q`: choose a `ℚ`-basis `b` of `Q` (`Module.finBasis ℚ Q`).
    let b := Module.finBasis ℚ Q
    let e2 : (Q →ₗ[ℚ] ℂ) ≃ₗ[ℂ] (Fin (Module.finrank ℚ Q) → ℂ) :=
      { toFun := fun ψ i => ψ (b i)
        invFun := fun f => b.constr ℚ f
        left_inv := fun ψ => by apply b.ext; intro i; simp
        right_inv := fun f => by ext i; simp
        map_add' := fun _ _ => by ext i; simp
        map_smul' := fun _ _ => by ext i; simp }
    rw [e2.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  rw [hQ_eq_Ann]
  -- Step 2: Construct a `ℂ`-linear injection `Ann →ₗ[ℂ] ℂ × OddDist N`:
  -- `φ ↦ (φ ePi, fun a => if a = 0 then 0 else φ (eAt a) - φ ePi)`.
  have hePi : ePi N ∈ ZeroAtZero N := rfl
  have heAt : ∀ a : ZMod N, a ≠ 0 → eAt N a ∈ ZeroAtZero N := fun a ha => by
    change Pi.single (M := fun _ => ℚ) a 1 0 = 0
    simp [ha.symm]
  let mkFun : Ann →ₗ[ℂ] (ZMod N → ℂ) :=
    { toFun := fun φ a => if h : a = 0 then 0 else φ.1 ⟨eAt N a, heAt a h⟩ - φ.1 ⟨ePi N, hePi⟩
      map_add' := fun φ ψ => by ext a; by_cases h : a = 0 <;> simp [h]; ring
      map_smul' := fun c φ => by ext a; by_cases h : a = 0 <;> simp [h, mul_sub] }
  have hmkFun_mem : ∀ φ : Ann, mkFun φ ∈ OddDist N := by
    intro φ
    -- First, oddness `f (-a) = -f a`:
    have hodd : ∀ a : ZMod N, mkFun φ (-a) = -mkFun φ a := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp [mkFun]
      · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
        simp only [mkFun, LinearMap.coe_mk, AddHom.coe_mk, ha, hna, ↓reduceDIte]
        have hrefl_mem : ⟨levelRefl N a, distSpan_le_zeroAtZero N
            (Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩))⟩ ∈ D0 :=
          Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩)
        have h0 := φ.2 _ hrefl_mem
        have hdecomp : (⟨levelRefl N a, distSpan_le_zeroAtZero N
            (Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩))⟩ : ZeroAtZero N) =
            (-2 : ℚ) • ⟨ePi N, hePi⟩ + ⟨eAt N a, heAt a ha⟩ + ⟨eAt N (-a), heAt (-a) hna⟩ := by
          apply Subtype.ext
          apply Prod.ext
          · simp [levelRefl, ePi, eAt]
          · ext x; simp [levelRefl, ePi, eAt]
        rw [hdecomp, map_add, map_add, _root_.map_smul, show (-2 : ℚ) • φ.1 ⟨ePi N, hePi⟩ = (-2 : ℂ) * φ.1 ⟨ePi N, hePi⟩ by
          rw [Rat.smul_def]; norm_cast] at h0
        linear_combination h0
    refine ⟨hodd, fun p hp hdvd y => ?_⟩
    by_cases hpy : (p : ZMod N) * y = 0
    · -- When `p * y = 0`, `mkFun φ (p * y) = mkFun φ 0 = 0`, and the LHS is invariant under `x ↦ -x`,
      -- so by `hodd` it equals its own negation, hence `0`!
      rw [hpy]
      have h0 : mkFun φ 0 = 0 := by simp [mkFun]
      rw [h0]
      let S : Finset (ZMod N) := Finset.univ.image (fun j : Fin p => y + ((j.1 * (N / p) : ℕ) : ZMod N))
      have hinj : Function.Injective (fun j : Fin p => y + ((j.1 * (N / p) : ℕ) : ZMod N)) := by
        intro j₁ j₂ hj
        have h1 : ((j₁.1 * (N / p) : ℕ) : ZMod N) = ((j₂.1 * (N / p) : ℕ) : ZMod N) :=
          add_left_cancel hj
        have hd_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd) hp.pos
        have hlt1 : j₁.1 * (N / p) < N :=
          lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right j₁.2 hd_pos) (Nat.mul_div_cancel' hdvd)
        have hlt2 : j₂.1 * (N / p) < N :=
          lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right j₂.2 hd_pos) (Nat.mul_div_cancel' hdvd)
        have h2 := congr_arg ZMod.val h1
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h2
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd_pos h2)
      rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
      -- Show `x ∈ S ↔ -x ∈ S`:
      have hS_neg : ∀ x : ZMod N, x ∈ S ↔ (p : ZMod N) * x = 0 ∧ ∃ j : Fin p, x = y + ((j.1 * (N / p) : ℕ) : ZMod N) := by
        intro x; simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          refine ⟨?_, j, rfl⟩
          rw [mul_add, hpy, zero_add]
          have : (p : ZMod N) * ((j.1 * (N / p) : ℕ) : ZMod N) = ((j.1 * (p * (N / p)) : ℕ) : ZMod N) := by
            push_cast; ring
          rw [this, Nat.mul_div_cancel' hdvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
        · rintro ⟨_, j, rfl⟩; exact ⟨j, rfl⟩
      have hS_eq : S = Finset.univ.filter (fun x : ZMod N => (p : ZMod N) * x = 0) := by
        -- Both have cardinality `p` and `S ⊆ filter`!
        have hsub : S ⊆ Finset.univ.filter (fun x : ZMod N => (p : ZMod N) * x = 0) := by
          intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_neg x).mp hx |>.1⟩
        have hcard_S : S.card = p := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        have hcard_F : (Finset.univ.filter (fun x : ZMod N => (p : ZMod N) * x = 0)).card = p := by
          have hbij : Finset.univ.filter (fun x : ZMod N => (p : ZMod N) * x = 0) =
              Finset.univ.image (fun j : Fin p => ((j.1 * (N / p) : ℕ) : ZMod N)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hpx
              rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hpx
              have hdp : p * (N / p) = N := Nat.mul_div_cancel' hdvd
              have hpx' : p * (N / p) ∣ p * x.val := hdp.symm ▸ hpx
              have hd_dvd : (N / p) ∣ x.val := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpx'
              obtain ⟨j, hj⟩ := hd_dvd
              have hj_lt : j < p := by
                have hx_lt : x.val < p * (N / p) := hdp.symm ▸ ZMod.val_lt x
                rw [hj, mul_comm (N / p) j] at hx_lt
                exact Nat.lt_of_mul_lt_mul_right hx_lt
              refine ⟨⟨j, hj_lt⟩, ?_⟩
              rw [mul_comm, ← hj, ZMod.natCast_zmod_val]
            · rintro ⟨j, rfl⟩
              have : (p : ZMod N) * ((j.1 * (N / p) : ℕ) : ZMod N) = ((j.1 * (p * (N / p)) : ℕ) : ZMod N) := by
                push_cast; ring
              rw [this, Nat.mul_div_cancel' hdvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro j₁ j₂ hj
            have hd_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd) hp.pos
            have hlt1 : j₁.1 * (N / p) < N :=
              lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right j₁.2 hd_pos) (Nat.mul_div_cancel' hdvd)
            have hlt2 : j₂.1 * (N / p) < N :=
              lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right j₂.2 hd_pos) (Nat.mul_div_cancel' hdvd)
            have h2 := congr_arg ZMod.val hj
            rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h2
            exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd_pos h2)
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      have hneg_sum : ∑ x ∈ S, mkFun φ x = - ∑ x ∈ S, mkFun φ x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun x _ => -x) ?_ ?_ ?_ ?_
        · intro x hx
          rw [hS_eq, Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, by rw [mul_neg, hx.2, neg_zero]⟩
        · intro a _ b _ h; exact neg_inj.mp h
        · intro x hx
          refine ⟨-x, ?_, neg_neg x⟩
          rw [hS_eq, Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, by rw [mul_neg, hx.2, neg_zero]⟩
        · intro x _; rw [hodd x, neg_neg]
      have h2 : (2 : ℂ) * ∑ x ∈ S, mkFun φ x = 0 := by linear_combination hneg_sum
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · -- When `p * y ≠ 0`, use `levelMult N p y ∈ D0`!
      have hmult_mem : ⟨levelMult N p y, distSpan_le_zeroAtZero N
          (Submodule.subset_span (Or.inr ⟨p, hp, hdvd, y, hpy, rfl⟩))⟩ ∈ D0 :=
        Submodule.subset_span (Or.inr ⟨p, hp, hdvd, y, hpy, rfl⟩)
      have h0 := φ.2 _ hmult_mem
      have hne_j : ∀ j : Fin p, y + ((j.1 * (N / p) : ℕ) : ZMod N) ≠ 0 := by
        intro j hj
        apply hpy
        have h1 : (p : ZMod N) * (y + ((j.1 * (N / p) : ℕ) : ZMod N)) = 0 := by rw [hj, mul_zero]
        have h2 : (p : ZMod N) * ((j.1 * (N / p) : ℕ) : ZMod N) = 0 := by
          have : (p : ZMod N) * ((j.1 * (N / p) : ℕ) : ZMod N) =
              ((j.1 * (p * (N / p)) : ℕ) : ZMod N) := by push_cast; ring
          rw [this, Nat.mul_div_cancel' hdvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
        rwa [mul_add, h2, add_zero] at h1
      have hdecomp : (⟨levelMult N p y, distSpan_le_zeroAtZero N
          (Submodule.subset_span (Or.inr ⟨p, hp, hdvd, y, hpy, rfl⟩))⟩ : ZeroAtZero N) =
          (-((p : ℚ) - 1)) • ⟨ePi N, hePi⟩ +
          (∑ j : Fin p, (⟨eAt N (y + ((j.1 * (N / p) : ℕ) : ZMod N)), heAt _ (hne_j j)⟩ : ZeroAtZero N)) -
          ⟨eAt N ((p : ZMod N) * y), heAt _ hpy⟩ := by
        apply Subtype.ext
        apply Prod.ext
        · simp [levelMult, ePi, eAt, Prod.fst_sum]
        · ext x
          simp [levelMult, ePi, eAt, Prod.snd_sum]
      rw [hdecomp, map_sub, map_add, _root_.map_smul, map_sum,
        show (-((p : ℚ) - 1)) • φ.1 ⟨ePi N, hePi⟩ = (-((p : ℂ) - 1)) * φ.1 ⟨ePi N, hePi⟩ by
          rw [Rat.smul_def]; push_cast; ring] at h0
      simp only [mkFun, LinearMap.coe_mk, AddHom.coe_mk, hpy, ↓reduceDIte]
      have hsum_eq : ∑ j : Fin p,
          (if h : y + ((j.1 * (N / p) : ℕ) : ZMod N) = 0 then (0 : ℂ)
           else φ.1 ⟨eAt N (y + ((j.1 * (N / p) : ℕ) : ZMod N)), heAt _ h⟩ - φ.1 ⟨ePi N, hePi⟩) =
          (∑ j : Fin p, φ.1 ⟨eAt N (y + ((j.1 * (N / p) : ℕ) : ZMod N)), heAt _ (hne_j j)⟩) -
            (p : ℂ) * φ.1 ⟨ePi N, hePi⟩ := by
        simp only [hne_j, ↓reduceDIte]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_eq]
      linear_combination h0
  let emb : Ann →ₗ[ℂ] ℂ × OddDist N :=
    { toFun := fun φ => (φ.1 ⟨ePi N, hePi⟩, ⟨mkFun φ, hmkFun_mem φ⟩)
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    have hc0 : φ.1 ⟨ePi N, hePi⟩ = 0 := congr_arg Prod.fst hφ
    have hf0 : mkFun φ = 0 := congr_arg (fun p => p.2.1) hφ
    have ha0 : ∀ (a : ZMod N) (ha : a ≠ 0), φ.1 ⟨eAt N a, heAt a ha⟩ = 0 := by
      intro a ha
      have h := congr_fun hf0 a
      simp only [mkFun, LinearMap.coe_mk, AddHom.coe_mk, ha, ↓reduceDIte, Pi.zero_apply, hc0, sub_zero] at h
      exact h
    ext v
    have hv_eq : v = v.1.1 • ⟨ePi N, hePi⟩ +
        ∑ a : ZMod N, if h : a = 0 then (0 : ZeroAtZero N) else v.1.2 a • ⟨eAt N a, heAt a h⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sum,
          Prod.fst_add, Prod.smul_fst, Prod.fst_sum, ePi, smul_eq_mul, mul_one]
        have h0 : ∑ c : ZMod N,
            ((if h : c = 0 then (0 : ZeroAtZero N) else v.1.2 c • (⟨eAt N c, heAt c h⟩ : ZeroAtZero N)) : ZeroAtZero N).1.1 = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          split_ifs <;> simp [eAt]
        rw [h0, add_zero]
      · ext x
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sum,
          Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, ePi]
        have hzero_pi : ((v.1.1 • (0 : ZMod N → ℚ)) x) = 0 := by simp
        rw [hzero_pi, zero_add, Finset.sum_apply]
        by_cases hx : x = 0
        · subst hx
          rw [v.2]
          symm
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with ha
          · simp
          · simp [eAt, Ne.symm ha]
        · rw [Finset.sum_eq_single x]
          · simp [hx, eAt]
          · intro a _ hax
            split_ifs with ha
            · simp
            · simp [eAt, hax]
          · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hv_eq, map_add, _root_.map_smul, hc0, smul_zero, zero_add, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with ha
    · exact map_zero _
    · rw [_root_.map_smul, ha0 a ha, smul_zero]
  have hle1 : Module.finrank ℂ Ann ≤ Module.finrank ℂ (ℂ × OddDist N) :=
    LinearMap.finrank_le_finrank_of_injective hemb_inj
  rw [Module.finrank_prod, Module.finrank_self] at hle1
  exact le_trans hle1 (Nat.add_le_add_left (finrank_oddDist_le N) 1)

/-- Lower bound: `1 + finrank ℂ (OddUnitFun N) ≤ finrank ℚ (LinearMap.range (Phi N))`.
Proved by complexifying `range (Phi N)` and using `exists_a_sum_odd_char_ne_zero` +
character orthogonality on `(ZMod N)ˣ` to show it contains `1` and every odd Dirichlet character! -/
theorem one_add_finrank_oddUnitFun_le_range_phi (N : ℕ) [NeZero N] :
    1 + Module.finrank ℂ (OddUnitFun N) ≤ Module.finrank ℚ (LinearMap.range (Phi N)) := by
  -- Let `W : Submodule ℂ ((ZMod N)ˣ → ℂ)` be the `ℂ`-span of `range (Phi N)` embedded via `ℚ → ℂ`.
  let castFun : ((ZMod N)ˣ → ℚ) →ₗ[ℚ] ((ZMod N)ˣ → ℂ) :=
    { toFun := fun f u => (f u : ℂ)
      map_add' := fun _ _ => by ext u; simp
      map_smul' := fun c f => by ext u; simp [Rat.smul_def] }
  let W : Submodule ℂ ((ZMod N)ˣ → ℂ) :=
    Submodule.span ℂ (castFun '' (LinearMap.range (Phi N) : Set ((ZMod N)ˣ → ℚ)))
  -- Step 1: `finrank ℂ W ≤ finrank ℚ (LinearMap.range (Phi N))`.
  have hW_le : Module.finrank ℂ W ≤ Module.finrank ℚ (LinearMap.range (Phi N)) := by
    let b := Module.finBasis ℚ (LinearMap.range (Phi N))
    have hspan : W ≤ Submodule.span ℂ (Set.range (fun i => castFun (b i).1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hf_eq : (⟨f, hf⟩ : LinearMap.range (Phi N)) = ∑ i, b.repr ⟨f, hf⟩ i • b i :=
        (b.sum_repr ⟨f, hf⟩).symm
      have hf_val : f = ∑ i, b.repr ⟨f, hf⟩ i • (b i).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congr_arg Subtype.val hf_eq
      rw [hf_val, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [_root_.map_smul, show b.repr ⟨f, hf⟩ i • castFun (b i).1 =
          ((b.repr ⟨f, hf⟩ i : ℂ)) • castFun (b i).1 by ext u; simp [Rat.smul_def]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    calc Module.finrank ℂ W
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i => castFun (b i).1))) :=
          Submodule.finrank_mono hspan
      _ ≤ (Set.range (fun i => castFun (b i).1)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin (Module.finrank ℚ (LinearMap.range (Phi N)))) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = Module.finrank ℚ (LinearMap.range (Phi N)) := Fintype.card_fin _
  -- Step 2: `1 ∈ W` (since `Phi N (ePi N) = 1/2`, so `2 • castFun (Phi N (ePi N)) = 1`).
  have hone_mem : (1 : (ZMod N)ˣ → ℂ) ∈ W := by
    have hmem : castFun (Phi N (ePi N)) ∈ W :=
      Submodule.subset_span ⟨Phi N (ePi N), ⟨ePi N, rfl⟩, rfl⟩
    have h2 : (2 : ℂ) • castFun (Phi N (ePi N)) = (1 : (ZMod N)ˣ → ℂ) := by
      ext u
      simp [castFun, Phi, ePi]
    rw [← h2]
    exact Submodule.smul_mem W 2 hmem
  -- Step 3: `W` is `(ZMod N)ˣ`-invariant under translation `(g • h) u = h (g * u)`!
  have hW_inv : ∀ g : (ZMod N)ˣ, ∀ h ∈ W, (fun u : (ZMod N)ˣ => h (g * u)) ∈ W := by
    intro g h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      -- `Phi N v (g * u) = Phi N (v.1, fun a => v.2 (g⁻¹ * a)) u`!
      let vg : LevelVec N := (v.1, fun a => v.2 ((g⁻¹ : (ZMod N)ˣ) * a))
      let eg : ZMod N ≃ ZMod N :=
        { toFun := fun a => (g : ZMod N) * a
          invFun := fun a => ((g⁻¹ : (ZMod N)ˣ) : ZMod N) * a
          left_inv := fun a => by dsimp; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          right_inv := fun a => by dsimp; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
      have hvg : (fun u : (ZMod N)ˣ => castFun (Phi N v) (g * u)) = castFun (Phi N vg) := by
        ext u
        simp only [castFun, Phi, LinearMap.coe_mk, AddHom.coe_mk, vg]
        congr 1
        congr 1
        refine Fintype.sum_equiv eg _ _ fun a => ?_
        have h0 : (g : ZMod N) * a = 0 ↔ a = 0 := by
          constructor
          · intro h; have := congr_arg (((g⁻¹ : (ZMod N)ˣ) : ZMod N) * ·) h
            simpa [← mul_assoc, ← Units.val_mul] using this
          · rintro rfl; simp
        simp only [eg, Equiv.coe_fn_mk, h0]
        split_ifs with ha
        · rfl
        · congr 2
          · rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          · congr 3; rw [Units.val_mul]; ring
      rw [hvg]
      exact Submodule.subset_span ⟨Phi N vg, ⟨vg, rfl⟩, rfl⟩
    · exact Submodule.zero_mem W
    · intro x y _ _ hx hy; exact Submodule.add_mem W hx hy
    · intro c x _ hx; exact Submodule.smul_mem W c hx
  -- Step 4: Every odd Dirichlet character `χ` mod `N` (restricted to `(ZMod N)ˣ`) lies in `W`!
  have hodd_char_mem : ∀ χ : DirichletCharacter ℂ N, χ.Odd →
      (fun u : (ZMod N)ˣ => χ (u : ZMod N)) ∈ W := by
    intro χ hodd
    have hodd_inv : χ⁻¹.Odd := by
      change χ⁻¹ (-1) = -1
      have h1 : χ (-1) * χ⁻¹ (-1) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_one.neg)]
      have h2 : χ (-1) = -1 := hodd
      rw [h2] at h1
      linear_combination -h1
    obtain ⟨a, ha0, hsum_ne⟩ := exists_a_sum_odd_char_ne_zero χ⁻¹ hodd_inv
    -- Take `v_a = eAt N a - ePi N`, so `Phi N v_a u = 1/2 - (u * a).val / N`.
    let va : LevelVec N := eAt N a - ePi N
    have hva_mem : castFun (Phi N va) ∈ W :=
      Submodule.subset_span ⟨Phi N va, ⟨va, rfl⟩, rfl⟩
    have hva_eval : ∀ u : (ZMod N)ˣ,
        castFun (Phi N va) u = (1 / 2 : ℂ) - ((((u : ZMod N) * a).val : ℂ) / (N : ℂ)) := by
      intro u
      simp only [castFun, Phi, va, eAt, ePi, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub,
        Prod.snd_sub, Pi.sub_apply, Pi.zero_apply, sub_zero, zero_sub]
      rw [Finset.sum_eq_single a]
      · simp only [ha0, ↓reduceIte, Pi.single_eq_same, one_mul]
        push_cast
        ring
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- Form `ψ = ∑ g : (ZMod N)ˣ, χ⁻¹ g • (fun u => castFun (Phi N va) (g * u)) ∈ W`.
    let ψ : (ZMod N)ˣ → ℂ :=
      ∑ g : (ZMod N)ˣ, χ⁻¹ (g : ZMod N) • (fun u : (ZMod N)ˣ => castFun (Phi N va) (g * u))
    have hψ_mem : ψ ∈ W :=
      Submodule.sum_mem W fun g _ => Submodule.smul_mem W _ (hW_inv g _ hva_mem)
    -- Compute `ψ u = (∑ w, χ⁻¹ w * (1/2 - (w * a).val / N)) * χ u`:
    let c : ℂ := ∑ w : (ZMod N)ˣ, χ⁻¹ (w : ZMod N) *
      ((1 / 2 : ℂ) - ((((w : ZMod N) * a).val : ℂ) / (N : ℂ)))
    have hψ_eq : ψ = c • (fun u : (ZMod N)ˣ => χ (u : ZMod N)) := by
      ext u
      simp only [ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
      rw [Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun g => ?_
      simp only [Equiv.coe_mulRight, hva_eval]
      have hmul_char : χ⁻¹ (g : ZMod N) = χ⁻¹ ((g * u : (ZMod N)ˣ) : ZMod N) * χ (u : ZMod N) := by
        rw [Units.val_mul, map_mul, mul_assoc, ← MulChar.mul_apply, inv_mul_cancel,
          MulChar.one_apply u.isUnit, mul_one]
      rw [hmul_char]
      ring
    rw [hψ_eq] at hψ_mem
    have hscale := Submodule.smul_mem W c⁻¹ hψ_mem
    rwa [smul_smul, inv_mul_cancel₀ hsum_ne, one_smul] at hscale
  -- Step 5: `OddUnitFun N ≤ W`! (Since every `h ∈ OddUnitFun N` is a linear combination of
  -- odd Dirichlet characters by character orthogonality on `(ZMod N)ˣ`.)
  have hOdd_le_W : OddUnitFun N ≤ W := by
    intro h hh
    -- Finite abelian group Fourier expansion on `G = (ZMod N)ˣ` using `DirichletCharacter ℂ N`:
    -- `h u = (1 / |G|) * ∑ χ : DirichletCharacter ℂ N, (∑ v, χ⁻¹ v * h v) * χ u`.
    have hcard_ne : (Fintype.card (ZMod N)ˣ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hexpand : h = (Fintype.card (ZMod N)ˣ : ℂ)⁻¹ •
        ∑ χ : DirichletCharacter ℂ N,
          (∑ v : (ZMod N)ˣ, χ⁻¹ (v : ZMod N) * h v) • (fun u : (ZMod N)ˣ => χ (u : ZMod N)) := by
      ext u
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hinner : ∑ χ : DirichletCharacter ℂ N,
          (∑ v : (ZMod N)ˣ, χ⁻¹ (v : ZMod N) * h v) * χ (u : ZMod N) =
          (Fintype.card (ZMod N)ˣ : ℂ) * h u := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        calc ∑ v : (ZMod N)ˣ, ∑ χ : DirichletCharacter ℂ N, χ⁻¹ (v : ZMod N) * h v * χ (u : ZMod N)
            = ∑ v : (ZMod N)ˣ, h v * ∑ χ : DirichletCharacter ℂ N, χ ((u * v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun χ _ => ?_
              have hinv : χ⁻¹ (v : ZMod N) * χ (u : ZMod N) = χ ((u * v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
                rw [Units.val_mul, map_mul, mul_comm]
                congr 1
                have h1 : χ (v : ZMod N) * χ ((v⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
                  rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
                have h2 : χ (v : ZMod N) * χ⁻¹ (v : ZMod N) = 1 := by
                  rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply v.isUnit]
                have hne : χ (v : ZMod N) ≠ 0 := by
                  intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
                exact mul_left_cancel₀ hne (h2.trans h1.symm)
              rw [← hinv]; ring
          _ = ∑ v : (ZMod N)ˣ, h v * (if u * v⁻¹ = 1 then (Fintype.card (ZMod N)ˣ : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              congr 1
              rw [DirichletCharacter.sum_characters_eq ℂ ((u * v⁻¹ : (ZMod N)ˣ) : ZMod N)]
              have hiff : ((u * v⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 ↔ u * v⁻¹ = 1 :=
                ⟨fun h => Units.ext h, fun h => by rw [h, Units.val_one]⟩
              simp only [hiff, ZMod.card_units_eq_totient N]
          _ = (Fintype.card (ZMod N)ˣ : ℂ) * h u := by
              simp [mul_inv_eq_one, mul_comm]
      rw [hinner, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    rw [hexpand]
    refine Submodule.smul_mem W _ (Submodule.sum_mem W fun χ _ => ?_)
    rcases χ.even_or_odd with heven | hodd
    · -- Even `χ` has `∑ v, χ⁻¹ v * h v = 0` because `h` is odd!
      have h0 : ∑ v : (ZMod N)ˣ, χ⁻¹ (v : ZMod N) * h v = 0 := by
        have hneg : ∑ v : (ZMod N)ˣ, χ⁻¹ (v : ZMod N) * h v =
            - ∑ v : (ZMod N)ˣ, χ⁻¹ (v : ZMod N) * h v := by
          rw [← Finset.sum_neg_distrib]
          refine Fintype.sum_equiv (Equiv.neg (ZMod N)ˣ) _ _ fun v => ?_
          have hχe : χ⁻¹ ((-v : (ZMod N)ˣ) : ZMod N) = χ⁻¹ (v : ZMod N) := by
            rw [Units.val_neg, ← neg_one_mul, map_mul]
            have h1 : χ (-1) * χ⁻¹ (-1) = 1 := by
              rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_one.neg)]
            have h2 : χ (-1) = 1 := heven
            rw [h2, one_mul] at h1
            rw [h1, one_mul]
          rw [Equiv.neg_apply, hχe, hh v, mul_neg, neg_neg]
        have h2 : (2 : ℂ) * ∑ v : (ZMod N)ˣ, χ⁻¹ (v : ZMod N) * h v = 0 := by
          linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [h0, zero_smul]
      exact Submodule.zero_mem W
    · exact Submodule.smul_mem W _ (hodd_char_mem χ hodd)
  -- Step 6: `ℂ ∙ 1` and `OddUnitFun N` are disjoint inside `W` (since `1` is even and nonzero)!
  have hdisj : Disjoint (Submodule.span ℂ ({(1 : (ZMod N)ˣ → ℂ)} : Set ((ZMod N)ˣ → ℂ))) (OddUnitFun N) := by
    rw [Submodule.disjoint_def]
    intro f hf1 hfodd
    rw [Submodule.mem_span_singleton] at hf1
    obtain ⟨c, rfl⟩ := hf1
    have h1 := hfodd 1
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1
    have h2 : (2 : ℂ) * c = 0 := by linear_combination h1
    have hc : c = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    simp [hc]
  have hsup_le : Submodule.span ℂ ({(1 : (ZMod N)ˣ → ℂ)} : Set ((ZMod N)ˣ → ℂ)) ⊔ OddUnitFun N ≤ W :=
    sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hone_mem)) hOdd_le_W
  have h1_ne : (1 : (ZMod N)ˣ → ℂ) ≠ 0 := by
    intro h; have := congr_fun h 1; simp at this
  have hrank_sup : Module.finrank ℂ
      (Submodule.span ℂ ({(1 : (ZMod N)ˣ → ℂ)} : Set ((ZMod N)ˣ → ℂ)) ⊔ OddUnitFun N : Submodule ℂ _) =
      1 + Module.finrank ℂ (OddUnitFun N) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℂ ({(1 : (ZMod N)ˣ → ℂ)} : Set ((ZMod N)ˣ → ℂ))) (OddUnitFun N)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton h1_ne] at h
    exact h
  calc 1 + Module.finrank ℂ (OddUnitFun N)
      = Module.finrank ℂ
          (Submodule.span ℂ ({(1 : (ZMod N)ˣ → ℂ)} : Set ((ZMod N)ˣ → ℂ)) ⊔ OddUnitFun N : Submodule ℂ _) :=
        hrank_sup.symm
    _ ≤ Module.finrank ℂ W := Submodule.finrank_mono hsup_le
    _ ≤ Module.finrank ℚ (LinearMap.range (Phi N)) := hW_le

/-- **Main Level-`N` Kubert–Koblitz–Ogus Theorem:**
1. `ker (Phi N) ⊓ ZeroAtZero N = DistSpan N`,
2. `finrank ℚ (range (Phi N)) = 1 + finrank ℂ (OddUnitFun N)`. -/
theorem ker_phi_inf_zeroAtZero_eq_distSpan (N : ℕ) [NeZero N] :
    LinearMap.ker (Phi N) ⊓ ZeroAtZero N = DistSpan N ∧
    Module.finrank ℚ (LinearMap.range (Phi N)) = 1 + Module.finrank ℂ (OddUnitFun N) := by
  let D0 : Submodule ℚ (ZeroAtZero N) := (DistSpan N).comap (ZeroAtZero N).subtype
  let K0 : Submodule ℚ (ZeroAtZero N) := (LinearMap.ker (Phi N)).comap (ZeroAtZero N).subtype
  have hD0_le_K0 : D0 ≤ K0 := Submodule.comap_mono (distSpan_le_ker_phi N)
  -- `Phi N` restricted to `ZeroAtZero N` has the SAME range as `Phi N`!
  have hrange_eq : LinearMap.range ((Phi N).comp (ZeroAtZero N).subtype) = LinearMap.range (Phi N) := by
    apply le_antisymm
    · exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨v, rfl⟩
      let v0 : LevelVec N := (v.1, fun a => if a = 0 then 0 else v.2 a)
      have hv0 : v0 ∈ ZeroAtZero N := by simp [ZeroAtZero, v0]
      refine ⟨⟨v0, hv0⟩, ?_⟩
      ext u
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, Phi, LinearMap.coe_mk, AddHom.coe_mk, v0]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> rfl
  -- Rank-nullity on `(Phi N).comp (ZeroAtZero N).subtype`:
  have hrn : Module.finrank ℚ (ZeroAtZero N ⧸ K0) = Module.finrank ℚ (LinearMap.range (Phi N)) := by
    rw [← hrange_eq]
    exact (LinearMap.quotKerEquivRange ((Phi N).comp (ZeroAtZero N).subtype)).finrank_eq
  -- Since `D0 ≤ K0`, `finrank (ZeroAtZero N ⧸ K0) ≤ finrank (ZeroAtZero N ⧸ D0)`.
  have hquot_le : Module.finrank ℚ (ZeroAtZero N ⧸ K0) ≤ Module.finrank ℚ (ZeroAtZero N ⧸ D0) := by
    have hsurj : Function.Surjective (Submodule.factor hD0_le_K0) := Submodule.factor_surjective hD0_le_K0
    exact LinearMap.finrank_le_finrank_of_surjective hsurj
  have hlower := one_add_finrank_oddUnitFun_le_range_phi N
  have hupper : Module.finrank ℚ (ZeroAtZero N ⧸ D0) ≤ 1 + Module.finrank ℂ (OddUnitFun N) :=
    finrank_quot_distSpan_le N
  have hrank_eq : Module.finrank ℚ (LinearMap.range (Phi N)) = 1 + Module.finrank ℂ (OddUnitFun N) := by
    omega
  have hquot_eq : Module.finrank ℚ (ZeroAtZero N ⧸ K0) = Module.finrank ℚ (ZeroAtZero N ⧸ D0) := by
    omega
  -- Therefore `D0 = K0`!
  have hD0_eq_K0 : D0 = K0 := by
    have h1 := Submodule.finrank_quotient_add_finrank D0
    have h2 := Submodule.finrank_quotient_add_finrank K0
    exact Submodule.eq_of_le_of_finrank_eq hD0_le_K0 (by omega)
  refine ⟨?_, hrank_eq⟩
  apply le_antisymm
  · intro v hv
    have hvK0 : (⟨v, hv.2⟩ : ZeroAtZero N) ∈ K0 := hv.1
    rw [← hD0_eq_K0] at hvK0
    exact hvK0
  · exact le_inf (distSpan_le_ker_phi N) (distSpan_le_zeroAtZero N)

end

end Rohrlich.Kubert
