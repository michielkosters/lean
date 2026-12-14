module

public import Mathlib
public import Rohrlich.Defs
public import Rohrlich.OAIInterface
public import Rohrlich.Kubert
public import Rohrlich.Counterexample

@[expose] public section

/-!
# Rohrlich's Conjecture on Gamma Values (ProofAtlas Top 500 `#414`)

We prove:
1. **`rohrlich_saturated_theorem`** (from OpenAI's `CMTheory.assembled` + `GammaLabels.assembled`):
   For every `v : GammaVec` representing `π^(b/2) * ∏ a, Γ(a)^(m a)` (`b ∈ ℤ`, finitely supported
   `m a ∈ ℤ` at rational `0 < a < 1`), if `evalGammaVec v ∈ qbar`, then there exists a positive
   integer `k ≥ 1` such that `k • v ∈ StandardGammaRelations`.
2. **`rohrlich_unsaturated_false`** (completely unconditional, via `Rohrlich.Counterexample`):
   There exists `v : GammaVec` (the Koblitz–Ogus `N = 12` element `Γ(2/3) Γ(3/4) / (Γ(11/12) √π)`)
   such that `evalGammaVec v ∈ qbar`, `evalGammaVec v ≠ 0`, and `v ∉ StandardGammaRelations`.
3. **`rohrlich_lang_trdeg`** (from `OAIGammaLabelsWithTrdeg`, including `EP.Labels.trdeg_eq`):
   For every integer `N ≥ 3`,
   $$\operatorname{trdeg}_{\overline{\mathbb{Q}}} \overline{\mathbb{Q}}\!\left(\pi, \Gamma\!\left(\frac{1}{N}\right), \dots, \Gamma\!\left(\frac{N-1}{N}\right)\right) = 1 + \frac{\varphi(N)}{2}.$$
-/

namespace Rohrlich

open Complex ZMod Finset Rohrlich.OAI Rohrlich.Kubert

noncomputable section

/-- Embed a nonzero `a : ZMod N` into `RatUnit` via `a.val / N`. -/
def zmodToRatUnit {N : ℕ} [NeZero N] (a : ZMod N) (ha : a ≠ 0) : RatUnit :=
  ⟨(a.val : ℚ) / (N : ℚ), by
    have hN : (0 : ℚ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (by
      rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
    exact div_pos (Nat.cast_pos.mpr ha_pos) hN, by
    have hN : (0 : ℚ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    rw [div_lt_one hN]
    exact_mod_cast ZMod.val_lt a⟩

/-- Helper: evaluating a finite sum of `Finsupp`s at a point. -/
private lemma finsupp_sum_apply {ι α β : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (x : α) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Map a level-`N` integer vector `(b, m)` (represented as a `LevelVec N` with integer entries,
or via a `ℚ`-linear map from `LevelVec N` into `ℚ × (RatUnit →₀ ℚ)`)!
Here we define the `ℚ`-linear lift `liftLevel N : LevelVec N →ₗ[ℚ] (ℚ × (RatUnit →₀ ℚ))`. -/
def liftLevel (N : ℕ) [NeZero N] : LevelVec N →ₗ[ℚ] (ℚ × (RatUnit →₀ ℚ)) where
  toFun v := (v.1, ∑ a : ZMod N, if h : a = 0 then 0 else Finsupp.single (zmodToRatUnit a h) (v.2 a))
  map_add' v w := by
    apply Prod.ext
    · rfl
    · ext x
      simp only [Prod.snd_add, Pi.add_apply, Finsupp.add_apply, finsupp_sum_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · simp
      · simp [Finsupp.single_add]
  map_smul' c v := by
    apply Prod.ext
    · rfl
    · ext x
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finsupp.smul_apply, finsupp_sum_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · simp
      · simp only [Finsupp.single_apply, mul_ite, mul_zero]

/-- Cast `GammaVec` into the `ℚ`-vector space `ℚ × (RatUnit →₀ ℚ)`. -/
def toRatGammaVec : GammaVec →+ (ℚ × (RatUnit →₀ ℚ)) where
  toFun v := ((v.1 : ℚ), v.2.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero)
  map_zero' := by ext <;> simp
  map_add' u v := by
    ext
    · simp
    · simp [Finsupp.mapRange_add]

/-- Every `levelRefl N a` lifts to `toRatGammaVec (reflVec _)`. -/
lemma liftLevel_levelRefl {N : ℕ} [NeZero N] (a : ZMod N) (ha : a ≠ 0) :
    liftLevel N (levelRefl N a) = toRatGammaVec (reflVec (zmodToRatUnit a ha)) := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have honeSub : oneSub (zmodToRatUnit a ha) = zmodToRatUnit (-a) hna := by
    apply Subtype.ext
    change 1 - (a.val : ℚ) / (N : ℚ) = ((-a).val : ℚ) / (N : ℚ)
    have hneg_val : (-a).val = N - a.val := by
      have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 =>
        ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
      have hlt : N - a.val < N := Nat.sub_lt (NeZero.pos N) hpos
      have heq : -a = ((N - a.val : ℕ) : ZMod N) := by
        rw [Nat.cast_sub (ZMod.val_lt a).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      rw [heq, ZMod.val_natCast_of_lt hlt]
    rw [hneg_val]
    have hle : a.val ≤ N := (ZMod.val_lt a).le
    rw [Nat.cast_sub hle]
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN0]
  apply Prod.ext
  · simp [liftLevel, levelRefl, toRatGammaVec, reflVec]
  · ext x
    change (∑ b : ZMod N, if h : b = 0 then (0 : RatUnit →₀ ℚ) else
        Finsupp.single (zmodToRatUnit b h) (Pi.single (M := fun _ => ℚ) a 1 b + Pi.single (M := fun _ => ℚ) (-a) 1 b)) x =
      ((Finsupp.single (zmodToRatUnit a ha) (1 : ℤ) + Finsupp.single (oneSub (zmodToRatUnit a ha)) 1).mapRange
        (Int.cast : ℤ → ℚ) Int.cast_zero) x
    rw [honeSub, Finsupp.mapRange_add (fun _ _ => Int.cast_add _ _), Finsupp.mapRange_single,
      Finsupp.mapRange_single, Int.cast_one, finsupp_sum_apply, Finsupp.add_apply]
    have hsplit : ∀ b : ZMod N,
        (if h : b = 0 then (0 : RatUnit →₀ ℚ) else
          Finsupp.single (zmodToRatUnit b h) (Pi.single (M := fun _ => ℚ) a 1 b + Pi.single (M := fun _ => ℚ) (-a) 1 b)) x =
        (if h : b = 0 then (0 : ℚ) else Finsupp.single (zmodToRatUnit b h) (Pi.single (M := fun _ => ℚ) a 1 b) x) +
        (if h : b = 0 then (0 : ℚ) else Finsupp.single (zmodToRatUnit b h) (Pi.single (M := fun _ => ℚ) (-a) 1 b) x) := by
      intro b; split_ifs with h
      · simp
      · simp [Finsupp.single_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro b _ hba; split_ifs <;> simp [Pi.single_eq_of_ne hba]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single (-a)]
      · simp [hna]
      · intro b _ hba; split_ifs <;> simp [Pi.single_eq_of_ne hba]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every `levelMult N p y` (with `p` prime, `p ∣ N`, `p * y ≠ 0`) lifts to `toRatGammaVec (multVec p hp _)`. -/
lemma liftLevel_levelMult {N : ℕ} [NeZero N] {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ N)
    (y : ZMod N) (hpy : (p : ZMod N) * y ≠ 0) :
    liftLevel N (levelMult N p y) = toRatGammaVec (multVec p hp.two_le (zmodToRatUnit ((p : ZMod N) * y) hpy)) := by
  let d := N / p
  have hdp : p * d = N := Nat.mul_div_cancel' hdvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd) hp.pos
  have hne_j : ∀ j : Fin p, y + ((j.1 * d : ℕ) : ZMod N) ≠ 0 := by
    intro j hj
    apply hpy
    have h1 : (p : ZMod N) * (y + ((j.1 * d : ℕ) : ZMod N)) = 0 := by rw [hj, mul_zero]
    have h2 : (p : ZMod N) * ((j.1 * d : ℕ) : ZMod N) = 0 := by
      have : (p : ZMod N) * ((j.1 * d : ℕ) : ZMod N) = ((j.1 * (p * d) : ℕ) : ZMod N) := by
        push_cast; ring
      rw [this, hdp, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rwa [mul_add, h2, add_zero] at h1
  -- Bijection `σ : Fin p ≃ Fin p` matching `y + j * d` with `divShift p hp.two_le (p*y / N) k`!
  let r := y.val % d
  have hr_lt : r < d := Nat.mod_lt _ hd_pos
  have hy_eq : y = (r : ZMod N) + (((y.val / d) * d : ℕ) : ZMod N) := by
    rw [← Nat.cast_add, mul_comm (y.val / d) d, Nat.mod_add_div, ZMod.natCast_zmod_val]
  have hpy_val : ((p : ZMod N) * y).val = p * r := by
    have hlt : p * r < N := by rw [← hdp]; exact Nat.mul_lt_mul_of_pos_left hr_lt hp.pos
    have heq : (p : ZMod N) * y = ((p * r : ℕ) : ZMod N) := by
      rw [hy_eq, mul_add, ← Nat.cast_mul]
      have h0 : (p : ZMod N) * (((y.val / d) * d : ℕ) : ZMod N) = 0 := by
        have : (p : ZMod N) * (((y.val / d) * d : ℕ) : ZMod N) =
            (((y.val / d) * (p * d) : ℕ) : ZMod N) := by push_cast; ring
        rw [this, hdp, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [h0, add_zero]
    rw [heq, ZMod.val_natCast_of_lt hlt]
  let σ : Fin p ≃ Fin p :=
    { toFun := fun j => ⟨(y.val / d + j.1) % p, Nat.mod_lt _ hp.pos⟩
      invFun := fun k => ⟨(k.1 + (p - (y.val / d) % p)) % p, Nat.mod_lt _ hp.pos⟩
      left_inv := fun j => by
        ext; dsimp
        have hlt : y.val / d % p < p := Nat.mod_lt _ hp.pos
        have h1 : (y.val / d + j.1) % p + (p - y.val / d % p) ≡ j.1 [MOD p] := by
          have h2 := Nat.mod_modEq (y.val / d + j.1) p
          have h3 : y.val / d + j.1 + (p - y.val / d % p) = (y.val / d / p + 1) * p + j.1 := by
            have := Nat.div_add_mod (y.val / d) p
            have hmul : (y.val / d / p + 1) * p = p * (y.val / d / p) + p := by ring
            omega
          calc (y.val / d + j.1) % p + (p - y.val / d % p)
              ≡ y.val / d + j.1 + (p - y.val / d % p) [MOD p] := h2.add_right _
            _ = (y.val / d / p + 1) * p + j.1 := h3
            _ ≡ 0 + j.1 [MOD p] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p _)).add_right _
            _ = j.1 := zero_add _
        exact Nat.ModEq.eq_of_lt_of_lt ((Nat.mod_modEq _ p).trans h1) (Nat.mod_lt _ hp.pos) j.2
      right_inv := fun k => by
        ext; dsimp
        have hlt : y.val / d % p < p := Nat.mod_lt _ hp.pos
        have h1 : y.val / d + (k.1 + (p - y.val / d % p)) % p ≡ k.1 [MOD p] := by
          have h2 := Nat.mod_modEq (k.1 + (p - y.val / d % p)) p
          have h3 : y.val / d + (k.1 + (p - y.val / d % p)) = (y.val / d / p + 1) * p + k.1 := by
            have := Nat.div_add_mod (y.val / d) p
            have hmul : (y.val / d / p + 1) * p = p * (y.val / d / p) + p := by ring
            omega
          calc y.val / d + (k.1 + (p - y.val / d % p)) % p
              ≡ y.val / d + (k.1 + (p - y.val / d % p)) [MOD p] := h2.add_left _
            _ = (y.val / d / p + 1) * p + k.1 := h3
            _ ≡ 0 + k.1 [MOD p] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p _)).add_right _
            _ = k.1 := zero_add _
        exact Nat.ModEq.eq_of_lt_of_lt ((Nat.mod_modEq _ p).trans h1) (Nat.mod_lt _ hp.pos) k.2 }
  have hshift_eq : ∀ j : Fin p,
      zmodToRatUnit (y + ((j.1 * d : ℕ) : ZMod N)) (hne_j j) =
      divShift p hp.two_le (zmodToRatUnit ((p : ZMod N) * y) hpy) (σ j) := by
    intro j
    apply Subtype.ext
    change ((y + ((j.1 * d : ℕ) : ZMod N)).val : ℚ) / (N : ℚ) =
      ((((p : ZMod N) * y).val : ℚ) / (N : ℚ) + ((σ j).1 : ℚ)) / (p : ℚ)
    have hval_j : (y + ((j.1 * d : ℕ) : ZMod N)).val = r + (σ j).1 * d := by
      have hlt : r + (σ j).1 * d < N := by
        have : r + (σ j).1 * d < ((σ j).1 + 1) * d := by nlinarith
        calc r + (σ j).1 * d < ((σ j).1 + 1) * d := this
          _ ≤ p * d := Nat.mul_le_mul_right d (σ j).2
          _ = N := hdp
      have heq : y + ((j.1 * d : ℕ) : ZMod N) = ((r + (σ j).1 * d : ℕ) : ZMod N) := by
        rw [hy_eq, add_assoc, ← Nat.cast_add, ← Nat.cast_add, ← add_mul]
        rw [ZMod.natCast_eq_natCast_iff]
        have hmod : (y.val / d + j.1) ≡ (σ j).1 [MOD p] := (Nat.mod_modEq _ _).symm
        have hmul := hmod.mul_right' d
        rw [hdp] at hmul
        exact hmul.add_left r
      rw [heq, ZMod.val_natCast_of_lt hlt]
    rw [hval_j, hpy_val]
    have hN_eq : (N : ℚ) = (p : ℚ) * (d : ℚ) := by exact_mod_cast hdp.symm
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    push_cast
    rw [hN_eq]
    field_simp [hp0, hd0]
  apply Prod.ext
  · simp [liftLevel, levelMult, toRatGammaVec, multVec]
  · ext x
    have hmap_sum : ∀ s : Finset (Fin p),
        (∑ j ∈ s, Finsupp.single (divShift p hp.two_le (zmodToRatUnit ((p : ZMod N) * y) hpy) j) (1 : ℤ)).mapRange
          (Int.cast : ℤ → ℚ) Int.cast_zero =
        ∑ j ∈ s, Finsupp.single (divShift p hp.two_le (zmodToRatUnit ((p : ZMod N) * y) hpy) j) (1 : ℚ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj,
          Finsupp.mapRange_add (fun _ _ => Int.cast_add _ _), ih,
          Finsupp.mapRange_single, Int.cast_one]
    have hLHS : ((liftLevel N) (levelMult N p y)).2 x =
        (∑ b : ZMod N, if h : b = 0 then (0 : RatUnit →₀ ℚ) else
          Finsupp.single (zmodToRatUnit b h)
            ((∑ j : Fin p, Pi.single (M := fun _ => ℚ) (y + ((j.1 * d : ℕ) : ZMod N)) 1 b) -
              Pi.single (M := fun _ => ℚ) ((p : ZMod N) * y) 1 b)) x := by
      simp [liftLevel, levelMult, d]
    have hRHS : (toRatGammaVec (multVec p hp.two_le (zmodToRatUnit ((p : ZMod N) * y) hpy))).2 x =
        (((∑ j : Fin p, Finsupp.single (divShift p hp.two_le (zmodToRatUnit ((p : ZMod N) * y) hpy) j) (1 : ℤ)) -
          Finsupp.single (zmodToRatUnit ((p : ZMod N) * y) hpy) 1).mapRange
          (Int.cast : ℤ → ℚ) Int.cast_zero) x := rfl
    rw [hLHS, hRHS, Finsupp.mapRange_sub (fun _ _ => Int.cast_sub _ _), hmap_sum Finset.univ,
      Finsupp.mapRange_single, Int.cast_one, finsupp_sum_apply, Finsupp.sub_apply,
      finsupp_sum_apply]
    have hsplit : ∀ b : ZMod N,
        (if h : b = 0 then (0 : RatUnit →₀ ℚ) else
          Finsupp.single (zmodToRatUnit b h)
            ((∑ j : Fin p, Pi.single (M := fun _ => ℚ) (y + ((j.1 * d : ℕ) : ZMod N)) 1 b) -
              Pi.single (M := fun _ => ℚ) ((p : ZMod N) * y) 1 b)) x =
        (∑ j : Fin p, if h : b = 0 then (0 : ℚ) else
          Finsupp.single (zmodToRatUnit b h) (Pi.single (M := fun _ => ℚ) (y + ((j.1 * d : ℕ) : ZMod N)) 1 b) x) -
        (if h : b = 0 then (0 : ℚ) else
          Finsupp.single (zmodToRatUnit b h) (Pi.single (M := fun _ => ℚ) ((p : ZMod N) * y) 1 b) x) := by
      intro b; split_ifs with h
      · simp
      · simp only [Finsupp.single_sub, Finsupp.sub_apply]
        congr 1
        simp only [Finsupp.single_apply]
        split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      have hterm : ∀ j : Fin p,
          (∑ b : ZMod N, if h : b = 0 then (0 : ℚ) else
            Finsupp.single (zmodToRatUnit b h) (Pi.single (M := fun _ => ℚ) (y + ((j.1 * d : ℕ) : ZMod N)) 1 b) x) =
          Finsupp.single (divShift p hp.two_le (zmodToRatUnit ((p : ZMod N) * y) hpy) (σ j)) (1 : ℚ) x := by
        intro j
        rw [Finset.sum_eq_single (y + ((j.1 * d : ℕ) : ZMod N))]
        · simp only [hne_j j, ↓reduceDIte, Pi.single_eq_same, hshift_eq j]
        · intro b _ hbj
          split_ifs
          · rfl
          · simp only [Pi.single_eq_of_ne hbj, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hterm]
      exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
    · rw [Finset.sum_eq_single ((p : ZMod N) * y)]
      · simp [hpy]
      · intro b _ hby; split_ifs <;> simp [Pi.single_eq_of_ne hby]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every vector in `DistSpan N` lifts to the `ℚ`-span of `toRatGammaVec '' StandardGammaRelations`. -/
lemma liftLevel_distSpan_subset {N : ℕ} [NeZero N] {v : LevelVec N} (hv : v ∈ DistSpan N) :
    liftLevel N v ∈ Submodule.span ℚ (toRatGammaVec '' (StandardGammaRelations : Set GammaVec)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ (⟨a, ha, rfl⟩ | ⟨p, hp, hdvd, y, hpy, rfl⟩)
    · rw [liftLevel_levelRefl a ha]
      exact Submodule.subset_span ⟨reflVec (zmodToRatUnit a ha), reflVec_mem_standard _, rfl⟩
    · rw [liftLevel_levelMult hp hdvd y hpy]
      exact Submodule.subset_span ⟨multVec p hp.two_le _, multVec_mem_standard _ _ _, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [_root_.map_smul]; exact Submodule.smul_mem _ c hx

/-- If `toRatGammaVec v` lies in the `ℚ`-span of `toRatGammaVec '' StandardGammaRelations`,
then `k • v ∈ StandardGammaRelations` for some positive natural `k ≥ 1`. -/
lemma exists_pos_nsmul_mem_standard {v : GammaVec}
    (hv : toRatGammaVec v ∈ Submodule.span ℚ (toRatGammaVec '' (StandardGammaRelations : Set GammaVec))) :
    ∃ k : ℕ, 0 < k ∧ k • v ∈ StandardGammaRelations := by
  have hcast_inj : Function.Injective toRatGammaVec := by
    intro u w huw
    apply Prod.ext
    · have h1 := congr_arg Prod.fst huw
      exact Int.cast_injective h1
    · ext a
      have h2 := congr_fun (congr_arg (fun p => (p.2 : RatUnit → ℚ)) huw) a
      simpa [toRatGammaVec] using h2
  have hind : ∀ w ∈ Submodule.span ℚ (toRatGammaVec '' (StandardGammaRelations : Set GammaVec)),
      ∃ k : ℕ, 0 < k ∧ ∃ u ∈ StandardGammaRelations, (k : ℚ) • w = toRatGammaVec u := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨1, Nat.one_pos, u, hu, by simp⟩
    · exact ⟨1, Nat.one_pos, 0, AddSubgroup.zero_mem _, by simp⟩
    · rintro x y _ _ ⟨k₁, hk₁, u₁, hu₁, hx⟩ ⟨k₂, hk₂, u₂, hu₂, hy⟩
      refine ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, k₂ • u₁ + k₁ • u₂,
        AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hu₁ k₂) (AddSubgroup.nsmul_mem _ hu₂ k₁), ?_⟩
      rw [map_add, map_nsmul, map_nsmul, Nat.cast_mul, smul_add,
        show ((k₁ : ℚ) * (k₂ : ℚ)) • x = (k₂ : ℚ) • ((k₁ : ℚ) • x) by rw [mul_comm, smul_smul],
        show ((k₁ : ℚ) * (k₂ : ℚ)) • y = (k₁ : ℚ) • ((k₂ : ℚ) • y) by rw [smul_smul],
        hx, hy, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    · rintro c x _ ⟨k₀, hk₀, u₀, hu₀, hx⟩
      refine ⟨c.den * k₀, Nat.mul_pos c.den_pos hk₀, c.num • u₀,
        AddSubgroup.zsmul_mem _ hu₀ c.num, ?_⟩
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, ← hx, smul_smul, smul_smul, Nat.cast_mul]
      have hcd : (c.den : ℚ) * c = (c.num : ℚ) := Rat.den_mul_eq_num c
      have hmul : (c.den : ℚ) * (k₀ : ℚ) * c = (c.num : ℚ) * (k₀ : ℚ) := by
        calc (c.den : ℚ) * (k₀ : ℚ) * c = ((c.den : ℚ) * c) * (k₀ : ℚ) := by ring
          _ = (c.num : ℚ) * (k₀ : ℚ) := by rw [hcd]
      rw [hmul]
  obtain ⟨k, hk, u, hu, heq⟩ := hind (toRatGammaVec v) hv
  have hk_eq : k • v = u := by
    apply hcast_inj
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, heq]
  exact ⟨k, hk, hk_eq ▸ hu⟩

/-- **Saturated Rohrlich Theorem (ProofAtlas Top 500 `#414`):**
Assuming OpenAI's `CMTheory.assembled` + `GammaLabels.assembled` (`OAIGammaLabels`),
every multiplicative relation `π^(b/2) * ∏ a, Γ(a)^(m a) ∈ qbar` (`b ∈ ℤ`, finitely supported
`m a ∈ ℤ` at `0 < a < 1`) has a positive integer power `k ≥ 1` in `StandardGammaRelations`
(generated by reflection and Gauss multiplication modulo translation). -/
theorem rohrlich_saturated_theorem (hOAI : OAIGammaLabels) (v : GammaVec)
    (hmem : evalGammaVec v ∈ qbar) :
    ∃ k : ℕ, 0 < k ∧ k • v ∈ StandardGammaRelations := by
  -- Choose common denominator `N = max 1 (v.2.support.lcm (fun a => a.1.den))`.
  let N : ℕ := max 1 (v.2.support.lcm (fun a => a.1.den))
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hden_dvd : ∀ a ∈ v.2.support, a.1.den ∣ N := by
    intro a ha
    have h1 : a.1.den ∣ v.2.support.lcm (fun a => a.1.den) := Finset.dvd_lcm ha
    have hl : v.2.support.lcm (fun a => a.1.den) ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨b, _, hb⟩ := h0
      exact b.1.den_pos.ne' hb
    have hge : 1 ≤ v.2.support.lcm (fun a => a.1.den) := Nat.pos_of_ne_zero hl
    have hN_eq : N = v.2.support.lcm (fun a => a.1.den) := max_eq_right hge
    rwa [hN_eq]
  -- Define `vN : LevelVec N` with `vN ∈ ZeroAtZero N` and `liftLevel N vN = toRatGammaVec v`.
  let vN : LevelVec N :=
    ((v.1 : ℚ), fun x => if hx : x = 0 then 0 else (v.2 (zmodToRatUnit x hx) : ℚ))
  have hvN_zero : vN ∈ ZeroAtZero N := by simp [ZeroAtZero, vN]
  have hlift_eq : liftLevel N vN = toRatGammaVec v := by
    apply Prod.ext
    · rfl
    · ext a
      change (∑ x : ZMod N, if h : x = 0 then (0 : RatUnit →₀ ℚ) else
          Finsupp.single (zmodToRatUnit x h) (if hx : x = 0 then 0 else (v.2 (zmodToRatUnit x hx) : ℚ))) a =
        (v.2 a : ℚ)
      rw [finsupp_sum_apply]
      by_cases ha : a ∈ v.2.support
      · -- `a.1 = num / den` with `den ∣ N`, so `a = zmodToRatUnit x hx` for a unique `x : ZMod N`!
        let numN : ℕ := a.1.num.natAbs * (N / a.1.den)
        have hnum_eq : (a.1.num.natAbs : ℤ) = a.1.num :=
          Int.natAbs_of_nonneg (Rat.num_nonneg.mpr a.2.1.le)
        have hnum_pos : 0 < a.1.num.natAbs := by
          have : 0 < a.1.num := Rat.num_pos.mpr a.2.1
          omega
        have hnum_lt_den : a.1.num.natAbs < a.1.den := by
          have h1 : (a.1.num : ℚ) < (a.1.den : ℚ) := by
            have := a.2.2
            rw [← Rat.num_div_den a.1, div_lt_one (Nat.cast_pos.mpr a.1.den_pos)] at this
            exact this
          have h2 : a.1.num < (a.1.den : ℤ) := by exact_mod_cast h1
          omega
        have hdiv_pos : 0 < N / a.1.den :=
          Nat.div_pos (Nat.le_of_dvd hN_pos (hden_dvd a ha)) a.1.den_pos
        have hnumN_pos : 0 < numN := Nat.mul_pos hnum_pos hdiv_pos
        have hnumN_lt : numN < N := by
          calc numN = a.1.num.natAbs * (N / a.1.den) := rfl
            _ < a.1.den * (N / a.1.den) := Nat.mul_lt_mul_of_pos_right hnum_lt_den hdiv_pos
            _ = N := Nat.mul_div_cancel' (hden_dvd a ha)
        let x0 : ZMod N := (numN : ZMod N)
        have hx0_val : x0.val = numN := ZMod.val_natCast_of_lt hnumN_lt
        have hx0_ne : x0 ≠ 0 := by
          intro h0; have := congr_arg ZMod.val h0; rw [hx0_val, ZMod.val_zero] at this; omega
        have hx0_eq : zmodToRatUnit x0 hx0_ne = a := by
          apply Subtype.ext
          change (x0.val : ℚ) / (N : ℚ) = a.1
          rw [hx0_val]
          have hN_eq : (N : ℚ) = (a.1.den : ℚ) * ((N / a.1.den : ℕ) : ℚ) := by
            exact_mod_cast (Nat.mul_div_cancel' (hden_dvd a ha)).symm
          have ha_eq : a.1 = (a.1.num.natAbs : ℚ) / (a.1.den : ℚ) := by
            have := Rat.num_div_den a.1
            rw [← hnum_eq] at this; simpa using this.symm
          rw [ha_eq, Nat.cast_mul, hN_eq]
          have h1 : ((N / a.1.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv_pos.ne'
          have h2 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.den_pos.ne'
          field_simp [h1, h2]
        rw [Finset.sum_eq_single x0]
        · simp [hx0_ne, hx0_eq]
        · intro b _ hbx0
          split_ifs with hb
          · simp
          · simp only [Finsupp.single_apply]
            have hne : zmodToRatUnit b hb ≠ a := by
              intro heq
              apply hbx0
              have hval : (b.val : ℚ) / (N : ℚ) = (x0.val : ℚ) / (N : ℚ) := by
                have h1 := congr_arg Subtype.val heq
                have h2 := congr_arg Subtype.val hx0_eq
                exact h1.trans h2.symm
              have hbval : b.val = x0.val := by
                have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
                have : (b.val : ℚ) = (x0.val : ℚ) := (div_left_inj₀ hN0).mp hval
                exact_mod_cast this
              exact ZMod.val_injective N hbval
            simp only [hne, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hv0 : v.2 a = 0 := Finsupp.notMem_support_iff.mp ha
        rw [hv0, Int.cast_zero]
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hb
        · simp
        · simp only [Finsupp.single_apply]
          split_ifs with heq
          · rw [heq, hv0, Int.cast_zero]
          · rfl
  -- Now prove `vN ∈ LinearMap.ker (Phi N)` using `hOAI` and `exists_gal_cisQ`!
  have hvN_ker : vN ∈ LinearMap.ker (Phi N) := by
    rw [LinearMap.mem_ker]
    ext u
    simp only [Pi.zero_apply]
    -- Show `mclass (evalGammaVec v) = 0` and express it in terms of `mclass tatePeriod` and `mclass (Gamma a)`.
    have hsqpi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hgamma_ne : ∀ a : RatUnit, Complex.Gamma (a.1 : ℂ) ≠ 0 := fun a =>
      Complex.Gamma_ne_zero_of_re_pos (by simpa using (show (0 : ℝ) < (a.1 : ℝ) by exact_mod_cast a.2.1))
    have heval_ne : evalGammaVec v ≠ 0 := by
      unfold evalGammaVec
      refine mul_ne_zero (zpow_ne_zero v.1 hsqpi_ne) ?_
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (hgamma_ne a)
    have hm0 : mclass (evalGammaVec v) = 0 := mclass_eq_zero_of_mem_qbar heval_ne hmem
    have hmsqpi : mclass ((Real.sqrt Real.pi : ℝ) : ℂ) = (1 / 2 : ℚ) • mclass tatePeriod := by
      have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
        norm_cast; exact Real.sq_sqrt Real.pi_pos.le
      have h2 := mclass_pow hsqpi_ne 2
      rw [hsq, ← mclass_tatePeriod_eq_pi] at h2
      have hscale := congr_arg ((1 / 2 : ℚ) • ·) h2
      simp only [smul_smul] at hscale
      norm_num at hscale
      exact hscale.symm
    have hmc_eq : mclass (evalGammaVec v) =
        ((v.1 : ℚ) / 2) • mclass tatePeriod +
          ∑ a ∈ v.2.support, (v.2 a : ℚ) • mclass (Complex.Gamma (a.1 : ℂ)) := by
      unfold evalGammaVec
      rw [Finsupp.prod, mclass_mul (zpow_ne_zero _ hsqpi_ne)
        (Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (hgamma_ne a)),
        mclass_zpow hsqpi_ne v.1, hmsqpi, smul_smul,
        show (v.1 : ℚ) * (1 / 2 : ℚ) = (v.1 : ℚ) / 2 by ring,
        mclass_prod (fun a _ => zpow_ne_zero _ (hgamma_ne a))]
      congr 1
      refine Finset.sum_congr rfl fun a _ => mclass_zpow (hgamma_ne a) (v.2 a)
    -- Apply `hOAI.L` to `hm0` and evaluate at `g ∈ GQ` from `exists_gal_cisQ u`!
    obtain ⟨g, hg⟩ := exists_gal_cisQ (N := N) u
    have hL0 : hOAI.L (mclass (evalGammaVec v)) g = 0 := by rw [hm0, map_zero]; rfl
    rw [hmc_eq, map_add, _root_.map_smul, map_sum, hOAI.tate_label] at hL0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply, smul_eq_mul, mul_one,
      _root_.map_smul] at hL0
    -- Match `Phi N vN u` with `hL0`!
    have hPhi_eq : Phi N vN u =
        (v.1 : ℚ) / 2 + ∑ a ∈ v.2.support, (v.2 a : ℚ) * hOAI.L (mclass (Complex.Gamma (a.1 : ℂ))) g := by
      simp only [Phi, vN, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      -- Both sides sum over `a ∈ v.2.support` with `x = (a.num * (N / a.den) : ZMod N)`!
      have hterm_b : ∀ b : ZMod N,
          (if b = 0 then (0 : ℚ) else
            (if hx : b = 0 then 0 else (v.2 (zmodToRatUnit b hx) : ℚ)) *
              (1 - (((u : ZMod N) * b).val : ℚ) / (N : ℚ))) =
          (if hx : b = 0 then 0 else
            (v.2 (zmodToRatUnit b hx) : ℚ) *
              hOAI.L (mclass (Complex.Gamma ((zmodToRatUnit b hx).1 : ℂ))) g) := by
        intro b
        by_cases hb : b = 0
        · simp [hb]
        · simp only [hb, ↓reduceDIte, ↓reduceIte]
          congr 1
          have hnot_int : ¬ ∃ n : ℤ, (zmodToRatUnit b hb).1 = n := by
            rintro ⟨n, hn⟩
            have h1 := (zmodToRatUnit b hb).2.1
            have h2 := (zmodToRatUnit b hb).2.2
            rw [hn] at h1 h2
            have h1' : (0 : ℤ) < n := by exact_mod_cast h1
            have h2' : n < 1 := by exact_mod_cast h2
            omega
          have hcyc := hg b.val
          have hcast : ((u : ZMod N) * (b.val : ZMod N)) = (u : ZMod N) * b := by
            rw [ZMod.natCast_zmod_val]
          rw [hcast] at hcyc
          exact (hOAI.gamma_label _ hnot_int g _ hcyc).symm
      simp_rw [hterm_b]
      -- Now match the `ZMod N` sum with the `v.2.support` sum via `zmodToRatUnit`!
      let embed : {b : ZMod N // b ≠ 0} → RatUnit := fun b => zmodToRatUnit b.1 b.2
      have hinj : Function.Injective embed := by
        intro b₁ b₂ h
        have h1 : (b₁.1.val : ℚ) / (N : ℚ) = (b₂.1.val : ℚ) / (N : ℚ) := congr_arg Subtype.val h
        have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        have h2 : b₁.1.val = b₂.1.val := by exact_mod_cast (div_left_inj₀ hN0).mp h1
        exact Subtype.ext (ZMod.val_injective N h2)
      -- Every `a ∈ v.2.support` is in the range of `embed`:
      have hsurj_supp : ∀ a ∈ v.2.support, ∃ b : ZMod N, ∃ hb : b ≠ 0, zmodToRatUnit b hb = a := by
        intro a ha
        let numN : ℕ := a.1.num.natAbs * (N / a.1.den)
        have hnum_eq : (a.1.num.natAbs : ℤ) = a.1.num :=
          Int.natAbs_of_nonneg (Rat.num_nonneg.mpr a.2.1.le)
        have hnum_pos : 0 < a.1.num.natAbs := by
          have : 0 < a.1.num := Rat.num_pos.mpr a.2.1; omega
        have hnum_lt_den : a.1.num.natAbs < a.1.den := by
          have h1 : (a.1.num : ℚ) < (a.1.den : ℚ) := by
            have := a.2.2
            rw [← Rat.num_div_den a.1, div_lt_one (Nat.cast_pos.mpr a.1.den_pos)] at this
            exact this
          have h2 : a.1.num < (a.1.den : ℤ) := by exact_mod_cast h1
          omega
        have hdiv_pos : 0 < N / a.1.den :=
          Nat.div_pos (Nat.le_of_dvd hN_pos (hden_dvd a ha)) a.1.den_pos
        have hnumN_lt : numN < N := by
          calc numN = a.1.num.natAbs * (N / a.1.den) := rfl
            _ < a.1.den * (N / a.1.den) := Nat.mul_lt_mul_of_pos_right hnum_lt_den hdiv_pos
            _ = N := Nat.mul_div_cancel' (hden_dvd a ha)
        let x0 : ZMod N := (numN : ZMod N)
        have hx0_val : x0.val = numN := ZMod.val_natCast_of_lt hnumN_lt
        have hx0_ne : x0 ≠ 0 := by
          intro h0; have := congr_arg ZMod.val h0; rw [hx0_val, ZMod.val_zero] at this
          exact (Nat.mul_pos hnum_pos hdiv_pos).ne' this
        refine ⟨x0, hx0_ne, Subtype.ext ?_⟩
        change (x0.val : ℚ) / (N : ℚ) = a.1
        rw [hx0_val]
        have hN_eq : (N : ℚ) = (a.1.den : ℚ) * ((N / a.1.den : ℕ) : ℚ) := by
          exact_mod_cast (Nat.mul_div_cancel' (hden_dvd a ha)).symm
        have ha_eq : a.1 = (a.1.num.natAbs : ℚ) / (a.1.den : ℚ) := by
          have := Rat.num_div_den a.1
          rw [← hnum_eq] at this; simpa using this.symm
        rw [ha_eq, Nat.cast_mul, hN_eq]
        have h1 : ((N / a.1.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv_pos.ne'
        have h2 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.den_pos.ne'
        field_simp [h1, h2]
      -- Sum over `b : ZMod N` equals sum over `a ∈ v.2.support`:
      let S_img : Finset RatUnit := Finset.univ.image embed
      have hsub : v.2.support ⊆ S_img := by
        intro a ha
        obtain ⟨b, hb, hba⟩ := hsurj_supp a ha
        exact Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, hba⟩
      calc (∑ b : ZMod N, if hx : b = 0 then (0 : ℚ) else
              (v.2 (zmodToRatUnit b hx) : ℚ) * hOAI.L (mclass (Complex.Gamma ((zmodToRatUnit b hx).1 : ℂ))) g)
          = ∑ b ∈ Finset.univ.filter (fun b : ZMod N => b ≠ 0),
              (if hx : b = 0 then (0 : ℚ) else
                (v.2 (zmodToRatUnit b hx) : ℚ) * hOAI.L (mclass (Complex.Gamma ((zmodToRatUnit b hx).1 : ℂ))) g) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : b = 0 <;> simp [hb]
        _ = ∑ b : {b : ZMod N // b ≠ 0},
              (v.2 (embed b) : ℚ) * hOAI.L (mclass (Complex.Gamma ((embed b).1 : ℂ))) g := by
            refine Finset.sum_bij (fun b hb => ⟨b, (Finset.mem_filter.mp hb).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congr_arg Subtype.val h
            · intro b _; exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
            · intro b hb; simp [(Finset.mem_filter.mp hb).2, embed]
        _ = ∑ a ∈ S_img, (v.2 a : ℚ) * hOAI.L (mclass (Complex.Gamma (a.1 : ℂ))) g := by
            rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        _ = ∑ a ∈ v.2.support, (v.2 a : ℚ) * hOAI.L (mclass (Complex.Gamma (a.1 : ℂ))) g := by
            symm
            refine Finset.sum_subset hsub fun a _ ha => ?_
            rw [Finsupp.notMem_support_iff.mp ha, Int.cast_zero, zero_mul]
    rw [hPhi_eq]
    exact hL0
  -- By `Kubert.ker_phi_inf_zeroAtZero_eq_distSpan N`, `vN ∈ DistSpan N`!
  have hvN_dist : vN ∈ DistSpan N := by
    rw [← (ker_phi_inf_zeroAtZero_eq_distSpan N).1]
    exact ⟨hvN_ker, hvN_zero⟩
  have hspan : toRatGammaVec v ∈ Submodule.span ℚ (toRatGammaVec '' (StandardGammaRelations : Set GammaVec)) := by
    rw [← hlift_eq]
    exact liftLevel_distSpan_subset hvN_dist
  exact exists_pos_nsmul_mem_standard hspan

/-- **Unconditional Disproof of the Literal Unsaturated Wording of `#414`:**
Re-exported from `Rohrlich.Counterexample`: the Koblitz–Ogus `N = 12` element is a nonzero
algebraic Gamma product not lying in `StandardGammaRelations`. -/
theorem rohrlich_unsaturated_false :
    ∃ v : GammaVec, evalGammaVec v ∈ qbar ∧ evalGammaVec v ≠ 0 ∧ v ∉ StandardGammaRelations :=
  ⟨Counterexample.koblitzOgusVec,
    Counterexample.koblitzOgus_mem_qbar.1,
    Counterexample.koblitzOgus_mem_qbar.2,
    Counterexample.koblitzOgus_not_mem_standard⟩

/-- **Rohrlich–Lang Transcendence Degree Formula (Bonus Corollary):**
Assuming `OAIGammaLabelsWithTrdeg` (from OpenAI's `CMTheory.assembled` + `GammaLabels.assembled` +
`EP.Labels.assembled`), for every integer `N ≥ 3`,
$$\operatorname{trdeg}_{\overline{\mathbb{Q}}} \overline{\mathbb{Q}}\!\left(\pi, \Gamma\!\left(\frac{1}{N}\right), \dots, \Gamma\!\left(\frac{N-1}{N}\right)\right) = 1 + \frac{\varphi(N)}{2}.$$ -/
theorem rohrlich_lang_trdeg (hOAI : OAIGammaLabelsWithTrdeg) (N : ℕ) (hN : 3 ≤ N) :
    let vals : Option {a : ZMod N // a ≠ 0} → ℂ := fun
      | none => (Real.pi : ℂ)
      | some a => Complex.Gamma (((a.1.val : ℚ) / (N : ℚ) : ℚ) : ℂ)
    Algebra.trdeg qbar (IntermediateField.adjoin qbar (Set.range vals)) =
      ((1 + N.totient / 2 : ℕ) : Cardinal) := by
  have hNpos : 0 < N := by omega
  have : NeZero N := ⟨hNpos.ne'⟩
  intro vals
  have hnot_int_zmod : ∀ (a : ZMod N) (ha : a ≠ 0), ¬ ∃ n : ℤ, ((a.val : ℚ) / (N : ℚ)) = n := by
    intro a ha ⟨n, hn⟩
    have h1 : (0 : ℚ) < (a.val : ℚ) / (N : ℚ) := (zmodToRatUnit a ha).2.1
    have h2 : (a.val : ℚ) / (N : ℚ) < 1 := (zmodToRatUnit a ha).2.2
    rw [hn] at h1 h2
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  have hvals_mem : ∀ i, vals i ≠ 0 ∧ mclass (vals i) ∈ hOAI.cmSpace := by
    rintro (rfl | ⟨a, ha⟩)
    · refine ⟨Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, ?_⟩
      rw [← mclass_tatePeriod_eq_pi]
      exact hOAI.tate_mem
    · have hpos : (0 : ℝ) < (((a.val : ℚ) / (N : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast (zmodToRatUnit a ha).2.1
      refine ⟨Complex.Gamma_ne_zero_of_re_pos (by simpa [vals] using hpos), ?_⟩
      exact hOAI.gamma_mem _ (hnot_int_zmod a ha)
  rw [hOAI.trdeg_eq _ vals hvals_mem]
  let S : Submodule ℚ (GQ → ℚ) :=
    Submodule.span ℚ (Set.range (fun i => hOAI.L (mclass (vals i))))
  choose gOf hgOf using fun u : (ZMod N)ˣ => exists_gal_cisQ (N := N) u
  let res : S →ₗ[ℚ] ((ZMod N)ˣ → ℚ) :=
    { toFun := fun f u => f.1 (gOf u)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hexists_u : ∀ g : GQ, ∃ u : (ZMod N)ˣ, ∀ i, hOAI.L (mclass (vals i)) g = hOAI.L (mclass (vals i)) (gOf u) := by
    intro g
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    have hζ_prim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hNpos.ne'
    let ζq : qbar := cisQ (1 / (N : ℚ))
    have hζq_val : (ζq : ℂ) = ζ := by
      simp only [ζq, cisQ, ζ]
      congr 1; push_cast; ring
    have hpowN : (g ζq : ℂ) ^ N = 1 := by
      have h1 : ζq ^ N = 1 := by ext; simpa [hζq_val] using hζ_prim.pow_eq_one
      have h2 := congr_arg g h1
      rw [map_pow, map_one] at h2
      exact_mod_cast congr_arg Subtype.val h2
    obtain ⟨k, hk_lt, hgk⟩ := hζ_prim.eq_pow_of_pow_eq_one hpowN
    have hcop : Nat.Coprime k N := by
      have hprim_g : IsPrimitiveRoot (g ζq : ℂ) N := by
        rw [IsPrimitiveRoot.iff_def]
        refine ⟨hpowN, fun l hl => ?_⟩
        have hl' : g (ζq ^ l) = 1 := by
          rw [map_pow]; ext; exact hl
        have hζl : ζq ^ l = 1 := g.injective (hl'.trans (map_one g).symm)
        exact hζ_prim.dvd_of_pow_eq_one l (by simpa [hζq_val] using congr_arg Subtype.val hζl)
      rw [← hgk] at hprim_g
      exact (hζ_prim.pow_iff_coprime hNpos k).mp hprim_g
    let u : (ZMod N)ˣ := (ZMod.isUnit_iff_coprime k N).mpr hcop |>.unit
    have hu_val : (u : ZMod N).val = k := by
      change ((k : ZMod N)).val = k
      exact ZMod.val_natCast_of_lt hk_lt
    refine ⟨u, fun i => ?_⟩
    cases i with
    | none =>
      simp only [vals, ← mclass_tatePeriod_eq_pi, hOAI.tate_label, Pi.one_apply]
    | some a =>
      have hcyc_g : Cyc g ((a.1.val : ℚ) / (N : ℚ)) ((((u : ZMod N) * a.1).val : ℚ) / (N : ℚ)) := by
        refine ⟨⟨by positivity, ?_⟩, cisQ ((a.1.val : ℚ) / (N : ℚ)), rfl, ?_⟩
        · rw [div_lt_one (Nat.cast_pos.mpr hNpos)]; exact_mod_cast ZMod.val_lt _
        · have hcis_pow : cisQ ((a.1.val : ℚ) / (N : ℚ)) = ζq ^ a.1.val := by
            ext; simp only [cisQ, ζq, SubmonoidClass.coe_pow, ← Complex.exp_nat_mul]
            congr 1; push_cast; ring
          rw [hcis_pow, map_pow, SubmonoidClass.coe_pow, ← hgk, ← pow_mul]
          have hmod : k * a.1.val ≡ ((u : ZMod N) * a.1).val [MOD N] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            simp [← hu_val]
          have hpow_mod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % N) := by
            intro m; conv_lhs => rw [← Nat.div_add_mod m N]
            rw [pow_add, pow_mul, hζ_prim.pow_eq_one, one_pow, one_mul]
          rw [hpow_mod (k * a.1.val), hmod, ← hpow_mod]
          simp only [ζ, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
      have hcyc_u := hgOf u a.1.val
      rw [ZMod.natCast_zmod_val] at hcyc_u
      have h1 := hOAI.gamma_label _ (hnot_int_zmod a.1 a.2) g _ hcyc_g
      have h2 := hOAI.gamma_label _ (hnot_int_zmod a.1 a.2) (gOf u) _ hcyc_u
      exact h1.trans h2.symm
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext g
    obtain ⟨u, hu⟩ := hexists_u g
    have hfg : f.1 g = f.1 (gOf u) := by
      have hfmem := f.2
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hfmem
      · rintro _ ⟨i, rfl⟩; exact hu i
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    rw [hfg]
    exact congr_fun hf u
  have hres_range : LinearMap.range res = LinearMap.range (Phi N) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      have hfmem := f.2
      change (fun u => f.1 (gOf u)) ∈ LinearMap.range (Phi N)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hfmem
      · rintro _ ⟨i, rfl⟩
        cases i with
        | none =>
          refine ⟨(2 : ℚ) • ePi N, ?_⟩
          ext u
          simp [Phi, ePi, vals, ← mclass_tatePeriod_eq_pi, hOAI.tate_label]
        | some a =>
          refine ⟨eAt N a.1, ?_⟩
          ext u
          simp only [Phi, eAt, LinearMap.coe_mk, AddHom.coe_mk, zero_div, zero_add]
          rw [Finset.sum_eq_single a.1]
          · simp only [a.2, ↓reduceIte, Pi.single_eq_same, one_mul]
            have hcyc_u := hgOf u a.1.val
            rw [ZMod.natCast_zmod_val] at hcyc_u
            exact (hOAI.gamma_label _ (hnot_int_zmod a.1 a.2) (gOf u) _ hcyc_u).symm
          · intro b _ hba; simp [Pi.single_eq_of_ne hba]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; exact Submodule.smul_mem _ c hx
    · rintro _ ⟨v, rfl⟩
      let fπ : S := ⟨hOAI.L (mclass (vals none)), Submodule.subset_span ⟨none, rfl⟩⟩
      let fA : {a : ZMod N // a ≠ 0} → S := fun a =>
        ⟨hOAI.L (mclass (vals (some a))), Submodule.subset_span ⟨some a, rfl⟩⟩
      refine ⟨(v.1 / 2) • fπ + ∑ a : {a : ZMod N // a ≠ 0}, v.2 a.1 • fA a, ?_⟩
      ext u
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Submodule.coe_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, fπ, fA,
        Phi, vals, ← mclass_tatePeriod_eq_pi, hOAI.tate_label, Pi.one_apply, mul_one]
      congr 1
      have hflip : (∑ a : ZMod N, if a = 0 then (0 : ℚ) else v.2 a * (1 - (((u : ZMod N) * a).val : ℚ) / (N : ℚ))) =
          ∑ a ∈ Finset.univ.filter (fun a : ZMod N => a ≠ 0),
            v.2 a * (1 - (((u : ZMod N) * a).val : ℚ) / (N : ℚ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = 0 <;> simp [ha]
      rw [hflip]
      refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩
      · intro a _
        congr 1
        have hcyc_u := hgOf u a.1.val
        rw [ZMod.natCast_zmod_val] at hcyc_u
        exact hOAI.gamma_label _ (hnot_int_zmod a.1 a.2) (gOf u) _ hcyc_u
  -- Equate `Module.rank ℚ S` with `finrank ℚ (LinearMap.range (Phi N)) = 1 + N.totient / 2`!
  let eS : S ≃ₗ[ℚ] LinearMap.range (Phi N) :=
    (LinearEquiv.ofInjective res hres_inj).trans (LinearEquiv.ofEq _ _ hres_range)
  have hfin : Module.finrank ℚ S = 1 + N.totient / 2 := by
    rw [eS.finrank_eq, (ker_phi_inf_zeroAtZero_eq_distSpan N).2,
      finrank_oddUnitFun_of_three_le hN]
  have : Module.Finite ℚ S := Module.Finite.equiv eS.symm
  rw [← Module.finrank_eq_rank ℚ S, hfin]

end

end Rohrlich
