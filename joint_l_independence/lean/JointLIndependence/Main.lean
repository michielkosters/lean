import JointLIndependence.TowerTranscendence
import JointLIndependence.PeriodsBridge

/-!
# Joint Algebraic Independence of Critical Abelian-Variety L-Leading Terms and Higher Elliptic L-Values

Wires `TowerTranscendence` and `PeriodsBridge` with faithful interfaces matching
OpenAI's `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec`:
* `Periods.pureField` and `Periods.field 2`,
* `Concord.Theorem` (`independent`, `trdeg`, `positive`, `Distinct`, `Presents`, `Leading`),
* `Higher.Theorem` (at `b = 2`: `AlgebraicIndependent (Periods.field 2) (fun i => (E i).LSeries (m i))`),

to prove:
1. `joint_algebraic_independence_over_pureField`:
   `{L*(B_i, 1)}_{rk > 0} ⊔ {L(E_j, m_j)}_{m_j ≥ 2}` is jointly `AlgebraicIndependent pureField`.
2. `joint_trdeg_over_pureField`:
   for any finite family `A_1/K_1, …, A_N/K_N` over varying number fields and `M` higher elliptic
   values, exact `trdeg = rk_ℚ(M_{rk>0}) + M`.
3. `tower_infinite_trdeg_both_steps`:
   `pureField ≤ Periods.field 2 ≤ ℂ` has infinite transcendence degree at BOTH steps.
-/

set_option autoImplicit false

namespace JointLIndependence.Main

open Cardinal JointLIndependence.TowerTranscendence JointLIndependence.PeriodsBridge

/-! ### Faithful Specification Interfaces (matching OpenAI BSDSpec) -/

/-- The period-field tower `pureField ≤ Periods.field 2 ≤ ℂ`, equipped with the structural
properties of `Periods.field 2` (conjugation closure and `Complex.I ∈ Periods.field 2`). -/
structure PeriodTowerSpec where
  /-- The pure period field (`OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.pureField`). -/
  pureField : IntermediateField ℚ ℂ
  /-- The degree-≤-2 / mixed period field (`OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.field 2`). -/
  periodsField2 : IntermediateField ℚ ℂ
  /-- `pureField ≤ Periods.field 2` (every pure period is certified and lies in `Periods.field 2`). -/
  pure_le_periods2 : pureField ≤ periodsField2
  /-- `Periods.field 2` is closed under complex conjugation. -/
  conj_closed : ConjClosed periodsField2.toSubfield
  /-- `Complex.I` lies in `Periods.field 2` (as an algebraic number over `ℚ`). -/
  I_mem : Complex.I ∈ periodsField2.toSubfield

/-- Faithful interface to `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Concord.Theorem`,
plus Strong BSD period membership data for each leading term. -/
structure ConcordSpec (T : PeriodTowerSpec) where
  /-- Abelian varieties over `ℚ` (matching `BSDSpec.Abelian.Points ℚ`). -/
  PointsQ : Type
  /-- Mordell–Weil rank of a variety over `ℚ`. -/
  rank : PointsQ → ℕ
  /-- Leading coefficient at `s = 1` for a variety over `ℚ` (matching `Concord.Leading`). -/
  LeadingQ : PointsQ → ℂ → Prop
  /-- Pairwise non-isogenous simple abelian varieties over `ℚ` (matching `Concord.Distinct`). -/
  Distinct : {J : Type} → (J → PointsQ) → Prop
  /-- An abelian variety `A / K` over a varying number field `K` (matching `Concord.Entry`). -/
  Entry : Type
  /-- Leading coefficient at `s = 1` for an entry `A / K` (matching `Concord.Leading x.A z`). -/
  LeadingEntry : Entry → ℂ → Prop
  /-- Product presentation up to isogeny of `Res_{K/ℚ} A` (matching `Concord.Presents`). -/
  Presents : Entry → {J : Type} → (J → PointsQ) → (J → ℕ) → Prop
  /-- `Concord.Theorem.independent`: leading terms of pairwise non-isogenous positive-rank
  simple abelian varieties over `ℚ` are algebraically independent over `pureField`. -/
  independent : ∀ {J : Type} [Finite J] (B : J → PointsQ),
    Distinct B → (∀ j, 0 < rank (B j)) →
    ∀ z : J → ℂ, (∀ j, LeadingQ (B j) (z j)) →
      AlgebraicIndependent T.pureField z
  /-- `Concord.Theorem.trdeg`: exact transcendence degree over `pureField` of the leading terms
  of a finite family of abelian varieties over varying number fields equals the `ℚ`-rank of
  the positive-rank multiplicity matrix. -/
  trdeg : ∀ {I J : Type} [Finite I] [Finite J]
    (x : I → Entry) (B : J → PointsQ) (m : I → J → ℕ),
    Distinct B → (∀ i, Presents (x i) B (m i)) →
    ∀ z : I → ℂ, (∀ i, LeadingEntry (x i) (z i)) →
      Algebra.trdeg T.pureField (IntermediateField.adjoin T.pureField (Set.range z)) =
        Module.rank ℚ (Submodule.span ℚ (Set.range fun i =>
          (fun j : {j : J // 0 < rank (B j)} => (m i j.1 : ℚ))))

/-- Restrict a multiplicity row to columns of positive rank (matching `Concord.positive`). -/
def ConcordSpec.positive {T : PeriodTowerSpec} (C : ConcordSpec T)
    {J : Type} (B : J → C.PointsQ) (m : J → ℕ) :
    {j : J // 0 < C.rank (B j)} → ℚ :=
  fun j => (m j.1 : ℚ)

/-- Faithful interface to `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Higher.Theorem`
specialized at `b = 2`. -/
structure HigherSpec (T : PeriodTowerSpec) where
  /-- Elliptic curves over `ℚ` (matching `WeierstrassCurve ℚ`). -/
  CurveQ : Type
  /-- Smoothness predicate (`WeierstrassCurve.IsElliptic`). -/
  IsElliptic : CurveQ → Prop
  /-- Absence of a non-constant `ℚ`-isogeny (`Elliptic.NoQMap`). -/
  NoQMap : CurveQ → CurveQ → Prop
  /-- L-series value `L(E, m)` (`WeierstrassCurve.LSeries`). -/
  LSeries : CurveQ → ℕ → ℂ
  /-- `Higher.Theorem` at `b = 2`: higher elliptic L-values at `m_j ≥ 2` (pairwise non-isogenous
  at equal `m`) are algebraically independent over `Periods.field 2`. -/
  higher : ∀ (ι : Type) (E : ι → CurveQ) (m : ι → ℕ),
    (∀ i, IsElliptic (E i)) →
    (∀ i, 2 ≤ m i) →
    (Pairwise fun i j => m i = m j → NoQMap (E i) (E j)) →
    AlgebraicIndependent T.periodsField2 (fun i => LSeries (E i) (m i))

/-! ### Main Theorems -/

/-- **Theorem 1: Joint algebraic independence over `pureField` (via Strong BSD & `PeriodsBridge`)**.
For any finite family of pairwise non-isogenous positive-rank simple abelian varieties
`B : J → PointsQ` whose leading terms `z j = L*(B_j, 1)` satisfy Strong BSD (hence lie in
`Periods.field 2` by `PeriodsBridge.regulator_and_leading_term_mem_P2`), and any family of
elliptic curves `E : ι → CurveQ` with integers `m : ι → ℕ` (`2 ≤ m i`, pairwise non-isogenous
at equal `m`), the disjoint union
`{L*(B_j, 1)}_{j ∈ J} ⊔ {L(E_i, m_i)}_{i ∈ ι}`
is jointly algebraically independent over `pureField`. -/
theorem joint_algebraic_independence_over_pureField
    (T : PeriodTowerSpec) (C : ConcordSpec T) (H : HigherSpec T)
    {J : Type} [Finite J] (B : J → C.PointsQ)
    (hdist : C.Distinct B) (hrk : ∀ j, 0 < C.rank (B j))
    (z : J → ℂ) (hlead : ∀ j, C.LeadingQ (B j) (z j))
    (hbsd : ∀ j, ∃ d : StrongBSDData T.pureField.toSubfield T.periodsField2.toSubfield,
      d.L_star = z j)
    {ι : Type} (E : ι → H.CurveQ) (m : ι → ℕ)
    (hell : ∀ i, H.IsElliptic (E i))
    (hm : ∀ i, 2 ≤ m i)
    (hnoq : Pairwise fun i j => m i = m j → H.NoQMap (E i) (E j)) :
    AlgebraicIndependent T.pureField (Sum.elim z (fun i => H.LSeries (E i) (m i))) := by
  have hz_mem : ∀ j, z j ∈ T.periodsField2 := by
    intro j
    obtain ⟨d, hd⟩ := hbsd j
    have hmem := (regulator_and_leading_term_mem_P2 T.pure_le_periods2 T.conj_closed T.I_mem d).2
    simpa [hd] using hmem
  have hz_ind : AlgebraicIndependent T.pureField z :=
    C.independent B hdist hrk z hlead
  have hL_ind : AlgebraicIndependent T.periodsField2 (fun i => H.LSeries (E i) (m i)) :=
    H.higher ι E m hell hm hnoq
  exact algebraicIndependent_sum_of_tower T.pure_le_periods2 hz_mem hz_ind hL_ind

/-- **Theorem 2: Exact joint transcendence degree over `pureField`**.
For any finite family `x : I → Entry` of abelian varieties `A_1/K_1, …, A_N/K_N` over varying
number fields with simple decomposition `B : J → PointsQ` and multiplicities `m : I → J → ℕ`,
whose leading terms `z i = L*(A_i, 1)` satisfy Strong BSD (hence lie in `Periods.field 2`),
and any `M` higher elliptic L-values `L(E_j, k_j)` (`k_j ≥ 2`, pairwise non-isogenous at equal `k`):
`trdeg_{pureField} (pureField({L*(A_i, 1)} ∪ {L(E_j, k_j)})) = rk_ℚ(M_{rk > 0}) + M`. -/
theorem joint_trdeg_over_pureField
    (T : PeriodTowerSpec) (C : ConcordSpec T) (H : HigherSpec T)
    {I J : Type} [Finite I] [Finite J]
    (x : I → C.Entry) (B : J → C.PointsQ) (m : I → J → ℕ)
    (hdist : C.Distinct B) (hpres : ∀ i, C.Presents (x i) B (m i))
    (z : I → ℂ) (hlead : ∀ i, C.LeadingEntry (x i) (z i))
    (hbsd : ∀ i, ∃ d : StrongBSDData T.pureField.toSubfield T.periodsField2.toSubfield,
      d.L_star = z i)
    {M : ℕ} (E : Fin M → H.CurveQ) (k : Fin M → ℕ)
    (hell : ∀ j, H.IsElliptic (E j))
    (hk : ∀ j, 2 ≤ k j)
    (hnoq : Pairwise fun i j => k i = k j → H.NoQMap (E i) (E j)) :
    Algebra.trdeg T.pureField
      (IntermediateField.adjoin T.pureField
        (Set.range z ∪ Set.range (fun j => H.LSeries (E j) (k j)))) =
      Module.rank ℚ (Submodule.span ℚ (Set.range fun i => C.positive B (m i))) + (M : Cardinal) := by
  have hz_mem : ∀ i, z i ∈ T.periodsField2 := by
    intro i
    obtain ⟨d, hd⟩ := hbsd i
    have hmem := (regulator_and_leading_term_mem_P2 T.pure_le_periods2 T.conj_closed T.I_mem d).2
    simpa [hd] using hmem
  have hL_ind : AlgebraicIndependent T.periodsField2 (fun j => H.LSeries (E j) (k j)) :=
    H.higher (Fin M) E k hell hk hnoq
  have hadd := trdeg_adjoin_union_eq_add_cardinal T.pure_le_periods2 hz_mem hL_ind
  have hconcord := C.trdeg x B m hdist hpres z hlead
  rw [hadd, hconcord, Cardinal.mk_fintype, Fintype.card_fin]
  rfl

/-- **Theorem 3: Infinite transcendence degree at BOTH steps of the tower
`pureField ≤ Periods.field 2 ≤ ℂ`**.
Given:
* an infinite family `a : I → ℂ` of elements of `Periods.field 2` (for instance, leading terms
  `L*(B_n, 1)` of an infinite family of pairwise non-isogenous positive-rank simple abelian
  varieties over `ℚ`, every finite subfamily of which is algebraically independent over
  `pureField` by `Concord.independent`), and
* an infinite family of higher elliptic L-values `L(E_n, m_n)` (`2 ≤ m_n`, pairwise non-isogenous
  at equal `m`), which is algebraically independent over `Periods.field 2` by `Higher.higher`,

BOTH `Periods.field 2 / pureField` and `ℂ / Periods.field 2` have infinite transcendence degree! -/
theorem tower_infinite_trdeg_both_steps
    (T : PeriodTowerSpec) (H : HigherSpec T)
    {I : Type} [Infinite I] (a : I → ℂ)
    (ha_mem : ∀ i, a i ∈ T.periodsField2)
    (ha_fin_ind : ∀ s : Finset I, AlgebraicIndependent T.pureField (fun i : s => a i))
    {ι : Type} [Infinite ι] (E : ι → H.CurveQ) (m : ι → ℕ)
    (hell : ∀ i, H.IsElliptic (E i))
    (hm : ∀ i, 2 ≤ m i)
    (hnoq : Pairwise fun i j => m i = m j → H.NoQMap (E i) (E j)) :
    letI : Algebra T.pureField T.periodsField2 := algebraOfLe T.pure_le_periods2
    Cardinal.aleph0 ≤ Algebra.trdeg T.pureField T.periodsField2 ∧
      Cardinal.aleph0 ≤ Algebra.trdeg T.periodsField2 ℂ := by
  have ha_ind : AlgebraicIndependent T.pureField a := by
    refine algebraicIndependent_of_finite_type fun s hs => ?_
    let g : s → { x : I // x ∈ hs.toFinset } := fun x => ⟨x.1, hs.mem_toFinset.mpr x.2⟩
    have hg : Function.Injective g := by
      intro x y hxy
      exact Subtype.ext (congrArg (fun z : { x : I // x ∈ hs.toFinset } => z.1) hxy)
    exact (ha_fin_ind hs.toFinset).comp g hg
  have hL_ind : AlgebraicIndependent T.periodsField2 (fun i => H.LSeries (E i) (m i)) :=
    H.higher ι E m hell hm hnoq
  exact infinite_trdeg_both_steps T.pure_le_periods2 ha_mem ha_ind hL_ind

/-- **Theorem 1 (Arbitrary / possibly infinite index type `J`)**:
By the finite character of algebraic independence (`algebraicIndependent_of_finite_type`),
`joint_algebraic_independence_over_pureField` lifts immediately from finite `J` to arbitrary
(possibly infinite) families `B : J → PointsQ` of pairwise non-isogenous positive-rank simple
abelian varieties over `ℚ`. -/
theorem joint_algebraic_independence_over_pureField_arbitrary
    (T : PeriodTowerSpec) (C : ConcordSpec T) (H : HigherSpec T)
    {J : Type} (B : J → C.PointsQ)
    (hdist : ∀ s : Finset J, C.Distinct (fun j : s => B j))
    (hrk : ∀ j, 0 < C.rank (B j))
    (z : J → ℂ) (hlead : ∀ j, C.LeadingQ (B j) (z j))
    (hbsd : ∀ j, ∃ d : StrongBSDData T.pureField.toSubfield T.periodsField2.toSubfield,
      d.L_star = z j)
    {ι : Type} (E : ι → H.CurveQ) (m : ι → ℕ)
    (hell : ∀ i, H.IsElliptic (E i))
    (hm : ∀ i, 2 ≤ m i)
    (hnoq : Pairwise fun i j => m i = m j → H.NoQMap (E i) (E j)) :
    AlgebraicIndependent T.pureField (Sum.elim z (fun i => H.LSeries (E i) (m i))) := by
  have hz_mem : ∀ j, z j ∈ T.periodsField2 := by
    intro j
    obtain ⟨d, hd⟩ := hbsd j
    have hmem := (regulator_and_leading_term_mem_P2 T.pure_le_periods2 T.conj_closed T.I_mem d).2
    simpa [hd] using hmem
  have hz_ind : AlgebraicIndependent T.pureField z := by
    refine algebraicIndependent_of_finite_type fun s hs => ?_
    let g : s → { j : J // j ∈ hs.toFinset } := fun j => ⟨j.1, hs.mem_toFinset.mpr j.2⟩
    have hg : Function.Injective g := fun x y hxy =>
      Subtype.ext (congrArg (fun u : { j : J // j ∈ hs.toFinset } => u.1) hxy)
    have hfin := C.independent (fun j : hs.toFinset => B j) (hdist hs.toFinset)
      (fun j => hrk j.1) (fun j => z j.1) (fun j => hlead j.1)
    exact hfin.comp g hg
  have hL_ind : AlgebraicIndependent T.periodsField2 (fun i => H.LSeries (E i) (m i)) :=
    H.higher ι E m hell hm hnoq
  exact algebraicIndependent_sum_of_tower T.pure_le_periods2 hz_mem hz_ind hL_ind

/-- **Headline Single-Curve Corollary**:
For ANY positive-rank elliptic curve `E / ℚ` satisfying Strong BSD, the entire infinite sequence
of critical and higher special values
`{L*(E, 1), L(E, 2), L(E, 3), L(E, 4), ...}`
is jointly algebraically independent over `pureField`. -/
theorem single_curve_all_L_values_independent
    (T : PeriodTowerSpec) (C : ConcordSpec T) (H : HigherSpec T)
    (B_E : C.PointsQ)
    (hdist : C.Distinct (fun _ : Unit => B_E))
    (hrk : 0 < C.rank B_E)
    (L_star : ℂ) (hlead : C.LeadingQ B_E L_star)
    (hbsd : ∃ d : StrongBSDData T.pureField.toSubfield T.periodsField2.toSubfield,
      d.L_star = L_star)
    (E : H.CurveQ) (hell : H.IsElliptic E) :
    AlgebraicIndependent T.pureField
      (fun n : ℕ => match n with | 0 => L_star | k + 1 => H.LSeries E (k + 2)) := by
  have hjoint := joint_algebraic_independence_over_pureField T C H
    (J := Unit) (fun _ => B_E) hdist (fun _ => hrk)
    (fun _ => L_star) (fun _ => hlead) (fun _ => hbsd)
    (ι := ℕ) (fun _ => E) (fun k => k + 2)
    (fun _ => hell) (fun k => Nat.le_add_left 2 k)
    (fun i j hij h => absurd (Nat.add_right_cancel h) hij)
  let e : ℕ ≃ Unit ⊕ ℕ :=
    { toFun := fun n => match n with | 0 => Sum.inl () | k + 1 => Sum.inr k
      invFun := Sum.elim (fun _ => 0) (fun k => k + 1)
      left_inv := fun n => by cases n <;> rfl
      right_inv := fun x => by rcases x with ⟨⟩ | k <;> rfl }
  have hcomp : (fun n : ℕ => match n with | 0 => L_star | k + 1 => H.LSeries E (k + 2)) =
      Sum.elim (fun _ : Unit => L_star) (fun k : ℕ => H.LSeries E (k + 2)) ∘ e := by
    ext n
    cases n <;> rfl
  rw [hcomp]
  exact hjoint.comp e e.injective

/-- **Regulator-Included Joint Algebraic Independence**:
Replacing each Strong BSD leading term `L*(B_j, 1) = q_j · Ω_j · R(B_j)` (with `q_j ∈ ℚ×` and
`Ω_j ∈ pureField×`) by the Mordell–Weil regulator `R(B_j)` preserves joint algebraic independence
over `pureField` with all higher elliptic `L`-values `{L(E_i, m_i)}_{m_i ≥ 2}`. -/
theorem joint_regulator_and_higher_L_independence
    (T : PeriodTowerSpec) (C : ConcordSpec T) (H : HigherSpec T)
    {J : Type} (B : J → C.PointsQ)
    (hdist : ∀ s : Finset J, C.Distinct (fun j : s => B j))
    (hrk : ∀ j, 0 < C.rank (B j))
    (d : J → StrongBSDData T.pureField.toSubfield T.periodsField2.toSubfield)
    (hlead : ∀ j, C.LeadingQ (B j) (d j).L_star)
    (hq : ∀ j, (d j).q ≠ 0)
    (homega : ∀ j, (d j).omega ≠ 0)
    {ι : Type} (E : ι → H.CurveQ) (m : ι → ℕ)
    (hell : ∀ i, H.IsElliptic (E i))
    (hm : ∀ i, 2 ≤ m i)
    (hnoq : Pairwise fun i j => m i = m j → H.NoQMap (E i) (E j)) :
    AlgebraicIndependent T.pureField
      (Sum.elim (fun j => ((d j).regulator : ℂ)) (fun i => H.LSeries (E i) (m i))) := by
  have hjoint := joint_algebraic_independence_over_pureField_arbitrary T C H B hdist hrk
    (fun j => (d j).L_star) hlead (fun j => ⟨d j, rfl⟩) E m hell hm hnoq
  let u : J ⊕ ι → T.pureField := Sum.elim
    (fun j => (⟨((d j).q : ℂ) * (d j).omega,
      T.pureField.mul_mem (ratCast_mem T.pureField.toSubfield (d j).q) (d j).omega_mem⟩ : T.pureField)⁻¹)
    (fun _ => 1)
  have hu : ∀ x, u x ≠ 0 := by
    rintro (j | i)
    · apply inv_ne_zero
      intro h0
      have hval : ((d j).q : ℂ) * (d j).omega = 0 := congrArg Subtype.val h0
      exact mul_ne_zero (Rat.cast_ne_zero.mpr (hq j)) (homega j) hval
    · exact one_ne_zero
  have hscaled := algebraicIndependent_mul_units hjoint hu
  have heq : (fun x => algebraMap T.pureField ℂ (u x) *
        Sum.elim (fun j => (d j).L_star) (fun i => H.LSeries (E i) (m i)) x) =
      Sum.elim (fun j => ((d j).regulator : ℂ)) (fun i => H.LSeries (E i) (m i)) := by
    ext x
    rcases x with j | i
    · have hne : ((d j).q : ℂ) * (d j).omega ≠ 0 :=
        mul_ne_zero (Rat.cast_ne_zero.mpr (hq j)) (homega j)
      change (((d j).q : ℂ) * (d j).omega)⁻¹ * (d j).L_star = ((d j).regulator : ℂ)
      rw [(d j).bsd_formula, inv_mul_cancel_left₀ hne]
      rfl
    · simp [u]
  rwa [heq] at hscaled

end JointLIndependence.Main
