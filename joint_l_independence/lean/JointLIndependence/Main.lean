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

end JointLIndependence.Main
