import IwasawaP2.KatoMuEquality
import IwasawaP2.SignedColeman2
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module

/-!
# Good Supersingular `p = 2` Signed Iwasawa Main Conjecture

This module formalizes the global-to-local passage from Kato's Euler system length
relations (away from `v = (2)` and at `v = (2)` with exact `v₂(2 · Z.b)` bookkeeping)
to the signed Iwasawa Main Conjecture at `p = 2`, matching and strengthening
`Mazur.Correct` from OpenAI's `BSDSpec/Mazur/Mazur.lean` to **all** height-1 primes `v`
of `Λ₂ = ℤ₂⟦T⟧`, **including `v = (2)`**.

Main results:
1. `poitou_tate_length_identity`: For any 4-term exact sequence
   `0 → A → B → C → D → 0` of `R`-modules (in particular over any localization `R = (Λ₂)_v`,
   including `v = (2)`),
   `Module.length R A + Module.length R C = Module.length R B + Module.length R D`.
2. `length_quotient_span_unit_mul_pow_irreducible`: Over any integral domain `R` with
   an irreducible element `ϖ` generating a maximal ideal (e.g. a DVR `R = (Λ₂)_v`),
   `Module.length R (R ⧸ Ideal.span {u * ϖ ^ k}) = k` for every unit `u` and `k : ℕ`.
3. `supersingular_signed_imc_p2_away_from_two`, `supersingular_signed_imc_p2_at_two`,
   and `supersingular_signed_imc_p2`: Combining the 4-term Poitou–Tate exact sequence,
   the `2`-adic signed Coleman isomorphism `Col^{♯/♭}`, Kato's length equality away from
   `v = (2)`, and the exact `v = (2)` branch length relation (with `e₂` tracking the
   `v₂(2 · Z.b)` bookkeeping), establishes `Correct2` at **every** height-1 prime `v` of `Λ₂`.
-/

set_option autoImplicit false

namespace IwasawaP2

/-! ### 1. 4-Term Poitou–Tate Exact Sequence and Length Additivity -/

/-- A 4-term exact sequence `0 → A → B → C → D → 0` of `R`-modules.
In the signed Iwasawa Main Conjecture at a height-1 prime `v` of `Λ₂` (including `v = (2)`),
this models the localized Poitou–Tate sequence:
`0 → (H¹(G_S, M) / Λ₂ z_Kato)_v → (H¹_Iw(ℚ₂, T₂E) / (Im(loc₂) + ker(Col^{♯/♭})))_v
   → (X^{♯/♭}(E/ℚ_∞)^∨)_v → H²(G_S, M)_v → 0`. -/
structure PoitouTateExact4 (R : Type*) [CommRing R]
    (A B C D : Type*)
    [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] where
  f : A →ₗ[R] B
  g : B →ₗ[R] C
  h : C →ₗ[R] D
  inj_f : Function.Injective f
  exact_fg : Function.Exact f g
  exact_gh : Function.Exact g h
  surj_h : Function.Surjective h

section PoitouTateLength

variable {R : Type*} [CommRing R]
variable {A B C D : Type*}
variable [AddCommGroup A] [Module R A]
variable [AddCommGroup B] [Module R B]
variable [AddCommGroup C] [Module R C]
variable [AddCommGroup D] [Module R D]

/-- Fundamental length identity for a 4-term exact sequence `0 → A → B → C → D → 0`:
`length(A) + length(C) = length(B) + length(D)`. -/
theorem poitou_tate_length_identity (pt : PoitouTateExact4 R A B C D) :
    Module.length R A + Module.length R C = Module.length R B + Module.length R D := by
  let K : Submodule R C := LinearMap.range pt.g
  have hB : Module.length R B = Module.length R A + Module.length R K := by
    apply Module.length_eq_add_of_exact pt.f pt.g.rangeRestrict pt.inj_f
      (LinearMap.surjective_rangeRestrict pt.g)
    intro b
    constructor
    · intro hb
      have hg0 : pt.g b = 0 := congrArg Subtype.val hb
      exact (pt.exact_fg b).1 hg0
    · intro hb
      ext
      exact (pt.exact_fg b).2 hb
  have hC : Module.length R C = Module.length R K + Module.length R D := by
    apply Module.length_eq_add_of_exact K.subtype pt.h K.injective_subtype pt.surj_h
    intro c
    constructor
    · intro hc
      rcases (pt.exact_gh c).1 hc with ⟨b, rfl⟩
      exact ⟨⟨pt.g b, ⟨b, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, ⟨b, rfl⟩⟩, rfl⟩
      exact (pt.exact_gh (pt.g b)).2 ⟨b, rfl⟩
  calc
    Module.length R A + Module.length R C
        = Module.length R A + (Module.length R K + Module.length R D) := by rw [hC]
    _ = (Module.length R A + Module.length R K) + Module.length R D := by rw [add_assoc]
    _ = Module.length R B + Module.length R D := by rw [hB]

/-- When `length(A) = length(D) < ∞` (Kato's main conjecture at a prime `v`),
the 4-term Poitou–Tate sequence yields `length(C) = length(B)`. -/
theorem poitou_tate_length_eq_of_kato_eq (pt : PoitouTateExact4 R A B C D)
    (hAD : Module.length R A = Module.length R D)
    (hfin : Module.length R A ≠ ⊤) :
    Module.length R C = Module.length R B := by
  have hid := poitou_tate_length_identity pt
  rw [← hAD, add_comm (Module.length R B)] at hid
  exact (WithTop.add_left_cancel hfin hid)

/-- When `length(A) + e = length(D)` with `length(A) < ∞` (exact `v = (2)` branch
bookkeeping with offset `e`), the 4-term Poitou–Tate sequence yields
`length(C) = length(B) + e`. -/
theorem poitou_tate_length_eq_of_kato_offset_right (pt : PoitouTateExact4 R A B C D)
    (e : ℕ)
    (hAD : Module.length R A + (e : ℕ∞) = Module.length R D)
    (hfin : Module.length R A ≠ ⊤) :
    Module.length R C = Module.length R B + (e : ℕ∞) := by
  have hid := poitou_tate_length_identity pt
  rw [← hAD] at hid
  have hid' : Module.length R A + Module.length R C =
      Module.length R A + (Module.length R B + (e : ℕ∞)) := by
    calc
      Module.length R A + Module.length R C
          = Module.length R B + (Module.length R A + (e : ℕ∞)) := hid
      _ = Module.length R A + (Module.length R B + (e : ℕ∞)) := by
          rw [← add_assoc, add_comm (Module.length R B), add_assoc]
  exact WithTop.add_left_cancel hfin hid'

/-- Dual offset variant: when `length(D) + e = length(A)` with `length(D) < ∞`,
the 4-term Poitou–Tate sequence yields `length(C) + e = length(B)`. -/
theorem poitou_tate_length_eq_of_kato_offset_left (pt : PoitouTateExact4 R A B C D)
    (e : ℕ)
    (hDA : Module.length R D + (e : ℕ∞) = Module.length R A)
    (hfin : Module.length R D ≠ ⊤) :
    Module.length R C + (e : ℕ∞) = Module.length R B := by
  have hid := poitou_tate_length_identity pt
  rw [← hDA] at hid
  have hid' : Module.length R D + (Module.length R C + (e : ℕ∞)) =
      Module.length R D + Module.length R B := by
    calc
      Module.length R D + (Module.length R C + (e : ℕ∞))
          = (Module.length R D + (e : ℕ∞)) + Module.length R C := by
            rw [add_comm (Module.length R C), add_assoc]
      _ = Module.length R B + Module.length R D := hid
      _ = Module.length R D + Module.length R B := add_comm _ _
  exact WithTop.add_left_cancel hfin hid'

/-- If `length(B) < ∞` and `length(D) < ∞`, then `length(C) < ∞`. -/
theorem poitou_tate_length_ne_top (pt : PoitouTateExact4 R A B C D)
    (hB : Module.length R B ≠ ⊤) (hD : Module.length R D ≠ ⊤) :
    Module.length R C ≠ ⊤ := by
  intro hC
  have hid := poitou_tate_length_identity pt
  rw [hC, add_top] at hid
  exact (WithTop.add_ne_top.2 ⟨hB, hD⟩) hid.symm

end PoitouTateLength

/-! ### 2. DVR Length of Cyclic Quotients `R ⧸ (u · ϖ^k)` -/

section DVRLength

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- If `I` is a maximal ideal of `R`, then `R ⧸ I` is a simple `R`-module and has length `1`. -/
theorem length_quotient_maximal {I : Ideal R} (hI : I.IsMaximal) :
    Module.length R (R ⧸ I) = 1 := by
  rw [Module.length_eq_one_iff]
  have hbot_ne_top : (⊥ : Submodule R (R ⧸ I)) ≠ ⊤ := by
    intro h
    have h1 : (Submodule.Quotient.mk (1 : R) : R ⧸ I) = 0 := by
      have hmem : (Submodule.Quotient.mk (1 : R) : R ⧸ I) ∈ (⊥ : Submodule R (R ⧸ I)) := by
        rw [h]; trivial
      exact (Submodule.mem_bot R).1 hmem
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I ((Submodule.Quotient.mk_eq_zero I).1 h1) isUnit_one)
  have _ : Nontrivial (Submodule R (R ⧸ I)) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  have hsimple : IsSimpleOrder (Submodule R (R ⧸ I)) :=
    { eq_bot_or_eq_top := fun M => by
        let J : Ideal R := M.comap (Submodule.mkQ I)
        have hIJ : I ≤ J := by
          intro x hx
          change (Submodule.Quotient.mk x : R ⧸ I) ∈ M
          rw [(Submodule.Quotient.mk_eq_zero I).2 hx]
          exact M.zero_mem
        by_cases hJtop : J = ⊤
        · right
          ext q
          induction q using Submodule.Quotient.induction_on with
          | _ r =>
            simp only [Submodule.mem_top, iff_true]
            have hrJ : r ∈ J := hJtop ▸ Submodule.mem_top
            exact hrJ
        · left
          have hJI : I = J := hI.eq_of_le hJtop hIJ
          ext q
          induction q using Submodule.Quotient.induction_on with
          | _ r =>
            simp only [Submodule.mem_bot]
            constructor
            · intro hr
              have hrJ : r ∈ J := hr
              rw [← hJI] at hrJ
              exact (Submodule.Quotient.mk_eq_zero I).2 hrJ
            · intro hr
              rw [hr]
              exact M.zero_mem }
  exact ⟨⟩

/-- In an integral domain `R`, if `ϖ` is nonzero and `Ideal.span {ϖ}` is maximal,
then `Module.length R (R ⧸ Ideal.span {ϖ ^ k}) = k` for all `k : ℕ`. -/
theorem length_quotient_span_pow_maximal {ϖ : R} (hϖ0 : ϖ ≠ 0)
    (hmax : (Ideal.span ({ϖ} : Set R)).IsMaximal) (k : ℕ) :
    Module.length R (R ⧸ Ideal.span ({ϖ ^ k} : Set R)) = (k : ℕ∞) := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one, Nat.cast_zero, Module.length_eq_zero_iff]
    infer_instance
  | succ k ih =>
    let I1 : Ideal R := Ideal.span ({ϖ} : Set R)
    let Ik : Ideal R := Ideal.span ({ϖ ^ k} : Set R)
    let Ik1 : Ideal R := Ideal.span ({ϖ ^ (k + 1)} : Set R)
    have hle : Ik1 ≤ Ik := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow ϖ (Nat.le_succ k)
    let mulK : R →ₗ[R] R ⧸ Ik1 :=
      (Submodule.mkQ Ik1).comp (LinearMap.mulLeft R (ϖ ^ k))
    have hker : I1 ≤ LinearMap.ker mulK := by
      intro r hr
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (ϖ ^ k * r) = (0 : R ⧸ Ik1)
      rw [Submodule.Quotient.mk_eq_zero]
      rcases Ideal.mem_span_singleton.1 hr with ⟨s, rfl⟩
      exact Ideal.mem_span_singleton.2 ⟨s, by rw [pow_succ, mul_assoc]⟩
    let ι : (R ⧸ I1) →ₗ[R] (R ⧸ Ik1) := Submodule.liftQ I1 mulK hker
    let π : (R ⧸ Ik1) →ₗ[R] (R ⧸ Ik) := Submodule.factor hle
    have hinj : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ r =>
        have hr0 : Submodule.Quotient.mk (ϖ ^ k * r) = (0 : R ⧸ Ik1) := hq
        rw [Submodule.Quotient.mk_eq_zero] at hr0
        rcases Ideal.mem_span_singleton.1 hr0 with ⟨s, hs⟩
        have hpow_ne : ϖ ^ k ≠ 0 := pow_ne_zero k hϖ0
        have hrs : r = ϖ * s := mul_left_cancel₀ hpow_ne (by rw [hs, pow_succ, mul_assoc])
        exact (Submodule.Quotient.mk_eq_zero I1).2 (Ideal.mem_span_singleton.2 ⟨s, hrs⟩)
    have hsurj : Function.Surjective π := Submodule.factor_surjective hle
    have hexact : Function.Exact ι π := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ r =>
        constructor
        · intro hq
          have hrk : r ∈ Ik := (Submodule.Quotient.mk_eq_zero Ik).1 hq
          rcases Ideal.mem_span_singleton.1 hrk with ⟨s, rfl⟩
          exact ⟨Submodule.Quotient.mk s, rfl⟩
        · rintro ⟨q', hq'⟩
          induction q' using Submodule.Quotient.induction_on with
          | _ s =>
            rw [← hq']
            change Submodule.Quotient.mk (ϖ ^ k * s) = (0 : R ⧸ Ik)
            exact (Submodule.Quotient.mk_eq_zero Ik).2 (Ideal.mem_span_singleton.2 ⟨s, rfl⟩)
    have hlen := Module.length_eq_add_of_exact ι π hinj hsurj hexact
    rw [hlen, length_quotient_maximal hmax, ih, Nat.cast_succ, add_comm]

/-- In a discrete valuation ring `R`, for any unit `u`, irreducible element (uniformizer) `ϖ`,
and `k : ℕ`, `Module.length R (R ⧸ Ideal.span {u * ϖ ^ k}) = k`. -/
theorem length_quotient_span_unit_mul_pow_irreducible [IsDiscreteValuationRing R]
    {u ϖ : R} (hu : IsUnit u) (hϖ : Irreducible ϖ) (k : ℕ) :
    Module.length R (R ⧸ Ideal.span ({u * ϖ ^ k} : Set R)) = (k : ℕ∞) := by
  have hspan : Ideal.span ({u * ϖ ^ k} : Set R) = Ideal.span ({ϖ ^ k} : Set R) := by
    rw [Ideal.span_singleton_mul_left_unit hu]
  rw [hspan]
  have hmax : (Ideal.span ({ϖ} : Set R)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hϖ
  exact length_quotient_span_pow_maximal hϖ.ne_zero hmax k

end DVRLength

/-! ### 3. Global-to-Local Good Supersingular `p = 2` Signed IMC -/

/-- Localized length of a `Λ₂`-module `M` at a prime ideal `v` of `Λ₂ = ℤ₂⟦T⟧`,
matching `BSDSpec.Kato.locLength` / `Mazur.lean`. -/
noncomputable def locLength (v : Ideal Λ₂) [v.IsPrime]
    (M : Type*) [AddCommGroup M] [Module Λ₂ M] : ℕ∞ :=
  Module.length (Localization.AtPrime v) (LocalizedModule v.primeCompl M)

/-- Strengthened `p = 2` version of `Mazur.Correct` covering **ALL** height-1 primes `v`
of `Λ₂ = ℤ₂⟦T⟧`, **including `v = (2)`** (with exact `2`-adic bookkeeping offset `e₂ : ℕ`,
e.g. `e₂ = v₂(2 · Z.b)` at `v = (2)`, and `0` away from `v = (2)`). -/
def Correct2 (X_dual : Type*) [AddCommGroup X_dual] [Module Λ₂ X_dual]
    (L_signed : Λ₂) (e₂ : ℕ) : Prop :=
  ∀ (v : Ideal Λ₂) [v.IsPrime], v.height = 1 →
    locLength v X_dual ≠ ⊤ ∧
    ((2 : Λ₂) ∈ v →
      locLength v X_dual = locLength v (Λ₂ ⧸ Ideal.span ({L_signed} : Set Λ₂)) + (e₂ : ℕ∞)) ∧
    ((2 : Λ₂) ∉ v →
      locLength v X_dual = locLength v (Λ₂ ⧸ Ideal.span ({L_signed} : Set Λ₂)))

/-- Exact `e₂ = 0` specialization of `Correct2`: at EVERY height-1 prime `v` of `Λ₂`
(including `v = (2)`), `locLength v X_dual = locLength v (Λ₂ ⧸ (L_signed))`. -/
def Correct2Exact (X_dual : Type*) [AddCommGroup X_dual] [Module Λ₂ X_dual]
    (L_signed : Λ₂) : Prop :=
  ∀ (v : Ideal Λ₂) [v.IsPrime], v.height = 1 →
    locLength v X_dual ≠ ⊤ ∧
    locLength v X_dual = locLength v (Λ₂ ⧸ Ideal.span ({L_signed} : Set Λ₂))

/-- Global-to-local data for the signed Selmer group at `p = 2` on a fixed branch `η`,
combining the Poitou–Tate exact sequence and the localized signed Coleman isomorphism
at every height-1 prime `v` of `Λ₂ = ℤ₂⟦T⟧` (including `v = (2)`). -/
structure SignedSelmer2 (a : ℤ) where
  /-- The signed Coleman package (`Generator2`, `a ∈ {0, 2, -2}`, `L₂^{♯/♭}(E, η)`). -/
  col : SignedColeman2 a
  /-- Global `H¹(G_S, M) / Λ₂ z_Kato`. -/
  H1_quot : Type
  [addH1 : AddCommGroup H1_quot]
  [modH1 : Module Λ₂ H1_quot]
  /-- Local quotient `H¹_Iw(ℚ₂, T₂E) / (Im(loc₂) + ker(Col^{♯/♭}))`. -/
  Loc_quot : Type
  [addLoc : AddCommGroup Loc_quot]
  [modLoc : Module Λ₂ Loc_quot]
  /-- Pontryagin dual of the signed Selmer group `X^{♯/♭}(E/ℚ_∞)^∨`. -/
  X_dual : Type
  [addX : AddCommGroup X_dual]
  [modX : Module Λ₂ X_dual]
  /-- Global `H²(G_S, M)`. -/
  H2 : Type
  [addH2 : AddCommGroup H2]
  [modH2 : Module Λ₂ H2]
  /-- Localized 4-term Poitou–Tate exact sequence at every height-1 prime `v` of `Λ₂`. -/
  poitouTate :
    ∀ (v : Ideal Λ₂) [v.IsPrime], v.height = 1 →
      PoitouTateExact4 (Localization.AtPrime v)
        (LocalizedModule v.primeCompl H1_quot)
        (LocalizedModule v.primeCompl Loc_quot)
        (LocalizedModule v.primeCompl X_dual)
        (LocalizedModule v.primeCompl H2)
  /-- Localized signed Coleman isomorphism `Col^{♯/♭}_v` sending `loc₂(z_Kato)` to `L₂^{♯/♭}`. -/
  colemanIso :
    ∀ (v : Ideal Λ₂) [v.IsPrime], v.height = 1 →
      LocalizedModule v.primeCompl Loc_quot ≃ₗ[Localization.AtPrime v]
        LocalizedModule v.primeCompl (Λ₂ ⧸ Ideal.span ({col.L} : Set Λ₂))
  /-- Non-vanishing / finite localized length of `Λ₂ ⧸ (L₂^{♯/♭})` at every height-1 prime `v`. -/
  L_fin :
    ∀ (v : Ideal Λ₂) [v.IsPrime], v.height = 1 →
      locLength v (Λ₂ ⧸ Ideal.span ({col.L} : Set Λ₂)) ≠ ⊤

attribute [instance] SignedSelmer2.addH1 SignedSelmer2.modH1
  SignedSelmer2.addLoc SignedSelmer2.modLoc
  SignedSelmer2.addX SignedSelmer2.modX
  SignedSelmer2.addH2 SignedSelmer2.modH2

/-- At any height-1 prime `v` of `Λ₂` with `(2 : Λ₂) ∉ v`, Kato's length equality
(`locLength v H1_quot = locLength v H2 < ∞`) combined with Poitou–Tate and the
signed Coleman isomorphism yields the exact signed IMC length equality at `v`. -/
theorem supersingular_signed_imc_p2_away_from_two {a : ℤ} (S : SignedSelmer2 a)
    (v : Ideal Λ₂) [v.IsPrime] (hv : v.height = 1)
    (hKato_eq : locLength v S.H1_quot = locLength v S.H2)
    (hKato_fin : locLength v S.H1_quot ≠ ⊤) :
    locLength v S.X_dual ≠ ⊤ ∧
      locLength v S.X_dual = locLength v (Λ₂ ⧸ Ideal.span ({S.col.L} : Set Λ₂)) := by
  have hcol : locLength v S.Loc_quot = locLength v (Λ₂ ⧸ Ideal.span ({S.col.L} : Set Λ₂)) :=
    (S.colemanIso v hv).length_eq
  have hX : locLength v S.X_dual = locLength v S.Loc_quot :=
    poitou_tate_length_eq_of_kato_eq (S.poitouTate v hv) hKato_eq hKato_fin
  rw [hX, hcol]
  exact ⟨S.L_fin v hv, rfl⟩

/-- At the height-1 prime `v = (2)` (`(2 : Λ₂) ∈ v`), the Half 1A exact `v = (2)` branch
length relation (`locLength v H1_quot + e₂ = locLength v H2`, where `e₂` tracks the
exact `v₂(2 · Z.b)` bookkeeping) combined with Poitou–Tate and the signed Coleman
isomorphism yields the exact `μ`-invariant / length equality at `v = (2)`. -/
theorem supersingular_signed_imc_p2_at_two {a : ℤ} (S : SignedSelmer2 a)
    (v : Ideal Λ₂) [v.IsPrime] (hv : v.height = 1) (e₂ : ℕ)
    (hKato_two : locLength v S.H1_quot + (e₂ : ℕ∞) = locLength v S.H2)
    (hKato_fin : locLength v S.H1_quot ≠ ⊤) :
    locLength v S.X_dual ≠ ⊤ ∧
      locLength v S.X_dual = locLength v (Λ₂ ⧸ Ideal.span ({S.col.L} : Set Λ₂)) + (e₂ : ℕ∞) := by
  have hcol : locLength v S.Loc_quot = locLength v (Λ₂ ⧸ Ideal.span ({S.col.L} : Set Λ₂)) :=
    (S.colemanIso v hv).length_eq
  have hX : locLength v S.X_dual = locLength v S.Loc_quot + (e₂ : ℕ∞) :=
    poitou_tate_length_eq_of_kato_offset_right (S.poitouTate v hv) e₂ hKato_two hKato_fin
  rw [hX, hcol]
  refine ⟨?_, rfl⟩
  exact WithTop.add_ne_top.2 ⟨S.L_fin v hv, WithTop.coe_ne_top⟩

/-- **Main Theorem (`supersingular_signed_imc_p2`)**:
Combining Kato's length equality at all height-1 primes `v` away from `v = (2)`
with the exact `v = (2)` branch length relation (tracking the exact `e₂ = v₂(2 · Z.b)`
bookkeeping), the signed Selmer group `X^{♯/♭}(E/ℚ_∞)^∨` satisfies `Correct2` at
**every** height-1 prime `v` of `Λ₂ = ℤ₂⟦T⟧`, including `v = (2)`. -/
theorem supersingular_signed_imc_p2 {a : ℤ} (S : SignedSelmer2 a) (e₂ : ℕ)
    (hKato_away :
      ∀ (v : Ideal Λ₂) [v.IsPrime], v.height = 1 → (2 : Λ₂) ∉ v →
        locLength v S.H1_quot = locLength v S.H2 ∧ locLength v S.H1_quot ≠ ⊤)
    (hKato_two :
      ∀ (v : Ideal Λ₂) [v.IsPrime], v.height = 1 → (2 : Λ₂) ∈ v →
        locLength v S.H1_quot + (e₂ : ℕ∞) = locLength v S.H2 ∧ locLength v S.H1_quot ≠ ⊤) :
    Correct2 S.X_dual S.col.L e₂ := by
  intro v _ hv
  by_cases h2 : (2 : Λ₂) ∈ v
  · rcases hKato_two v hv h2 with ⟨heq, hfin⟩
    rcases supersingular_signed_imc_p2_at_two S v hv e₂ heq hfin with ⟨hXfin, hXeq⟩
    exact ⟨hXfin, fun _ => hXeq, fun hnot => absurd h2 hnot⟩
  · rcases hKato_away v hv h2 with ⟨heq, hfin⟩
    rcases supersingular_signed_imc_p2_away_from_two S v hv heq hfin with ⟨hXfin, hXeq⟩
    exact ⟨hXfin, fun hmem => absurd hmem h2, fun _ => hXeq⟩

/-- When the `v = (2)` offset vanishes (`e₂ = 0`), `supersingular_signed_imc_p2` gives
exact characteristic-ideal / localized-length equality `Correct2Exact` at ALL height-1
primes `v` of `Λ₂`, including `v = (2)`. -/
theorem supersingular_signed_imc_p2_exact {a : ℤ} (S : SignedSelmer2 a)
    (hKato_all :
      ∀ (v : Ideal Λ₂) [v.IsPrime], v.height = 1 →
        locLength v S.H1_quot = locLength v S.H2 ∧ locLength v S.H1_quot ≠ ⊤) :
    Correct2Exact S.X_dual S.col.L := by
  intro v _ hv
  rcases hKato_all v hv with ⟨heq, hfin⟩
  exact supersingular_signed_imc_p2_away_from_two S v hv heq hfin

/-- Explicit DVR valuation formula: over any DVR `R` (e.g. `R = (Λ₂)_v` at a height-1 prime
`v` of `Λ₂`) with uniformizer `ϖ`, if `0 → A → B → C → D → 0` is exact, `B ≃ₗ[R] R ⧸ (u · ϖ^k)`
via the signed Coleman isomorphism (so `v(L₂^{♯/♭}) = k`), and `length(A) + e = length(D)`
with `length(A) < ∞`, then `Module.length R C = k + e`. -/
theorem supersingular_signed_imc_p2_dvr_valuation
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A B C D : Type*}
    [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D]
    (pt : PoitouTateExact4 R A B C D)
    {u ϖ : R} (hu : IsUnit u) (hϖ : Irreducible ϖ) (k e : ℕ)
    (colIso : B ≃ₗ[R] R ⧸ Ideal.span ({u * ϖ ^ k} : Set R))
    (hKato : Module.length R A + (e : ℕ∞) = Module.length R D)
    (hfin : Module.length R A ≠ ⊤) :
    Module.length R C = (k : ℕ∞) + (e : ℕ∞) := by
  have hC := poitou_tate_length_eq_of_kato_offset_right pt e hKato hfin
  rw [hC, colIso.length_eq, length_quotient_span_unit_mul_pow_irreducible hu hϖ k]

/-! ### 4. Direct End-to-End `v = (2)` Bridge from Kato's Branch-Length Theorem -/

/-- Direct end-to-end `v = (2)` signed `μ`-invariant bridge:
Over any DVR `R` with uniformizer `2` (in particular `R = (Λ₂)_{(2)}`), combining
`kato_mu_equality_at_two` (with automatic finiteness `kato_H2_length_ne_top`), the 4-term
Poitou–Tate exact sequence `0 → H1ModZ → LocQuot → XDual → H2 → 0`, and the signed Coleman
isomorphism `LocQuot ≃ₗ[R] R ⧸ (L_loc)` unconditionally yields:
`μ(X^{♯/♭}(E/ℚ_∞)^∨) + (1 + v₂(Z.b)) = v₂(L_loc)`. -/
theorem supersingular_signed_imc_p2_from_kato_at_two
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod LocQuot XDual : Type*}
    [AddCommGroup H1PlusModZ] [AddCommGroup H1ModZ] [AddCommGroup H1RealMod]
    [AddCommGroup H2Plus] [AddCommGroup H2] [AddCommGroup H2RealMod]
    [AddCommGroup LocQuot] [AddCommGroup XDual]
    [Module R H1PlusModZ] [Module R H1ModZ] [Module R H1RealMod]
    [Module R H2Plus] [Module R H2] [Module R H2RealMod]
    [Module R LocQuot] [Module R XDual]
    (h2 : Irreducible (2 : R))
    (Zb : R) (hZb : Zb ≠ 0)
    (gen : Generates R (2 * Zb) H1PlusModZ H2Plus)
    (tc : RealComponentType)
    (eH1Real : H1RealMod ≃ₗ[R] (realTateModule R tc).H1Real)
    (eH2Real : H2RealMod ≃ₗ[R] (realTateModule R tc).H2Real)
    (seq : FiberExactSeq R H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod)
    (pt : PoitouTateExact4 R H1ModZ LocQuot XDual H2)
    (L_loc : R)
    (colIso : LocQuot ≃ₗ[R] R ⧸ Ideal.span ({L_loc} : Set R)) :
    muInvariant R XDual + (1 + IsDiscreteValuationRing.addVal R Zb) =
      IsDiscreteValuationRing.addVal R L_loc := by
  have hkato := kato_mu_equality_at_two h2 Zb hZb gen tc eH1Real eH2Real seq
  have hH2fin := kato_H2_length_ne_top h2 Zb gen tc eH2Real seq
  have hpt := poitou_tate_length_identity pt
  rw [hkato] at hpt
  have hcancel : Module.length R XDual + IsDiscreteValuationRing.addVal R (2 * Zb) =
      Module.length R LocQuot := by
    apply WithTop.add_right_cancel hH2fin
    calc (Module.length R XDual + IsDiscreteValuationRing.addVal R (2 * Zb)) + Module.length R H2
        = (IsDiscreteValuationRing.addVal R (2 * Zb) + Module.length R H2) +
            Module.length R XDual := by abel
      _ = Module.length R LocQuot + Module.length R H2 := hpt
  unfold muInvariant
  rw [← addVal_two_mul_eq_one_add h2 Zb, hcancel, colIso.length_eq,
    length_quotient_span_singleton L_loc]

/-- Normalized exact `v = (2)` `μ`-invariant equality: when the signed Coleman image of
`loc₂([Z])` absorbs the branch denominator `2 * Z.b` (`L_loc = (2 * Z.b) * L_norm`),
`supersingular_signed_imc_p2_from_kato_at_two` cancels `1 + v₂(Z.b)` to yield the exact
`2`-adic `μ`-invariant equality `μ(X^{♯/♭}(E/ℚ_∞)^∨) = v₂(L_norm)`. -/
theorem supersingular_signed_imc_p2_mu_exact_of_normalized
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod LocQuot XDual : Type*}
    [AddCommGroup H1PlusModZ] [AddCommGroup H1ModZ] [AddCommGroup H1RealMod]
    [AddCommGroup H2Plus] [AddCommGroup H2] [AddCommGroup H2RealMod]
    [AddCommGroup LocQuot] [AddCommGroup XDual]
    [Module R H1PlusModZ] [Module R H1ModZ] [Module R H1RealMod]
    [Module R H2Plus] [Module R H2] [Module R H2RealMod]
    [Module R LocQuot] [Module R XDual]
    (h2 : Irreducible (2 : R))
    (Zb : R) (hZb : Zb ≠ 0)
    (gen : Generates R (2 * Zb) H1PlusModZ H2Plus)
    (tc : RealComponentType)
    (eH1Real : H1RealMod ≃ₗ[R] (realTateModule R tc).H1Real)
    (eH2Real : H2RealMod ≃ₗ[R] (realTateModule R tc).H2Real)
    (seq : FiberExactSeq R H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod)
    (pt : PoitouTateExact4 R H1ModZ LocQuot XDual H2)
    (L_loc L_norm : R)
    (hL : L_loc = (2 * Zb) * L_norm)
    (colIso : LocQuot ≃ₗ[R] R ⧸ Ideal.span ({L_loc} : Set R)) :
    muInvariant R XDual = IsDiscreteValuationRing.addVal R L_norm := by
  have hmain := supersingular_signed_imc_p2_from_kato_at_two
    h2 Zb hZb gen tc eH1Real eH2Real seq pt L_loc colIso
  rw [hL, IsDiscreteValuationRing.addVal_mul, addVal_two_mul_eq_one_add h2 Zb,
    add_comm (1 + IsDiscreteValuationRing.addVal R Zb)] at hmain
  have hval_ne_top : 1 + IsDiscreteValuationRing.addVal R Zb ≠ ⊤ := by
    rw [← addVal_two_mul_eq_one_add h2 Zb, ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
    exact mul_ne_zero h2.ne_zero hZb
  exact WithTop.add_right_cancel hval_ne_top hmain

end IwasawaP2
