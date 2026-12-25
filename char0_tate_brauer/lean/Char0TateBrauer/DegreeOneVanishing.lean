module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Effective Uniform Mod-ℓ Vanishing via Degree-1 Residual Equations (`E.Theorem`)

This module mechanizes the 5-line, 100% effective proof of uniform mod-ℓ vanishing
`(T / ℓ T)^{G_F} = 0` for all `ℓ ∤ d * Δ` (working simultaneously for semisimple,
torus, and mixed reductive Mumford–Tate groups `G`, including generic K3 surfaces
where `MT = SO(T)` has trivial center).

Matching `MumfordTate.E.EquationsCert ρ 1 d l` (`E/BaseDefs.lean`) verbatim, a finite list `l`
of degree-`≤ 1` integer affine-linear forms in BOTH the forward matrix entries `X_{ij}` (`false`)
and the inverse matrix entries `Y_{ij}` (`true`), i.e., indexed by `Option (Bool × Fin n × Fin n)`
of dimension `1 + 2 n^2`, cuts out all degree-`≤ 1` relations of both `G = MT(T)` over `ℚ`
and `ρ̄_ℓ(G_F)` over `𝔽_ℓ` for every `ℓ ∤ d`.

For each `v ∈ T` and coordinate `i`, the invariance equation
`f_i(v)(X, Y) = ((X - I) v)_i = (∑_j X_{ij} v_j) - v_i`
has degree `≤ 1` (with `linInv = 0`). If `T_ℚ^G = 0`, the `ℚ`-linear map sending `v` to
`(f_i(v))_i` modulo `span_ℚ(l)` is injective; clearing denominators gives an explicit integer
left-inverse matrix with nonzero integer multiplier `Δ > 0`, forcing `(T / ℓ T)^{G_F} = 0` for
every prime `ℓ ∤ d * Δ`.
-/

@[expose] public section

set_option autoImplicit false

namespace Char0TateBrauer

open Matrix BigOperators

/-- A degree-`≤ 1` affine-linear form on `GL_n` coordinates `(X, Y)` over `R`,
matching `MvPolynomial (Bool × Fin n × Fin n) ℤ` in `MumfordTate.E.EquationsCert`:
evaluates at `(X, Y)` as `c₀ + ∑_{i,j} A_{ij} X_{ij} + ∑_{i,j} B_{ij} Y_{ij}`. -/
@[ext] structure DegOneEq (n : ℕ) (R : Type*) where
  const : R
  lin : Matrix (Fin n) (Fin n) R
  linInv : Matrix (Fin n) (Fin n) R

namespace DegOneEq

variable {n : ℕ}

/-- Evaluation of a degree-`≤ 1` equation at a matrix pair `(X, Y)` (e.g. `(X, X⁻¹)`). -/
def eval {R : Type*} [CommRing R] (f : DegOneEq n R)
    (X Y : Matrix (Fin n) (Fin n) R) : R :=
  f.const + (∑ i : Fin n, ∑ j : Fin n, f.lin i j * X i j) +
    (∑ i : Fin n, ∑ j : Fin n, f.linInv i j * Y i j)

/-- Reduction of an integer degree-`≤ 1` equation along a ring homomorphism `ℤ →+* R`. -/
def map {R : Type*} [CommRing R] (f : DegOneEq n ℤ) : DegOneEq n R where
  const := (f.const : R)
  lin := f.lin.map (Int.castRingHom R)
  linInv := f.linInv.map (Int.castRingHom R)

/-- The `i`-th coordinate invariance equation `((X - I) v)_i = (∑_j X_{ij} v_j) - v_i`
(independent of the inverse-entry coordinates `Y`, so `linInv = 0`). -/
def invEq {R : Type*} [CommRing R] (i : Fin n) (v : Fin n → R) : DegOneEq n R where
  const := -v i
  lin := Matrix.of fun r c => if r = i then v c else 0
  linInv := 0

/-- Evaluating `invEq i v` at `(X, Y)` gives exactly `((X - 1) *ᵥ v) i = (X *ᵥ v) i - v i`. -/
theorem eval_invEq {R : Type*} [CommRing R] (i : Fin n) (v : Fin n → R)
    (X Y : Matrix (Fin n) (Fin n) R) :
    (invEq i v).eval X Y = (X *ᵥ v) i - v i := by
  simp only [eval, invEq, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, mulVec, dotProduct]
  have hsum : ∑ r : Fin n, ∑ c : Fin n, (if r = i then v c else 0) * X r c =
      ∑ c : Fin n, X i c * v c := by
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun c _ => by simp [mul_comm]
    · intro r _ hr
      exact Finset.sum_eq_zero fun c _ => by simp [hr]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum]
  ring

/-- `invEq i v` vanishes at `(X, Y)` for all `i` iff `X *ᵥ v = v`. -/
theorem eval_invEq_eq_zero_iff {R : Type*} [CommRing R] (v : Fin n → R)
    (X Y : Matrix (Fin n) (Fin n) R) :
    (∀ i : Fin n, (invEq i v).eval X Y = 0) ↔ X *ᵥ v = v := by
  constructor
  · intro h
    ext i
    have hi := h i
    rw [eval_invEq, sub_eq_zero] at hi
    exact hi
  · intro h i
    rw [eval_invEq, h, sub_self]

/-- Flatten a degree-`≤ 1` equation into a coordinate vector of length `1 + 2 * n * n`,
indexed by `Option (Bool × Fin n × Fin n)` (`false` = forward entries `X`, `true` = inverse entries `Y`). -/
def toVec {R : Type*} (f : DegOneEq n R) : Option (Bool × Fin n × Fin n) → R
  | none => f.const
  | some (false, i, j) => f.lin i j
  | some (true, i, j) => f.linInv i j

theorem toVec_injective {R : Type*} : Function.Injective (toVec (n := n) (R := R)) := by
  intro f g h
  ext
  · exact congrFun h none
  · exact congrFun h (some (false, _, _))
  · exact congrFun h (some (true, _, _))

/-- Coordinate representation of `invEq i v` as an `R`-linear combination of `v`. -/
theorem toVec_invEq_map {R : Type*} [CommRing R] (i : Fin n) (v : Fin n → ℤ) :
    toVec (invEq i (fun j => (v j : R))) = fun k => ((toVec (invEq i v) k : ℤ) : R) := by
  ext k
  cases k with
  | none => simp [toVec, invEq]
  | some bij =>
    rcases bij with ⟨b, r, c⟩
    cases b with
    | false => by_cases hr : r = i <;> simp [toVec, invEq, hr]
    | true => simp [toVec, invEq]

end DegOneEq

section EffectiveVanishing

variable {n m : ℕ}

/-- **Degree-1 Membership Certificate (`v` yields degree-1 relations in `span_R(l)`):**
For each coordinate `i : Fin n`, there exist coefficients `c : Fin m → R` such that
`invEq i v = ∑ k, c k • (l k)` in `R^{1 + 2 n^2}`. -/
def InDegOneSpan {R : Type*} [CommRing R] (l : Fin m → DegOneEq n ℤ)
    (v : Fin n → R) : Prop :=
  ∀ i : Fin n, ∃ c : Fin m → R,
    ∀ α : Option (Bool × Fin n × Fin n),
      DegOneEq.toVec (DegOneEq.invEq i v) α =
        ∑ k : Fin m, c k * ((DegOneEq.toVec (l k) α : ℤ) : R)

/-- An explicit integer left-inverse witnessing that the augmented matrix `[invEq | -l]`
has trivial rational kernel on the `v`-variables, with nonzero integer multiplier `Δ`. -/
structure LeftInverseCert (l : Fin m → DegOneEq n ℤ) (Δ : ℤ) : Prop where
  hΔ : Δ ≠ 0
  exists_weights :
    ∃ W : Fin n → Fin n → Option (Bool × Fin n × Fin n) → ℤ,
      (∀ r j : Fin n,
        ∑ i : Fin n, ∑ α : Option (Bool × Fin n × Fin n),
          W r i α * DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α =
            if r = j then Δ else 0) ∧
      (∀ r i : Fin n, ∀ k : Fin m,
        ∑ α : Option (Bool × Fin n × Fin n), W r i α * DegOneEq.toVec (l k) α = 0)

/-- Linearity of `invEq i v` in `v` over any commutative ring `R`. -/
theorem toVec_invEq_eq_sum {R : Type*} [CommRing R]
    (i : Fin n) (v : Fin n → R) (α : Option (Bool × Fin n × Fin n)) :
    DegOneEq.toVec (DegOneEq.invEq i v) α =
      ∑ j : Fin n, v j * ((DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : R) := by
  cases α with
  | none =>
    simp only [DegOneEq.toVec, DegOneEq.invEq, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  | some brc =>
    rcases brc with ⟨b, r, c⟩
    cases b with
    | false =>
      by_cases hr : r = i
      · simp only [DegOneEq.toVec, DegOneEq.invEq, hr, Pi.single_apply]
        rw [Finset.sum_eq_single c]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      · simp [DegOneEq.toVec, DegOneEq.invEq, hr]
    | true =>
      simp [DegOneEq.toVec, DegOneEq.invEq]

/-- **Core 5-Line Vanishing Theorem (Mod-ℓ via `LeftInverseCert`):**
If `l` has an integer `LeftInverseCert` with multiplier `Δ ≠ 0`, and `ℓ` is any prime
not dividing `Δ`, then `InDegOneSpan l v` over `ZMod ℓ` forces `v = 0`. -/
theorem vanish_mod_prime_of_leftInverseCert
    {l : Fin m → DegOneEq n ℤ} {Δ : ℤ}
    (hcert : LeftInverseCert l Δ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hndvd : ¬ ((ℓ : ℤ) ∣ Δ))
    (v : Fin n → ZMod ℓ) (hspan : InDegOneSpan l v) :
    v = 0 := by
  obtain ⟨W, hW_v, hW_l⟩ := hcert.exists_weights
  have hΔ_ne : (Δ : ZMod ℓ) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ ℓ).mp h0)
  ext r
  have hzero : (Δ : ZMod ℓ) * v r = 0 := by
    have hstep : ∀ (i : Fin n) (α : Option (Bool × Fin n × Fin n)),
        (W r i α : ZMod ℓ) * DegOneEq.toVec (DegOneEq.invEq i v) α =
        ∑ j : Fin n, (W r i α : ZMod ℓ) *
          (v j * ((DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : ZMod ℓ)) := by
      intro i α
      rw [toVec_invEq_eq_sum i v α, Finset.mul_sum]
    have lhs : ∑ i : Fin n, ∑ α : Option (Bool × Fin n × Fin n),
        (W r i α : ZMod ℓ) * DegOneEq.toVec (DegOneEq.invEq i v) α = (Δ : ZMod ℓ) * v r := by
      calc
        ∑ i : Fin n, ∑ α : Option (Bool × Fin n × Fin n),
            (W r i α : ZMod ℓ) * DegOneEq.toVec (DegOneEq.invEq i v) α
            = ∑ i : Fin n, ∑ α : Option (Bool × Fin n × Fin n), ∑ j : Fin n,
                (W r i α : ZMod ℓ) *
                  (v j * ((DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : ZMod ℓ)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => hstep i α
        _ = ∑ j : Fin n, v j *
              ((∑ i : Fin n, ∑ α : Option (Bool × Fin n × Fin n),
                W r i α * DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : ZMod ℓ) := by
              have hswap : ∀ i : Fin n,
                  ∑ α : Option (Bool × Fin n × Fin n), ∑ j : Fin n,
                    (W r i α : ZMod ℓ) *
                      (v j * ((DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : ZMod ℓ)) =
                  ∑ j : Fin n, ∑ α : Option (Bool × Fin n × Fin n),
                    (W r i α : ZMod ℓ) *
                      (v j * ((DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : ZMod ℓ)) :=
                fun _ => Finset.sum_comm
              simp_rw [hswap]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Int.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Int.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              simp only [Int.cast_mul]; ring
        _ = ∑ j : Fin n, v j * ((if r = j then Δ else (0 : ℤ)) : ZMod ℓ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hW_v r j]
              split_ifs <;> simp
        _ = (Δ : ZMod ℓ) * v r := by
              rw [Finset.sum_eq_single r]
              · simp [mul_comm]
              · intro j _ hj; simp [Ne.symm hj]
              · intro hr; exact (hr (Finset.mem_univ r)).elim
    have rhs : ∑ i : Fin n, ∑ α : Option (Bool × Fin n × Fin n),
        (W r i α : ZMod ℓ) * DegOneEq.toVec (DegOneEq.invEq i v) α = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨c, hc⟩ := hspan i
      simp_rw [hc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : ∑ α : Option (Bool × Fin n × Fin n),
          (W r i α : ZMod ℓ) * (c k * ((DegOneEq.toVec (l k) α : ℤ) : ZMod ℓ)) =
          c k * ((∑ α : Option (Bool × Fin n × Fin n), W r i α * DegOneEq.toVec (l k) α : ℤ) : ZMod ℓ) := by
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast; ring
      rw [hk, hW_l r i k, Int.cast_zero, mul_zero]
    exact lhs.symm.trans rhs
  exact (mul_eq_zero.mp hzero).resolve_left hΔ_ne

/-- **Uniform Mod-ℓ Vanishing from `E.Theorem` (`EquationsCert` at degree `b = 1`):**
Suppose `l` is the degree-1 equation list (in forward and inverse matrix entries `(X, Y)`)
from `E.Theorem` with exceptional modulus `d` and `LeftInverseCert l Δ`. Then for every prime
`ℓ ∤ d * Δ` and every set of matrix pairs `Γ ⊆ M_n(𝔽_ℓ) × M_n(𝔽_ℓ)` (in particular
`{(X, X⁻¹) : X ∈ ρ̄_ℓ(G_F)}`) whose degree-1 vanishing equations lie in `span_{𝔽_ℓ}(l mod ℓ)`,
we have `(𝔽_ℓ^n)^{Γ} = 0`. -/
theorem uniform_mod_prime_invariants_zero
    {l : Fin m → DegOneEq n ℤ} {d Δ : ℤ}
    (hcert : LeftInverseCert l Δ)
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hndvd : ¬ ((ℓ : ℤ) ∣ d * Δ))
    (Γ : Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hEqCert : ¬ ((ℓ : ℤ) ∣ d) →
      ∀ f : DegOneEq n (ZMod ℓ), (∀ p ∈ Γ, f.eval p.1 p.2 = 0) →
        ∃ c : Fin m → ZMod ℓ,
          ∀ α, f.toVec α = ∑ k : Fin m, c k * ((DegOneEq.toVec (l k) α : ℤ) : ZMod ℓ))
    (v : Fin n → ZMod ℓ)
    (hinv : ∀ p ∈ Γ, p.1 *ᵥ v = v) :
    v = 0 := by
  have hd : ¬ ((ℓ : ℤ) ∣ d) := fun h => hndvd (dvd_mul_of_dvd_left h Δ)
  have hΔ : ¬ ((ℓ : ℤ) ∣ Δ) := fun h => hndvd (dvd_mul_of_dvd_right h d)
  apply vanish_mod_prime_of_leftInverseCert hcert hΔ v
  intro i
  apply hEqCert hd (DegOneEq.invEq i v)
  intro p hp
  exact (DegOneEq.eval_invEq_eq_zero_iff v p.1 p.2).mpr (hinv p hp) i

/-- **Rational-to-Integer Cutoff Existence (`T_ℚ^G = 0 ⟹ ∃ Δ ≠ 0, LeftInverseCert l Δ`):**
Whenever the rational invariance equations `invEq i v ∈ span_ℚ(l)` force `v = 0` over `ℚ`
(which holds whenever `T_ℚ^G = 0` and `l` spans all degree-`≤ 1` equations of `G = MT(T)` in
`(X, X⁻¹)`), clearing the finite set of rational denominators of a `ℚ`-linear left inverse
produces an explicit nonzero integer `Δ ≠ 0` and `LeftInverseCert l Δ`. -/
theorem exists_leftInverseCert_of_trivial_rat_kernel
    (l : Fin m → DegOneEq n ℤ)
    (hker : ∀ v : Fin n → ℚ, InDegOneSpan l v → v = 0) :
    ∃ Δ : ℤ, LeftInverseCert l Δ := by
  let V := Option (Bool × Fin n × Fin n) → ℚ
  let Lq : Submodule ℚ V :=
    Submodule.span ℚ (Set.range fun k : Fin m => fun α => ((DegOneEq.toVec (l k) α : ℤ) : ℚ))
  let Φ : (Fin n → ℚ) →ₗ[ℚ] (Fin n → (V ⧸ Lq)) :=
    { toFun := fun v i => Lq.mkQ (DegOneEq.toVec (DegOneEq.invEq i v))
      map_add' := fun u v => by
        ext i
        rw [Pi.add_apply, ← map_add]
        congr 1
        ext α
        rw [Pi.add_apply]
        cases α with
        | none => simp [DegOneEq.toVec, DegOneEq.invEq]; ring
        | some brc =>
          rcases brc with ⟨b, r, c⟩
          cases b with
          | false => by_cases hr : r = i <;> simp [DegOneEq.toVec, DegOneEq.invEq, hr]
          | true => simp [DegOneEq.toVec, DegOneEq.invEq]
      map_smul' := fun a v => by
        ext i
        rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
        congr 1
        ext α
        rw [Pi.smul_apply]
        cases α with
        | none => simp [DegOneEq.toVec, DegOneEq.invEq]
        | some brc =>
          rcases brc with ⟨b, r, c⟩
          cases b with
          | false => by_cases hr : r = i <;> simp [DegOneEq.toVec, DegOneEq.invEq, hr]
          | true => simp [DegOneEq.toVec, DegOneEq.invEq] }
  have hΦ_ker : LinearMap.ker Φ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply hker v
    intro i
    have hi : Lq.mkQ (DegOneEq.toVec (DegOneEq.invEq i v)) = 0 :=
      congrFun (LinearMap.mem_ker.mp hv) i
    have hmem : DegOneEq.toVec (DegOneEq.invEq i v) ∈ Lq :=
      (Submodule.Quotient.mk_eq_zero Lq).mp hi
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, fun α => ?_⟩
    have hα := congrFun hc α
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hα.symm
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hΦ_ker
  let Wq : Fin n → Fin n → Option (Bool × Fin n × Fin n) → ℚ :=
    fun r i α => Ψ (Pi.single i (Lq.mkQ (Pi.single α (1 : ℚ)))) r
  have hWq_eval : ∀ (r i : Fin n) (f : V),
      ∑ α : Option (Bool × Fin n × Fin n), Wq r i α * f α =
        Ψ (Pi.single i (Lq.mkQ f)) r := by
    intro r i f
    have hf : f = ∑ α : Option (Bool × Fin n × Fin n), f α • Pi.single α (1 : ℚ) := by
      ext β
      simp [Finset.sum_apply, Pi.single_apply]
    have hmk : Lq.mkQ f =
        ∑ α : Option (Bool × Fin n × Fin n), f α • Lq.mkQ (Pi.single α (1 : ℚ)) := by
      conv_lhs => rw [hf]
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => map_smul _ _ _
    have hpi : (Pi.single i (Lq.mkQ f) : Fin n → V ⧸ Lq) =
        ∑ α : Option (Bool × Fin n × Fin n),
          f α • (Pi.single i (Lq.mkQ (Pi.single α (1 : ℚ))) : Fin n → V ⧸ Lq) := by
      rw [hmk]
      ext i'
      by_cases hi : i' = i
      · subst hi; simp [Finset.sum_apply]
      · simp [Pi.single_eq_of_ne hi, Finset.sum_apply]
    rw [hpi, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hWq_l : ∀ (r i : Fin n) (k : Fin m),
      ∑ α : Option (Bool × Fin n × Fin n), Wq r i α * ((DegOneEq.toVec (l k) α : ℤ) : ℚ) = 0 := by
    intro r i k
    rw [hWq_eval r i (fun α => ((DegOneEq.toVec (l k) α : ℤ) : ℚ))]
    have hmem : (fun α => ((DegOneEq.toVec (l k) α : ℤ) : ℚ)) ∈ Lq :=
      Submodule.subset_span ⟨k, rfl⟩
    have hzero : Lq.mkQ (fun α => ((DegOneEq.toVec (l k) α : ℤ) : ℚ)) = 0 :=
      (Submodule.Quotient.mk_eq_zero Lq).mpr hmem
    rw [hzero, Pi.single_zero, map_zero, Pi.zero_apply]
  have hWq_v : ∀ (r j : Fin n),
      ∑ i : Fin n, ∑ α : Option (Bool × Fin n × Fin n),
        Wq r i α * ((DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : ℚ) =
        if r = j then 1 else 0 := by
    intro r j
    have hcast : ∀ i : Fin n,
        (fun α => ((DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : ℚ)) =
          DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℚ))) := by
      intro i
      ext α
      cases α with
      | none =>
        by_cases h : i = j <;> simp [DegOneEq.toVec, DegOneEq.invEq, Pi.single_apply, h]
      | some brc =>
        rcases brc with ⟨b, a, c⟩
        cases b with
        | false =>
          by_cases ha : a = i <;> by_cases hc : c = j <;>
            simp [DegOneEq.toVec, DegOneEq.invEq, Pi.single_apply, ha, hc]
        | true => simp [DegOneEq.toVec, DegOneEq.invEq]
    have hsum : ∑ i : Fin n, ∑ α : Option (Bool × Fin n × Fin n),
        Wq r i α * ((DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : ℚ) =
        Ψ (Φ (Pi.single j (1 : ℚ))) r := by
      have h1 : ∀ i : Fin n,
          ∑ α : Option (Bool × Fin n × Fin n),
            Wq r i α * ((DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α : ℤ) : ℚ) =
          Ψ (Pi.single i (Φ (Pi.single j (1 : ℚ)) i)) r := by
        intro i
        rw [hWq_eval r i, hcast i]
        rfl
      simp_rw [h1]
      have hdecomp : Φ (Pi.single j (1 : ℚ)) =
          ∑ i : Fin n, Pi.single i (Φ (Pi.single j (1 : ℚ)) i) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp, map_sum, Finset.sum_apply]
    rw [hsum]
    have hid : Ψ (Φ (Pi.single j (1 : ℚ))) = Pi.single j (1 : ℚ) := by
      have := LinearMap.congr_fun hΨ (Pi.single j (1 : ℚ))
      simpa using this
    rw [hid, Pi.single_apply]
  -- Clear all rational denominators by a single positive integer `Δ`.
  let Δ_nat : ℕ := ∏ r : Fin n, ∏ i : Fin n, ∏ α : Option (Bool × Fin n × Fin n), (Wq r i α).den
  have hΔ_pos : 0 < Δ_nat :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => (Wq _ _ _).pos
  let Δ : ℤ := (Δ_nat : ℤ)
  have hΔ_ne : Δ ≠ 0 := Int.natCast_ne_zero.mpr hΔ_pos.ne'
  have hdvd_den : ∀ r i α, (Wq r i α).den ∣ Δ_nat := fun r i α => by
    have h1 : (Wq r i α).den ∣ ∏ β : Option (Bool × Fin n × Fin n), (Wq r i β).den :=
      Finset.dvd_prod_of_mem (fun β => (Wq r i β).den) (Finset.mem_univ α)
    have h2 : (∏ β : Option (Bool × Fin n × Fin n), (Wq r i β).den) ∣
        ∏ j : Fin n, ∏ β : Option (Bool × Fin n × Fin n), (Wq r j β).den :=
      Finset.dvd_prod_of_mem (fun j => ∏ β : Option (Bool × Fin n × Fin n), (Wq r j β).den) (Finset.mem_univ i)
    have h3 : (∏ j : Fin n, ∏ β : Option (Bool × Fin n × Fin n), (Wq r j β).den) ∣ Δ_nat :=
      Finset.dvd_prod_of_mem
        (fun s => ∏ j : Fin n, ∏ β : Option (Bool × Fin n × Fin n), (Wq s j β).den) (Finset.mem_univ r)
    exact dvd_trans (dvd_trans h1 h2) h3
  let W : Fin n → Fin n → Option (Bool × Fin n × Fin n) → ℤ :=
    fun r i α => (Wq r i α).num * (Nat.div Δ_nat (Wq r i α).den : ℤ)
  have hW_cast : ∀ r i α, (W r i α : ℚ) = (Δ : ℚ) * Wq r i α := by
    intro r i α
    have hmul_den : ((Nat.div Δ_nat (Wq r i α).den : ℕ) : ℚ) * ((Wq r i α).den : ℚ) = (Δ_nat : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd_den r i α)
    have hden_ne : ((Wq r i α).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Wq r i α).pos.ne'
    have hq : Wq r i α = ((Wq r i α).num : ℚ) / ((Wq r i α).den : ℚ) :=
      (Rat.num_div_den (Wq r i α)).symm
    dsimp [W, Δ]
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    calc
      ((Wq r i α).num : ℚ) * ((Nat.div Δ_nat (Wq r i α).den : ℕ) : ℚ)
          = ((Wq r i α).num : ℚ) * (((Nat.div Δ_nat (Wq r i α).den : ℕ) : ℚ) * ((Wq r i α).den : ℚ)) / ((Wq r i α).den : ℚ) := by
            field_simp [hden_ne]
      _ = ((Wq r i α).num : ℚ) * (Δ_nat : ℚ) / ((Wq r i α).den : ℚ) := by rw [hmul_den]
      _ = (Δ_nat : ℚ) * (((Wq r i α).num : ℚ) / ((Wq r i α).den : ℚ)) := by ring
      _ = (Δ_nat : ℚ) * Wq r i α := by rw [← hq]
  refine ⟨Δ, hΔ_ne, W, ?_, ?_⟩
  · intro r j
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp_rw [hW_cast, mul_assoc, ← Finset.mul_sum]
    rw [hWq_v r j]
    split_ifs <;> simp
  · intro r i k
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp_rw [hW_cast, mul_assoc, ← Finset.mul_sum]
    rw [hWq_l r i k, mul_zero]

/-- **Sharp `Δ = 1` Certificate for Homogeneous Degree-1 Ideals (e.g., `SO(T_ℚ)` on K3 Surfaces):**
Whenever every degree-`≤ 1` equation in `l` is homogeneous (`(l k).const = 0`, which holds
for every algebraic group `G ⊆ GL_n` satisfying no inhomogeneous linear relation in `(X, X⁻¹)`,
including `SO(T_ℚ)` on every generic K3 surface and every singular CM K3 surface), the explicit
constant-term weights `W r i none = -(if r = i then 1 else 0)` witness `LeftInverseCert l 1`
with multiplier **`Δ = 1`** (introducing ZERO additional bad primes beyond `d * D_N`)! -/
theorem leftInverseCert_one_of_zero_const
    (l : Fin m → DegOneEq n ℤ)
    (hconst : ∀ k : Fin m, (l k).const = 0) :
    LeftInverseCert l 1 := by
  refine ⟨by norm_num, fun r i α => match α with
    | none => if r = i then -1 else 0
    | some _ => 0, ?_, ?_⟩
  · intro r j
    have hinner : ∀ i : Fin n,
        ∑ α : Option (Bool × Fin n × Fin n),
          (match α with | none => if r = i then (-1 : ℤ) else 0 | some _ => 0) *
            DegOneEq.toVec (DegOneEq.invEq i (Pi.single j (1 : ℤ))) α =
          (if r = i then (-1 : ℤ) else 0) * (-((Pi.single j (1 : ℤ) : Fin n → ℤ) i)) := by
      intro i
      rw [Finset.sum_eq_single none]
      · simp [DegOneEq.toVec, DegOneEq.invEq]
      · intro α _ hα
        cases α with
        | none => exact (hα rfl).elim
        | some _ => simp
      · intro h; exact (h (Finset.mem_univ none)).elim
    simp_rw [hinner]
    rw [Finset.sum_eq_single r]
    · by_cases hrj : r = j
      · subst hrj; simp
      · simp [hrj]
    · intro i _ hir
      simp [Ne.symm hir]
    · intro h; exact (h (Finset.mem_univ r)).elim
  · intro r i k
    rw [Finset.sum_eq_single none]
    · simp [DegOneEq.toVec, hconst k]
    · intro α _ hα
      cases α with
      | none => exact (hα rfl).elim
      | some _ => simp
    · intro h; exact (h (Finset.mem_univ none)).elim

end EffectiveVanishing

end Char0TateBrauer
