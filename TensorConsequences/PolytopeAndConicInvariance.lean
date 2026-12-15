/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Complete Decidability of Convex Polytope & 2D Conic Invariance, Trapping, and Escape

Assuming `Alpoge.SkolemPositivity` (`Deicyde/alpoge-dec14`,
`Arithmetic/project-03/src/Statements/SkolemPositivity.lean`) and `Alpoge.SkolemProblem`
(`SkolemProblem.lean`), this module establishes:

1. **Part 1 — Computable Squarefree-LCM Recurrence Difference & Simple Recurrence Dominance**:
   - Computable (`Primrec`) rational polynomial arithmetic, Euclidean division, and monic GCD over `ℚ[X]`
     represented via `List RatCode`.
   - Given two simple integer linear recurrences `(c₁, u₁)` and `(c₂, u₂)` (`IsSimpleList`),
     computably constructs `squarefreeLcmDiff` corresponding to the monic integer polynomial
     `Q = P₁ * (P₂ / gcd_ℚ(P₁, P₂))` (via Gauss's lemma), which is `Separable`, has nonzero
     constant term, and annihilates `v_k - u_k` even when `P₁` and `P₂` share roots.
   - Deduces `simpleRecurrence_dominance_decidable` and
     `simpleRecurrence_ultimate_dominance_decidable` from `positivitySimple` and
     `ultimatePositivitySimple` (plus `recSeqList` corollaries).

2. **Part 2 — Convex Polytope Invariance, Ultimate Trapping, Escape & Explicit Trapping Time**:
   - For any `M : Matrix (Fin n) (Fin n) ℚ` with `M.charpoly.Separable` and `M.det ≠ 0`,
     initial point `x : Fin n → ℚ`, and rational polytope
     `𝒫 = {y | ∀ i : Fin r, b i ≤ ∑ j, A i j * y j}`:
     - Clears denominators to `(q • M)` and `(q • x)` so
       `b i ≤ ⟨A i, M^k x⟩ ↔ b'_i * q^(k+1) ≤ ⟨A'_i, (qM)^k x'⟩`.
     - Applies Part 1 to each facet `i : Fin r` (preserving `IsSimpleList` even when `q` is an
       eigenvalue of `q • M`) and takes the finite conjunction over `Fin r`.
     - Proves `Computable` decidability of:
       - `polytopeInvariance_decidable` (`∀ k, M^k *ᵥ x ∈ 𝒫`)
       - `polytopeUltimateTrapping_decidable` (`∀ᶠ k in Filter.atTop, M^k *ᵥ x ∈ 𝒫`)
       - `polytopeEscape_decidable` (`∃ k, M^k *ᵥ x ∉ 𝒫`)
       - `polytopeInfiniteEscape_decidable` (`{k | M^k *ᵥ x ∉ 𝒫}.Infinite`)
     - Deduces `polytope_explicit_trapping_time` from `Alpoge.SkolemProblem.positivity_explicit`.

3. **Part 3 — Unrestricted 2D Conic / Ellipsoid Invariance & Trapping (Jordan Blocks Allowed)**:
   - For ANY `M : Matrix (Fin 2) (Fin 2) ℚ` with `M.det ≠ 0` (no `Separable` hypothesis!),
     constructs the `3 × 3` symmetric-square matrix `sym2Matrix M` acting on
     `quadLift y = ![y 0 ^ 2, y 0 * y 1, y 1 ^ 2]`, proving `(sym2Matrix M).det = (M.det) ^ 3 ≠ 0`
     and `(sym2Matrix M) ^ k *ᵥ quadLift x = quadLift (M ^ k *ᵥ x)`.
   - For any centered quadratic form `q(y) = c₀ y₀² + c₁ y₀ y₁ + c₂ y₁² + c₃`, proves that
     after denominator clearing, `k ↦ D^(2k+3) * q(M^k x)` satisfies the degree-4 recurrence
     `charpoly (sym2Matrix (D • M)) * (X - D²)` of order `4 ≤ 5` with nonzero constant term.
   - Invokes `Alpoge.SkolemPositivity.PositivityOrderFive` directly to prove
     `conic2D_invariance_decidable` and `conic2D_ultimate_trapping_decidable`.
-/

@[expose] public section

namespace TensorConsequences.PolytopeAndConicInvariance

/-! ## 0. Verbatim `Alpoge` Interfaces (`SkolemPositivity.lean` & `SkolemProblem.lean`) -/

namespace Alpoge

namespace SkolemPositivity

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField Polynomial

def expPolySum {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

def IsRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

def IsClassForm (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum β Q m

def IsRecList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def dominantModulus {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

def dominantIndices {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus β

def dominantPart {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m).re

def dominantDegree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices β).sup fun i => (Q i).natDegree

def dominantLead {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).coeff (dominantDegree β Q) * β i ^ m).re

def dominantCount {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices β, ((Q i).natDegree + 1)

def IsStableClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m

def IsOscillatingClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead β Q m < 0

def IsCriticalClass (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m =
      dominantModulus β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def IsTameClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass β Q ∨ IsOscillatingClass β Q ∨ dominantCount β Q ≤ 5 ∨ dominantCount β Q = 7 ∨
    (dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q)

def ClassesSatisfy (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassForm u (skolemPeriod k) r β Q → 0 < s → P s β Q

def ClassFormExists : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q

def ClassFormCount : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

def SignThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (skolemPeriod k * m + r) : ℝ) * dominantPart β Q m m

def SignThresholdEffective : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ SignThresholdWith N

def ClassDichotomyWith (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod k * m + r) < 0)

def ClassDichotomyEffective (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ ClassDichotomyWith P N N'

def PositivityDecisionOn (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList a init →
    ClassesSatisfy P a.length (listRecurrence a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

def UltimatePositivityDecisionOn (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList a init →
    ClassesSatisfy P a.length (listRecurrence a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

def PositivityStableOrOscillating : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q)

def PositivitySimpleDominant : Prop :=
  PositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0) ∧
    UltimatePositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0)

def PositivityTame : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsTameClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsTameClass β Q)

def PositivityOrderFive : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, IsRecList a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

end Arithmetic.Roth.Positivity

end

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

def simpleListDominant : Prop :=
    ∀ a init : List ℤ, IsSimpleList a init → IsRecList a init ∧
      ClassesSatisfy (fun _ β Q => dominantDegree β Q = 0) a.length (listRecurrence a init)

def positivitySimple : Prop :=
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

def ultimatePositivitySimple : Prop :=
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)

end Arithmetic.Roth.Positivity

end

def Statement : Prop :=
  Arithmetic.Roth.Positivity.ClassFormExists ∧
  Arithmetic.Roth.Positivity.ClassFormCount ∧
  Arithmetic.Roth.Positivity.SignThresholdEffective ∧
  Arithmetic.Roth.Positivity.PositivityStableOrOscillating ∧
  Arithmetic.Roth.Positivity.PositivityTame ∧
  Arithmetic.Roth.Positivity.PositivitySimpleDominant ∧
  Arithmetic.Roth.Positivity.PositivityOrderFive ∧
  Arithmetic.Roth.Positivity.simpleListDominant ∧
  Arithmetic.Roth.Positivity.positivitySimple ∧
  Arithmetic.Roth.Positivity.ultimatePositivitySimple

end SkolemPositivity

namespace SkolemProblem

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.Roth.Subspace

def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def SkolemDecidable : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0

def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    recSeqList p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ progression ∈ (Z p).2, progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2

end Arithmetic.Roth.Subspace

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField Polynomial

def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField Polynomial

def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

end Arithmetic.Roth.Subspace

end

namespace Arithmetic.Roth.Subspace

def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

def skolemBound_explicit : Prop := SkolemBound skolemExplicit

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def computable_skolemExplicit : Prop := Computable₂ skolemExplicit

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def skolemZerosPeriodic_explicit : Prop := SkolemZerosPeriodic skolemPeriod skolemExplicit

end Arithmetic.Roth.Subspace

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

end Arithmetic.Roth.Subspace

end

namespace Arithmetic.Roth.Subspace

def positivityDecision : Prop :=
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

open AbcStatement (tower)

def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

def positivity_explicit : Prop := PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit

end Arithmetic.Roth.Subspace

def Statement : Prop :=
  Arithmetic.Roth.Subspace.SkolemDecidable ∧
  Arithmetic.Roth.Subspace.SkolemZeroSet ∧
  Arithmetic.Roth.Subspace.skolemBound_explicit ∧
  Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
  Arithmetic.Roth.Subspace.positivityDecision ∧
  Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
  Arithmetic.Roth.Subspace.positivity_explicit

end SkolemProblem

end Alpoge

open Alpoge.SkolemPositivity.Arithmetic.Roth.Subspace
open Alpoge.SkolemPositivity.Arithmetic.Roth.Positivity
open scoped Matrix

/-! ## 1. Primitive Recursive Toolkit (`ℤ`, `List`, `RatCode`, `ℚ[X]`) -/

section PrimrecToolkit

section IntAndListPrimrec

private def natPosPart (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 0

private def natNegPart (n : ℕ) : ℕ :=
  if n % 2 = 0 then 0 else n / 2 + 1

private def natEncodeDiff (p q : ℕ) : ℕ :=
  if q ≤ p then 2 * (p - q) else 2 * (q - p - 1) + 1

private lemma natPosPart_primrec : Primrec natPosPart :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_div.comp .id (Primrec.const 2)) (Primrec.const 0)

private lemma natNegPart_primrec : Primrec natNegPart :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const 0) (Primrec.succ.comp (Primrec.nat_div.comp .id (Primrec.const 2)))

private lemma natEncodeDiff_primrec : Primrec₂ natEncodeDiff :=
  Primrec.to₂ <|
    Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (Primrec.succ.comp <| Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.pred.comp <| Primrec.nat_sub.comp Primrec.snd Primrec.fst))

private lemma ofNat_int_eq (n : ℕ) :
    Denumerable.ofNat ℤ n = (natPosPart n : ℤ) - (natNegPart n : ℤ) := by
  have hof : Denumerable.ofNat ℤ n = Equiv.intEquivNat.symm n := rfl
  rw [hof, Equiv.intEquivNat, Equiv.symm_trans_apply]
  have hdiv2 : n.div2 = n / 2 := Nat.div2_val n
  have hsum : n.bodd.toNat + 2 * n.div2 = n := Nat.bodd_add_div2 n
  have h1 : Equiv.natSumNatEquivNat.symm n =
      if n.bodd then Sum.inr n.div2 else Sum.inl n.div2 := by
    simp only [Equiv.natSumNatEquivNat, Equiv.boolProdNatEquivNat_symm_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.boolProdEquivSum_apply]
  rw [h1]
  cases hb : n.bodd
  · have hmod : n % 2 = 0 := by
      rw [hb] at hsum; simp only [Bool.toNat_false, zero_add] at hsum; omega
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
      natPosPart, natNegPart, hmod, hdiv2]
    change ((n / 2 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) - (0 : ℤ)
    omega
  · have hmod : n % 2 ≠ 0 := by
      rw [hb] at hsum; simp only [Bool.toNat_true] at hsum; omega
    simp only [↓reduceIte, Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
      natPosPart, natNegPart, hmod, hdiv2]
    change Int.negSucc (n / 2) = (0 : ℤ) - ((n / 2 + 1 : ℕ) : ℤ)
    omega

private lemma encode_int_sub_nat (p q : ℕ) :
    Encodable.encode ((p : ℤ) - (q : ℤ)) = natEncodeDiff p q := by
  have henc : Encodable.encode ((p : ℤ) - (q : ℤ)) = Equiv.intEquivNat ((p : ℤ) - (q : ℤ)) := rfl
  rw [henc, Equiv.intEquivNat, Equiv.trans_apply]
  by_cases h : q ≤ p
  · have hdiff : (p : ℤ) - (q : ℤ) = Int.ofNat (p - q) := by
      rw [Int.ofNat_eq_natCast]; omega
    rw [hdiff]
    simp only [natEncodeDiff, h, ↓reduceIte]
    rfl
  · have hdiff : (p : ℤ) - (q : ℤ) = Int.negSucc (q - p - 1) := by omega
    rw [hdiff]
    simp only [natEncodeDiff, h, ↓reduceIte]
    rfl

private lemma primrec_int_of_diff (f : ℤ → ℤ → ℤ)
    (g₁ g₂ : ℕ × ℕ × ℕ × ℕ → ℕ) (hg₁ : Primrec g₁) (hg₂ : Primrec g₂)
    (hf : ∀ p₁ q₁ p₂ q₂ : ℕ,
      f ((p₁ : ℤ) - (q₁ : ℤ)) ((p₂ : ℤ) - (q₂ : ℤ)) =
        (g₁ (p₁, q₁, p₂, q₂) : ℤ) - (g₂ (p₁, q₁, p₂, q₂) : ℤ)) :
    Primrec₂ f := by
  rw [Primrec₂, Primrec.ofNat_iff, ← Primrec.encode_iff]
  have hunp : Primrec (fun nm : ℕ =>
      (natPosPart (Nat.unpair nm).1, natNegPart (Nat.unpair nm).1,
       natPosPart (Nat.unpair nm).2, natNegPart (Nat.unpair nm).2)) :=
    Primrec.pair (natPosPart_primrec.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.pair (natNegPart_primrec.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.pair (natPosPart_primrec.comp (Primrec.snd.comp Primrec.unpair))
          (natNegPart_primrec.comp (Primrec.snd.comp Primrec.unpair))))
  have hcomp : Primrec (fun nm : ℕ =>
      natEncodeDiff
        (g₁ (natPosPart (Nat.unpair nm).1, natNegPart (Nat.unpair nm).1,
             natPosPart (Nat.unpair nm).2, natNegPart (Nat.unpair nm).2))
        (g₂ (natPosPart (Nat.unpair nm).1, natNegPart (Nat.unpair nm).1,
             natPosPart (Nat.unpair nm).2, natNegPart (Nat.unpair nm).2))) :=
    natEncodeDiff_primrec.comp (hg₁.comp hunp) (hg₂.comp hunp)
  refine hcomp.of_eq fun nm => ?_
  have hof : Denumerable.ofNat (ℤ × ℤ) nm =
      (Denumerable.ofNat ℤ (Nat.unpair nm).1, Denumerable.ofNat ℤ (Nat.unpair nm).2) := by
    simp
  rw [hof, ofNat_int_eq, ofNat_int_eq, hf, encode_int_sub_nat]

lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma primrec_int_natCast : Primrec (Int.ofNat) := by
  rw [← Primrec.encode_iff]
  refine (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n => ?_
  have h : Int.ofNat n = (n : ℤ) - ((0 : ℕ) : ℤ) := by
    rw [Int.ofNat_eq_natCast]; omega
  rw [h, encode_int_sub_nat]
  simp [natEncodeDiff]

lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) :=
  primrec_int_of_diff (· + ·) (fun x => x.1 + x.2.2.1) (fun x => x.2.1 + x.2.2.2)
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    fun p₁ q₁ p₂ q₂ => by push_cast; ring

lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  primrec_int_of_diff (· - ·) (fun x => x.1 + x.2.2.2) (fun x => x.2.1 + x.2.2.1)
    (Primrec.nat_add.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    fun p₁ q₁ p₂ q₂ => by push_cast; ring

lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) :=
  primrec_int_of_diff (· * ·)
    (fun x => x.1 * x.2.2.1 + x.2.1 * x.2.2.2)
    (fun x => x.1 * x.2.2.2 + x.2.1 * x.2.2.1)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    fun p₁ q₁ p₂ q₂ => by push_cast; ring

lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) :=
  (primrec_int_sub.comp (Primrec.const 0) Primrec.id).of_eq fun z => by
    change (0 : ℤ) - z = -z; ring

lemma primrec_int_nonneg : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  refine (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2))
    (Primrec.const 0)).of_eq fun z => ?_
  cases z with
  | ofNat k =>
    have henc : Encodable.encode (Int.ofNat k) = 2 * k := by
      have h : Int.ofNat k = ((k : ℕ) : ℤ) - ((0 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [h, encode_int_sub_nat]
      simp [natEncodeDiff]
    have hk : 0 ≤ Int.ofNat k := by rw [Int.ofNat_eq_natCast]; omega
    rw [henc]
    simp
  | negSucc k =>
    have henc : Encodable.encode (Int.negSucc k) = 2 * k + 1 := by
      have h : Int.negSucc k = ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; omega
      rw [h, encode_int_sub_nat]
      have hle : ¬ (k + 1 ≤ 0) := by omega
      simp [natEncodeDiff, hle]
    have hlt : ¬ (0 ≤ Int.negSucc k) := by rw [Int.negSucc_eq]; omega
    rw [henc]
    simp [hlt]

lemma primrec_int_natAbs : Primrec Int.natAbs := by
  refine (Primrec.ite primrec_int_nonneg
    (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))).of_eq fun z => ?_
  cases z with
  | ofNat k =>
    have hk : 0 ≤ Int.ofNat k := by rw [Int.ofNat_eq_natCast]; omega
    have henc : Encodable.encode (Int.ofNat k) = 2 * k := by
      have h : Int.ofNat k = ((k : ℕ) : ℤ) - ((0 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [h, encode_int_sub_nat]; simp [natEncodeDiff]
    rw [henc]
    simp only [hk, ↓reduceIte]
    rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    omega
  | negSucc k =>
    have hk : ¬ (0 ≤ Int.negSucc k) := by rw [Int.negSucc_eq]; omega
    have henc : Encodable.encode (Int.negSucc k) = 2 * k + 1 := by
      have h : Int.negSucc k = ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; omega
      rw [h, encode_int_sub_nat]
      have hle : ¬ (k + 1 ≤ 0) := by omega
      simp [natEncodeDiff, hle]
    rw [henc]
    simp only [hk, ↓reduceIte, Int.natAbs_negSucc]
    omega

lemma primrec_list_sum_int {α : Type} [Primcodable α] {f : α → List ℤ} (hf : Primrec f) :
    Primrec fun a => (f a).sum :=
  (Primrec.list_foldl hf (Primrec.const 0)
    (Primrec.to₂ (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).of_eq
    fun a => by
      dsimp
      rw [← List.sum_eq_foldl]

lemma primrec_list_replicate {α : Type} [Primcodable α] :
    Primrec₂ (@List.replicate α) :=
  (Primrec.nat_iterate Primrec.fst (Primrec.const ([] : List α))
    (Primrec.to₂ (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq
    fun ⟨n, a⟩ => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', List.replicate_succ, ih]

lemma primrec_list_drop {α : Type} [Primcodable α] :
    Primrec₂ (@List.drop α) := by
  have hdrop : ∀ (n : ℕ) (l : List α), (List.tail^[n] l) = l.drop n := by
    intro n l
    induction n generalizing l with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply]
      rw [ih l.tail]
      cases l <;> simp
  exact (Primrec.nat_iterate Primrec.fst Primrec.snd
    (Primrec.to₂ (Primrec.list_tail.comp Primrec.snd))).of_eq fun ⟨n, l⟩ => hdrop n l

lemma primrec_list_take {α : Type} [Primcodable α] :
    Primrec₂ (@List.take α) :=
  (Primrec.list_reverse.comp
    (primrec_list_drop.comp
      (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
      (Primrec.list_reverse.comp Primrec.snd))).of_eq fun ⟨n, l⟩ => by
    dsimp only
    rw [← List.reverse_take]
    simp

lemma primrec_list_eraseIdx {α : Type} [Primcodable α] :
    Primrec₂ (@List.eraseIdx α) :=
  (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp Primrec.fst))
    (Primrec.list_append.comp
      (primrec_list_take.comp Primrec.snd Primrec.fst)
      (primrec_list_drop.comp (Primrec.succ.comp Primrec.snd) Primrec.fst))
    Primrec.fst).of_eq fun ⟨l, n⟩ => by
    by_cases h : n < l.length
    · simp [h, List.eraseIdx_eq_take_drop_succ]
    · simp [h, List.eraseIdx_of_length_le (Nat.le_of_not_gt h)]

end IntAndListPrimrec

section RatCodes

/-- Effective code `(num, denPred)` for a rational number `num / (denPred + 1)`. -/
abbrev RatCode : Type := ℤ × ℕ

/-- Rational value denoted by a `RatCode`. -/
def RatCode.toRat (r : RatCode) : ℚ :=
  (r.1 : ℚ) / ((r.2 + 1 : ℕ) : ℚ)

/-- Canonical `RatCode` for an arbitrary rational number `q : ℚ`. -/
def Rat.toCode (q : ℚ) : RatCode :=
  (q.num, q.den - 1)

@[simp]
lemma RatCode.toRat_toCode (q : ℚ) : (Rat.toCode q).toRat = q := by
  simp only [RatCode.toRat, Rat.toCode]
  have hden : q.den ≠ 0 := q.den_nz
  have h1 : q.den - 1 + 1 = q.den := Nat.sub_add_cancel (Nat.pos_of_ne_zero hden)
  rw [h1]
  exact Rat.num_div_den q

/-- Effective code for an `n × n` rational matrix. -/
abbrev RatMatCode (n : ℕ) : Type := Fin n → Fin n → RatCode

/-- Effective code for a rational `n`-vector. -/
abbrev RatVecCode (n : ℕ) : Type := Fin n → RatCode

/-- Rational matrix denoted by `Mc : RatMatCode n`. -/
def RatMatCode.toMatrix {n : ℕ} (Mc : RatMatCode n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (Mc i j).toRat

/-- Rational vector denoted by `xc : RatVecCode n`. -/
def RatVecCode.toVec {n : ℕ} (xc : RatVecCode n) : Fin n → ℚ :=
  fun i => (xc i).toRat

/-- Canonical `RatMatCode n` for any `M : Matrix (Fin n) (Fin n) ℚ`. -/
def Matrix.toRatMatCode {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : RatMatCode n :=
  fun i j => Rat.toCode (M i j)

/-- Canonical `RatVecCode n` for any `x : Fin n → ℚ`. -/
def Vec.toRatVecCode {n : ℕ} (x : Fin n → ℚ) : RatVecCode n :=
  fun i => Rat.toCode (x i)

@[simp]
lemma RatMatCode.toMatrix_toCode {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    (Matrix.toRatMatCode M).toMatrix = M := by
  ext i j
  simp [RatMatCode.toMatrix, Matrix.toRatMatCode]

@[simp]
lemma RatVecCode.toVec_toCode {n : ℕ} (x : Fin n → ℚ) :
    (Vec.toRatVecCode x).toVec = x := by
  ext i
  simp [RatVecCode.toVec, Vec.toRatVecCode]

/-- Computable rational addition on `RatCode`. -/
def ratAdd (a b : RatCode) : RatCode :=
  (a.1 * ((b.2 + 1 : ℕ) : ℤ) + b.1 * ((a.2 + 1 : ℕ) : ℤ), (a.2 + 1) * (b.2 + 1) - 1)

/-- Computable rational negation on `RatCode`. -/
def ratNeg (a : RatCode) : RatCode :=
  (-a.1, a.2)

/-- Computable rational subtraction on `RatCode`. -/
def ratSub (a b : RatCode) : RatCode :=
  ratAdd a (ratNeg b)

/-- Computable rational multiplication on `RatCode`. -/
def ratMul (a b : RatCode) : RatCode :=
  (a.1 * b.1, (a.2 + 1) * (b.2 + 1) - 1)

/-- Computable rational multiplicative inverse on `RatCode`. -/
def ratInv (a : RatCode) : RatCode :=
  if a.1 = 0 then (0, 0)
  else if 0 ≤ a.1 then (((a.2 + 1 : ℕ) : ℤ), a.1.natAbs - 1)
  else (-((a.2 + 1 : ℕ) : ℤ), a.1.natAbs - 1)

/-- Computable exact integer extraction from `RatCode`. -/
def ratToInt (r : RatCode) : ℤ :=
  if 0 ≤ r.1 then ((r.1.natAbs / (r.2 + 1) : ℕ) : ℤ)
  else -((r.1.natAbs / (r.2 + 1) : ℕ) : ℤ)

@[simp]
lemma ratAdd_toRat (a b : RatCode) : (ratAdd a b).toRat = a.toRat + b.toRat := by
  dsimp only [ratAdd, RatCode.toRat]
  have ha : ((a.2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : ((b.2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hab : (a.2 + 1) * (b.2 + 1) - 1 + 1 = (a.2 + 1) * (b.2 + 1) := by
    have hpos : 0 < (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  rw [hab]
  push_cast
  field_simp

@[simp]
lemma ratNeg_toRat (a : RatCode) : (ratNeg a).toRat = -a.toRat := by
  dsimp only [ratNeg, RatCode.toRat]
  push_cast
  ring

@[simp]
lemma ratSub_toRat (a b : RatCode) : (ratSub a b).toRat = a.toRat - b.toRat := by
  simp [ratSub, sub_eq_add_neg]

@[simp]
lemma ratMul_toRat (a b : RatCode) : (ratMul a b).toRat = a.toRat * b.toRat := by
  dsimp only [ratMul, RatCode.toRat]
  have hab : (a.2 + 1) * (b.2 + 1) - 1 + 1 = (a.2 + 1) * (b.2 + 1) := by
    have hpos : 0 < (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  rw [hab, div_mul_div_comm]
  push_cast
  rfl

@[simp]
lemma ratInv_toRat (a : RatCode) : (ratInv a).toRat = a.toRat⁻¹ := by
  dsimp only [ratInv, RatCode.toRat]
  by_cases h0 : a.1 = 0
  · simp [h0]
  · have hpos : 0 < a.1.natAbs := Int.natAbs_pos.mpr h0
    have hsub : a.1.natAbs - 1 + 1 = a.1.natAbs := Nat.sub_add_cancel hpos
    by_cases hnn : 0 ≤ a.1
    · simp only [h0, ↓reduceIte, hnn, hsub]
      have ha_z : ((a.1.natAbs : ℕ) : ℤ) = a.1 := Int.natAbs_of_nonneg hnn
      have ha : ((a.1.natAbs : ℕ) : ℚ) = (a.1 : ℚ) := by rw [← Int.cast_natCast, ha_z]
      rw [ha, inv_div]
      simp
    · simp only [h0, ↓reduceIte, hnn, hsub]
      have ha_z : ((a.1.natAbs : ℕ) : ℤ) = -a.1 :=
        Int.ofNat_natAbs_of_nonpos (lt_of_not_ge hnn).le
      have ha : ((a.1.natAbs : ℕ) : ℚ) = -(a.1 : ℚ) := by
        rw [← Int.cast_natCast, ha_z, Int.cast_neg]
      rw [ha, inv_div]
      push_cast
      ring

lemma ratCode_toRat_eq_zero_iff (a : RatCode) : a.toRat = 0 ↔ a.1 = 0 := by
  dsimp only [RatCode.toRat]
  have hden : ((a.2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden]
  exact Int.cast_eq_zero

lemma ratToInt_eq_of_int (r : RatCode) (z : ℤ) (hz : (z : ℚ) = r.toRat) :
    ratToInt r = z := by
  dsimp only [RatCode.toRat] at hz
  have hd : ((r.2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hmul : (r.1 : ℚ) = (z : ℚ) * ((r.2 + 1 : ℕ) : ℚ) := by
    rw [eq_div_iff hd] at hz
    exact hz.symm
  have hr : r.1 = z * ((r.2 + 1 : ℕ) : ℤ) := by exact_mod_cast hmul
  have habs : r.1.natAbs = z.natAbs * (r.2 + 1) := by
    rw [hr, Int.natAbs_mul, Int.natAbs_natCast]
  have hdiv : r.1.natAbs / (r.2 + 1) = z.natAbs := by
    rw [habs, Nat.mul_div_cancel _ (Nat.succ_pos _)]
  have hr2 : (0 : ℤ) < ((r.2 + 1 : ℕ) : ℤ) := by positivity
  dsimp only [ratToInt]
  rw [hdiv]
  by_cases hnn : 0 ≤ r.1
  · simp only [hnn, ↓reduceIte]
    have hz_nn : 0 ≤ z := by
      have : (0 : ℤ) ≤ z * ((r.2 + 1 : ℕ) : ℤ) := hr ▸ hnn
      nlinarith
    exact Int.natAbs_of_nonneg hz_nn
  · simp only [hnn, ↓reduceIte]
    have hz_np : z ≤ 0 := by
      have : z * ((r.2 + 1 : ℕ) : ℤ) < 0 := hr ▸ lt_of_not_ge hnn
      nlinarith
    have h := Int.ofNat_natAbs_of_nonpos hz_np
    omega

lemma primrec_ratAdd : Primrec₂ ratAdd := by
  have h : Primrec (fun p : RatCode × RatCode => ratAdd p.1 p.2) := by
    refine Primrec.pair ?_ ?_
    · exact primrec_int_add.comp
        (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
          (primrec_int_natCast.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))
        (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
          (primrec_int_natCast.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))))
    · exact Primrec.pred.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
  exact h

lemma primrec_ratNeg : Primrec ratNeg :=
  Primrec.pair (primrec_int_neg.comp Primrec.fst) Primrec.snd

lemma primrec_ratSub : Primrec₂ ratSub :=
  Primrec.to₂ <| primrec_ratAdd.comp Primrec.fst (primrec_ratNeg.comp Primrec.snd)

lemma primrec_ratMul : Primrec₂ ratMul :=
  Primrec.to₂ <| Primrec.pair
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.pred.comp
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))

lemma primrec_ratInv : Primrec ratInv :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const (0 : ℤ)))
    (Primrec.const ((0 : ℤ), (0 : ℕ)))
    (Primrec.ite (primrec_int_nonneg.comp Primrec.fst)
      (Primrec.pair (primrec_int_natCast.comp (Primrec.succ.comp Primrec.snd))
        (Primrec.pred.comp (primrec_int_natAbs.comp Primrec.fst)))
      (Primrec.pair (primrec_int_neg.comp (primrec_int_natCast.comp (Primrec.succ.comp Primrec.snd)))
        (Primrec.pred.comp (primrec_int_natAbs.comp Primrec.fst))))

lemma primrec_ratToInt : Primrec ratToInt :=
  Primrec.ite (primrec_int_nonneg.comp Primrec.fst)
    (primrec_int_natCast.comp
      (Primrec.nat_div.comp (primrec_int_natAbs.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
    (primrec_int_neg.comp
      (primrec_int_natCast.comp
        (Primrec.nat_div.comp (primrec_int_natAbs.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))))

end RatCodes

section RatPolyArithmetic

/-- Denotation of `List RatCode` as a polynomial in `ℚ[X]`. -/
noncomputable def ratPolyOfList : List RatCode → Polynomial ℚ
  | [] => 0
  | r :: rs => Polynomial.C r.toRat + Polynomial.X * ratPolyOfList rs

lemma ratPolyOfList_coeff (l : List RatCode) (k : ℕ) :
    (ratPolyOfList l).coeff k = (l.getD k (0, 0)).toRat := by
  induction l generalizing k with
  | nil => simp [ratPolyOfList, RatCode.toRat]
  | cons r rs ih =>
    cases k with
    | zero => simp [ratPolyOfList]
    | succ k =>
      simp only [ratPolyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

lemma ratPolyOfList_append_zero_left (k : ℕ) (p : List RatCode) :
    ratPolyOfList (List.replicate k (0, 0) ++ p) = Polynomial.X ^ k * ratPolyOfList p := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ratPolyOfList, ih]
    have h0 : RatCode.toRat (0, 0) = 0 := by simp [RatCode.toRat]
    rw [h0, Polynomial.C_0, zero_add, pow_succ', mul_assoc]

/-- Strip leading zeros from a reversed coefficient list. -/
def ratPolyTrimRev : List RatCode → List RatCode
  | [] => []
  | r :: rs => if r.1 = 0 then ratPolyTrimRev rs else r :: rs

/-- Strip trailing zeros from a `List RatCode` polynomial. -/
def ratPolyTrim (p : List RatCode) : List RatCode :=
  (ratPolyTrimRev p.reverse).reverse

def ratPolyAdd (a b : List RatCode) : List RatCode :=
  (List.range (max a.length b.length)).map fun i =>
    ratAdd (a.getD i (0, 0)) (b.getD i (0, 0))

def ratPolySub (a b : List RatCode) : List RatCode :=
  (List.range (max a.length b.length)).map fun i =>
    ratSub (a.getD i (0, 0)) (b.getD i (0, 0))

def ratPolyScale (c : RatCode) (a : List RatCode) : List RatCode :=
  a.map (ratMul c)

def ratPolyMul (a b : List RatCode) : List RatCode :=
  (List.range (a.length + b.length)).map fun k =>
    (List.range (k + 1)).foldl
      (fun acc i => ratAdd acc (ratMul (a.getD i (0, 0)) (b.getD (k - i) (0, 0))))
      (0, 0)

def ratPolyShift (k : ℕ) (a : List RatCode) : List RatCode :=
  List.replicate k (0, 0) ++ a

def ratPolyDivStep (b : List RatCode) (qr : List RatCode × List RatCode) :
    List RatCode × List RatCode :=
  let b' := ratPolyTrim b
  let r' := ratPolyTrim qr.2
  if b'.length = 0 ∨ r'.length < b'.length then (qr.1, r')
  else
    let k := r'.length - b'.length
    let leadR := r'.getD (r'.length - 1) (0, 0)
    let leadB := b'.getD (b'.length - 1) (0, 0)
    let c := ratMul leadR (ratInv leadB)
    let q' := ratPolyAdd qr.1 (ratPolyShift k [c])
    let r'' := ratPolyTrim (ratPolySub r' (ratPolyShift k (ratPolyScale c b')))
    (q', r'')

def ratPolyDivMod (a b : List RatCode) : List RatCode × List RatCode :=
  (ratPolyDivStep b)^[a.length + 1] ([], ratPolyTrim a)

def ratPolyGcdStep (ab : List RatCode × List RatCode) : List RatCode × List RatCode :=
  let b' := ratPolyTrim ab.2
  if b'.length = 0 then (ratPolyTrim ab.1, [])
  else (b', (ratPolyDivMod ab.1 b').2)

def ratPolyMonic (p : List RatCode) : List RatCode :=
  let p' := ratPolyTrim p
  if p'.length = 0 then []
  else ratPolyScale (ratInv (p'.getD (p'.length - 1) (0, 0))) p'

def ratPolyGcd (a b : List RatCode) : List RatCode :=
  let res := ratPolyGcdStep^[b.length + 1] (ratPolyTrim a, ratPolyTrim b)
  ratPolyMonic res.1

private lemma ratPolyTrimRev_length_le (l : List RatCode) :
    (ratPolyTrimRev l).length ≤ l.length := by
  induction l with
  | nil => simp [ratPolyTrimRev]
  | cons r rs ih =>
    dsimp only [ratPolyTrimRev]
    split_ifs
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact le_rfl

lemma ratPolyTrim_length_le (p : List RatCode) : (ratPolyTrim p).length ≤ p.length := by
  dsimp only [ratPolyTrim]
  rw [List.length_reverse]
  exact (ratPolyTrimRev_length_le p.reverse).trans_eq (List.length_reverse (as := p))

private lemma ratPolyTrimRev_idem (l : List RatCode) :
    ratPolyTrimRev (ratPolyTrimRev l) = ratPolyTrimRev l := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [ratPolyTrimRev]
    split_ifs with h
    · exact ih
    · simp [ratPolyTrimRev, h]

lemma ratPolyTrim_idem (p : List RatCode) : ratPolyTrim (ratPolyTrim p) = ratPolyTrim p := by
  dsimp only [ratPolyTrim]
  rw [List.reverse_reverse, ratPolyTrimRev_idem]

private lemma ratPolyTrimRev_head_ne_zero (l : List RatCode) (h : ratPolyTrimRev l ≠ []) :
    ((ratPolyTrimRev l).getD 0 (0, 0)).1 ≠ 0 := by
  induction l with
  | nil => exact absurd rfl h
  | cons r rs ih =>
    dsimp only [ratPolyTrimRev] at h ⊢
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceIte] at h ⊢
      exact ih h
    · simp only [hr, ↓reduceIte, List.getD_cons_zero]
      exact hr

lemma ratPolyTrim_last_ne_zero (p : List RatCode) (h : 0 < (ratPolyTrim p).length) :
    ((ratPolyTrim p).getD ((ratPolyTrim p).length - 1) (0, 0)).1 ≠ 0 := by
  have hne : ratPolyTrimRev p.reverse ≠ [] := by
    intro hnil
    simp [ratPolyTrim, hnil] at h
  have hhead := ratPolyTrimRev_head_ne_zero p.reverse hne
  cases hr : ratPolyTrimRev p.reverse with
  | nil => exact absurd hr hne
  | cons x xs =>
    rw [hr] at hhead
    dsimp only [ratPolyTrim]
    rw [hr, List.reverse_cons]
    have hlen : (xs.reverse ++ [x]).length = xs.reverse.length + 1 := by simp
    rw [hlen, Nat.add_sub_cancel]
    have hget : (xs.reverse ++ [x]).getD xs.reverse.length (0, 0) = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    rw [hget]
    exact hhead

lemma ratPolyOfList_ratPolyTrim (p : List RatCode) :
    ratPolyOfList (ratPolyTrim p) = ratPolyOfList p := by
  have hrev : ∀ l : List RatCode, ratPolyOfList (ratPolyTrimRev l).reverse = ratPolyOfList l.reverse := by
    intro l
    induction l with
    | nil => rfl
    | cons r rs ih =>
      dsimp only [ratPolyTrimRev]
      split_ifs with hr
      · rw [List.reverse_cons, ih]
        ext k
        simp only [ratPolyOfList_coeff]
        by_cases hk : k < rs.reverse.length
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
        · have hk' : rs.reverse.length ≤ k := Nat.le_of_not_gt hk
          by_cases heq : k = rs.reverse.length
          · subst heq
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_eq_none le_rfl]
            simp [RatCode.toRat, hr]
          · have hgt : rs.reverse.length + 1 ≤ k := by omega
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none hk',
              List.getElem?_eq_none (by simp only [List.length_append, List.length_cons,
                List.length_nil, Nat.zero_add]; omega)]
      · rfl
  simpa [ratPolyTrim] using hrev p.reverse

lemma ratPolyOfList_eq_zero_iff_trim (p : List RatCode) :
    ratPolyOfList p = 0 ↔ ratPolyTrim p = [] := by
  constructor
  · intro hp
    by_contra hne
    have hpos : 0 < (ratPolyTrim p).length := List.length_pos_of_ne_nil hne
    have hlast := ratPolyTrim_last_ne_zero p hpos
    have hc := congrArg (fun f : Polynomial ℚ => f.coeff ((ratPolyTrim p).length - 1)) hp
    rw [← ratPolyOfList_ratPolyTrim p, ratPolyOfList_coeff, Polynomial.coeff_zero] at hc
    exact hlast ((ratCode_toRat_eq_zero_iff _).mp hc)
  · intro htrim
    rw [← ratPolyOfList_ratPolyTrim p, htrim, ratPolyOfList]

lemma ratPolyOfList_natDegree (p : List RatCode) (hp : ratPolyOfList p ≠ 0) :
    (ratPolyOfList p).natDegree + 1 = (ratPolyTrim p).length := by
  have hne : ratPolyTrim p ≠ [] := fun h => hp ((ratPolyOfList_eq_zero_iff_trim p).mpr h)
  have hpos : 0 < (ratPolyTrim p).length := List.length_pos_of_ne_nil hne
  have hlast : ((ratPolyTrim p).getD ((ratPolyTrim p).length - 1) (0, 0)).toRat ≠ 0 := by
    rw [ne_eq, ratCode_toRat_eq_zero_iff]
    exact ratPolyTrim_last_ne_zero p hpos
  have hdeg : (ratPolyOfList p).natDegree = (ratPolyTrim p).length - 1 := by
    rw [← ratPolyOfList_ratPolyTrim p]
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [ratPolyOfList_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp [RatCode.toRat]
    · rw [ratPolyOfList_coeff]
      exact hlast
  omega

private lemma ratPolyTrim_length_lt_of_coeff_zero (p : List RatCode) (N : ℕ) (hN : 0 < N)
    (hcoeff : ∀ m, N - 1 ≤ m → (ratPolyOfList p).coeff m = 0) :
    (ratPolyTrim p).length < N := by
  by_cases hp : ratPolyOfList p = 0
  · rw [(ratPolyOfList_eq_zero_iff_trim p).mp hp]
    simpa using hN
  · have hdeg := ratPolyOfList_natDegree p hp
    have hlt : (ratPolyOfList p).natDegree < N - 1 := by
      by_contra hge
      have hge' : N - 1 ≤ (ratPolyOfList p).natDegree := Nat.le_of_not_gt hge
      have hl := Polynomial.leadingCoeff_ne_zero.mpr hp
      exact hl (hcoeff _ hge')
    omega

lemma ratPolyOfList_ratPolyAdd (a b : List RatCode) :
    ratPolyOfList (ratPolyAdd a b) = ratPolyOfList a + ratPolyOfList b := by
  ext k
  rw [ratPolyOfList_coeff, Polynomial.coeff_add, ratPolyOfList_coeff, ratPolyOfList_coeff]
  dsimp only [ratPolyAdd]
  by_cases hk : k < max a.length b.length
  · simp [List.getD_eq_getElem?_getD, hk]
  · have ha : a.length ≤ k := by omega
    have hb : b.length ≤ k := by omega
    have hge : (List.range (max a.length b.length)).length ≤ k := by
      rw [List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simpa [List.length_map, List.length_range] using hge),
        List.getElem?_eq_none ha, List.getElem?_eq_none hb]
    simp [RatCode.toRat]

lemma ratPolyOfList_ratPolySub (a b : List RatCode) :
    ratPolyOfList (ratPolySub a b) = ratPolyOfList a - ratPolyOfList b := by
  ext k
  rw [ratPolyOfList_coeff, Polynomial.coeff_sub, ratPolyOfList_coeff, ratPolyOfList_coeff]
  dsimp only [ratPolySub]
  by_cases hk : k < max a.length b.length
  · simp [List.getD_eq_getElem?_getD, hk]
  · have ha : a.length ≤ k := by omega
    have hb : b.length ≤ k := by omega
    have hge : (List.range (max a.length b.length)).length ≤ k := by
      rw [List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simpa [List.length_map, List.length_range] using hge),
        List.getElem?_eq_none ha, List.getElem?_eq_none hb]
    simp [RatCode.toRat]

lemma ratPolyOfList_ratPolyScale (c : RatCode) (a : List RatCode) :
    ratPolyOfList (ratPolyScale c a) = Polynomial.C c.toRat * ratPolyOfList a := by
  induction a with
  | nil => simp [ratPolyScale, ratPolyOfList]
  | cons x xs ih =>
    change ratPolyOfList (ratMul c x :: ratPolyScale c xs) = _
    simp only [ratPolyOfList, ratMul_toRat, map_mul, ih]
    ring

lemma ratPolyOfList_ratPolyShift (k : ℕ) (a : List RatCode) :
    ratPolyOfList (ratPolyShift k a) = Polynomial.X ^ k * ratPolyOfList a :=
  ratPolyOfList_append_zero_left k a

private lemma ratPolyMul_foldl_toRat (a b : List RatCode) (k m : ℕ) :
    ((List.range m).foldl
      (fun acc i => ratAdd acc (ratMul (a.getD i (0, 0)) (b.getD (k - i) (0, 0))))
      (0, 0)).toRat =
      ∑ i ∈ Finset.range m, (a.getD i (0, 0)).toRat * (b.getD (k - i) (0, 0)).toRat := by
  induction m with
  | zero => simp [RatCode.toRat]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ratAdd_toRat, ratMul_toRat, ih, Finset.sum_range_succ]

lemma ratPolyOfList_ratPolyMul (a b : List RatCode) :
    ratPolyOfList (ratPolyMul a b) = ratPolyOfList a * ratPolyOfList b := by
  ext k
  rw [ratPolyOfList_coeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [ratPolyOfList_coeff]
  dsimp only [ratPolyMul]
  by_cases hk : k < a.length + b.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some]
    exact ratPolyMul_foldl_toRat a b k (k + 1)
  · have hge : (List.range (a.length + b.length)).length ≤ k := by
      rw [List.length_range]; omega
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa [List.length_map, List.length_range] using hge)]
    simp only [Option.getD_none]
    have h0 : RatCode.toRat (0, 0) = 0 := by simp [RatCode.toRat]
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hia : i < a.length
    · have hib : b.length ≤ k - i := by omega
      rw [List.getD_eq_getElem?_getD (l := b), List.getElem?_eq_none hib]
      simp [RatCode.toRat]
    · rw [List.getD_eq_getElem?_getD (l := a), List.getElem?_eq_none (Nat.le_of_not_gt hia)]
      simp [RatCode.toRat]

private lemma ratPolyDivStep_invariant (b : List RatCode) (qr : List RatCode × List RatCode)
    (hqr : qr.2 = ratPolyTrim qr.2) :
    let res := ratPolyDivStep b qr
    res.2 = ratPolyTrim res.2 ∧
      ratPolyOfList res.1 * ratPolyOfList b + ratPolyOfList res.2 =
        ratPolyOfList qr.1 * ratPolyOfList b + ratPolyOfList qr.2 ∧
      ((ratPolyTrim b).length = 0 ∨ qr.2.length < (ratPolyTrim b).length ∨
        res.2.length < qr.2.length) := by
  dsimp only [ratPolyDivStep]
  by_cases hstop : (ratPolyTrim b).length = 0 ∨ (ratPolyTrim qr.2).length < (ratPolyTrim b).length
  · simp only [hstop, ↓reduceIte]
    refine ⟨(ratPolyTrim_idem qr.2).symm ▸ rfl, ?_, ?_⟩
    · rw [ratPolyOfList_ratPolyTrim]
    · rcases hstop with hb0 | hlt
      · exact Or.inl hb0
      · exact Or.inr (Or.inl (hqr ▸ hlt))
  · simp only [hstop, ↓reduceIte]
    push Not at hstop
    rcases hstop with ⟨hb_pos, hle⟩
    have hb_pos' : 0 < (ratPolyTrim b).length := Nat.pos_of_ne_zero hb_pos
    have hr_pos : 0 < (ratPolyTrim qr.2).length := lt_of_lt_of_le hb_pos' hle
    set b' := ratPolyTrim b
    set r' := ratPolyTrim qr.2
    set k := r'.length - b'.length
    set leadR := r'.getD (r'.length - 1) (0, 0)
    set leadB := b'.getD (b'.length - 1) (0, 0)
    set c := ratMul leadR (ratInv leadB)
    have hleadB_ne : leadB.toRat ≠ 0 := by
      rw [ne_eq, ratCode_toRat_eq_zero_iff]
      exact ratPolyTrim_last_ne_zero b hb_pos'
    have hc_eq : c.toRat * leadB.toRat = leadR.toRat := by
      dsimp only [c]
      rw [ratMul_toRat, ratInv_toRat, mul_assoc, inv_mul_cancel₀ hleadB_ne, mul_one]
    refine ⟨(ratPolyTrim_idem _).symm, ?_, ?_⟩
    · rw [ratPolyOfList_ratPolyAdd, ratPolyOfList_ratPolyTrim, ratPolyOfList_ratPolySub,
        ratPolyOfList_ratPolyShift, ratPolyOfList_ratPolyShift,
        ratPolyOfList_ratPolyScale, ratPolyOfList_ratPolyTrim, ratPolyOfList_ratPolyTrim]
      have hsingle : ratPolyOfList [c] = Polynomial.C c.toRat := by
        simp [ratPolyOfList]
      rw [hsingle]
      ring
    · refine Or.inr (Or.inr ?_)
      rw [hqr]
      refine ratPolyTrim_length_lt_of_coeff_zero _ r'.length hr_pos fun m hm => ?_
      rw [ratPolyOfList_ratPolySub, Polynomial.coeff_sub, ratPolyOfList_ratPolyShift,
        ratPolyOfList_ratPolyScale, ratPolyOfList_ratPolyTrim, Polynomial.coeff_X_pow_mul']
      have hkm : k ≤ m := by omega
      simp only [hkm, ↓reduceIte, Polynomial.coeff_C_mul]
      by_cases hm_eq : m = r'.length - 1
      · subst hm_eq
        have hksub : r'.length - 1 - k = b'.length - 1 := by omega
        rw [hksub, ratPolyOfList_coeff, ratPolyOfList_coeff, hqr]
        change leadR.toRat - c.toRat * leadB.toRat = 0
        linarith [hc_eq]
      · have hm_gt : r'.length ≤ m := by omega
        have hmb_gt : b'.length ≤ m - k := by omega
        rw [ratPolyOfList_coeff, hqr, List.getD_eq_getElem?_getD, List.getElem?_eq_none hm_gt,
          ratPolyOfList_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hmb_gt]
        simp [RatCode.toRat]

lemma ratPolyDivMod_spec (a b : List RatCode) :
    let qr := ratPolyDivMod a b
    qr.2 = ratPolyTrim qr.2 ∧
      ratPolyOfList qr.1 * ratPolyOfList b + ratPolyOfList qr.2 = ratPolyOfList a ∧
      (ratPolyOfList b ≠ 0 →
        ratPolyOfList qr.2 = 0 ∨ (ratPolyOfList qr.2).natDegree < (ratPolyOfList b).natDegree) := by
  have hit : ∀ (n : ℕ) (qr₀ : List RatCode × List RatCode), qr₀.2 = ratPolyTrim qr₀.2 →
      let res := (ratPolyDivStep b)^[n] qr₀
      res.2 = ratPolyTrim res.2 ∧
        ratPolyOfList res.1 * ratPolyOfList b + ratPolyOfList res.2 =
          ratPolyOfList qr₀.1 * ratPolyOfList b + ratPolyOfList qr₀.2 ∧
        ((ratPolyTrim b).length = 0 ∨ res.2.length < (ratPolyTrim b).length ∨
          res.2.length + n ≤ qr₀.2.length) := by
    intro n qr₀ hqr₀
    induction n with
    | zero => exact ⟨hqr₀, rfl, Or.inr (Or.inr le_rfl)⟩
    | succ n ih =>
      rcases ih with ⟨htrim, heq, hlen⟩
      rw [Function.iterate_succ_apply']
      have hstep := ratPolyDivStep_invariant b ((ratPolyDivStep b)^[n] qr₀) htrim
      refine ⟨hstep.1, hstep.2.1.trans heq, ?_⟩
      rcases hlen with hb0 | hlt | hdec
      · exact Or.inl hb0
      · rcases hstep.2.2 with hb0' | hlt' | hstep_lt
        · exact Or.inl hb0'
        · exact Or.inr (Or.inl (by
            have hle : (ratPolyDivStep b ((ratPolyDivStep b)^[n] qr₀)).2.length ≤
                ((ratPolyDivStep b)^[n] qr₀).2.length := by
              dsimp [ratPolyDivStep]
              rw [← htrim]
              simp [hlt']
            exact lt_of_le_of_lt hle hlt))
        · exact Or.inr (Or.inl (lt_trans hstep_lt hlt))
      · rcases hstep.2.2 with hb0' | hlt' | hstep_lt
        · exact Or.inl hb0'
        · exact Or.inr (Or.inl (by
            have hle : ((ratPolyDivStep b ((ratPolyDivStep b)^[n] qr₀)).2).length ≤
                ((ratPolyDivStep b)^[n] qr₀).2.length := by
              dsimp [ratPolyDivStep]
              rw [← htrim]
              simp [hlt']
            exact lt_of_le_of_lt hle hlt'))
        · exact Or.inr (Or.inr (by omega))
  have hmain := hit (a.length + 1) ([], ratPolyTrim a) (ratPolyTrim_idem a).symm
  dsimp only [ratPolyDivMod]
  refine ⟨hmain.1, ?_, ?_⟩
  · simpa [ratPolyOfList, ratPolyOfList_ratPolyTrim] using hmain.2.1
  · intro hb_ne
    have htrim_b_ne : ratPolyTrim b ≠ [] :=
      fun h => hb_ne ((ratPolyOfList_eq_zero_iff_trim b).mpr h)
    have hb_len_pos : 0 < (ratPolyTrim b).length := List.length_pos_of_ne_nil htrim_b_ne
    rcases hmain.2.2 with hb0 | hlt | hle
    · omega
    · by_cases hr0 : ratPolyOfList ((ratPolyDivStep b)^[a.length + 1] ([], ratPolyTrim a)).2 = 0
      · exact Or.inl hr0
      · right
        have hdeg_r := ratPolyOfList_natDegree _ hr0
        have hdeg_b := ratPolyOfList_natDegree b hb_ne
        rw [hmain.1] at hlt
        omega
    · exfalso
      have ha_le := ratPolyTrim_length_le a
      have hlen_sub : ((ratPolyDivStep b)^[a.length + 1] ([], ratPolyTrim a)).2.length + (a.length + 1) ≤
          (ratPolyTrim a).length := hle
      omega

lemma ratPolyDivMod_fst_dvd (a b : List RatCode)
    (hdvd : ratPolyOfList b ∣ ratPolyOfList a) (hb : ratPolyOfList b ≠ 0) :
    ratPolyOfList (ratPolyDivMod a b).1 * ratPolyOfList b = ratPolyOfList a := by
  obtain ⟨_, heq, hrem⟩ := ratPolyDivMod_spec a b
  by_cases hr0 : ratPolyOfList (ratPolyDivMod a b).2 = 0
  · simpa [hr0] using heq
  · exfalso
    rcases hrem hb with hr0' | hdeg
    · exact hr0 hr0'
    · rcases hdvd with ⟨q, hq⟩
      have hrem_eq : ratPolyOfList (ratPolyDivMod a b).2 =
          (q - ratPolyOfList (ratPolyDivMod a b).1) * ratPolyOfList b := by
        rw [hq] at heq
        linear_combination heq
      have hq_ne : q - ratPolyOfList (ratPolyDivMod a b).1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hrem_eq
        exact hr0 hrem_eq
      have hdeg_mul : (ratPolyOfList (ratPolyDivMod a b).2).natDegree =
          (q - ratPolyOfList (ratPolyDivMod a b).1).natDegree + (ratPolyOfList b).natDegree := by
        rw [hrem_eq, Polynomial.natDegree_mul hq_ne hb]
      omega

private lemma ratPolyGcdStep_invariant (ab : List RatCode × List RatCode)
    (_ha : ab.1 = ratPolyTrim ab.1) (hb : ab.2 = ratPolyTrim ab.2) :
    let res := ratPolyGcdStep ab
    res.1 = ratPolyTrim res.1 ∧ res.2 = ratPolyTrim res.2 ∧
      (∀ D : Polynomial ℚ,
        (D ∣ ratPolyOfList res.1 ∧ D ∣ ratPolyOfList res.2) ↔
          (D ∣ ratPolyOfList ab.1 ∧ D ∣ ratPolyOfList ab.2)) ∧
      (ab.2.length = 0 ∨ res.2.length < ab.2.length) := by
  dsimp only [ratPolyGcdStep]
  by_cases hb0 : (ratPolyTrim ab.2).length = 0
  · simp only [hb0, ↓reduceIte]
    refine ⟨(ratPolyTrim_idem ab.1).symm, rfl, fun D => ?_, Or.inl (by rw [← hb] at hb0; exact hb0)⟩
    have hb_nil : ratPolyTrim ab.2 = [] := List.eq_nil_of_length_eq_zero hb0
    have hpoly_b : ratPolyOfList ab.2 = 0 := (ratPolyOfList_eq_zero_iff_trim ab.2).mpr hb_nil
    simp [ratPolyOfList, ratPolyOfList_ratPolyTrim, hpoly_b]
  · simp only [hb0, ↓reduceIte]
    have hb_ne : ratPolyOfList ab.2 ≠ 0 := by
      intro h
      rw [(ratPolyOfList_eq_zero_iff_trim ab.2).mp h] at hb0
      simp at hb0
    have hdiv := ratPolyDivMod_spec ab.1 (ratPolyTrim ab.2)
    refine ⟨(ratPolyTrim_idem ab.2).symm, hdiv.1, fun D => ?_, Or.inr ?_⟩
    · rw [ratPolyOfList_ratPolyTrim]
      have heq := hdiv.2.1
      rw [ratPolyOfList_ratPolyTrim] at heq
      constructor
      · rintro ⟨hDb, hDr⟩
        refine ⟨?_, hDb⟩
        rw [← heq]
        exact dvd_add (dvd_mul_of_dvd_right hDb _) hDr
      · rintro ⟨hDa, hDb⟩
        refine ⟨hDb, ?_⟩
        have hsub : ratPolyOfList (ratPolyDivMod ab.1 (ratPolyTrim ab.2)).2 =
            ratPolyOfList ab.1 - ratPolyOfList (ratPolyDivMod ab.1 (ratPolyTrim ab.2)).1 *
              ratPolyOfList ab.2 := by
          linear_combination heq
        rw [hsub]
        exact dvd_sub hDa (dvd_mul_of_dvd_right hDb _)
    · have hb_trim_ne : ratPolyOfList (ratPolyTrim ab.2) ≠ 0 := by
        rw [ratPolyOfList_ratPolyTrim]; exact hb_ne
      by_cases hr_zero : ratPolyOfList (ratPolyDivMod ab.1 (ratPolyTrim ab.2)).2 = 0
      · have hr_nil : (ratPolyDivMod ab.1 (ratPolyTrim ab.2)).2 = [] := by
          rw [hdiv.1]
          exact (ratPolyOfList_eq_zero_iff_trim _).mp hr_zero
        rw [hr_nil, List.length_nil, hb]
        exact Nat.pos_of_ne_zero hb0
      · rcases hdiv.2.2 hb_trim_ne with hr0 | hdeg
        · exact absurd hr0 hr_zero
        · have hdeg_r := ratPolyOfList_natDegree _ hr_zero
          have hdeg_b := ratPolyOfList_natDegree _ hb_trim_ne
          rw [← hdiv.1] at hdeg_r
          rw [ratPolyOfList_ratPolyTrim] at hdeg
          rw [ratPolyTrim_idem, ← hb] at hdeg_b
          omega

lemma ratPolyGcd_spec (a b : List RatCode) (ha_ne : ratPolyOfList a ≠ 0) :
    let G := ratPolyOfList (ratPolyGcd a b)
    G.Monic ∧ G ∣ ratPolyOfList a ∧ G ∣ ratPolyOfList b ∧
      ∀ D : Polynomial ℚ, D ∣ ratPolyOfList a → D ∣ ratPolyOfList b → D ∣ G := by
  have hit : ∀ (n : ℕ) (ab₀ : List RatCode × List RatCode),
      ab₀.1 = ratPolyTrim ab₀.1 → ab₀.2 = ratPolyTrim ab₀.2 →
      let res := ratPolyGcdStep^[n] ab₀
      res.1 = ratPolyTrim res.1 ∧ res.2 = ratPolyTrim res.2 ∧
        (∀ D : Polynomial ℚ,
          (D ∣ ratPolyOfList res.1 ∧ D ∣ ratPolyOfList res.2) ↔
            (D ∣ ratPolyOfList ab₀.1 ∧ D ∣ ratPolyOfList ab₀.2)) ∧
        res.2.length + n ≤ ab₀.2.length ∨
          (res.1 = ratPolyTrim res.1 ∧ res.2 = ratPolyTrim res.2 ∧
            (∀ D : Polynomial ℚ,
              (D ∣ ratPolyOfList res.1 ∧ D ∣ ratPolyOfList res.2) ↔
                (D ∣ ratPolyOfList ab₀.1 ∧ D ∣ ratPolyOfList ab₀.2)) ∧
            res.2.length = 0) := by
    intro n ab₀ ha₀ hb₀
    induction n with
    | zero => exact Or.inl ⟨ha₀, hb₀, fun _ => Iff.rfl, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨h1, h2, hdvd, hlen⟩ | ⟨h1, h2, hdvd, hz⟩
      · have hstep := ratPolyGcdStep_invariant (ratPolyGcdStep^[n] ab₀) h1 h2
        rcases hstep.2.2.2 with hz | hlt
        · refine Or.inr ⟨hstep.1, hstep.2.1, fun D => (hstep.2.2.1 D).trans (hdvd D), ?_⟩
          have hnil : (ratPolyGcdStep^[n] ab₀).2 = [] := List.eq_nil_of_length_eq_zero hz
          have htrim_nil : ratPolyTrim (ratPolyGcdStep^[n] ab₀).2 = [] := by
            rw [← h2, hnil]
          change (ratPolyGcdStep (ratPolyGcdStep^[n] ab₀)).2.length = 0
          dsimp only [ratPolyGcdStep]
          simp [htrim_nil]
        · refine Or.inl ⟨hstep.1, hstep.2.1, fun D => (hstep.2.2.1 D).trans (hdvd D), ?_⟩
          omega
      · have hstep := ratPolyGcdStep_invariant (ratPolyGcdStep^[n] ab₀) h1 h2
        have hnil : (ratPolyGcdStep^[n] ab₀).2 = [] := List.eq_nil_of_length_eq_zero hz
        have htrim_nil : ratPolyTrim (ratPolyGcdStep^[n] ab₀).2 = [] := by
          rw [← h2, hnil]
        refine Or.inr ⟨hstep.1, hstep.2.1, fun D => (hstep.2.2.1 D).trans (hdvd D), ?_⟩
        simp [ratPolyGcdStep, htrim_nil]
  have hmain := hit (b.length + 1) (ratPolyTrim a, ratPolyTrim b)
    (ratPolyTrim_idem a).symm (ratPolyTrim_idem b).symm
  have hb_len := ratPolyTrim_length_le b
  rcases hmain with ⟨h1, h2, hdvd, hlen⟩ | ⟨h1, h2, hdvd, hz⟩
  · exfalso
    change (ratPolyGcdStep^[b.length + 1] (ratPolyTrim a, ratPolyTrim b)).2.length + (b.length + 1) ≤
      (ratPolyTrim b).length at hlen
    omega
  · set res := ratPolyGcdStep^[b.length + 1] (ratPolyTrim a, ratPolyTrim b)
    have hres2_nil : res.2 = [] := List.eq_nil_of_length_eq_zero hz
    have hpoly2_zero : ratPolyOfList res.2 = 0 := by simp [hres2_nil, ratPolyOfList]
    have hdvd_iff : ∀ D : Polynomial ℚ,
        D ∣ ratPolyOfList res.1 ↔ (D ∣ ratPolyOfList a ∧ D ∣ ratPolyOfList b) := by
      intro D
      have h := hdvd D
      simp only [hpoly2_zero, dvd_zero, and_true, ratPolyOfList_ratPolyTrim] at h
      exact h
    have hres1_ne : ratPolyOfList res.1 ≠ 0 := by
      intro h0
      have ha_dvd : ratPolyOfList a ∣ ratPolyOfList res.1 := by rw [h0]; exact dvd_zero _
      exact ha_ne (zero_dvd_iff.mp (h0 ▸ ((hdvd_iff (ratPolyOfList res.1)).mp dvd_rfl).1 |> fun _ =>
        by
          have h := (hdvd_iff (ratPolyOfList a)).mp (by rw [h0]; exact dvd_zero _)
          exact absurd h.1 (fun _ => ha_ne (by
            -- actually simpler: `0 ∣ a` directly from `hdvd_iff 0`
            have h0dvd : (0 : Polynomial ℚ) ∣ ratPolyOfList res.1 := by rw [h0]
            exact zero_dvd_iff.mp ((hdvd_iff 0).mp h0dvd).1))))
    have hres1_trim_ne : (ratPolyTrim res.1).length ≠ 0 := by
      intro h0
      have hnil := List.eq_nil_of_length_eq_zero h0
      exact hres1_ne ((ratPolyOfList_eq_zero_iff_trim res.1).mpr hnil)
    have hres1_pos : 0 < (ratPolyTrim res.1).length := Nat.pos_of_ne_zero hres1_trim_ne
    set lead := (ratPolyTrim res.1).getD ((ratPolyTrim res.1).length - 1) (0, 0)
    have hlead_ne : lead.toRat ≠ 0 := by
      rw [ne_eq, ratCode_toRat_eq_zero_iff]
      exact ratPolyTrim_last_ne_zero res.1 hres1_pos
    have hG_eq : ratPolyOfList (ratPolyGcd a b) =
        Polynomial.C lead.toRat⁻¹ * ratPolyOfList res.1 := by
      dsimp only [ratPolyGcd, ratPolyMonic]
      change ratPolyOfList (if (ratPolyTrim res.1).length = 0 then []
        else ratPolyScale (ratInv lead) (ratPolyTrim res.1)) = _
      simp only [hres1_trim_ne, ↓reduceIte, ratPolyOfList_ratPolyScale, ratInv_toRat,
        ratPolyOfList_ratPolyTrim]
    have hlead_eq : lead.toRat = (ratPolyOfList res.1).leadingCoeff := by
      have hdeg := ratPolyOfList_natDegree res.1 hres1_ne
      have hdeg' : (ratPolyOfList res.1).natDegree = (ratPolyTrim res.1).length - 1 := by omega
      rw [Polynomial.leadingCoeff, hdeg', ← ratPolyOfList_ratPolyTrim res.1, ratPolyOfList_coeff]
    have hmonic : (ratPolyOfList (ratPolyGcd a b)).Monic := by
      rw [hG_eq, hlead_eq, mul_comm]
      exact Polynomial.monic_mul_leadingCoeff_inv hres1_ne
    have hassoc : Associated (ratPolyOfList (ratPolyGcd a b)) (ratPolyOfList res.1) := by
      rw [hG_eq, mul_comm]
      exact associated_mul_unit_left _ _ (Polynomial.isUnit_C.mpr (inv_ne_zero hlead_ne).isUnit)
    refine ⟨hmonic, ?_, ?_, ?_⟩
    · exact hassoc.dvd_iff_dvd_left.mpr ((hdvd_iff (ratPolyOfList res.1)).mp dvd_rfl).1
    · exact hassoc.dvd_iff_dvd_left.mpr ((hdvd_iff (ratPolyOfList res.1)).mp dvd_rfl).2
    · intro D hDa hDb
      exact hassoc.dvd_iff_dvd_right.mpr ((hdvd_iff D).mpr ⟨hDa, hDb⟩)

lemma primrec_ratPolyTrimRev : Primrec ratPolyTrimRev := by
  let step (_ : List RatCode) (p : RatCode × List RatCode × List RatCode) : List RatCode :=
    if p.1.1 = 0 then p.2.2 else p.1 :: p.2.1
  have hstep : Primrec₂ step :=
    Primrec.to₂ <|
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const (0 : ℤ)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have heq : ∀ l : List RatCode,
      List.rec ([] : List RatCode) (fun b l' ih => step l (b, l', ih)) l = ratPolyTrimRev l := by
    intro l
    induction l with
    | nil => rfl
    | cons r rs ih =>
      change (if r.1 = 0 then List.rec [] (fun b l' ih => step (r :: rs) (b, l', ih)) rs else r :: rs) =
        if r.1 = 0 then ratPolyTrimRev rs else r :: rs
      have hrec : List.rec ([] : List RatCode) (fun b l' ih => step (r :: rs) (b, l', ih)) rs =
          ratPolyTrimRev rs := by
        simpa [step] using ih
      rw [hrec]
  exact (Primrec.list_rec Primrec.id (Primrec.const ([] : List RatCode)) hstep).of_eq heq

lemma primrec_ratPolyTrim : Primrec ratPolyTrim :=
  Primrec.list_reverse.comp (primrec_ratPolyTrimRev.comp Primrec.list_reverse)

lemma primrec_ratPolyAdd : Primrec₂ ratPolyAdd := by
  have hlen : Primrec (fun p : List RatCode × List RatCode => List.range (max p.1.length p.2.length)) :=
    Primrec.list_range.comp
      (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
  exact Primrec.to₂ <| Primrec.list_map hlen <| Primrec.to₂ <|
    primrec_ratAdd.comp
      ((Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_ratPolySub : Primrec₂ ratPolySub := by
  have hlen : Primrec (fun p : List RatCode × List RatCode => List.range (max p.1.length p.2.length)) :=
    Primrec.list_range.comp
      (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
  exact Primrec.to₂ <| Primrec.list_map hlen <| Primrec.to₂ <|
    primrec_ratSub.comp
      ((Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_ratPolyScale : Primrec₂ ratPolyScale :=
  Primrec.to₂ <| Primrec.list_map Primrec.snd <| Primrec.to₂ <|
    primrec_ratMul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

lemma primrec_ratPolyMul : Primrec₂ ratPolyMul := by
  have hlen : Primrec (fun p : List RatCode × List RatCode => List.range (p.1.length + p.2.length)) :=
    Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
  have hinner : Primrec₂ (fun (p : List RatCode × List RatCode) (k : ℕ) =>
      (List.range (k + 1)).foldl
        (fun acc i => ratAdd acc (ratMul (p.1.getD i (0, 0)) (p.2.getD (k - i) (0, 0))))
        (0, 0)) :=
    Primrec.to₂ <| Primrec.list_foldl (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.const ((0 : ℤ), (0 : ℕ))) <| Primrec.to₂ <|
      primrec_ratAdd.comp (Primrec.fst.comp Primrec.snd) <|
        primrec_ratMul.comp
          ((Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
          ((Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  exact Primrec.to₂ <| Primrec.list_map hlen hinner

lemma primrec_ratPolyShift : Primrec₂ ratPolyShift :=
  Primrec.to₂ <| Primrec.list_append.comp
    (primrec_list_replicate.comp Primrec.fst (Primrec.const ((0 : ℤ), (0 : ℕ)))) Primrec.snd

lemma primrec_ratPolyDivStep : Primrec₂ ratPolyDivStep := by
  let α := List RatCode × (List RatCode × List RatCode)
  have hb' : Primrec (fun p : α => ratPolyTrim p.1) := primrec_ratPolyTrim.comp Primrec.fst
  have hr' : Primrec (fun p : α => ratPolyTrim p.2.2) :=
    primrec_ratPolyTrim.comp (Primrec.snd.comp Primrec.snd)
  have hstop : PrimrecPred (fun p : α =>
      (ratPolyTrim p.1).length = 0 ∨ (ratPolyTrim p.2.2).length < (ratPolyTrim p.1).length) :=
    PrimrecPred.or
      (Primrec.eq.comp (Primrec.list_length.comp hb') (Primrec.const 0))
      (Primrec.nat_lt.comp (Primrec.list_length.comp hr') (Primrec.list_length.comp hb'))
  have hk : Primrec (fun p : α => (ratPolyTrim p.2.2).length - (ratPolyTrim p.1).length) :=
    Primrec.nat_sub.comp (Primrec.list_length.comp hr') (Primrec.list_length.comp hb')
  have hleadR : Primrec (fun p : α => (ratPolyTrim p.2.2).getD ((ratPolyTrim p.2.2).length - 1) (0, 0)) :=
    (Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp hr' (Primrec.pred.comp (Primrec.list_length.comp hr'))
  have hleadB : Primrec (fun p : α => (ratPolyTrim p.1).getD ((ratPolyTrim p.1).length - 1) (0, 0)) :=
    (Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp hb' (Primrec.pred.comp (Primrec.list_length.comp hb'))
  have hc : Primrec (fun p : α =>
      ratMul ((ratPolyTrim p.2.2).getD ((ratPolyTrim p.2.2).length - 1) (0, 0))
        (ratInv ((ratPolyTrim p.1).getD ((ratPolyTrim p.1).length - 1) (0, 0)))) :=
    primrec_ratMul.comp hleadR (primrec_ratInv.comp hleadB)
  have hq' : Primrec (fun p : α =>
      ratPolyAdd p.2.1 (ratPolyShift ((ratPolyTrim p.2.2).length - (ratPolyTrim p.1).length) [
        ratMul ((ratPolyTrim p.2.2).getD ((ratPolyTrim p.2.2).length - 1) (0, 0))
          (ratInv ((ratPolyTrim p.1).getD ((ratPolyTrim p.1).length - 1) (0, 0)))])) :=
    primrec_ratPolyAdd.comp (Primrec.fst.comp Primrec.snd)
      (primrec_ratPolyShift.comp hk (Primrec.list_cons.comp hc (Primrec.const ([] : List RatCode))))
  have hr'' : Primrec (fun p : α =>
      ratPolyTrim (ratPolySub (ratPolyTrim p.2.2)
        (ratPolyShift ((ratPolyTrim p.2.2).length - (ratPolyTrim p.1).length)
          (ratPolyScale (ratMul ((ratPolyTrim p.2.2).getD ((ratPolyTrim p.2.2).length - 1) (0, 0))
            (ratInv ((ratPolyTrim p.1).getD ((ratPolyTrim p.1).length - 1) (0, 0)))) (ratPolyTrim p.1))))) :=
    primrec_ratPolyTrim.comp
      (primrec_ratPolySub.comp hr'
        (primrec_ratPolyShift.comp hk (primrec_ratPolyScale.comp hc hb')))
  exact Primrec.to₂ <| Primrec.ite hstop (Primrec.pair (Primrec.fst.comp Primrec.snd) hr')
    (Primrec.pair hq' hr'')

lemma primrec_ratPolyDivMod : Primrec₂ ratPolyDivMod :=
  Primrec.to₂ <| Primrec.nat_iterate
    (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.pair (Primrec.const ([] : List RatCode)) (primrec_ratPolyTrim.comp Primrec.fst))
    (Primrec.to₂ <| primrec_ratPolyDivStep.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_ratPolyGcdStep : Primrec ratPolyGcdStep := by
  have hb' : Primrec (fun ab : List RatCode × List RatCode => ratPolyTrim ab.2) :=
    primrec_ratPolyTrim.comp Primrec.snd
  have hstop : PrimrecPred (fun ab : List RatCode × List RatCode => (ratPolyTrim ab.2).length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp hb') (Primrec.const 0)
  exact Primrec.ite hstop
    (Primrec.pair (primrec_ratPolyTrim.comp Primrec.fst) (Primrec.const ([] : List RatCode)))
    (Primrec.pair hb' (Primrec.snd.comp (primrec_ratPolyDivMod.comp Primrec.fst hb')))

lemma primrec_ratPolyMonic : Primrec ratPolyMonic := by
  have hp' : Primrec ratPolyTrim := primrec_ratPolyTrim
  have hstop : PrimrecPred (fun p : List RatCode => (ratPolyTrim p).length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp hp') (Primrec.const 0)
  have hlead : Primrec (fun p : List RatCode => (ratPolyTrim p).getD ((ratPolyTrim p).length - 1) (0, 0)) :=
    (Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp hp' (Primrec.pred.comp (Primrec.list_length.comp hp'))
  exact Primrec.ite hstop (Primrec.const ([] : List RatCode))
    (primrec_ratPolyScale.comp (primrec_ratInv.comp hlead) hp')

lemma primrec_ratPolyGcd : Primrec₂ ratPolyGcd :=
  Primrec.to₂ <| primrec_ratPolyMonic.comp <| Primrec.fst.comp <|
    Primrec.nat_iterate
      (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.pair (primrec_ratPolyTrim.comp Primrec.fst) (primrec_ratPolyTrim.comp Primrec.snd))
      (Primrec.to₂ <| primrec_ratPolyGcdStep.comp Primrec.snd)

end RatPolyArithmetic

end PrimrecToolkit

/-! ## 2. Part 1 — Computable Squarefree-LCM Recurrence Difference & Simple Dominance -/

section Part1SquarefreeLCM

section ListRecurrenceProperties

lemma dotList_eq_zipWith_sum (a w : List ℤ) :
    ((List.range (min a.length w.length)).map (fun i => a.getD i 0 * w.getD i 0)).sum =
      (List.zipWith (· * ·) a w).sum := by
  induction a generalizing w with
  | nil => simp
  | cons x xs ih =>
    cases w with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, Nat.succ_min_succ, List.zipWith_cons_cons, List.sum_cons]
      have hrange : List.range (min xs.length ys.length + 1) =
          0 :: (List.range (min xs.length ys.length)).map Nat.succ := by
        refine List.ext_getElem? fun i => ?_
        cases i with
        | zero => simp
        | succ k =>
          by_cases hk : k < min xs.length ys.length <;> simp [hk]
      rw [hrange, List.map_cons, List.sum_cons, List.map_map]
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
      rw [ih ys]

lemma primrec_recurrenceStep : Primrec₂ recurrenceStep := by
  have hdot : Primrec₂ (fun a w : List ℤ => (List.zipWith (· * ·) a w).sum) := by
    refine (primrec_list_sum_int (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_min.comp
        (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
      (Primrec.to₂ <| primrec_int_mul.comp
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))).of_eq ?_
    intro ⟨a, w⟩
    exact dotList_eq_zipWith_sum a w
  exact Primrec.to₂ <| Primrec.list_append.comp (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp hdot (Primrec.const ([] : List ℤ)))

lemma primrec_listRecurrence : Primrec (fun p : List ℤ × List ℤ × ℕ => listRecurrence p.1 p.2.1 p.2.2) := by
  have hit : Primrec (fun p : List ℤ × List ℤ × ℕ => (recurrenceStep p.1)^[p.2.2] p.2.1) :=
    Primrec.nat_iterate (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
      (Primrec.to₂ <| primrec_recurrenceStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact ((Primrec.list_getD (0 : ℤ)).comp hit (Primrec.const 0)).of_eq fun p => by
    dsimp only [listRecurrence]
    cases ((recurrenceStep p.1)^[p.2.2] p.2.1) <;> rfl

private lemma recurrenceStep_length (a w : List ℤ) (hw : w.length = a.length) (ha : 0 < a.length) :
    (recurrenceStep a w).length = a.length := by
  dsimp only [recurrenceStep]
  rw [List.length_append, List.length_tail, hw]
  simp only [List.length_singleton]
  omega

private lemma recurrenceStep_iterate_length (a init : List ℤ) (hinit : init.length = a.length)
    (ha : 0 < a.length) (m : ℕ) :
    ((recurrenceStep a)^[m] init).length = a.length := by
  induction m with
  | zero => exact hinit
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact recurrenceStep_length a _ ih ha

private lemma recurrenceStep_getD_lt (a w : List ℤ) (j : ℕ) (hj : j + 1 < w.length) :
    (recurrenceStep a w).getD j 0 = w.getD (j + 1) 0 := by
  dsimp only [recurrenceStep]
  have hj_tail : j < w.tail.length := by rw [List.length_tail]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_tail, List.getElem?_tail]
  rfl

private lemma recurrenceStep_iterate_getD (a init : List ℤ) (hinit : init.length = a.length)
    (ha : 0 < a.length) :
    ∀ (j : ℕ) (_hj : j < a.length) (m : ℕ),
      ((recurrenceStep a)^[m] init).getD j 0 = listRecurrence a init (m + j)
  | 0, _hj, m => by
    have hlen : ((recurrenceStep a)^[m] init).length = a.length :=
      recurrenceStep_iterate_length a init hinit ha m
    have hpos : 0 < ((recurrenceStep a)^[m] init).length := hlen ▸ ha
    cases hw : ((recurrenceStep a)^[m] init) with
    | nil => simp [hw] at hpos
    | cons x xs =>
      simp [listRecurrence, hw]
  | j + 1, hj, m => by
    have hj' : j < a.length := Nat.lt_of_succ_lt hj
    have ih := recurrenceStep_iterate_getD a init hinit ha j hj' (m + 1)
    rw [Function.iterate_succ_apply'] at ih
    have hlen : ((recurrenceStep a)^[m] init).length = a.length :=
      recurrenceStep_iterate_length a init hinit ha m
    rw [recurrenceStep_getD_lt a _ j (by omega)] at ih
    rw [ih]
    congr 1
    omega

lemma listRecurrence_lt_length (a init : List ℤ) (hinit : init.length = a.length)
    {j : ℕ} (hj : j < a.length) :
    listRecurrence a init j = init.getD j 0 := by
  have ha : 0 < a.length := lt_of_le_of_lt (Nat.zero_le _) hj
  have h := recurrenceStep_iterate_getD a init hinit ha j hj 0
  simpa using h.symm

lemma listRecurrence_nil_eq_zero (init : List ℤ) (m : ℕ) (hinit : init = []) :
    listRecurrence [] init m = 0 := by
  subst hinit
  cases m with
  | zero => simp [listRecurrence]
  | succ m =>
    have hstep : ∀ k, (recurrenceStep [])^[k + 1] [] = [0] := by
      intro k
      induction k with
      | zero => simp [recurrenceStep]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        simp [recurrenceStep]
    simp [listRecurrence, hstep m]

lemma listRecurrence_add_length (a init : List ℤ) (hinit : init.length = a.length) (m : ℕ) :
    listRecurrence a init (m + a.length) =
      ∑ i : Fin a.length, a.get i * listRecurrence a init (m + i.val) := by
  by_cases ha : a.length = 0
  · have ha_nil : a = [] := List.eq_nil_of_length_eq_zero ha
    have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha_nil hinit_nil
    simp [listRecurrence_nil_eq_zero]
  · have ha_pos : 0 < a.length := Nat.pos_of_ne_zero ha
    have h1 : m + a.length = (m + 1) + (a.length - 1) := by omega
    rw [h1, ← recurrenceStep_iterate_getD a init hinit ha_pos (a.length - 1) (by omega) (m + 1)]
    rw [Function.iterate_succ_apply']
    set w := (recurrenceStep a)^[m] init
    have hw_len : w.length = a.length := recurrenceStep_iterate_length a init hinit ha_pos m
    dsimp only [recurrenceStep]
    have htail_len : w.tail.length = a.length - 1 := by rw [List.length_tail, hw_len]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htail_len, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    rw [← dotList_eq_zipWith_sum, hw_len, min_self]
    clear h1
    have hsum : ∀ n (hn : n ≤ a.length),
        ((List.range n).map (fun i => a.getD i 0 * w.getD i 0)).sum =
          ∑ i ∈ Finset.range n, if hi : i < a.length then a.get ⟨i, hi⟩ * listRecurrence a init (m + i) else 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, add_zero, ih (Nat.le_of_succ_le hn), Finset.sum_range_succ]
        have hnlt : n < a.length := hn
        simp only [hnlt, ↓reduceDIte]
        congr 1
        have ha_eq : a.getD n 0 = a.get ⟨n, hnlt⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnlt]
          rfl
        have hw_eq : w.getD n 0 = listRecurrence a init (m + n) :=
          recurrenceStep_iterate_getD a init hinit ha_pos n hnlt m
        rw [ha_eq, hw_eq]
    rw [hsum a.length le_rfl, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]

lemma listRecurrence_isLinearRecurrence (a init : List ℤ) (hinit : init.length = a.length) :
    IsLinearRecurrence (fun i : Fin a.length => a.get i) (listRecurrence a init) :=
  fun m => listRecurrence_add_length a init hinit m

lemma listRecurrence_eq_of_recurrence (a init : List ℤ) (hinit : init.length = a.length)
    (u : ℕ → ℤ)
    (hu_init : ∀ j : Fin a.length, u j.val = init.getD j.val 0)
    (hu_rec : IsLinearRecurrence (fun i : Fin a.length => a.get i) u) :
    ∀ m : ℕ, listRecurrence a init m = u m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < a.length
    · rw [listRecurrence_lt_length a init hinit hm, hu_init ⟨m, hm⟩]
    · have hge : a.length ≤ m := Nat.le_of_not_gt hm
      have hsub : (m - a.length) + a.length = m := Nat.sub_add_cancel hge
      rw [← hsub, listRecurrence_add_length a init hinit (m - a.length), hu_rec (m - a.length)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact ih (m - a.length + i.val) (by omega)

end ListRecurrenceProperties

section PolyShiftAndGauss

/-- Integer polynomial represented by `l : List ℤ`. -/
noncomputable def intPolyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * intPolyOfList cs

lemma intPolyOfList_coeff (l : List ℤ) (k : ℕ) :
    (intPolyOfList l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [intPolyOfList]
  | cons c cs ih =>
    cases k with
    | zero => simp [intPolyOfList]
    | succ k =>
      simp only [intPolyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

/-- Apply the shift operator `p(S)` to an integer sequence `u : ℕ → ℤ`. -/
noncomputable def applyPolyShift (p : Polynomial ℤ) (u : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (m + i)

lemma applyPolyShift_eq_sum_of_le (p : Polynomial ℤ) (u : ℕ → ℤ) (N : ℕ)
    (hN : p.natDegree ≤ N) (m : ℕ) :
    applyPolyShift p u m = ∑ i ∈ Finset.range (N + 1), p.coeff i * u (m + i) := by
  dsimp only [applyPolyShift]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]

lemma applyPolyShift_zero (u : ℕ → ℤ) (m : ℕ) : applyPolyShift 0 u m = 0 := by
  simp [applyPolyShift]

lemma applyPolyShift_one (u : ℕ → ℤ) (m : ℕ) : applyPolyShift 1 u m = u m := by
  simp [applyPolyShift]

lemma applyPolyShift_add (p q : Polynomial ℤ) (u : ℕ → ℤ) (m : ℕ) :
    applyPolyShift (p + q) u m = applyPolyShift p u m + applyPolyShift q u m := by
  set N := max p.natDegree (max q.natDegree (p + q).natDegree)
  rw [applyPolyShift_eq_sum_of_le (p + q) u N (le_trans (le_max_right _ _) (le_max_right _ _)),
    applyPolyShift_eq_sum_of_le p u N (le_max_left _ _),
    applyPolyShift_eq_sum_of_le q u N (le_trans (le_max_left _ _) (le_max_right _ _)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_add, add_mul]

lemma applyPolyShift_sub (p q : Polynomial ℤ) (u : ℕ → ℤ) (m : ℕ) :
    applyPolyShift (p - q) u m = applyPolyShift p u m - applyPolyShift q u m := by
  set N := max p.natDegree (max q.natDegree (p - q).natDegree)
  rw [applyPolyShift_eq_sum_of_le (p - q) u N (le_trans (le_max_right _ _) (le_max_right _ _)),
    applyPolyShift_eq_sum_of_le p u N (le_max_left _ _),
    applyPolyShift_eq_sum_of_le q u N (le_trans (le_max_left _ _) (le_max_right _ _)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_sub, sub_mul]

lemma applyPolyShift_C_mul (a : ℤ) (p : Polynomial ℤ) (u : ℕ → ℤ) (m : ℕ) :
    applyPolyShift (Polynomial.C a * p) u m = a * applyPolyShift p u m := by
  set N := max p.natDegree (Polynomial.C a * p).natDegree
  rw [applyPolyShift_eq_sum_of_le (Polynomial.C a * p) u N (le_max_right _ _),
    applyPolyShift_eq_sum_of_le p u N (le_max_left _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, mul_assoc]

lemma applyPolyShift_X_mul (p : Polynomial ℤ) (u : ℕ → ℤ) (m : ℕ) :
    applyPolyShift (Polynomial.X * p) u m = applyPolyShift p u (m + 1) := by
  set N := max p.natDegree (Polynomial.X * p).natDegree
  rw [applyPolyShift_eq_sum_of_le (Polynomial.X * p) u (N + 1) (Nat.le_succ_of_le (le_max_right _ _)),
    applyPolyShift_eq_sum_of_le p u N (le_max_left _ _), Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul_zero, zero_mul, add_zero, Polynomial.coeff_X_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show m + (i + 1) = m + 1 + i by omega]

lemma applyPolyShift_mul (p q : Polynomial ℤ) (u : ℕ → ℤ) (m : ℕ) :
    applyPolyShift (p * q) u m = applyPolyShift p (applyPolyShift q u) m := by
  induction p using Polynomial.induction_on' generalizing m with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, applyPolyShift_add, applyPolyShift_add, ih₁ m, ih₂ m]
  | monomial n a =>
    induction n generalizing m with
    | zero =>
      simp only [Polynomial.monomial_zero_left, applyPolyShift_C_mul]
      by_cases ha : a = 0
      · simp [ha, applyPolyShift_zero]
      · simp [applyPolyShift]
    | succ n ih =>
      have hm : Polynomial.monomial (n + 1) a = Polynomial.X * Polynomial.monomial n a := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ']
        ring
      rw [hm, mul_assoc, applyPolyShift_X_mul, applyPolyShift_X_mul]
      exact ih (m + 1)

lemma applyPolyShift_dvd (p q : Polynomial ℤ) (hpq : p ∣ q) (u : ℕ → ℤ)
    (hu : ∀ m, applyPolyShift p u m = 0) :
    ∀ m, applyPolyShift q u m = 0 := by
  rcases hpq with ⟨r, rfl⟩
  intro m
  rw [mul_comm, applyPolyShift_mul]
  conv_lhs => rw [applyPolyShift]
  simp [hu]

lemma applyPolyShift_sub_seq (p : Polynomial ℤ) (u v : ℕ → ℤ) (m : ℕ) :
    applyPolyShift p (fun k => v k - u k) m = applyPolyShift p v m - applyPolyShift p u m := by
  dsimp only [applyPolyShift]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Integer-coefficient characteristic polynomial `X^k - ∑ i, a_i X^i`. -/
noncomputable def intRecCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℤ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)

lemma intRecCharPoly_map_cast {k : ℕ} (a : Fin k → ℤ) :
    (intRecCharPoly a).map (Int.castRingHom ℚ) = recurrenceCharPoly a := by
  simp [intRecCharPoly, recurrenceCharPoly, Polynomial.map_sub, Polynomial.map_sum]

lemma intRecCharPoly_coeff_lt {k : ℕ} (a : Fin k → ℤ) {j : ℕ} (hj : j < k) :
    (intRecCharPoly a).coeff j = -a ⟨j, hj⟩ := by
  dsimp only [intRecCharPoly]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (fun h => absurd h (by omega)), zero_sub, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro i _ hi
    have hne : j ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma intRecCharPoly_monic {k : ℕ} (a : Fin k → ℤ) : (intRecCharPoly a).Monic := by
  by_cases hk : k = 0
  · subst hk; simp [intRecCharPoly]
  · have hdeg : (∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).natDegree < k := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      change Finset.univ.sup (fun i : Fin k => (Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).natDegree) < k
      rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero hk)]
      intro i _
      exact (Polynomial.natDegree_C_mul_X_pow_le (a i) i.val).trans_lt i.isLt
    rw [intRecCharPoly]
    refine Polynomial.monic_X_pow_sub ?_
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg)

lemma intRecCharPoly_natDegree {k : ℕ} (a : Fin k → ℤ) : (intRecCharPoly a).natDegree = k := by
  by_cases hk : k = 0
  · subst hk; simp [intRecCharPoly]
  · have hdeg : (∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).natDegree < k := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      change Finset.univ.sup (fun i : Fin k => (Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).natDegree) < k
      rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero hk)]
      intro i _
      exact (Polynomial.natDegree_C_mul_X_pow_le (a i) i.val).trans_lt i.isLt
    have hlt : (∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).natDegree <
        (Polynomial.X ^ k : Polynomial ℤ).natDegree := by
      simpa using hdeg
    rw [intRecCharPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

lemma applyPolyShift_intRecCharPoly {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) (m : ℕ) :
    applyPolyShift (intRecCharPoly a) u m = u (m + k) - ∑ i : Fin k, a i * u (m + i.val) := by
  have hdeg := intRecCharPoly_natDegree a
  have hlead : (intRecCharPoly a).coeff k = 1 := by
    have hlc := (intRecCharPoly_monic a).leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  rw [applyPolyShift, hdeg, Finset.sum_range_succ, hlead, one_mul, ← Fin.sum_univ_eq_sum_range]
  have hsum : ∑ i : Fin k, (intRecCharPoly a).coeff i.val * u (m + i.val) =
      -∑ i : Fin k, a i * u (m + i.val) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intRecCharPoly_coeff_lt a i.isLt, neg_mul]
  rw [hsum]
  ring

lemma applyPolyShift_intRecCharPoly_eq_zero_iff {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) :
    (∀ m, applyPolyShift (intRecCharPoly a) u m = 0) ↔ IsLinearRecurrence a u := by
  simp only [applyPolyShift_intRecCharPoly, sub_eq_zero, IsLinearRecurrence]

lemma monic_int_of_dvd_map_cast {f : Polynomial ℤ} (hf : f.Monic) {g : Polynomial ℚ}
    (hg : g.Monic) (hdvd : g ∣ f.map (Int.castRingHom ℚ)) :
    ∃ g_int : Polynomial ℤ, g_int.Monic ∧ g_int.map (Int.castRingHom ℚ) = g := by
  obtain ⟨g_int, hg_eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R := ℤ) (K := ℚ) hf hdvd
  rw [hg.leadingCoeff, Polynomial.C_1, mul_one] at hg_eq
  refine ⟨g_int, ?_, hg_eq⟩
  have hlead : ((g_int.leadingCoeff : ℤ) : ℚ) = 1 := by
    have hmap : (g_int.map (Int.castRingHom ℚ)).leadingCoeff = 1 := hg_eq ▸ hg.leadingCoeff
    rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective)] at hmap
    exact hmap
  exact Polynomial.Monic.def.mpr (Int.cast_injective (hlead.trans Int.cast_one.symm))

end PolyShiftAndGauss

section SquarefreeLcmConstruction

/-- Convert recurrence coefficients `c : List ℤ` into `List RatCode` representing `X^k - ∑ c_i X^i`. -/
def recCoeffsToRatPoly (c : List ℤ) : List RatCode :=
  (List.range c.length).map (fun i => (-(c.getD i 0), (0 : ℕ))) ++ [(1, 0)]

/-- Convert a monic rational polynomial list `q` (of degree `q.length - 1`) with integer
coefficients back into recurrence coefficients of length `q.length - 1`. -/
def ratPolyToRecCoeffs (q : List RatCode) : List ℤ :=
  (List.range (q.length - 1)).map (fun i => -(ratToInt (q.getD i (0, 0))))

/-- Computable squarefree-LCM rational characteristic polynomial `P₁ * (P₂ / gcd(P₁, P₂))`. -/
def squarefreeLcmRatPoly (c₁ c₂ : List ℤ) : List RatCode :=
  let P₁ := recCoeffsToRatPoly c₁
  let P₂ := recCoeffsToRatPoly c₂
  let G := ratPolyGcd P₁ P₂
  let R := (ratPolyDivMod P₂ G).1
  ratPolyTrim (ratPolyMul P₁ R)

/-- Computable squarefree-LCM recurrence coefficient list of two recurrence lists. -/
def squarefreeLcmCoeffs (c₁ c₂ : List ℤ) : List ℤ :=
  ratPolyToRecCoeffs (squarefreeLcmRatPoly c₁ c₂)

/-- Computable squarefree-LCM difference recurrence `(c_diff, u_diff)` for `v_k - u_k`. -/
def squarefreeLcmDiff (p₁ p₂ : List ℤ × List ℤ) : List ℤ × List ℤ :=
  let c_diff := squarefreeLcmCoeffs p₁.1 p₂.1
  let u_diff := (List.range c_diff.length).map
    (fun j => listRecurrence p₂.1 p₂.2 j - listRecurrence p₁.1 p₁.2 j)
  (c_diff, u_diff)

lemma primrec_recCoeffsToRatPoly : Primrec recCoeffsToRatPoly :=
  Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (Primrec.to₂ <| Primrec.pair
        (primrec_int_neg.comp ((Primrec.list_getD (0 : ℤ)).comp Primrec.fst Primrec.snd))
        (Primrec.const (0 : ℕ))))
    (Primrec.const [((1 : ℤ), (0 : ℕ))])

lemma primrec_ratPolyToRecCoeffs : Primrec ratPolyToRecCoeffs :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.pred.comp Primrec.list_length))
    (Primrec.to₂ <| primrec_int_neg.comp <| primrec_ratToInt.comp <|
      (Primrec.list_getD ((0 : ℤ), (0 : ℕ))).comp Primrec.fst Primrec.snd)

lemma primrec_squarefreeLcmRatPoly : Primrec₂ squarefreeLcmRatPoly := by
  have hP₁ : Primrec (fun p : List ℤ × List ℤ => recCoeffsToRatPoly p.1) :=
    primrec_recCoeffsToRatPoly.comp Primrec.fst
  have hP₂ : Primrec (fun p : List ℤ × List ℤ => recCoeffsToRatPoly p.2) :=
    primrec_recCoeffsToRatPoly.comp Primrec.snd
  have hG : Primrec (fun p : List ℤ × List ℤ =>
      ratPolyGcd (recCoeffsToRatPoly p.1) (recCoeffsToRatPoly p.2)) :=
    primrec_ratPolyGcd.comp hP₁ hP₂
  have hR : Primrec (fun p : List ℤ × List ℤ =>
      (ratPolyDivMod (recCoeffsToRatPoly p.2)
        (ratPolyGcd (recCoeffsToRatPoly p.1) (recCoeffsToRatPoly p.2))).1) :=
    Primrec.fst.comp (primrec_ratPolyDivMod.comp hP₂ hG)
  have h : Primrec (fun p : List ℤ × List ℤ => squarefreeLcmRatPoly p.1 p.2) :=
    (primrec_ratPolyTrim.comp (primrec_ratPolyMul.comp hP₁ hR)).of_eq fun _ => rfl
  exact h

lemma primrec_squarefreeLcmCoeffs : Primrec₂ squarefreeLcmCoeffs :=
  primrec_ratPolyToRecCoeffs.comp (primrec_squarefreeLcmRatPoly.comp Primrec.fst Primrec.snd)

lemma primrec_squarefreeLcmDiff : Primrec₂ squarefreeLcmDiff := by
  have hc : Primrec (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      squarefreeLcmCoeffs p.1.1 p.2.1) :=
    primrec_squarefreeLcmCoeffs.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hu_term : Primrec₂ (fun (p : (List ℤ × List ℤ) × (List ℤ × List ℤ)) (j : ℕ) =>
      listRecurrence p.2.1 p.2.2 j - listRecurrence p.1.1 p.1.2 j) :=
    Primrec.to₂ <| primrec_int_sub.comp
      (primrec_listRecurrence.comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
      (primrec_listRecurrence.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
  have hu : Primrec (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      (List.range (squarefreeLcmCoeffs p.1.1 p.2.1).length).map
        (fun j => listRecurrence p.2.1 p.2.2 j - listRecurrence p.1.1 p.1.2 j)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hc)) hu_term
  have h : Primrec (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      squarefreeLcmDiff p.1 p.2) :=
    (Primrec.pair hc hu).of_eq fun _ => rfl
  exact h

lemma ratPolyOfList_recCoeffsToRatPoly (c : List ℤ) :
    ratPolyOfList (recCoeffsToRatPoly c) = recurrenceCharPoly (fun i : Fin c.length => c.get i) := by
  ext k
  rw [ratPolyOfList_coeff]
  dsimp only [recCoeffsToRatPoly, recurrenceCharPoly]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < c.length
  · have hlt_len : k < ((List.range c.length).map (fun i => (-(c.getD i 0), (0 : ℕ)))).length := by
      simpa using hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_len, List.getElem?_map,
      List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some, RatCode.toRat, Nat.zero_add, Nat.cast_one,
      div_one, Int.cast_neg]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), zero_sub, Finset.sum_eq_single ⟨k, hk⟩]
    · simp [List.getD_eq_getElem?_getD, hk]
    · intro i _ hi
      have hne : k ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hge : c.length ≤ k := Nat.le_of_not_gt hk
    have hlen : ((List.range c.length).map (fun i => (-(c.getD i 0), (0 : ℕ)))).length = c.length := by
      simp
    by_cases heq : k = c.length
    · subst heq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some, RatCode.toRat, Nat.zero_add,
        Nat.cast_one, div_one, Int.cast_one, ↓reduceIte]
      have hsum : ∑ x : Fin c.length, (Polynomial.C (c.get x : ℚ) * Polynomial.X ^ (x : ℕ)).coeff c.length = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : c.length ≠ (i : ℕ) := by omega
        simp [hne]
      rw [hsum, sub_zero]
    · have hgt : c.length + 1 ≤ k := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      simp only [Option.getD_none, RatCode.toRat, Nat.zero_add, Nat.cast_one, div_one, Int.cast_zero,
        ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      have hsum : ∑ x : Fin c.length, (Polynomial.C (c.get x : ℚ) * Polynomial.X ^ (x : ℕ)).coeff k = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : k ≠ (i : ℕ) := by omega
        simp [hne]
      rw [hsum, sub_zero]

private lemma ratPolyToRecCoeffs_intRecCharPoly (Q_rat : List RatCode) (Q_int : Polynomial ℤ)
    (hQ_int_monic : Q_int.Monic) (hQ_int_map : Q_int.map (Int.castRingHom ℚ) = ratPolyOfList Q_rat)
    (hQ_deg : Q_int.natDegree = Q_rat.length - 1) (_ : 0 < Q_rat.length) :
    intRecCharPoly (fun i : Fin (ratPolyToRecCoeffs Q_rat).length =>
      (ratPolyToRecCoeffs Q_rat).get i) = Q_int := by
  set c_diff := ratPolyToRecCoeffs Q_rat
  have hc_len : c_diff.length = Q_rat.length - 1 := by simp [c_diff, ratPolyToRecCoeffs]
  ext k
  by_cases hk : k < c_diff.length
  · rw [intRecCharPoly_coeff_lt _ hk]
    have hget : c_diff.get ⟨k, hk⟩ = -(ratToInt (Q_rat.getD k (0, 0))) := by
      change c_diff[k]'hk = _
      simp only [c_diff, ratPolyToRecCoeffs, List.getElem_map, List.getElem_range]
    rw [hget, neg_neg]
    refine ratToInt_eq_of_int _ (Q_int.coeff k) ?_
    rw [← ratPolyOfList_coeff, ← hQ_int_map, Polynomial.coeff_map]
    rfl
  · have hge : c_diff.length ≤ k := Nat.le_of_not_gt hk
    by_cases heq : k = c_diff.length
    · subst heq
      have h1 : (intRecCharPoly (fun i : Fin c_diff.length => c_diff.get i)).coeff c_diff.length = 1 := by
        have hlc := (intRecCharPoly_monic (fun i : Fin c_diff.length => c_diff.get i)).leadingCoeff
        rwa [Polynomial.leadingCoeff, intRecCharPoly_natDegree] at hlc
      have h2 : Q_int.coeff c_diff.length = 1 := by
        rw [hc_len, ← hQ_deg]
        exact hQ_int_monic.leadingCoeff
      rw [h1, h2]
    · have hgt : c_diff.length < k := lt_of_le_of_ne hge (Ne.symm heq)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [intRecCharPoly_natDegree]; exact hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg, ← hc_len]; exact hgt)]

lemma squarefreeLcmDiff_spec (p₁ p₂ : List ℤ × List ℤ)
    (h₁ : IsSimpleList p₁.1 p₁.2) (h₂ : IsSimpleList p₂.1 p₂.2) :
    let res := squarefreeLcmDiff p₁ p₂
    IsSimpleList res.1 res.2 ∧
      ∀ k : ℕ, listRecurrence res.1 res.2 k = listRecurrence p₂.1 p₂.2 k - listRecurrence p₁.1 p₁.2 k := by
  rcases h₁ with ⟨h1_len, h1_sep, h1_c0⟩
  rcases h₂ with ⟨h2_len, h2_sep, h2_c0⟩
  dsimp only [squarefreeLcmDiff, squarefreeLcmCoeffs]
  generalize hQ_def : squarefreeLcmRatPoly p₁.1 p₂.1 = Q_rat
  set P₁_rat := recCoeffsToRatPoly p₁.1
  set P₂_rat := recCoeffsToRatPoly p₂.1
  set G_rat := ratPolyGcd P₁_rat P₂_rat
  set R_rat := (ratPolyDivMod P₂_rat G_rat).1
  set P₁_int : Polynomial ℤ := intRecCharPoly (fun i : Fin p₁.1.length => p₁.1.get i)
  set P₂_int : Polynomial ℤ := intRecCharPoly (fun i : Fin p₂.1.length => p₂.1.get i)
  have hP₁_map : P₁_int.map (Int.castRingHom ℚ) = ratPolyOfList P₁_rat := by
    rw [intRecCharPoly_map_cast, ratPolyOfList_recCoeffsToRatPoly]
  have hP₂_map : P₂_int.map (Int.castRingHom ℚ) = ratPolyOfList P₂_rat := by
    rw [intRecCharPoly_map_cast, ratPolyOfList_recCoeffsToRatPoly]
  have hP₁_monic : (ratPolyOfList P₁_rat).Monic := by
    rw [← hP₁_map]; exact (intRecCharPoly_monic _).map _
  have hP₂_monic : (ratPolyOfList P₂_rat).Monic := by
    rw [← hP₂_map]; exact (intRecCharPoly_monic _).map _
  have hG := ratPolyGcd_spec P₁_rat P₂_rat hP₁_monic.ne_zero
  obtain ⟨hG_monic, hG_dvd1, hG_dvd2, hG_max⟩ := hG
  have hR_mul : ratPolyOfList R_rat * ratPolyOfList G_rat = ratPolyOfList P₂_rat :=
    ratPolyDivMod_fst_dvd P₂_rat G_rat hG_dvd2 hG_monic.ne_zero
  have hR_monic : (ratPolyOfList R_rat).Monic := by
    have hlead : (ratPolyOfList R_rat * ratPolyOfList G_rat).leadingCoeff = 1 :=
      hR_mul.symm ▸ hP₂_monic.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hG_monic.leadingCoeff, mul_one] at hlead
    exact Polynomial.Monic.def.mpr hlead
  have hQ_eq : ratPolyOfList Q_rat = ratPolyOfList P₁_rat * ratPolyOfList R_rat := by
    rw [← hQ_def]
    change ratPolyOfList (ratPolyTrim (ratPolyMul P₁_rat R_rat)) = _
    rw [ratPolyOfList_ratPolyTrim, ratPolyOfList_ratPolyMul]
  have hQ_monic : (ratPolyOfList Q_rat).Monic := by
    rw [hQ_eq]; exact hP₁_monic.mul hR_monic
  obtain ⟨G_int, hG_int_monic, hG_int_map⟩ :=
    monic_int_of_dvd_map_cast (intRecCharPoly_monic _) hG_monic (hP₁_map ▸ hG_dvd1)
  have hR_dvd_P₂ : ratPolyOfList R_rat ∣ P₂_int.map (Int.castRingHom ℚ) := by
    rw [hP₂_map]
    exact ⟨ratPolyOfList G_rat, by rw [← hR_mul, mul_comm]⟩
  obtain ⟨R_int, hR_int_monic, hR_int_map⟩ :=
    monic_int_of_dvd_map_cast (intRecCharPoly_monic _) hR_monic hR_dvd_P₂
  set Q_int : Polynomial ℤ := P₁_int * R_int
  have hQ_int_monic : Q_int.Monic := (intRecCharPoly_monic _).mul hR_int_monic
  have hQ_int_map : Q_int.map (Int.castRingHom ℚ) = ratPolyOfList Q_rat := by
    rw [Polynomial.map_mul, hP₁_map, hR_int_map, ← hQ_eq]
  have hQ_rat_ne : Q_rat ≠ [] := by
    intro hnil
    have h0 : ratPolyOfList Q_rat = 0 := by simp [hnil, ratPolyOfList]
    exact hQ_monic.ne_zero h0
  have hQ_len_pos : 0 < Q_rat.length := List.length_pos_of_ne_nil hQ_rat_ne
  have hQ_deg : (ratPolyOfList Q_rat).natDegree + 1 = Q_rat.length := by
    have h := ratPolyOfList_natDegree (ratPolyMul P₁_rat R_rat)
    have hne' : ratPolyOfList (ratPolyMul P₁_rat R_rat) ≠ 0 := by
      rw [ratPolyOfList_ratPolyMul]; exact (hP₁_monic.mul hR_monic).ne_zero
    have h' := h hne'
    have hQ_eq' : ratPolyOfList (ratPolyTrim (ratPolyMul P₁_rat R_rat)) =
        ratPolyOfList P₁_rat * ratPolyOfList R_rat := by
      rw [ratPolyOfList_ratPolyTrim, ratPolyOfList_ratPolyMul]
    rw [ratPolyOfList_ratPolyMul, ← hQ_eq'] at h'
    rw [← hQ_def]
    exact h'
  have hQ_int_deg : Q_int.natDegree = Q_rat.length - 1 := by
    have h : (Q_int.map (Int.castRingHom ℚ)).natDegree = Q_int.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    rw [hQ_int_map] at h
    omega
  set c_diff := ratPolyToRecCoeffs Q_rat
  have hc_char : intRecCharPoly (fun i : Fin c_diff.length => c_diff.get i) = Q_int :=
    ratPolyToRecCoeffs_intRecCharPoly Q_rat Q_int hQ_int_monic hQ_int_map hQ_int_deg hQ_len_pos
  have hc_rat_char : recurrenceCharPoly (fun i : Fin c_diff.length => c_diff.get i) =
      ratPolyOfList Q_rat := by
    rw [← intRecCharPoly_map_cast, hc_char, hQ_int_map]
  have hQ_sep : (ratPolyOfList Q_rat).Separable := by
    rw [hQ_eq]
    have hP₁_sep : (ratPolyOfList P₁_rat).Separable := by
      rw [ratPolyOfList_recCoeffsToRatPoly]; exact h1_sep
    have hP₂_sep : (ratPolyOfList P₂_rat).Separable := by
      rw [ratPolyOfList_recCoeffsToRatPoly]; exact h2_sep
    have hR_sep : (ratPolyOfList R_rat).Separable :=
      hP₂_sep.of_dvd ⟨ratPolyOfList G_rat, by rw [← hR_mul, mul_comm]⟩
    have hcop : IsCoprime (ratPolyOfList P₁_rat) (ratPolyOfList R_rat) := by
      refine EuclideanDomain.isCoprime_of_dvd (fun h => hP₁_monic.ne_zero h.1)
        (fun p hp_nonunit _ hp1 hpR => ?_)
      rw [mem_nonunits_iff] at hp_nonunit
      have hp_dvd_P₂ : p ∣ ratPolyOfList P₂_rat :=
        dvd_trans hpR ⟨ratPolyOfList G_rat, hR_mul.symm⟩
      have hp_dvd_G : p ∣ ratPolyOfList G_rat := hG_max p hp1 hp_dvd_P₂
      have hpp_dvd_P₂ : p * p ∣ ratPolyOfList P₂_rat := by
        rw [← hR_mul, mul_comm (ratPolyOfList R_rat)]
        exact mul_dvd_mul hp_dvd_G hpR
      exact hp_nonunit (Polynomial.isUnit_of_self_mul_dvd_separable hP₂_sep hpp_dvd_P₂)
    exact hP₁_sep.mul hR_sep hcop
  have hQ_c0 : (ratPolyOfList Q_rat).coeff 0 ≠ 0 := by
    rw [hQ_eq, Polynomial.mul_coeff_zero]
    have h1_c0' : (ratPolyOfList P₁_rat).coeff 0 ≠ 0 := by
      rw [ratPolyOfList_recCoeffsToRatPoly]; exact h1_c0
    have h2_c0' : (ratPolyOfList P₂_rat).coeff 0 ≠ 0 := by
      rw [ratPolyOfList_recCoeffsToRatPoly]; exact h2_c0
    have hR_c0 : (ratPolyOfList R_rat).coeff 0 ≠ 0 := by
      intro h0
      have := congrArg (fun f : Polynomial ℚ => f.coeff 0) hR_mul
      rw [Polynomial.mul_coeff_zero, h0, zero_mul] at this
      exact h2_c0' this.symm
    exact mul_ne_zero h1_c0' hR_c0
  have hdiff_len : ((List.range c_diff.length).map
      (fun j => listRecurrence p₂.1 p₂.2 j - listRecurrence p₁.1 p₁.2 j)).length = c_diff.length := by
    simp only [List.length_map, List.length_range]
  have hdiff_sep : (recurrenceCharPoly fun i : Fin c_diff.length => c_diff.get i).Separable :=
    hc_rat_char ▸ hQ_sep
  have hdiff_c0 : (recurrenceCharPoly fun i : Fin c_diff.length => c_diff.get i).coeff 0 ≠ 0 :=
    hc_rat_char ▸ hQ_c0
  have hP₁_dvd_Q : P₁_int ∣ Q_int := dvd_mul_right P₁_int R_int
  have hP₂_dvd_Q : P₂_int ∣ Q_int := by
    refine (hQ_int_monic.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)
      (intRecCharPoly_monic _)).mp ?_
    change P₂_int.map (Int.castRingHom ℚ) ∣ Q_int.map (Int.castRingHom ℚ)
    rw [hP₂_map, hQ_int_map, hQ_eq, ← hR_mul]
    rcases hG_dvd1 with ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [hS]
    ring
  have hrec_u : ∀ m, applyPolyShift P₁_int (listRecurrence p₁.1 p₁.2) m = 0 :=
    (applyPolyShift_intRecCharPoly_eq_zero_iff _ _).mpr
      (listRecurrence_isLinearRecurrence p₁.1 p₁.2 h1_len)
  have hrec_v : ∀ m, applyPolyShift P₂_int (listRecurrence p₂.1 p₂.2) m = 0 :=
    (applyPolyShift_intRecCharPoly_eq_zero_iff _ _).mpr
      (listRecurrence_isLinearRecurrence p₂.1 p₂.2 h2_len)
  have hQ_diff : ∀ m, applyPolyShift Q_int (fun k => listRecurrence p₂.1 p₂.2 k - listRecurrence p₁.1 p₁.2 k) m = 0 := by
    intro m
    rw [applyPolyShift_sub_seq]
    rw [applyPolyShift_dvd P₁_int Q_int hP₁_dvd_Q _ hrec_u m,
      applyPolyShift_dvd P₂_int Q_int hP₂_dvd_Q _ hrec_v m, sub_self]
  rw [← hc_char] at hQ_diff
  have hdiff_rec : IsLinearRecurrence (fun i : Fin c_diff.length => c_diff.get i)
      (fun k => listRecurrence p₂.1 p₂.2 k - listRecurrence p₁.1 p₁.2 k) :=
    (applyPolyShift_intRecCharPoly_eq_zero_iff _ _).mp hQ_diff
  have hseq_eq : ∀ k : ℕ,
      listRecurrence c_diff
        ((List.range c_diff.length).map (fun j => listRecurrence p₂.1 p₂.2 j - listRecurrence p₁.1 p₁.2 j)) k =
        listRecurrence p₂.1 p₂.2 k - listRecurrence p₁.1 p₁.2 k := by
    refine listRecurrence_eq_of_recurrence c_diff _ hdiff_len _ (fun j => ?_) hdiff_rec
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    rfl
  exact ⟨⟨hdiff_len, hdiff_sep, hdiff_c0⟩, hseq_eq⟩

end SquarefreeLcmConstruction

section DominanceDecidability

/-- **Simple Recurrence Dominance Decidability**:
Assuming `Alpoge.SkolemPositivity.positivitySimple`, given any two simple integer linear
recurrences `(c₁, u₁)` and `(c₂, u₂)` (`IsSimpleList`), it is `Computable`-decidable whether
`∀ k, listRecurrence c₁ u₁ k ≤ listRecurrence c₂ u₂ k`. -/
theorem simpleRecurrence_dominance_decidable (hPos : positivitySimple) :
    ∃ h : (List ℤ × List ℤ) × (List ℤ × List ℤ) → Bool, Computable h ∧
      ∀ c₁ u₁ c₂ u₂ : List ℤ, IsSimpleList c₁ u₁ → IsSimpleList c₂ u₂ →
        (h ((c₁, u₁), (c₂, u₂)) = true ↔
          ∀ k : ℕ, listRecurrence c₁ u₁ k ≤ listRecurrence c₂ u₂ k) := by
  rcases hPos with ⟨f, hf_comp, hf_spec⟩
  refine ⟨fun p => f (squarefreeLcmDiff p.1 p.2), hf_comp.comp primrec_squarefreeLcmDiff.to_comp, ?_⟩
  intro c₁ u₁ c₂ u₂ h₁ h₂
  obtain ⟨hsim, hseq⟩ := squarefreeLcmDiff_spec (c₁, u₁) (c₂, u₂) h₁ h₂
  rw [hf_spec _ _ hsim]
  simp only [hseq, sub_nonneg]

/-- **Simple Recurrence Ultimate Dominance Decidability**:
Assuming `Alpoge.SkolemPositivity.ultimatePositivitySimple`, given any two simple integer linear
recurrences `(c₁, u₁)` and `(c₂, u₂)` (`IsSimpleList`), it is `Computable`-decidable whether
`∀ᶠ k in Filter.atTop, listRecurrence c₁ u₁ k ≤ listRecurrence c₂ u₂ k`. -/
theorem simpleRecurrence_ultimate_dominance_decidable (hUlt : ultimatePositivitySimple) :
    ∃ h : (List ℤ × List ℤ) × (List ℤ × List ℤ) → Bool, Computable h ∧
      ∀ c₁ u₁ c₂ u₂ : List ℤ, IsSimpleList c₁ u₁ → IsSimpleList c₂ u₂ →
        (h ((c₁, u₁), (c₂, u₂)) = true ↔
          ∀ᶠ k in Filter.atTop, listRecurrence c₁ u₁ k ≤ listRecurrence c₂ u₂ k) := by
  rcases hUlt with ⟨g, hg_comp, hg_spec⟩
  refine ⟨fun p => g (squarefreeLcmDiff p.1 p.2), hg_comp.comp primrec_squarefreeLcmDiff.to_comp, ?_⟩
  intro c₁ u₁ c₂ u₂ h₁ h₂
  obtain ⟨hsim, hseq⟩ := squarefreeLcmDiff_spec (c₁, u₁) (c₂, u₂) h₁ h₂
  rw [hg_spec _ _ hsim]
  simp only [hseq, sub_nonneg]

/-! ### Bridge to `Alpoge.SkolemProblem.recSeqList` -/

open Alpoge.SkolemProblem.Arithmetic.Roth.Subspace (recStep recSeq recSeqList)

private lemma recStep_iterate_apply_bridge {N : ℕ} (c u0 : Fin N → ℤ) (hN : 0 < N) :
    ∀ (j : ℕ) (hj : j < N) (k : ℕ),
      ((recStep N c)^[k] u0) ⟨j, hj⟩ = recSeq N c u0 (k + j)
  | 0, hj, k => by simp [recSeq, hN]
  | j + 1, hj, k => by
    have hj' : j < N := Nat.lt_of_succ_lt hj
    have ih := recStep_iterate_apply_bridge c u0 hN j hj' (k + 1)
    rw [Function.iterate_succ_apply'] at ih
    have hstep : recStep N c ((recStep N c)^[k] u0) ⟨j, hj'⟩ =
        ((recStep N c)^[k] u0) ⟨j + 1, hj⟩ := by
      simp [recStep, hj]
    rw [hstep] at ih
    rw [ih]
    congr 1
    omega

private lemma recSeqList_eq_listRecurrence_reverse (c u0 : List ℤ) (hlen : u0.length = c.length) :
    ∀ k : ℕ, recSeqList c u0 k = listRecurrence c.reverse u0 k := by
  have hrev_len : c.reverse.length = c.length := List.length_reverse
  have hinit : u0.length = c.reverse.length := hlen.trans hrev_len.symm
  intro k
  symm
  refine listRecurrence_eq_of_recurrence c.reverse u0 hinit (recSeqList c u0) (fun j => ?_) (fun m => ?_) k
  · have hj : j.val < c.length := by rw [← hrev_len]; exact j.isLt
    dsimp only [recSeqList]
    have hcpos : 0 < c.length := lt_of_le_of_lt (Nat.zero_le _) hj
    have h := recStep_iterate_apply_bridge (fun i : Fin c.length => c.get i)
      (fun i : Fin c.length => u0.getD i 0) hcpos j.val hj 0
    simpa using h.symm
  · by_cases hc0 : c.length = 0
    · have hcnil : c = [] := List.eq_nil_of_length_eq_zero hc0
      subst hcnil
      simp [recSeqList, recSeq]
    · have hcpos : 0 < c.length := Nat.pos_of_ne_zero hc0
      have hN1 : c.length - 1 < c.length := Nat.sub_lt hcpos Nat.zero_lt_one
      have hm_eq : m + c.reverse.length = (m + 1) + (c.length - 1) := by rw [hrev_len]; omega
      dsimp only [recSeqList]
      rw [hm_eq, ← recStep_iterate_apply_bridge _ _ hcpos (c.length - 1) hN1 (m + 1),
        Function.iterate_succ_apply']
      have hnot : ¬ ((c.length - 1) + 1 < c.length) := by omega
      simp only [recStep, hnot, ↓reduceDIte]
      have hsum1 : ∑ i : Fin c.length, c.get i *
          ((recStep c.length fun i => c.get i)^[m] fun i => u0.getD i 0) (Fin.rev i) =
          ∑ i : Fin c.length, c.get (Fin.rev i) *
            ((recStep c.length fun i => c.get i)^[m] fun i => u0.getD i 0) i := by
        refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i => ?_
        simp
      rw [hsum1]
      refine Fintype.sum_equiv (finCongr hrev_len).symm _ _ fun i => ?_
      have hcrev : c.reverse.get ((finCongr hrev_len).symm i) = c.get (Fin.rev i) := by
        have hval : ((finCongr hrev_len).symm i).val = i.val := rfl
        simp only [List.get_eq_getElem, hval, List.getElem_reverse, Fin.val_rev]
        congr 1
        omega
      rw [hcrev, recStep_iterate_apply_bridge _ _ hcpos i.val i.isLt m]
      rfl

theorem recSeqList_dominance_decidable (hPos : positivitySimple) :
    ∃ h : (List ℤ × List ℤ) × (List ℤ × List ℤ) → Bool, Computable h ∧
      ∀ c₁ u₁ c₂ u₂ : List ℤ, IsSimpleList c₁.reverse u₁ → IsSimpleList c₂.reverse u₂ →
        (h ((c₁, u₁), (c₂, u₂)) = true ↔
          ∀ k : ℕ, recSeqList c₁ u₁ k ≤ recSeqList c₂ u₂ k) := by
  obtain ⟨h, hh_comp, hh_spec⟩ := simpleRecurrence_dominance_decidable hPos
  have hrev_comp : Computable (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      ((p.1.1.reverse, p.1.2), (p.2.1.reverse, p.2.2))) :=
    (Primrec.pair (Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))).to_comp
  refine ⟨fun p => h ((p.1.1.reverse, p.1.2), (p.2.1.reverse, p.2.2)), hh_comp.comp hrev_comp, ?_⟩
  intro c₁ u₁ c₂ u₂ h₁ h₂
  have hl1 : u₁.length = c₁.length := h₁.1.trans List.length_reverse
  have hl2 : u₂.length = c₂.length := h₂.1.trans List.length_reverse
  rw [hh_spec c₁.reverse u₁ c₂.reverse u₂ h₁ h₂]
  refine forall_congr' fun k => ?_
  rw [recSeqList_eq_listRecurrence_reverse c₁ u₁ hl1 k,
    recSeqList_eq_listRecurrence_reverse c₂ u₂ hl2 k]

theorem recSeqList_ultimate_dominance_decidable (hUlt : ultimatePositivitySimple) :
    ∃ h : (List ℤ × List ℤ) × (List ℤ × List ℤ) → Bool, Computable h ∧
      ∀ c₁ u₁ c₂ u₂ : List ℤ, IsSimpleList c₁.reverse u₁ → IsSimpleList c₂.reverse u₂ →
        (h ((c₁, u₁), (c₂, u₂)) = true ↔
          ∀ᶠ k in Filter.atTop, recSeqList c₁ u₁ k ≤ recSeqList c₂ u₂ k) := by
  obtain ⟨h, hh_comp, hh_spec⟩ := simpleRecurrence_ultimate_dominance_decidable hUlt
  have hrev_comp : Computable (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      ((p.1.1.reverse, p.1.2), (p.2.1.reverse, p.2.2))) :=
    (Primrec.pair (Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))).to_comp
  refine ⟨fun p => h ((p.1.1.reverse, p.1.2), (p.2.1.reverse, p.2.2)), hh_comp.comp hrev_comp, ?_⟩
  intro c₁ u₁ c₂ u₂ h₁ h₂
  have hl1 : u₁.length = c₁.length := h₁.1.trans List.length_reverse
  have hl2 : u₂.length = c₂.length := h₂.1.trans List.length_reverse
  rw [hh_spec c₁.reverse u₁ c₂.reverse u₂ h₁ h₂]
  simp only [recSeqList_eq_listRecurrence_reverse c₁ u₁ hl1,
    recSeqList_eq_listRecurrence_reverse c₂ u₂ hl2]

end DominanceDecidability

end Part1SquarefreeLCM

/-! ## 3. Part 2 — Convex Polytope Invariance, Ultimate Trapping, Escape & Explicit Trapping Time -/

section Part2PolytopeDecidability

section IntegerCharpolyAndMatrixRecurrence

def intPolyAdd (a b : List ℤ) : List ℤ :=
  (List.range (max a.length b.length)).map (fun i => a.getD i 0 + b.getD i 0)

def intPolyScale (c : ℤ) (a : List ℤ) : List ℤ :=
  a.map (c * ·)

def intPolyMul (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map fun k =>
    ((List.range (k + 1)).map (fun i => a.getD i 0 * b.getD (k - i) 0)).sum

def detPolyListAux : ℕ → List (List (List ℤ)) → List ℤ
  | 0, _ => [1]
  | _, [] => [1]
  | fuel + 1, row0 :: rest =>
    (List.range row0.length).foldl
      (fun acc j =>
        let sign : ℤ := if j % 2 = 0 then 1 else -1
        let minor := rest.map (fun r => r.eraseIdx j)
        intPolyAdd acc (intPolyScale sign (intPolyMul (row0.getD j []) (detPolyListAux fuel minor))))
      []

def detPolyList (A : List (List (List ℤ))) : List ℤ :=
  detPolyListAux A.length A

def charmatrixList (M : List (List ℤ)) : List (List (List ℤ)) :=
  let N := M.length
  (List.range N).map fun i =>
    (List.range N).map fun j =>
      let mij := (M.getD i []).getD j 0
      if i = j then [-mij, 1] else [-mij]

def charpolyList (M : List (List ℤ)) : List ℤ :=
  detPolyList (charmatrixList M)

def dotList (v w : List ℤ) : ℤ :=
  ((List.range (min v.length w.length)).map (fun i => v.getD i 0 * w.getD i 0)).sum

def matVecMulList (M : List (List ℤ)) (x : List ℤ) : List ℤ :=
  M.map (fun row => dotList row x)

/-- Forward-order recurrence `(c, u0)` for `listRecurrence` of `k ↦ ∑ i, v_i (M^k x)_i`. -/
def matrixLinFuncRecList (M : List (List ℤ)) (x v : List ℤ) : List ℤ × List ℤ :=
  let N := M.length
  let p := charpolyList M
  let c := (List.range N).map (fun i => -(p.getD i 0))
  let u0 := (List.range N).map (fun k => dotList v ((matVecMulList M)^[k] x))
  (c, u0)

lemma intPolyOfList_intPolyAdd (a b : List ℤ) :
    intPolyOfList (intPolyAdd a b) = intPolyOfList a + intPolyOfList b := by
  ext k
  rw [intPolyOfList_coeff, Polynomial.coeff_add, intPolyOfList_coeff, intPolyOfList_coeff]
  dsimp only [intPolyAdd]
  by_cases hk : k < max a.length b.length
  · simp [List.getD_eq_getElem?_getD, hk]
  · have ha : a.length ≤ k := by omega
    have hb : b.length ≤ k := by omega
    have hge : (List.range (max a.length b.length)).length ≤ k := by
      rw [List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simpa [List.length_map, List.length_range] using hge),
        List.getElem?_eq_none ha, List.getElem?_eq_none hb]
    simp

lemma intPolyOfList_intPolyScale (c : ℤ) (a : List ℤ) :
    intPolyOfList (intPolyScale c a) = Polynomial.C c * intPolyOfList a := by
  induction a with
  | nil => simp [intPolyScale, intPolyOfList]
  | cons x xs ih =>
    change intPolyOfList ((c * x) :: intPolyScale c xs) = _
    simp only [intPolyOfList, map_mul, ih]
    ring

private lemma list_sum_map_range_int (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma intPolyOfList_intPolyMul (a b : List ℤ) :
    intPolyOfList (intPolyMul a b) = intPolyOfList a * intPolyOfList b := by
  ext k
  rw [intPolyOfList_coeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [intPolyOfList_coeff]
  dsimp only [intPolyMul]
  by_cases hk : k < a.length + b.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some]
    rw [list_sum_map_range_int]
  · have hge : (List.range (a.length + b.length)).length ≤ k := by
      rw [List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [List.length_map, List.length_range] using hge)]
    simp only [Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hia : i < a.length
    · have hib : b.length ≤ k - i := by omega
      rw [List.getD_eq_getElem?_getD (l := b), List.getElem?_eq_none hib]
      simp
    · rw [List.getD_eq_getElem?_getD (l := a), List.getElem?_eq_none (Nat.le_of_not_gt hia)]
      simp

lemma primrec_intPolyAdd : Primrec₂ intPolyAdd := by
  have hlen : Primrec (fun p : List ℤ × List ℤ => List.range (max p.1.length p.2.length)) :=
    Primrec.list_range.comp
      (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
  exact Primrec.to₂ <| Primrec.list_map hlen <| Primrec.to₂ <|
    primrec_int_add.comp
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_intPolyScale : Primrec₂ intPolyScale :=
  Primrec.to₂ <| Primrec.list_map Primrec.snd <| Primrec.to₂ <|
    primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

lemma primrec_intPolyMul : Primrec₂ intPolyMul := by
  have hlen : Primrec (fun p : List ℤ × List ℤ => List.range (p.1.length + p.2.length)) :=
    Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
  have hinner : Primrec₂ (fun (p : List ℤ × List ℤ) (k : ℕ) =>
      ((List.range (k + 1)).map (fun i => p.1.getD i 0 * p.2.getD (k - i) 0)).sum) :=
    Primrec.to₂ <| primrec_list_sum_int <|
      Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) <| Primrec.to₂ <|
        primrec_int_mul.comp
          ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact Primrec.to₂ <| Primrec.list_map hlen hinner

private lemma detPolyListAux_eq_length :
    ∀ (n : ℕ) (A : List (List (List ℤ))),
      A.length ≤ n → detPolyListAux n A = detPolyList A
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => rfl
  | n + 1, row0 :: rest, h => by
    have hrest : rest.length ≤ n := by simp at h; omega
    change _ = detPolyListAux (rest.length + 1) (row0 :: rest)
    dsimp only [detPolyListAux]
    congr 1
    funext acc j
    have hmin_len : (rest.map (fun r => r.eraseIdx j)).length = rest.length := List.length_map _
    rw [detPolyListAux_eq_length n _ (by rw [hmin_len]; exact hrest),
      detPolyListAux_eq_length rest.length _ (by rw [hmin_len])]

private lemma detPolyList_nil : detPolyList [] = [1] := rfl

private lemma detPolyList_cons (row0 : List (List ℤ)) (rest : List (List (List ℤ))) :
    detPolyList (row0 :: rest) =
      (List.range row0.length).foldl
        (fun acc j =>
          let sign : ℤ := if j % 2 = 0 then 1 else -1
          let minor := rest.map (fun r => r.eraseIdx j)
          intPolyAdd acc (intPolyScale sign (intPolyMul (row0.getD j []) (detPolyList minor))))
        [] := by
  dsimp only [detPolyList, detPolyListAux]
  simp only [List.length_cons]
  dsimp only [detPolyListAux]
  congr 1
  funext acc j
  have hmin_len : (rest.map (fun r => r.eraseIdx j)).length = rest.length := List.length_map _
  have h1 := detPolyListAux_eq_length rest.length (rest.map (fun r => r.eraseIdx j)) (by rw [hmin_len])
  rw [h1]
  change intPolyAdd acc (intPolyScale (if j % 2 = 0 then 1 else -1)
    (intPolyMul (row0.getD j []) (detPolyListAux (rest.map (fun r => r.eraseIdx j)).length _))) = _
  rw [hmin_len]

lemma primrec_detPolyList : Primrec detPolyList := by
  let children (A : List (List (List ℤ))) : List (List (List (List ℤ))) :=
    match A with
    | [] => []
    | row0 :: rest => (List.range row0.length).map (fun j => rest.map (fun r => r.eraseIdx j))
  have hchildren : Primrec children :=
    (Primrec.list_casesOn Primrec.id (Primrec.const ([] : List (List (List (List ℤ))))) <|
      Primrec.to₂ <|
        Primrec.list_map
          (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.to₂ <|
            Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) <| Primrec.to₂ <|
              primrec_list_eraseIdx.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).of_eq
      fun A => by cases A <;> rfl
  let body (A : List (List (List ℤ))) (minors : List (List ℤ)) : List ℤ :=
    match A with
    | [] => [1]
    | row0 :: _ =>
      (List.range row0.length).foldl
        (fun acc j =>
          let sign : ℤ := if j % 2 = 0 then 1 else -1
          intPolyAdd acc (intPolyScale sign (intPolyMul (row0.getD j []) (minors.getD j []))))
        []
  let step (A : List (List (List ℤ))) (minors : List (List ℤ)) : Option (List ℤ) :=
    some (body A minors)
  have hstep : Primrec₂ step := by
    have hcons : Primrec (fun q : (List (List (List ℤ)) × List (List ℤ)) ×
        (List (List ℤ) × List (List (List ℤ))) =>
        (List.range q.2.1.length).foldl
          (fun acc j =>
            let sign : ℤ := if j % 2 = 0 then 1 else -1
            intPolyAdd acc (intPolyScale sign (intPolyMul (q.2.1.getD j []) (q.1.2.getD j []))))
          []) := by
      have hrange : Primrec (fun q : (List (List (List ℤ)) × List (List ℤ)) ×
          (List (List ℤ) × List (List (List ℤ))) => List.range q.2.1.length) :=
        Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      have hsign : Primrec (fun p : ((List (List (List ℤ)) × List (List ℤ)) ×
          (List (List ℤ) × List (List (List ℤ)))) × (List ℤ × ℕ) =>
          if p.2.2 % 2 = 0 then (1 : ℤ) else -1) :=
        Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2))
          (Primrec.const 0)) (Primrec.const (1 : ℤ)) (Primrec.const (-1 : ℤ))
      have hrowj : Primrec (fun p : ((List (List (List ℤ)) × List (List ℤ)) ×
          (List (List ℤ) × List (List (List ℤ)))) × (List ℤ × ℕ) =>
          p.1.2.1.getD p.2.2 []) :=
        (Primrec.list_getD ([] : List ℤ)).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)
      have hminj : Primrec (fun p : ((List (List (List ℤ)) × List (List ℤ)) ×
          (List (List ℤ) × List (List (List ℤ)))) × (List ℤ × ℕ) =>
          p.1.1.2.getD p.2.2 []) :=
        (Primrec.list_getD ([] : List ℤ)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)
      exact Primrec.list_foldl hrange (Primrec.const ([] : List ℤ)) <| Primrec.to₂ <|
        primrec_intPolyAdd.comp (Primrec.fst.comp Primrec.snd)
          (primrec_intPolyScale.comp hsign (primrec_intPolyMul.comp hrowj hminj))
    have hbody : Primrec (Function.uncurry body) :=
      (Primrec.list_casesOn Primrec.fst (Primrec.const ([1] : List ℤ)) (Primrec.to₂ hcons)).of_eq
        fun ⟨A, minors⟩ => by cases A <;> rfl
    exact Primrec.to₂ (Primrec.option_some.comp hbody)
  refine Primrec.nat_omega_rec' detPolyList Primrec.list_length hchildren hstep ?_ ?_
  · intro A A' hA'
    cases A with
    | nil => simp [children] at hA'
    | cons row0 rest =>
      simp only [children, List.mem_map, List.mem_range] at hA'
      rcases hA' with ⟨j, _, rfl⟩
      simp [List.length_map]
  · intro A
    cases A with
    | nil => simp [step, body, detPolyList_nil]
    | cons row0 rest =>
      simp only [step, body, children, List.map_map, Option.some.injEq]
      rw [detPolyList_cons]
      have hcongr : ∀ (l : List ℕ) (acc : List ℤ),
          (∀ j ∈ l, j < row0.length) →
          l.foldl (fun acc j =>
            intPolyAdd acc (intPolyScale (if j % 2 = 0 then 1 else -1)
              (intPolyMul (row0.getD j []) (((List.range row0.length).map
                (detPolyList ∘ fun j => rest.map (fun r => r.eraseIdx j))).getD j [])))) acc =
          l.foldl (fun acc j =>
            intPolyAdd acc (intPolyScale (if j % 2 = 0 then 1 else -1)
              (intPolyMul (row0.getD j []) (detPolyList (rest.map (fun r => r.eraseIdx j)))))) acc := by
        intro l acc hl
        induction l generalizing acc with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.foldl_cons]
          have hx : x < row0.length := hl x (by simp)
          have hget : ((List.range row0.length).map
              (detPolyList ∘ fun j => rest.map (fun r => r.eraseIdx j))).getD x [] =
              detPolyList (rest.map (fun r => r.eraseIdx x)) := by
            simp [List.getD_eq_getElem?_getD, hx]
          rw [hget]
          exact ih _ fun y hy => hl y (by simp [hy])
      exact hcongr (List.range row0.length) [] fun j hj => List.mem_range.mp hj

private lemma eraseIdx_getD {α : Type*} {n : ℕ} (l : List α) (d : α) (j : Fin (n + 1)) (k : Fin n)
    (hl : l.length = n + 1) :
    (l.eraseIdx j.val).getD k.val d = l.getD (j.succAbove k).val d := by
  have hlen : (l.eraseIdx j.val).length = n := by
    rw [List.length_eraseIdx_of_lt (by omega), hl]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  by_cases h : k.val < j.val
  · have hlt : Fin.castSucc k < j := by simp [Fin.lt_def, h]
    have hsucc : (j.succAbove k).val = k.val := by
      simp [Fin.succAbove, hlt]
    rw [List.getElem_eraseIdx_of_lt (by omega) h]
    congr 1
    exact hsucc.symm
  · have hge : j.val ≤ k.val := Nat.le_of_not_gt h
    have hnot : ¬ (Fin.castSucc k < j) := by simp [Fin.lt_def]; exact hge
    have hsucc : (j.succAbove k).val = k.val + 1 := by
      simp [Fin.succAbove, hnot]
    rw [List.getElem_eraseIdx_of_ge (by omega) hge]
    congr 1
    exact hsucc.symm

lemma intPolyOfList_detPolyList :
    ∀ (N : ℕ) (A : List (List (List ℤ))),
      A.length = N → (∀ r ∈ A, r.length = N) →
      intPolyOfList (detPolyList A) =
        (Matrix.of (fun i j : Fin N => intPolyOfList ((A.getD i.val []).getD j.val []))).det
  | 0, [], _, _ => by
    rw [detPolyList_nil]
    simp [intPolyOfList]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | N + 1, [], hlen, _ => by simp at hlen
  | N + 1, row0 :: rest, hlen, hrows => by
    have hrow0 : row0.length = N + 1 := hrows row0 (by simp)
    have hrest_len : rest.length = N := by simp at hlen; omega
    have hrest_rows : ∀ r ∈ rest, r.length = N + 1 := fun r hr => hrows r (by simp [hr])
    let M : Matrix (Fin (N + 1)) (Fin (N + 1)) (Polynomial ℤ) :=
      Matrix.of fun i j => intPolyOfList (((row0 :: rest).getD i.val []).getD j.val [])
    change intPolyOfList (detPolyList (row0 :: rest)) = M.det
    rw [Matrix.det_succ_row_zero M, detPolyList_cons]
    have hfold : ∀ (m : ℕ) (hm : m ≤ N + 1),
        intPolyOfList ((List.range m).foldl (fun acc j =>
          intPolyAdd acc (intPolyScale (if j % 2 = 0 then 1 else -1)
            (intPolyMul (row0.getD j []) (detPolyList (rest.map (fun r => r.eraseIdx j)))))) []) =
        ∑ j ∈ Finset.range m,
          (if hj : j < N + 1 then
            (-1 : Polynomial ℤ) ^ j * M 0 ⟨j, hj⟩ *
              (M.submatrix Fin.succ (Fin.succAbove ⟨j, hj⟩)).det
          else 0) := by
      intro m hm
      induction m with
      | zero => simp [intPolyOfList]
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            intPolyOfList_intPolyAdd, ih (Nat.le_of_succ_le hm), Finset.sum_range_succ]
        have hmN : m < N + 1 := hm
        simp only [hmN, ↓reduceDIte]
        congr 1
        rw [intPolyOfList_intPolyScale, intPolyOfList_intPolyMul]
        have hsign : (Polynomial.C (if m % 2 = 0 then (1 : ℤ) else -1) : Polynomial ℤ) = (-1) ^ m := by
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · split_ifs
            · simp only [Polynomial.C_1, ← two_mul, pow_mul]
              norm_num
            · omega
          · split_ifs
            · omega
            · simp only [map_neg, Polynomial.C_1, pow_add, pow_mul]
              norm_num
        have hM0 : M 0 ⟨m, hmN⟩ = intPolyOfList (row0.getD m []) := by simp [M]
        have hsub : intPolyOfList (detPolyList (rest.map (fun r => r.eraseIdx m))) =
            (M.submatrix Fin.succ (Fin.succAbove ⟨m, hmN⟩)).det := by
          have hminor_len : (rest.map (fun r => r.eraseIdx m)).length = N := by
            rw [List.length_map, hrest_len]
          have hminor_rows : ∀ r' ∈ rest.map (fun r => r.eraseIdx m), r'.length = N := by
            intro r' hr'
            rw [List.mem_map] at hr'
            rcases hr' with ⟨r, hr, rfl⟩
            rw [List.length_eraseIdx_of_lt (by rw [hrest_rows r hr]; exact hmN), hrest_rows r hr]
            omega
          rw [intPolyOfList_detPolyList N (rest.map (fun r => r.eraseIdx m)) hminor_len hminor_rows]
          congr 1
          ext i k
          simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.val_succ, M, List.getD_cons_succ]
          have hi : i.val < rest.length := by rw [hrest_len]; exact i.isLt
          rw [List.getD_eq_getElem?_getD (l := rest.map (fun r => r.eraseIdx m)),
            List.getElem?_map, List.getElem?_eq_getElem hi]
          simp only [Option.map_some, Option.getD_some]
          rw [List.getD_eq_getElem?_getD (l := rest), List.getElem?_eq_getElem hi, Option.getD_some]
          rw [eraseIdx_getD _ [] ⟨m, hmN⟩ k (hrest_rows _ (List.getElem_mem hi))]
        rw [hsign, hM0, hsub]
        ring
    rw [hrow0, hfold (N + 1) le_rfl, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]

lemma primrec_charmatrixList : Primrec charmatrixList := by
  have hlen : Primrec (fun M : List (List ℤ) => List.range M.length) :=
    Primrec.list_range.comp Primrec.list_length
  have hrow : Primrec₂ (fun (M : List (List ℤ)) (i : ℕ) =>
      (List.range M.length).map fun j =>
        let mij := (M.getD i []).getD j 0
        if i = j then [-mij, 1] else [-mij]) := by
    have hmij : Primrec (fun p : (List (List ℤ) × ℕ) × ℕ =>
        (p.1.1.getD p.1.2 []).getD p.2 (0 : ℤ)) :=
      (Primrec.list_getD (0 : ℤ)).comp
        ((Primrec.list_getD ([] : List ℤ)).comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd
    have hneg : Primrec (fun p : (List (List ℤ) × ℕ) × ℕ => -((p.1.1.getD p.1.2 []).getD p.2 (0 : ℤ))) :=
      primrec_int_neg.comp hmij
    exact Primrec.to₂ <| Primrec.list_map (hlen.comp Primrec.fst) <| Primrec.to₂ <|
      Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.list_cons.comp hneg (Primrec.const [(1 : ℤ)]))
        (Primrec.list_cons.comp hneg (Primrec.const ([] : List ℤ)))
  exact Primrec.list_map hlen hrow

lemma primrec_charpolyList : Primrec charpolyList :=
  primrec_detPolyList.comp primrec_charmatrixList

lemma intPolyOfList_charpolyList {N : ℕ} (M : List (List ℤ)) (hM : M.length = N) :
    intPolyOfList (charpolyList M) =
      (Matrix.of (fun i j : Fin N => (M.getD i.val []).getD j.val 0)).charpoly := by
  dsimp only [charpolyList]
  have hcl_len : (charmatrixList M).length = N := by simp [charmatrixList, hM]
  have hcl_rows : ∀ r ∈ charmatrixList M, r.length = N := by
    intro r hr
    simp only [charmatrixList, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨i, _, rfl⟩
    simp [hM]
  rw [intPolyOfList_detPolyList N (charmatrixList M) hcl_len hcl_rows]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply]
  have hi : i.val < M.length := by rw [hM]; exact i.isLt
  have hj : j.val < M.length := by rw [hM]; exact j.isLt
  dsimp only [charmatrixList]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, intPolyOfList, map_neg, mul_zero, add_zero, Polynomial.C_1,
      mul_one]
    ring
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [hval, ↓reduceIte, intPolyOfList, map_neg, mul_zero, add_zero, hij]
    ring

lemma primrec_dotList : Primrec₂ dotList :=
  Primrec.to₂ <| primrec_list_sum_int <|
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
      (Primrec.to₂ <| primrec_int_mul.comp
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primrec_matVecMulList : Primrec₂ matVecMulList :=
  Primrec.to₂ <| Primrec.list_map Primrec.fst <| Primrec.to₂ <|
    primrec_dotList.comp Primrec.snd (Primrec.snd.comp Primrec.fst)

lemma primrec_matrixLinFuncRecList :
    Primrec (fun p : List (List ℤ) × List ℤ × List ℤ => matrixLinFuncRecList p.1 p.2.1 p.2.2) := by
  have hc : Primrec (fun p : List (List ℤ) × List ℤ × List ℤ =>
      (List.range p.1.length).map (fun i => -((charpolyList p.1).getD i 0))) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) <| Primrec.to₂ <|
      primrec_int_neg.comp
        ((Primrec.list_getD (0 : ℤ)).comp (primrec_charpolyList.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have hpow : Primrec₂ (fun (p : List (List ℤ) × List ℤ × List ℤ) (k : ℕ) =>
      (matVecMulList p.1)^[k] p.2.1) :=
    Primrec.to₂ <| Primrec.nat_iterate Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.to₂ <| primrec_matVecMulList.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have hu0 : Primrec (fun p : List (List ℤ) × List ℤ × List ℤ =>
      (List.range p.1.length).map (fun k => dotList p.2.2 ((matVecMulList p.1)^[k] p.2.1))) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) <|
      Primrec.to₂ <| primrec_dotList.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hpow
  exact Primrec.pair hc hu0

private lemma dotList_eq_sum {N : ℕ} (v w : List ℤ) (hv : v.length = N) (hw : w.length = N) :
    dotList v w = ∑ i : Fin N, v.getD i.val 0 * w.getD i.val 0 := by
  dsimp only [dotList]
  rw [hv, hw, min_self, list_sum_map_range_int, ← Fin.sum_univ_eq_sum_range _ N]

private lemma matVecMulList_length (M : List (List ℤ)) (x : List ℤ) :
    (matVecMulList M x).length = M.length := by
  simp [matVecMulList]

private lemma matVecMulList_eq {N : ℕ} (M : List (List ℤ)) (x : List ℤ)
    (hM : M.length = N) (hrows : ∀ r ∈ M, r.length = N) (hx : x.length = N) :
    ∀ i : Fin N, (matVecMulList M x).getD i.val 0 =
      (Matrix.of (fun a b : Fin N => (M.getD a.val []).getD b.val 0) *ᵥ
        (fun b : Fin N => x.getD b.val 0)) i := by
  intro i
  have hi : i.val < M.length := by rw [hM]; exact i.isLt
  dsimp only [matVecMulList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hrow := hrows M[i.val] (List.getElem_mem hi)
  rw [dotList_eq_sum _ _ hrow hx]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem?_getD (l := M), List.getElem?_eq_getElem hi]
  simp

lemma matVecMulList_iterate_eq {N : ℕ} (M : List (List ℤ)) (x : List ℤ)
    (hM : M.length = N) (hrows : ∀ r ∈ M, r.length = N) (hx : x.length = N) :
    ∀ k : ℕ, ((matVecMulList M)^[k] x).length = N ∧
      ∀ i : Fin N, ((matVecMulList M)^[k] x).getD i.val 0 =
        ((Matrix.of (fun a b : Fin N => (M.getD a.val []).getD b.val 0) ^ k) *ᵥ
          (fun b : Fin N => x.getD b.val 0)) i := by
  intro k
  induction k with
  | zero => refine ⟨hx, fun i => by simp⟩
  | succ k ih =>
    rcases ih with ⟨hlen, hvec⟩
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [matVecMulList_length, hM], fun i => ?_⟩
    rw [matVecMulList_eq M _ hM hrows hlen i]
    have hveceq : (fun b : Fin N => ((matVecMulList M)^[k] x).getD b.val 0) =
        (Matrix.of (fun a b : Fin N => (M.getD a.val []).getD b.val 0) ^ k) *ᵥ
          (fun b : Fin N => x.getD b.val 0) := funext hvec
    rw [hveceq, pow_succ', Matrix.mulVec_mulVec]

lemma intRecCharPoly_neg_charpoly {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) :
    intRecCharPoly (fun i : Fin N => -(M.charpoly.coeff i.val)) = M.charpoly := by
  ext j
  by_cases hj : j < N
  · rw [intRecCharPoly_coeff_lt _ hj, neg_neg]
  · have hge : N ≤ j := Nat.le_of_not_gt hj
    by_cases heq : j = N
    · subst j
      have h1 : (intRecCharPoly (fun i : Fin N => -(M.charpoly.coeff i.val))).coeff N = 1 := by
        have hlc := (intRecCharPoly_monic (fun i : Fin N => -(M.charpoly.coeff i.val))).leadingCoeff
        rwa [Polynomial.leadingCoeff, intRecCharPoly_natDegree] at hlc
      have h2 : M.charpoly.coeff N = 1 := by
        have hlc := M.charpoly_monic.leadingCoeff
        rwa [Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hlc
      rw [h1, h2]
    · have hgt : N < j := lt_of_le_of_ne hge (Ne.symm heq)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [intRecCharPoly_natDegree]; exact hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simp [Matrix.charpoly_natDegree_eq_dim]; exact hgt)]

/-- Cayley–Hamilton recurrence for `k ↦ ∑ i, v i * (M ^ k *ᵥ x) i`. -/
theorem linearFunc_isLinearRecurrence {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (x v : Fin N → ℤ) :
    IsLinearRecurrence (fun i : Fin N => -(M.charpoly.coeff i.val))
      (fun k => ∑ i : Fin N, v i * (M ^ k *ᵥ x) i) := by
  intro m
  have hch := Matrix.aeval_self_charpoly M
  have hdeg : M.charpoly.natDegree = N := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hmonic : M.charpoly.coeff N = 1 := by
    have hlc := M.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  have haeval : M.charpoly.aeval M =
      M ^ N + ∑ j : Fin N, M.charpoly.coeff j.val • M ^ j.val := by
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hmonic, one_smul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j => M.charpoly.coeff j • M ^ j) N]
  rw [hch] at haeval
  have hmat : M ^ (m + N) + ∑ j : Fin N, M.charpoly.coeff j.val • M ^ (m + j.val) = 0 := by
    have hmul : (M ^ N + ∑ j : Fin N, M.charpoly.coeff j.val • M ^ j.val) * M ^ m = 0 := by
      rw [← haeval, zero_mul]
    rw [add_mul, Finset.sum_mul] at hmul
    rw [add_comm m N, pow_add]
    convert hmul using 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, add_comm m j.val, pow_add]
  have hvec : (M ^ (m + N) + ∑ j : Fin N, M.charpoly.coeff j.val • M ^ (m + j.val)) *ᵥ x = 0 := by
    rw [hmat, Matrix.zero_mulVec]
  rw [Matrix.add_mulVec, Matrix.sum_mulVec] at hvec
  have hvec' : ∀ i : Fin N, (M ^ (m + N) *ᵥ x) i +
      ∑ j : Fin N, M.charpoly.coeff j.val * (M ^ (m + j.val) *ᵥ x) i = 0 := by
    intro i
    have hi := congrFun hvec i
    simp only [Pi.add_apply, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hi
    exact hi
  have hdot : (∑ i : Fin N, v i *
      ((M ^ (m + N) *ᵥ x) i + ∑ j : Fin N, M.charpoly.coeff j.val * (M ^ (m + j.val) *ᵥ x) i)) = 0 := by
    simp [hvec']
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hdot
  have hsum_eq : (∑ i : Fin N, ∑ j : Fin N, v i * (M.charpoly.coeff j.val * (M ^ (m + j.val) *ᵥ x) i)) =
      ∑ j : Fin N, M.charpoly.coeff j.val * (∑ i : Fin N, v i * (M ^ (m + j.val) *ᵥ x) i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum_eq] at hdot
  simp only [neg_mul, Finset.sum_neg_distrib]
  omega

theorem listRecurrence_matrixLinFuncRecList {N : ℕ} (M : List (List ℤ)) (x v : List ℤ)
    (hM : M.length = N) (hrows : ∀ r ∈ M, r.length = N) (hx : x.length = N) (hv : v.length = N) :
    let res := matrixLinFuncRecList M x v
    let M_mat : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => (M.getD i.val []).getD j.val 0
    let x_vec : Fin N → ℤ := fun i => x.getD i.val 0
    let v_vec : Fin N → ℤ := fun i => v.getD i.val 0
    res.1.length = N ∧ res.2.length = N ∧
      recurrenceCharPoly (fun i : Fin res.1.length => res.1.get i) =
        M_mat.charpoly.map (Int.castRingHom ℚ) ∧
      ∀ k : ℕ, listRecurrence res.1 res.2 k = ∑ i : Fin N, v_vec i * (M_mat ^ k *ᵥ x_vec) i := by
  intro res M_mat x_vec v_vec
  have hc_len : res.1.length = N := by simp [res, matrixLinFuncRecList, hM]
  have hu_len : res.2.length = N := by simp [res, matrixLinFuncRecList, hM]
  have hget_eq : ∀ i : Fin res.1.length, res.1.get i = -(M_mat.charpoly.coeff i.val) := by
    intro i
    have hi : i.val < M.length := by rw [hM, ← hc_len]; exact i.isLt
    change ((List.range M.length).map (fun j => -((charpolyList M).getD j 0)))[i.val] = _
    simp only [List.getElem_map, List.getElem_range]
    rw [← intPolyOfList_coeff, intPolyOfList_charpolyList M hM]
  have hc_char : recurrenceCharPoly (fun i : Fin res.1.length => res.1.get i) =
      M_mat.charpoly.map (Int.castRingHom ℚ) := by
    rw [← intRecCharPoly_map_cast]
    congr 1
    rw [← intRecCharPoly_neg_charpoly M_mat]
    dsimp only [intRecCharPoly]
    congr 1
    · rw [hc_len]
    · refine Fintype.sum_equiv (finCongr hc_len) _ _ fun i => ?_
      rw [hget_eq i]
      rfl
  refine ⟨hc_len, hu_len, hc_char, ?_⟩
  refine listRecurrence_eq_of_recurrence res.1 res.2 (hu_len.trans hc_len.symm)
    (fun k => ∑ i : Fin N, v_vec i * (M_mat ^ k *ᵥ x_vec) i) (fun j => ?_) ?_
  · have hj : j.val < M.length := by rw [hM, ← hc_len]; exact j.isLt
    have hu_j : res.2.getD j.val 0 = dotList v ((matVecMulList M)^[j.val] x) := by
      dsimp only [res, matrixLinFuncRecList]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
      rfl
    rw [hu_j]
    obtain ⟨hlenj, hvecj⟩ := matVecMulList_iterate_eq M x hM hrows hx j.val
    rw [dotList_eq_sum _ _ hv hlenj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hvecj i]
  · intro m
    have hlin := linearFunc_isLinearRecurrence M_mat x_vec v_vec m
    have hm_eq : m + res.1.length = m + N := by rw [hc_len]
    rw [hm_eq, hlin]
    refine (Fintype.sum_equiv (finCongr hc_len) _ _ fun i => ?_).symm
    dsimp only
    rw [hget_eq i]
    rfl

end IntegerCharpolyAndMatrixRecurrence

section ScalingCharpolySeparability

lemma charpoly_smul_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) (hc : c ≠ 0) :
    (c • M).charpoly =
      Polynomial.C (c ^ n) * M.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) := by
  have hmat : (c • M).charmatrix =
      Matrix.map (Polynomial.C c • (Matrix.scalar (Fin n) (Polynomial.C c⁻¹ * Polynomial.X) -
        M.map Polynomial.C)) id := by
    ext i j
    simp only [Matrix.charmatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul, id_eq]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc,
        Polynomial.C_1, one_mul]
    · simp only [hij, ↓reduceIte, zero_sub, mul_neg, Polynomial.C_mul]
  have hdet : (c • M).charpoly = (Polynomial.C c •
      (Matrix.scalar (Fin n) (Polynomial.C c⁻¹ * Polynomial.X) - M.map Polynomial.C)).det := by
    simpa [Matrix.charpoly] using congrArg Matrix.det hmat
  rw [hdet, Matrix.det_smul, Fintype.card_fin, ← Polynomial.C_pow]
  congr 1
  have hcomp : M.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) =
      (M.charmatrix.map (Polynomial.compRingHom (Polynomial.C c⁻¹ * Polynomial.X))).det := by
    change (Polynomial.compRingHom (Polynomial.C c⁻¹ * Polynomial.X)) M.charpoly = _
    rw [Matrix.charpoly, RingHom.map_det]
    rfl
  rw [hcomp]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
    Matrix.charmatrix_apply]
  change _ = (Polynomial.compRingHom (Polynomial.C c⁻¹ * Polynomial.X)) _
  simp only [Polynomial.coe_compRingHom]
  by_cases hij : i = j
  · subst hij
    simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  · simp [hij, Polynomial.C_comp]

lemma charpoly_smul_separable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) (hc : c ≠ 0)
    (hsep : M.charpoly.Separable) :
    (c • M).charpoly.Separable := by
  rw [charpoly_smul_eq M c hc]
  have hunit : IsUnit (Polynomial.C (c ^ n)) :=
    Polynomial.isUnit_C.mpr (pow_ne_zero n hc).isUnit
  refine Polynomial.Separable.unit_mul hunit ?_
  rw [Polynomial.separable_def'] at hsep ⊢
  rcases hsep with ⟨a, b, hab⟩
  set s : Polynomial ℚ := Polynomial.C c⁻¹ * Polynomial.X
  refine ⟨a.comp s, b.comp s * Polynomial.C c, ?_⟩
  have hderiv : Polynomial.derivative (M.charpoly.comp s) =
      (Polynomial.derivative M.charpoly).comp s * Polynomial.C c⁻¹ := by
    have hs : Polynomial.derivative s = Polynomial.C c⁻¹ := by simp [s]
    rw [Polynomial.derivative_comp, hs, mul_comm]
  have hcomp_eq := congrArg (fun p : Polynomial ℚ => p.comp s) hab
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] at hcomp_eq
  rw [hderiv]
  calc a.comp s * M.charpoly.comp s + (b.comp s * Polynomial.C c) *
        ((Polynomial.derivative M.charpoly).comp s * Polynomial.C c⁻¹)
      = a.comp s * M.charpoly.comp s + b.comp s * (Polynomial.derivative M.charpoly).comp s *
          (Polynomial.C c * Polynomial.C c⁻¹) := by ring
    _ = a.comp s * M.charpoly.comp s + b.comp s * (Polynomial.derivative M.charpoly).comp s := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, mul_one]
    _ = 1 := hcomp_eq

lemma charpoly_smul_coeff_zero_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) (hc : c ≠ 0)
    (hdet : M.det ≠ 0) :
    (c • M).charpoly.coeff 0 ≠ 0 := by
  have hc0 : (c • M).charpoly.coeff 0 = (-1 : ℚ) ^ n * (c • M).det := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly, map_zero, zero_sub,
      Matrix.det_neg, Fintype.card_fin]
  rw [hc0, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (mul_ne_zero (pow_ne_zero n hc) hdet)

end ScalingCharpolySeparability

section PolytopeDenominatorsAndCompilation

/-- Code for a rational convex polytope `𝒫 = {y | ∀ i : Fin r, b i ≤ ∑ j, A i j * y j}`. -/
abbrev RatPolytopeCode (r n : ℕ) : Type := (Fin r → RatVecCode n) × RatVecCode r

/-- Membership predicate `y ∈ 𝒫` for rational polytope `(A, b)`. -/
def InPolytope {r n : ℕ} (A : Fin r → Fin n → ℚ) (b : Fin r → ℚ) (y : Fin n → ℚ) : Prop :=
  ∀ i : Fin r, b i ≤ ∑ j : Fin n, A i j * y j

def matDenom {n : ℕ} (Mc : RatMatCode n) : ℕ :=
  ((List.finRange n).map fun i => ((List.finRange n).map fun j => (Mc i j).2 + 1).prod).prod

def vecDenom {n : ℕ} (xc : RatVecCode n) : ℕ :=
  ((List.finRange n).map fun i => (xc i).2 + 1).prod

def facetDenom {n : ℕ} (ai : RatVecCode n) (bi : RatCode) : ℕ :=
  vecDenom ai * (bi.2 + 1)

lemma matDenom_pos {n : ℕ} (Mc : RatMatCode n) : 0 < matDenom Mc := by
  dsimp only [matDenom]
  refine List.prod_pos fun x hx => ?_
  rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩
  refine List.prod_pos fun y hy => ?_
  rw [List.mem_map] at hy; rcases hy with ⟨j, _, rfl⟩
  omega

lemma vecDenom_pos {n : ℕ} (xc : RatVecCode n) : 0 < vecDenom xc := by
  dsimp only [vecDenom]
  refine List.prod_pos fun x hx => ?_
  rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩
  omega

lemma facetDenom_pos {n : ℕ} (ai : RatVecCode n) (bi : RatCode) : 0 < facetDenom ai bi :=
  Nat.mul_pos (vecDenom_pos ai) (Nat.succ_pos _)

lemma dvd_matDenom {n : ℕ} (Mc : RatMatCode n) (i j : Fin n) :
    (Mc i j).2 + 1 ∣ matDenom Mc := by
  dsimp only [matDenom]
  refine dvd_trans ?_ (List.dvd_prod (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  exact List.dvd_prod (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

lemma dvd_vecDenom {n : ℕ} (xc : RatVecCode n) (i : Fin n) :
    (xc i).2 + 1 ∣ vecDenom xc :=
  List.dvd_prod (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

def scaleClearMat {n : ℕ} (q : ℕ) (Mc : RatMatCode n) : List (List ℤ) :=
  (List.finRange n).map fun i =>
    (List.finRange n).map fun j =>
      (Mc i j).1 * ((q / ((Mc i j).2 + 1) : ℕ) : ℤ)

def scaleClearVec {n : ℕ} (q : ℕ) (xc : RatVecCode n) : List ℤ :=
  (List.finRange n).map fun i =>
    (xc i).1 * ((q / ((xc i).2 + 1) : ℕ) : ℤ)

def polytopeFacetLhs {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n)
    (ai : RatVecCode n) (bi : RatCode) : List ℤ × List ℤ :=
  let q := matDenom Mc * vecDenom xc
  let d := facetDenom ai bi
  let b_int := bi.1 * ((d / (bi.2 + 1) : ℕ) : ℤ)
  ([(q : ℤ)], [b_int * (q : ℤ)])

def polytopeFacetRhs {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n)
    (ai : RatVecCode n) (bi : RatCode) : List ℤ × List ℤ :=
  let q := matDenom Mc * vecDenom xc
  let d := facetDenom ai bi
  matrixLinFuncRecList (scaleClearMat q Mc) (scaleClearVec q xc) (scaleClearVec d ai)

def polytopeFacetDiff {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n)
    (ai : RatVecCode n) (bi : RatCode) : List ℤ × List ℤ :=
  squarefreeLcmDiff (polytopeFacetLhs Mc xc ai bi) (polytopeFacetRhs Mc xc ai bi)

lemma primrec_matDenom {n : ℕ} : Primrec (matDenom (n := n)) := by
  have hrow : ∀ i : Fin n, Primrec (fun Mc : RatMatCode n =>
      (List.ofFn fun j : Fin n => (Mc i j).2 + 1).prod) := fun i =>
    (Primrec.list_foldr
      (Primrec.list_ofFn (n := n) fun j => Primrec.succ.comp (Primrec.snd.comp
        (Primrec.fin_app.comp (Primrec.fin_app.comp .id (Primrec.const i)) (Primrec.const j))))
      (Primrec.const 1)
      (Primrec.to₂ <| Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
      fun Mc => by simp [List.prod_eq_foldr]
  have houter : Primrec (fun Mc : RatMatCode n =>
      List.ofFn fun i : Fin n => (List.ofFn fun j : Fin n => (Mc i j).2 + 1).prod) :=
    Primrec.list_ofFn hrow
  exact (Primrec.list_foldr houter (Primrec.const 1)
    (Primrec.to₂ <| Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
    fun Mc => by simp only [matDenom, List.prod_eq_foldr, List.ofFn_eq_map]

lemma primrec_vecDenom {n : ℕ} : Primrec (vecDenom (n := n)) := by
  have hlist : Primrec (fun xc : RatVecCode n => List.ofFn fun i : Fin n => (xc i).2 + 1) :=
    Primrec.list_ofFn (n := n) fun i =>
      Primrec.succ.comp (Primrec.snd.comp (Primrec.fin_app.comp .id (Primrec.const i)))
  exact (Primrec.list_foldr hlist (Primrec.const 1)
    (Primrec.to₂ <| Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
    fun xc => by simp only [vecDenom, List.prod_eq_foldr, List.ofFn_eq_map]

lemma primrec_facetDenom {n : ℕ} : Primrec₂ (facetDenom (n := n)) :=
  Primrec.to₂ <| Primrec.nat_mul.comp (primrec_vecDenom.comp Primrec.fst)
    (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))

lemma primrec_scaleClearMat {n : ℕ} : Primrec₂ (scaleClearMat (n := n)) := by
  have hentry : ∀ i j : Fin n, Primrec (fun p : ℕ × RatMatCode n =>
      (p.2 i j).1 * ((p.1 / ((p.2 i j).2 + 1) : ℕ) : ℤ)) := fun i j =>
    primrec_int_mul.comp
      (Primrec.fst.comp (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const i))
        (Primrec.const j)))
      (primrec_int_natCast.comp (Primrec.nat_div.comp Primrec.fst
        (Primrec.succ.comp (Primrec.snd.comp
          (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const i)) (Primrec.const j))))))
  have h : Primrec (fun p : ℕ × RatMatCode n => scaleClearMat p.1 p.2) :=
    (Primrec.list_ofFn fun i => Primrec.list_ofFn (hentry i)).of_eq fun p => by
      dsimp only [scaleClearMat]
      simp [List.ofFn_eq_map]
  exact h

lemma primrec_scaleClearVec {n : ℕ} : Primrec₂ (scaleClearVec (n := n)) := by
  have hentry : ∀ i : Fin n, Primrec (fun p : ℕ × RatVecCode n =>
      (p.2 i).1 * ((p.1 / ((p.2 i).2 + 1) : ℕ) : ℤ)) := fun i =>
    primrec_int_mul.comp
      (Primrec.fst.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const i)))
      (primrec_int_natCast.comp (Primrec.nat_div.comp Primrec.fst
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const i))))))
  have h : Primrec (fun p : ℕ × RatVecCode n => scaleClearVec p.1 p.2) :=
    (Primrec.list_ofFn hentry).of_eq fun p => by
      dsimp only [scaleClearVec]
      simp [List.ofFn_eq_map]
  exact h

private lemma primrec_polytopeFacetLhs {n : ℕ} :
    Primrec (fun p : RatMatCode n × RatVecCode n × RatVecCode n × RatCode =>
      polytopeFacetLhs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let α := RatMatCode n × RatVecCode n × RatVecCode n × RatCode
  have hq : Primrec (fun p : α => matDenom p.1 * vecDenom p.2.1) :=
    Primrec.nat_mul.comp (primrec_matDenom.comp Primrec.fst)
      (primrec_vecDenom.comp (Primrec.fst.comp Primrec.snd))
  have hd : Primrec (fun p : α => facetDenom p.2.2.1 p.2.2.2) :=
    primrec_facetDenom.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec (fun p : α =>
      p.2.2.2.1 * ((facetDenom p.2.2.1 p.2.2.2 / (p.2.2.2.2 + 1) : ℕ) : ℤ)) :=
    primrec_int_mul.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (primrec_int_natCast.comp (Primrec.nat_div.comp hd
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  exact (Primrec.pair
    (Primrec.list_cons.comp (primrec_int_natCast.comp hq) (Primrec.const ([] : List ℤ)))
    (Primrec.list_cons.comp (primrec_int_mul.comp hb (primrec_int_natCast.comp hq))
      (Primrec.const ([] : List ℤ)))).of_eq fun _ => rfl

private lemma primrec_polytopeFacetRhs {n : ℕ} :
    Primrec (fun p : RatMatCode n × RatVecCode n × RatVecCode n × RatCode =>
      polytopeFacetRhs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let α := RatMatCode n × RatVecCode n × RatVecCode n × RatCode
  have hq : Primrec (fun p : α => matDenom p.1 * vecDenom p.2.1) :=
    Primrec.nat_mul.comp (primrec_matDenom.comp Primrec.fst)
      (primrec_vecDenom.comp (Primrec.fst.comp Primrec.snd))
  have hd : Primrec (fun p : α => facetDenom p.2.2.1 p.2.2.2) :=
    primrec_facetDenom.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hM : Primrec (fun p : α => scaleClearMat (matDenom p.1 * vecDenom p.2.1) p.1) :=
    primrec_scaleClearMat.comp hq Primrec.fst
  have hx : Primrec (fun p : α => scaleClearVec (matDenom p.1 * vecDenom p.2.1) p.2.1) :=
    primrec_scaleClearVec.comp hq (Primrec.fst.comp Primrec.snd)
  have ha : Primrec (fun p : α => scaleClearVec (facetDenom p.2.2.1 p.2.2.2) p.2.2.1) :=
    primrec_scaleClearVec.comp hd (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact (primrec_matrixLinFuncRecList.comp (Primrec.pair hM (Primrec.pair hx ha))).of_eq fun _ => rfl

lemma primrec_polytopeFacetDiff {n : ℕ} :
    Primrec (fun p : RatMatCode n × RatVecCode n × RatVecCode n × RatCode =>
      polytopeFacetDiff p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (primrec_squarefreeLcmDiff.comp primrec_polytopeFacetLhs primrec_polytopeFacetRhs).of_eq fun _ => rfl

private lemma getElem?_finRange_self {m : ℕ} (k : Fin m) :
    (List.finRange m)[k.val]? = some k := by
  rw [List.getElem?_eq_getElem (by simp)]
  simp

private lemma scaleClearMat_cast {n : ℕ} (q : ℕ) (Mc : RatMatCode n)
    (hq : ∀ i j : Fin n, (Mc i j).2 + 1 ∣ q) (i j : Fin n) :
    ((((scaleClearMat q Mc).getD i.val []).getD j.val 0 : ℤ) : ℚ) =
      (q : ℚ) * Mc.toMatrix i j := by
  dsimp only [scaleClearMat]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, getElem?_finRange_self i]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getElem?_map, getElem?_finRange_self j]
  simp only [Option.map_some, Option.getD_some]
  have hdvd : (((Mc i j).2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hmul : ((q / ((Mc i j).2 + 1) : ℕ) : ℚ) * (((Mc i j).2 + 1 : ℕ) : ℚ) = (q : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (hq i j)
  dsimp only [RatMatCode.toMatrix, RatCode.toRat]
  rw [Int.cast_mul, Int.cast_natCast]
  calc ((Mc i j).1 : ℚ) * ((q / ((Mc i j).2 + 1) : ℕ) : ℚ)
      = ((q / ((Mc i j).2 + 1) : ℕ) : ℚ) * ((Mc i j).1 : ℚ) := mul_comm _ _
    _ = (((q / ((Mc i j).2 + 1) : ℕ) : ℚ) * (((Mc i j).2 + 1 : ℕ) : ℚ)) *
          (((Mc i j).1 : ℚ) / (((Mc i j).2 + 1 : ℕ) : ℚ)) := by
        rw [mul_assoc, mul_div_cancel₀ _ hdvd]
    _ = (q : ℚ) * (((Mc i j).1 : ℚ) / (((Mc i j).2 + 1 : ℕ) : ℚ)) := by rw [hmul]

private lemma scaleClearVec_cast {n : ℕ} (q : ℕ) (xc : RatVecCode n)
    (hq : ∀ i : Fin n, (xc i).2 + 1 ∣ q) (i : Fin n) :
    (((scaleClearVec q xc).getD i.val 0 : ℤ) : ℚ) = (q : ℚ) * xc.toVec i := by
  dsimp only [scaleClearVec]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_finRange_self i]
  simp only [Option.map_some, Option.getD_some]
  have hdvd : (((xc i).2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hmul : ((q / ((xc i).2 + 1) : ℕ) : ℚ) * (((xc i).2 + 1 : ℕ) : ℚ) = (q : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (hq i)
  dsimp only [RatVecCode.toVec, RatCode.toRat]
  rw [Int.cast_mul, Int.cast_natCast]
  calc ((xc i).1 : ℚ) * ((q / ((xc i).2 + 1) : ℕ) : ℚ)
      = ((q / ((xc i).2 + 1) : ℕ) : ℚ) * ((xc i).1 : ℚ) := mul_comm _ _
    _ = (((q / ((xc i).2 + 1) : ℕ) : ℚ) * (((xc i).2 + 1 : ℕ) : ℚ)) *
          (((xc i).1 : ℚ) / (((xc i).2 + 1 : ℕ) : ℚ)) := by
        rw [mul_assoc, mul_div_cancel₀ _ hdvd]
    _ = (q : ℚ) * (((xc i).1 : ℚ) / (((xc i).2 + 1 : ℕ) : ℚ)) := by rw [hmul]

private lemma linearPowRecurrence_eq (q : ℕ) (b0 : ℤ) (k : ℕ) :
    listRecurrence [(q : ℤ)] [b0 * (q : ℤ)] k = b0 * (q : ℤ) ^ (k + 1) := by
  refine listRecurrence_eq_of_recurrence [(q : ℤ)] [b0 * (q : ℤ)] rfl
    (fun m => b0 * (q : ℤ) ^ (m + 1)) (fun j => by fin_cases j; simp) (fun m => ?_) k
  simp [pow_succ]
  ring

private lemma isSimpleList_linearPow (q : ℕ) (hq : 0 < q) (b0 : ℤ) :
    IsSimpleList [(q : ℤ)] [b0 * (q : ℤ)] := by
  refine ⟨rfl, ?_, ?_⟩
  · have hpoly : recurrenceCharPoly (fun i : Fin ([(q : ℤ)] : List ℤ).length => ([(q : ℤ)] : List ℤ).get i) =
        Polynomial.X - Polynomial.C (q : ℚ) := by
      simp [recurrenceCharPoly]
    rw [hpoly]
    exact Polynomial.separable_X_sub_C
  · have hpoly : recurrenceCharPoly (fun i : Fin ([(q : ℤ)] : List ℤ).length => ([(q : ℤ)] : List ℤ).get i) =
        Polynomial.X - Polynomial.C (q : ℚ) := by
      simp [recurrenceCharPoly]
    rw [hpoly]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      neg_ne_zero]
    positivity

private lemma intMat_pow_mulVec_cast {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (v : Fin N → ℤ) (k : ℕ) :
    (fun i : Fin N => ((M ^ k *ᵥ v) i : ℚ)) =
      (M.map (Int.castRingHom ℚ)) ^ k *ᵥ (fun i => (v i : ℚ)) := by
  induction k with
  | zero => ext i; simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    ext i
    change ((∑ j : Fin N, M i j * (M ^ k *ᵥ v) j : ℤ) : ℚ) =
      ∑ j : Fin N, (M.map (Int.castRingHom ℚ) i j) *
        ((M.map (Int.castRingHom ℚ)) ^ k *ᵥ (fun l => (v l : ℚ))) j
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul, congrFun ih j]
    simp only [Matrix.map_apply, Int.coe_castRingHom]

lemma polytopeFacetDiff_spec {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n)
    (ai : RatVecCode n) (bi : RatCode)
    (hsep : Mc.toMatrix.charpoly.Separable) (hdet : Mc.toMatrix.det ≠ 0) :
    IsSimpleList (polytopeFacetDiff Mc xc ai bi).1 (polytopeFacetDiff Mc xc ai bi).2 ∧
      ∀ k : ℕ, 0 ≤ listRecurrence (polytopeFacetDiff Mc xc ai bi).1 (polytopeFacetDiff Mc xc ai bi).2 k ↔
        bi.toRat ≤ ∑ j : Fin n, ai.toVec j * (Mc.toMatrix ^ k *ᵥ xc.toVec) j := by
  set q := matDenom Mc * vecDenom xc
  set d := facetDenom ai bi
  have hq_pos : 0 < q := Nat.mul_pos (matDenom_pos Mc) (vecDenom_pos xc)
  have hd_pos : 0 < d := facetDenom_pos ai bi
  set M_int := scaleClearMat q Mc
  set x_int := scaleClearVec q xc
  set a_int := scaleClearVec d ai
  set b_int := bi.1 * ((d / (bi.2 + 1) : ℕ) : ℤ)
  have hM_len : M_int.length = n := by simp [M_int, scaleClearMat]
  have hM_rows : ∀ r ∈ M_int, r.length = n := by
    intro r hr
    simp only [M_int, scaleClearMat, List.mem_map, List.mem_finRange] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp
  have hx_len : x_int.length = n := by simp [x_int, scaleClearVec]
  have ha_len : a_int.length = n := by simp [a_int, scaleClearVec]
  set M_mat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (M_int.getD i.val []).getD j.val 0
  set x_vec : Fin n → ℤ := fun i => x_int.getD i.val 0
  set a_vec : Fin n → ℤ := fun i => a_int.getD i.val 0
  have hM_cast : M_mat.map (Int.castRingHom ℚ) = (q : ℚ) • Mc.toMatrix := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, M_mat, Matrix.smul_apply, smul_eq_mul]
    exact scaleClearMat_cast q Mc (fun a b => dvd_trans (dvd_matDenom Mc a b) (dvd_mul_right _ _)) i j
  have hx_cast : (fun i => (x_vec i : ℚ)) = (q : ℚ) • xc.toVec := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, x_vec]
    exact scaleClearVec_cast q xc (fun a => dvd_trans (dvd_vecDenom xc a) (dvd_mul_left _ _)) i
  have ha_cast : (fun i => (a_vec i : ℚ)) = (d : ℚ) • ai.toVec := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, a_vec]
    exact scaleClearVec_cast d ai (fun a => dvd_trans (dvd_vecDenom ai a) (dvd_mul_right _ _)) i
  have hb_cast : (b_int : ℚ) = (d : ℚ) * bi.toRat := by
    dsimp only [b_int, RatCode.toRat]
    have hdvd : bi.2 + 1 ∣ d := dvd_mul_left _ _
    have hmul : ((d / (bi.2 + 1) : ℕ) : ℚ) * (((bi.2 + 1 : ℕ) : ℚ)) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden : (((bi.2 + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    rw [Int.cast_mul, Int.cast_natCast]
    calc (bi.1 : ℚ) * ((d / (bi.2 + 1) : ℕ) : ℚ)
        = ((d / (bi.2 + 1) : ℕ) : ℚ) * (bi.1 : ℚ) := mul_comm _ _
      _ = (((d / (bi.2 + 1) : ℕ) : ℚ) * (((bi.2 + 1 : ℕ) : ℚ))) *
            ((bi.1 : ℚ) / (((bi.2 + 1 : ℕ) : ℚ))) := by
          rw [mul_assoc, mul_div_cancel₀ _ hden]
      _ = (d : ℚ) * ((bi.1 : ℚ) / (((bi.2 + 1 : ℕ) : ℚ))) := by rw [hmul]
  have hrhs := listRecurrence_matrixLinFuncRecList M_int x_int a_int hM_len hM_rows hx_len ha_len
  rcases hrhs with ⟨hr_c_len, hr_u_len, hr_char, hr_seq⟩
  have hq_ne : (q : ℚ) ≠ 0 := by positivity
  have hrhs_simple : IsSimpleList (matrixLinFuncRecList M_int x_int a_int).1
      (matrixLinFuncRecList M_int x_int a_int).2 := by
    refine ⟨hr_u_len.trans hr_c_len.symm, ?_, ?_⟩
    · rw [hr_char, ← Matrix.charpoly_map, hM_cast]
      exact charpoly_smul_separable Mc.toMatrix (q : ℚ) hq_ne hsep
    · rw [hr_char, ← Matrix.charpoly_map, hM_cast]
      exact charpoly_smul_coeff_zero_ne_zero Mc.toMatrix (q : ℚ) hq_ne hdet
  have hlhs_simple : IsSimpleList [(q : ℤ)] [b_int * (q : ℤ)] := isSimpleList_linearPow q hq_pos b_int
  obtain ⟨hdiff_simple, hdiff_seq⟩ :=
    squarefreeLcmDiff_spec ([(q : ℤ)], [b_int * (q : ℤ)]) (matrixLinFuncRecList M_int x_int a_int)
      hlhs_simple hrhs_simple
  refine ⟨hdiff_simple, fun k => ?_⟩
  dsimp only [polytopeFacetDiff, polytopeFacetLhs, polytopeFacetRhs]
  rw [hdiff_seq k, hr_seq k, linearPowRecurrence_eq q b_int k, sub_nonneg]
  have hcast_iff : b_int * (q : ℤ) ^ (k + 1) ≤ ∑ i : Fin n, a_vec i * (M_mat ^ k *ᵥ x_vec) i ↔
      ((b_int * (q : ℤ) ^ (k + 1) : ℤ) : ℚ) ≤
        ((∑ i : Fin n, a_vec i * (M_mat ^ k *ᵥ x_vec) i : ℤ) : ℚ) :=
    Int.cast_le.symm
  rw [hcast_iff]
  have hpow_cast : (M_mat.map (Int.castRingHom ℚ)) ^ k *ᵥ (fun i => (x_vec i : ℚ)) =
      (q : ℚ) ^ (k + 1) • (Mc.toMatrix ^ k *ᵥ xc.toVec) := by
    rw [hM_cast, hx_cast, smul_pow, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      ← pow_succ]
  have hrhs_q : ((∑ i : Fin n, a_vec i * (M_mat ^ k *ᵥ x_vec) i : ℤ) : ℚ) =
      (d : ℚ) * (q : ℚ) ^ (k + 1) * ∑ j : Fin n, ai.toVec j * (Mc.toMatrix ^ k *ᵥ xc.toVec) j := by
    push_cast
    have hvec_cast : ∀ i : Fin n, ((M_mat ^ k *ᵥ x_vec) i : ℚ) =
        ((M_mat.map (Int.castRingHom ℚ)) ^ k *ᵥ (fun j => (x_vec j : ℚ))) i :=
      fun i => congrFun (intMat_pow_mulVec_cast M_mat x_vec k) i
    simp_rw [hvec_cast, hpow_cast, Pi.smul_apply, smul_eq_mul]
    have ha_eq : ∀ i : Fin n, (a_vec i : ℚ) = (d : ℚ) * ai.toVec i := fun i => by
      have := congrFun ha_cast i
      simpa using this
    simp_rw [ha_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hlhs_q : ((b_int * (q : ℤ) ^ (k + 1) : ℤ) : ℚ) =
      (d : ℚ) * (q : ℚ) ^ (k + 1) * bi.toRat := by
    push_cast
    rw [hb_cast]
    ring
  rw [hlhs_q, hrhs_q]
  have hscale_pos : 0 < (d : ℚ) * (q : ℚ) ^ (k + 1) := by positivity
  exact mul_le_mul_iff_right₀ hscale_pos

end PolytopeDenominatorsAndCompilation

section PolytopeDecidabilityTheorems

private def finAllBool : ∀ {r : ℕ}, (Fin r → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => p 0 && finAllBool (fun i => p i.succ)

private lemma finAllBool_eq_true_iff : ∀ {r : ℕ} (p : Fin r → Bool),
    finAllBool p = true ↔ ∀ i : Fin r, p i = true
  | 0, _ => by simp [finAllBool]
  | _ + 1, p => by
    simp only [finAllBool, Bool.and_eq_true, finAllBool_eq_true_iff, Fin.forall_fin_succ]

private lemma computable_finAllBool {α : Type} [Primcodable α] :
    ∀ (r : ℕ) (g : α → Fin r → Bool),
      (∀ i : Fin r, Computable (fun a => g a i)) →
      Computable (fun a => finAllBool (g a))
  | 0, _, _ => Computable.const true
  | r + 1, g, hg => by
    have hhead : Computable (fun a => g a 0) := hg 0
    have htail : Computable (fun a => finAllBool (fun i : Fin r => g a i.succ)) :=
      computable_finAllBool r (fun a i => g a i.succ) (fun i => hg i.succ)
    have hcond : Computable₂ (fun b₁ b₂ : Bool => b₁ && b₂) := by
      have h : Primrec (fun p : Bool × Bool => p.1 && p.2) :=
        (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq
          fun ⟨b₁, b₂⟩ => by cases b₁ <;> rfl
      exact h.to_comp
    exact hcond.comp hhead htail

private lemma computable_facetBool {r n : ℕ}
    (f : List ℤ × List ℤ → Bool) (hf_comp : Computable f) (i : Fin r) :
    Computable (fun p : RatMatCode n × RatVecCode n × RatPolytopeCode r n =>
      f (polytopeFacetDiff p.1 p.2.1 (p.2.2.1 i) (p.2.2.2 i))) := by
  have harg : Primrec (fun p : RatMatCode n × RatVecCode n × RatPolytopeCode r n =>
      (p.1, p.2.1, p.2.2.1 i, p.2.2.2 i)) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fin_app.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const i)).pair
      (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const i))))
  exact hf_comp.comp (primrec_polytopeFacetDiff.comp harg).to_comp

/-- **Convex Polytope Invariance Decidability**:
Assuming `Alpoge.SkolemPositivity.positivitySimple`, for any rational system `(M, x)` with
`M.charpoly.Separable` and `M.det ≠ 0` and any rational polytope `𝒫 = {y | ∀ i, b i ≤ ⟨A i, y⟩}`,
it is `Computable`-decidable whether `∀ k, M ^ k *ᵥ x ∈ 𝒫`. -/
theorem polytopeInvariance_decidable (r n : ℕ) (hPos : positivitySimple) :
    ∃ h : RatMatCode n × RatVecCode n × RatPolytopeCode r n → Bool, Computable h ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (Pc : RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, Pc) = true ↔
          ∀ k : ℕ, InPolytope (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) := by
  rcases hPos with ⟨f, hf_comp, hf_spec⟩
  let g (p : RatMatCode n × RatVecCode n × RatPolytopeCode r n) (i : Fin r) : Bool :=
    f (polytopeFacetDiff p.1 p.2.1 (p.2.2.1 i) (p.2.2.2 i))
  refine ⟨fun p => finAllBool (g p),
    computable_finAllBool r g (fun i => computable_facetBool f hf_comp i), ?_⟩
  intro Mc xc Pc hsep hdet
  rw [finAllBool_eq_true_iff]
  have hfacet : ∀ i : Fin r,
      g (Mc, xc, Pc) i = true ↔
        ∀ k : ℕ, (Pc.2 i).toRat ≤ ∑ j : Fin n, (Pc.1 i).toVec j * (Mc.toMatrix ^ k *ᵥ xc.toVec) j := by
    intro i
    obtain ⟨hsim, hiff⟩ := polytopeFacetDiff_spec Mc xc (Pc.1 i) (Pc.2 i) hsep hdet
    dsimp only [g]
    rw [hf_spec _ _ hsim]
    exact forall_congr' fun k => hiff k
  simp only [hfacet, InPolytope]
  exact ⟨fun h k i => h i k, fun h i k => h k i⟩

/-- **Convex Polytope Ultimate Trapping Decidability**:
Assuming `Alpoge.SkolemPositivity.ultimatePositivitySimple`, for any rational system `(M, x)` with
`M.charpoly.Separable` and `M.det ≠ 0` and any rational polytope `𝒫`, it is `Computable`-decidable
whether `∀ᶠ k in Filter.atTop, M ^ k *ᵥ x ∈ 𝒫`. -/
theorem polytopeUltimateTrapping_decidable (r n : ℕ) (hUlt : ultimatePositivitySimple) :
    ∃ h : RatMatCode n × RatVecCode n × RatPolytopeCode r n → Bool, Computable h ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (Pc : RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, Pc) = true ↔
          ∀ᶠ k in Filter.atTop,
            InPolytope (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) := by
  rcases hUlt with ⟨g, hg_comp, hg_spec⟩
  let gf (p : RatMatCode n × RatVecCode n × RatPolytopeCode r n) (i : Fin r) : Bool :=
    g (polytopeFacetDiff p.1 p.2.1 (p.2.2.1 i) (p.2.2.2 i))
  refine ⟨fun p => finAllBool (gf p),
    computable_finAllBool r gf (fun i => computable_facetBool g hg_comp i), ?_⟩
  intro Mc xc Pc hsep hdet
  rw [finAllBool_eq_true_iff]
  have hfacet : ∀ i : Fin r,
      gf (Mc, xc, Pc) i = true ↔
        ∀ᶠ k in Filter.atTop,
          (Pc.2 i).toRat ≤ ∑ j : Fin n, (Pc.1 i).toVec j * (Mc.toMatrix ^ k *ᵥ xc.toVec) j := by
    intro i
    obtain ⟨hsim, hiff⟩ := polytopeFacetDiff_spec Mc xc (Pc.1 i) (Pc.2 i) hsep hdet
    dsimp only [gf]
    rw [hg_spec _ _ hsim]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun k => hiff k)
  simp only [hfacet, InPolytope]
  exact Filter.eventually_all.symm

/-- **Convex Polytope Escape Decidability**:
Assuming `Alpoge.SkolemPositivity.positivitySimple`, it is `Computable`-decidable whether
`∃ k, M ^ k *ᵥ x ∉ 𝒫`. -/
theorem polytopeEscape_decidable (r n : ℕ) (hPos : positivitySimple) :
    ∃ h : RatMatCode n × RatVecCode n × RatPolytopeCode r n → Bool, Computable h ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (Pc : RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, Pc) = true ↔
          ∃ k : ℕ, ¬ InPolytope (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) := by
  obtain ⟨hinv, hinv_comp, hinv_spec⟩ := polytopeInvariance_decidable r n hPos
  have hnot : Computable not :=
    ((Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq
      fun b => by cases b <;> rfl).to_comp
  refine ⟨fun p => !(hinv p), hnot.comp hinv_comp, ?_⟩
  intro Mc xc Pc hsep hdet
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hinv_spec Mc xc Pc hsep hdet, not_forall]

/-- **Convex Polytope Infinite Escape Decidability**:
Assuming `Alpoge.SkolemPositivity.ultimatePositivitySimple`, it is `Computable`-decidable whether
`{k : ℕ | M ^ k *ᵥ x ∉ 𝒫}.Infinite`. -/
theorem polytopeInfiniteEscape_decidable (r n : ℕ) (hUlt : ultimatePositivitySimple) :
    ∃ h : RatMatCode n × RatVecCode n × RatPolytopeCode r n → Bool, Computable h ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (Pc : RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, Pc) = true ↔
          {k : ℕ | ¬ InPolytope (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)}.Infinite) := by
  obtain ⟨hult, hult_comp, hult_spec⟩ := polytopeUltimateTrapping_decidable r n hUlt
  have hnot : Computable not :=
    ((Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq
      fun b => by cases b <;> rfl).to_comp
  refine ⟨fun p => !(hult p), hnot.comp hult_comp, ?_⟩
  intro Mc xc Pc hsep hdet
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hult_spec Mc xc Pc hsep hdet,
    Nat.frequently_atTop_iff_infinite.symm, Filter.not_eventually]

/-! ### Explicit Trapping Time via `Alpoge.SkolemProblem.positivity_explicit` -/

open Alpoge.SkolemProblem.Arithmetic.Roth.Subspace (signsExplicit positivity_explicit)

private lemma primrec_nat_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec₁ (1 : ℕ)
    (Primrec.to₂ <| Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.factorial_succ, ih]

private lemma primrec_signsExplicit : Primrec₂ signsExplicit := by
  have hpow2 : Primrec (fun x : ℕ => 2 ^ x) :=
    primrec_nat_pow.comp (Primrec.const 2) Primrec.id
  have hbase : Primrec (fun p : ℕ × ℕ => p.1.factorial + p.2 + 490) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_nat_factorial.comp Primrec.fst) Primrec.snd)
      (Primrec.const 490)
  have h : Primrec (fun p : ℕ × ℕ => signsExplicit p.1 p.2) :=
    (hpow2.comp (hpow2.comp (hpow2.comp (hpow2.comp (hpow2.comp (hpow2.comp (hpow2.comp hbase))))))).of_eq
      fun _ => rfl
  exact h

private def listAbsMax (l : List ℤ) : ℕ :=
  l.foldr (fun z m => max z.natAbs m) 0

private lemma primrec_listAbsMax : Primrec listAbsMax :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.to₂ <| Primrec.nat_max.comp (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

private lemma abs_le_listAbsMax (l : List ℤ) (j : ℕ) :
    |l.getD j 0| ≤ (listAbsMax l : ℤ) := by
  have hle : (l.getD j 0).natAbs ≤ listAbsMax l := by
    induction l generalizing j with
    | nil => simp [listAbsMax]
    | cons x xs ih =>
      cases j with
      | zero => simp [listAbsMax]
      | succ j =>
        simp only [List.getD_cons_succ, listAbsMax, List.foldr_cons]
        exact le_trans (ih j) (le_max_right _ _)
  exact abs_le.mpr ⟨by omega, by omega⟩

private def finSupNat : ∀ {r : ℕ}, (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => max (f 0) (finSupNat (fun i => f i.succ))

private lemma le_finSupNat : ∀ {r : ℕ} (f : Fin r → ℕ) (i : Fin r), f i ≤ finSupNat f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_max_left _ _
    · exact le_trans (le_finSupNat (fun k => f k.succ) j) (le_max_right _ _)

private lemma computable_finSupNat {α : Type} [Primcodable α] :
    ∀ (r : ℕ) (f : α → Fin r → ℕ),
      (∀ i : Fin r, Computable (fun a => f a i)) →
      Computable (fun a => finSupNat (f a))
  | 0, _, _ => Computable.const 0
  | r + 1, f, hf =>
    Primrec.nat_max.to_comp.comp (hf 0)
      (computable_finSupNat r (fun a i => f a i.succ) (fun i => hf i.succ))

private def listPairBound (res : List ℤ × List ℤ) : ℕ :=
  signsExplicit res.1.length (max (listAbsMax res.1) (listAbsMax res.2))

private lemma primrec_listPairBound : Primrec listPairBound :=
  primrec_signsExplicit.comp (Primrec.list_length.comp Primrec.fst)
    (Primrec.nat_max.comp (primrec_listAbsMax.comp Primrec.fst)
      (primrec_listAbsMax.comp Primrec.snd))

private def facetBound {r n : ℕ} (p : RatMatCode n × RatVecCode n × RatPolytopeCode r n)
    (i : Fin r) : ℕ :=
  listPairBound (polytopeFacetDiff p.1 p.2.1 (p.2.2.1 i) (p.2.2.2 i))

private lemma computable_facetBound {r n : ℕ} (i : Fin r) :
    Computable (fun p : RatMatCode n × RatVecCode n × RatPolytopeCode r n => facetBound p i) := by
  have harg : Primrec (fun p : RatMatCode n × RatVecCode n × RatPolytopeCode r n =>
      (p.1, p.2.1, p.2.2.1 i, p.2.2.2 i)) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fin_app.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const i)).pair
      (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const i))))
  exact (primrec_listPairBound.comp (primrec_polytopeFacetDiff.comp harg)).to_comp

private lemma isSimpleRecurrence_of_isSimpleList (res : List ℤ × List ℤ)
    (hsim : IsSimpleList res.1 res.2) :
    Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence
      res.1.length (max (listAbsMax res.1) (listAbsMax res.2))
      (fun j => res.1.get j) (listRecurrence res.1 res.2) := by
  rcases hsim with ⟨hlen, hsep_i, hc0_i⟩
  refine ⟨listRecurrence_isLinearRecurrence _ _ hlen, hsep_i, hc0_i, ?_, ?_⟩
  · intro j
    have hget : res.1.get j = res.1.getD j.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]
      rfl
    dsimp only
    rw [hget]
    refine le_trans (abs_le_listAbsMax _ _) ?_
    exact_mod_cast le_max_left (listAbsMax res.1) (listAbsMax res.2)
  · intro j hj
    rw [listRecurrence_lt_length _ _ hlen hj]
    refine le_trans (abs_le_listAbsMax _ _) ?_
    exact_mod_cast le_max_right (listAbsMax res.1) (listAbsMax res.2)

/-- **Explicit Convex Polytope Trapping Time & Finite Invariance Bound**:
Assuming `Alpoge.SkolemProblem.positivity_explicit`, there is a `Computable` bound `T` such that:
1. If the orbit is ultimately trapped (`∀ᶠ k, M^k *ᵥ x ∈ 𝒫`), then `∀ k ≥ T, M^k *ᵥ x ∈ 𝒫`.
2. If the orbit remains in `𝒫` for all `k ≤ T`, then it remains in `𝒫` for all `k : ℕ`. -/
theorem polytope_explicit_trapping_time (r n : ℕ) (hExp : positivity_explicit) :
    ∃ T : RatMatCode n × RatVecCode n × RatPolytopeCode r n → ℕ, Computable T ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (Pc : RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        ((∀ᶠ k in Filter.atTop,
            InPolytope (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) →
          ∀ k ≥ T (Mc, xc, Pc),
            InPolytope (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) ∧
        ((∀ k ≤ T (Mc, xc, Pc),
            InPolytope (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) →
          ∀ k : ℕ,
            InPolytope (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) := by
  rcases hExp with ⟨hThresh, hFin⟩
  let T (p : RatMatCode n × RatVecCode n × RatPolytopeCode r n) : ℕ := finSupNat (facetBound p)
  refine ⟨T, computable_finSupNat r facetBound computable_facetBound, ?_⟩
  intro Mc xc Pc hsep hdet
  have hsimp_rec : ∀ i : Fin r,
      Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence
        (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).1.length
        (max (listAbsMax (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).1)
          (listAbsMax (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).2))
        (fun j => (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).1.get j)
        (listRecurrence (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).1
          (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).2) := fun i =>
    isSimpleRecurrence_of_isSimpleList _ (polytopeFacetDiff_spec Mc xc (Pc.1 i) (Pc.2 i) hsep hdet).1
  constructor
  · intro hult k hk i
    obtain ⟨_, hiff⟩ := polytopeFacetDiff_spec Mc xc (Pc.1 i) (Pc.2 i) hsep hdet
    have hult_i : ∀ᶠ m in Filter.atTop,
        0 ≤ listRecurrence (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).1
          (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).2 m := by
      refine hult.mono fun m hm => (hiff m).mpr (hm i)
    have hge_i : facetBound (Mc, xc, Pc) i ≤ k :=
      le_trans (le_finSupNat (facetBound (Mc, xc, Pc)) i) hk
    exact (hiff k).mp (hThresh _ _ _ _ (hsimp_rec i) hult_i k hge_i)
  · intro hinit k i
    obtain ⟨_, hiff⟩ := polytopeFacetDiff_spec Mc xc (Pc.1 i) (Pc.2 i) hsep hdet
    have hle_i : ∀ m ≤ facetBound (Mc, xc, Pc) i,
        0 ≤ listRecurrence (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).1
          (polytopeFacetDiff Mc xc (Pc.1 i) (Pc.2 i)).2 m := by
      intro m hm
      exact (hiff m).mpr (hinit m (le_trans hm (le_finSupNat (facetBound (Mc, xc, Pc)) i)) i)
    exact (hiff k).mp (hFin _ _ _ _ (hsimp_rec i) hle_i k)

end PolytopeDecidabilityTheorems

end Part2PolytopeDecidability

/-! ## 4. Part 3 — Unrestricted 2D Conic / Ellipsoid Invariance & Trapping (Jordan Blocks Allowed) -/

section Part3Conic2D

section SymmetricSquare

/-- Symmetric-square matrix `Sym²(M) : M₃(R)` acting on `(y₀², y₀ y₁, y₁²)`. -/
def sym2Matrix {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0 ^ 2, 2 * M 0 0 * M 0 1, M 0 1 ^ 2;
     M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, M 0 1 * M 1 1;
     M 1 0 ^ 2, 2 * M 1 0 * M 1 1, M 1 1 ^ 2]

/-- Quadratic lift `y ↦ (y₀², y₀ y₁, y₁²)`. -/
def quadLift {R : Type*} [CommRing R] (y : Fin 2 → R) : Fin 3 → R :=
  ![y 0 ^ 2, y 0 * y 1, y 1 ^ 2]

lemma sym2Matrix_mulVec {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (y : Fin 2 → R) :
    sym2Matrix M *ᵥ quadLift y = quadLift (M *ᵥ y) := by
  ext i
  fin_cases i <;>
    simp [sym2Matrix, quadLift, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

lemma sym2Matrix_pow_mulVec {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (x : Fin 2 → R) (k : ℕ) :
    (sym2Matrix M ^ k) *ᵥ quadLift x = quadLift (M ^ k *ᵥ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, sym2Matrix_mulVec, Matrix.mulVec_mulVec, ← pow_succ']

lemma sym2Matrix_det {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (sym2Matrix M).det = M.det ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [sym2Matrix]
  ring

lemma sym2Matrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (sym2Matrix M).map f = sym2Matrix (M.map f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2Matrix, map_ofNat]

end SymmetricSquare

section Conic2DCompilation

/-- Centered 2D quadratic form `c₀ y₀² + c₁ y₀ y₁ + c₂ y₁² + c₃`. -/
def conicEval (c : Fin 4 → ℚ) (y : Fin 2 → ℚ) : ℚ :=
  c 0 * y 0 ^ 2 + c 1 * (y 0 * y 1) + c 2 * y 1 ^ 2 + c 3

/-- Computable `3 × 3` symmetric-square matrix as `List (List ℤ)` from a `2 × 2` matrix list. -/
def sym2MatrixList (M : List (List ℤ)) : List (List ℤ) :=
  let m00 := (M.getD 0 []).getD 0 0
  let m01 := (M.getD 0 []).getD 1 0
  let m10 := (M.getD 1 []).getD 0 0
  let m11 := (M.getD 1 []).getD 1 0
  [ [m00 ^ 2, 2 * m00 * m01, m01 ^ 2],
    [m00 * m10, m00 * m11 + m01 * m10, m01 * m11],
    [m10 ^ 2, 2 * m10 * m11, m11 ^ 2] ]

/-- Computable quadratic lift `[x₀², x₀ x₁, x₁²]`. -/
def quadLiftList (x : List ℤ) : List ℤ :=
  let x0 := x.getD 0 0
  let x1 := x.getD 1 0
  [x0 ^ 2, x0 * x1, x1 ^ 2]

def conicDenom (Mc : RatMatCode 2) (xc : RatVecCode 2) (cc : RatVecCode 4) : ℕ :=
  matDenom Mc * vecDenom xc * vecDenom cc

def conicCoeffs (Mc : RatMatCode 2) (D : ℕ) : List ℤ :=
  let M_int := scaleClearMat D Mc
  let S_int := sym2MatrixList M_int
  let Q_list := intPolyMul (charpolyList S_int) [-(D : ℤ) ^ 2, 1]
  (List.range 4).map (fun i => -(Q_list.getD i 0))

def conicInit (Mc : RatMatCode 2) (xc : RatVecCode 2) (cc : RatVecCode 4) (D : ℕ) : List ℤ :=
  let M_int := scaleClearMat D Mc
  let x_int := scaleClearVec D xc
  let c_int := scaleClearVec D cc
  let S_int := sym2MatrixList M_int
  let z0 := quadLiftList x_int
  (List.range 4).map fun k =>
    let zk := (matVecMulList S_int)^[k] z0
    c_int.getD 0 0 * zk.getD 0 0 + c_int.getD 1 0 * zk.getD 1 0 +
      c_int.getD 2 0 * zk.getD 2 0 + c_int.getD 3 0 * (D : ℤ) ^ (2 * k + 2)

/-- Computable order-4 recurrence `(a, u0)` for `k ↦ D^(2k+3) * conicEval c (M^k x)`. -/
def compileConic2D (Mc : RatMatCode 2) (xc : RatVecCode 2) (cc : RatVecCode 4) :
    List ℤ × List ℤ :=
  (conicCoeffs Mc (conicDenom Mc xc cc), conicInit Mc xc cc (conicDenom Mc xc cc))

lemma primrec_sym2MatrixList : Primrec sym2MatrixList := by
  have hm : ∀ i j : ℕ, Primrec (fun M : List (List ℤ) => (M.getD i []).getD j (0 : ℤ)) := fun i j =>
    (Primrec.list_getD (0 : ℤ)).comp ((Primrec.list_getD ([] : List ℤ)).comp Primrec.id (Primrec.const i))
      (Primrec.const j)
  have e00 := hm 0 0; have e01 := hm 0 1; have e10 := hm 1 0; have e11 := hm 1 1
  have r0 : Primrec (fun M : List (List ℤ) =>
      [((M.getD 0 []).getD 0 0) ^ 2,
       2 * (M.getD 0 []).getD 0 0 * (M.getD 0 []).getD 1 0,
       ((M.getD 0 []).getD 1 0) ^ 2]) :=
    Primrec.list_cons.comp (primrec_int_mul.comp e00 e00 |>.of_eq fun M => by ring)
      (Primrec.list_cons.comp (primrec_int_mul.comp
        (primrec_int_mul.comp (Primrec.const (2 : ℤ)) e00) e01)
        (Primrec.list_cons.comp (primrec_int_mul.comp e01 e01 |>.of_eq fun M => by ring)
          (Primrec.const ([] : List ℤ))))
  have r1 : Primrec (fun M : List (List ℤ) =>
      [(M.getD 0 []).getD 0 0 * (M.getD 1 []).getD 0 0,
       (M.getD 0 []).getD 0 0 * (M.getD 1 []).getD 1 0 +
         (M.getD 0 []).getD 1 0 * (M.getD 1 []).getD 0 0,
       (M.getD 0 []).getD 1 0 * (M.getD 1 []).getD 1 0]) :=
    Primrec.list_cons.comp (primrec_int_mul.comp e00 e10)
      (Primrec.list_cons.comp (primrec_int_add.comp (primrec_int_mul.comp e00 e11)
        (primrec_int_mul.comp e01 e10))
        (Primrec.list_cons.comp (primrec_int_mul.comp e01 e11)
          (Primrec.const ([] : List ℤ))))
  have r2 : Primrec (fun M : List (List ℤ) =>
      [((M.getD 1 []).getD 0 0) ^ 2,
       2 * (M.getD 1 []).getD 0 0 * (M.getD 1 []).getD 1 0,
       ((M.getD 1 []).getD 1 0) ^ 2]) :=
    Primrec.list_cons.comp (primrec_int_mul.comp e10 e10 |>.of_eq fun M => by ring)
      (Primrec.list_cons.comp (primrec_int_mul.comp
        (primrec_int_mul.comp (Primrec.const (2 : ℤ)) e10) e11)
        (Primrec.list_cons.comp (primrec_int_mul.comp e11 e11 |>.of_eq fun M => by ring)
          (Primrec.const ([] : List ℤ))))
  exact (Primrec.list_cons.comp r0 (Primrec.list_cons.comp r1 (Primrec.list_cons.comp r2
    (Primrec.const ([] : List (List ℤ)))))).of_eq fun M => rfl

lemma primrec_quadLiftList : Primrec quadLiftList := by
  have x0 : Primrec (fun x : List ℤ => x.getD 0 (0 : ℤ)) :=
    (Primrec.list_getD (0 : ℤ)).comp Primrec.id (Primrec.const 0)
  have x1 : Primrec (fun x : List ℤ => x.getD 1 (0 : ℤ)) :=
    (Primrec.list_getD (0 : ℤ)).comp Primrec.id (Primrec.const 1)
  exact (Primrec.list_cons.comp (primrec_int_mul.comp x0 x0 |>.of_eq fun x => by ring)
    (Primrec.list_cons.comp (primrec_int_mul.comp x0 x1)
      (Primrec.list_cons.comp (primrec_int_mul.comp x1 x1 |>.of_eq fun x => by ring)
        (Primrec.const ([] : List ℤ))))).of_eq fun x => rfl

private lemma primrec_conicDenom :
    Primrec (fun p : RatMatCode 2 × RatVecCode 2 × RatVecCode 4 => conicDenom p.1 p.2.1 p.2.2) :=
  (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (primrec_matDenom.comp Primrec.fst)
      (primrec_vecDenom.comp (Primrec.fst.comp Primrec.snd)))
    (primrec_vecDenom.comp (Primrec.snd.comp Primrec.snd))).of_eq fun _ => rfl

private lemma primrec_conicCoeffs : Primrec₂ conicCoeffs := by
  have hS : Primrec (fun p : RatMatCode 2 × ℕ => sym2MatrixList (scaleClearMat p.2 p.1)) :=
    primrec_sym2MatrixList.comp (primrec_scaleClearMat.comp Primrec.snd Primrec.fst)
  have hD2 : Primrec (fun p : RatMatCode 2 × ℕ => [-(p.2 : ℤ) ^ 2, (1 : ℤ)]) :=
    Primrec.list_cons.comp
      (primrec_int_neg.comp (primrec_int_natCast.comp (primrec_nat_pow.comp Primrec.snd (Primrec.const 2))))
      (Primrec.const [(1 : ℤ)])
  have hQ : Primrec (fun p : RatMatCode 2 × ℕ =>
      intPolyMul (charpolyList (sym2MatrixList (scaleClearMat p.2 p.1))) [-(p.2 : ℤ) ^ 2, 1]) :=
    primrec_intPolyMul.comp (primrec_charpolyList.comp hS) hD2
  have h : Primrec (fun p : RatMatCode 2 × ℕ => conicCoeffs p.1 p.2) :=
    (Primrec.list_map (Primrec.const (List.range 4)) <| Primrec.to₂ <|
      primrec_int_neg.comp ((Primrec.list_getD (0 : ℤ)).comp (hQ.comp Primrec.fst) Primrec.snd)).of_eq
      fun _ => rfl
  exact h

private lemma primrec_compileConic2D_fst :
    Primrec (fun p : RatMatCode 2 × RatVecCode 2 × RatVecCode 4 =>
      conicCoeffs p.1 (conicDenom p.1 p.2.1 p.2.2)) :=
  Primrec₂.comp (f := conicCoeffs) primrec_conicCoeffs Primrec.fst primrec_conicDenom

private lemma primrec_compileConic2D_snd :
    Primrec (fun p : RatMatCode 2 × RatVecCode 2 × RatVecCode 4 =>
      conicInit p.1 p.2.1 p.2.2 (conicDenom p.1 p.2.1 p.2.2)) := by
  let γ := RatMatCode 2 × RatVecCode 2 × RatVecCode 4
  have hD : Primrec (fun p : γ => conicDenom p.1 p.2.1 p.2.2) := primrec_conicDenom
  have hM : Primrec (fun p : γ => scaleClearMat (conicDenom p.1 p.2.1 p.2.2) p.1) :=
    primrec_scaleClearMat.comp hD Primrec.fst
  have hx : Primrec (fun p : γ => scaleClearVec (conicDenom p.1 p.2.1 p.2.2) p.2.1) :=
    primrec_scaleClearVec.comp hD (Primrec.fst.comp Primrec.snd)
  have hc : Primrec (fun p : γ => scaleClearVec (conicDenom p.1 p.2.1 p.2.2) p.2.2) :=
    primrec_scaleClearVec.comp hD (Primrec.snd.comp Primrec.snd)
  have hS : Primrec (fun p : γ => sym2MatrixList (scaleClearMat (conicDenom p.1 p.2.1 p.2.2) p.1)) :=
    primrec_sym2MatrixList.comp hM
  have hpow : Primrec₂ (fun (p : γ) (k : ℕ) =>
      (matVecMulList (sym2MatrixList (scaleClearMat (conicDenom p.1 p.2.1 p.2.2) p.1)))^[k]
        (quadLiftList (scaleClearVec (conicDenom p.1 p.2.1 p.2.2) p.2.1))) :=
    Primrec.to₂ <| Primrec.nat_iterate Primrec.snd (primrec_quadLiftList.comp (hx.comp Primrec.fst))
      (Primrec.to₂ <| primrec_matVecMulList.comp (hS.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have hk_term : Primrec₂ (fun (p : γ) (k : ℕ) =>
      let c_int := scaleClearVec (conicDenom p.1 p.2.1 p.2.2) p.2.2
      let zk := (matVecMulList (sym2MatrixList (scaleClearMat (conicDenom p.1 p.2.1 p.2.2) p.1)))^[k]
        (quadLiftList (scaleClearVec (conicDenom p.1 p.2.1 p.2.2) p.2.1))
      c_int.getD 0 0 * zk.getD 0 0 + c_int.getD 1 0 * zk.getD 1 0 +
        c_int.getD 2 0 * zk.getD 2 0 + c_int.getD 3 0 * (conicDenom p.1 p.2.1 p.2.2 : ℤ) ^ (2 * k + 2)) := by
    let β := γ × ℕ
    have hc0 : Primrec (fun q : β => (scaleClearVec (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.2.2).getD 0 0) :=
      (Primrec.list_getD (0 : ℤ)).comp (hc.comp Primrec.fst) (Primrec.const 0)
    have hc1 : Primrec (fun q : β => (scaleClearVec (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.2.2).getD 1 0) :=
      (Primrec.list_getD (0 : ℤ)).comp (hc.comp Primrec.fst) (Primrec.const 1)
    have hc2 : Primrec (fun q : β => (scaleClearVec (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.2.2).getD 2 0) :=
      (Primrec.list_getD (0 : ℤ)).comp (hc.comp Primrec.fst) (Primrec.const 2)
    have hc3 : Primrec (fun q : β => (scaleClearVec (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.2.2).getD 3 0) :=
      (Primrec.list_getD (0 : ℤ)).comp (hc.comp Primrec.fst) (Primrec.const 3)
    have hzk : Primrec (fun q : β =>
        (matVecMulList (sym2MatrixList (scaleClearMat (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.1)))^[q.2]
          (quadLiftList (scaleClearVec (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.2.1))) :=
      hpow.comp Primrec.fst Primrec.snd
    have hzk0 : Primrec (fun q : β =>
        ((matVecMulList (sym2MatrixList (scaleClearMat (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.1)))^[q.2]
          (quadLiftList (scaleClearVec (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.2.1))).getD 0 0) :=
      (Primrec.list_getD (0 : ℤ)).comp hzk (Primrec.const 0)
    have hzk1 : Primrec (fun q : β =>
        ((matVecMulList (sym2MatrixList (scaleClearMat (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.1)))^[q.2]
          (quadLiftList (scaleClearVec (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.2.1))).getD 1 0) :=
      (Primrec.list_getD (0 : ℤ)).comp hzk (Primrec.const 1)
    have hzk2 : Primrec (fun q : β =>
        ((matVecMulList (sym2MatrixList (scaleClearMat (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.1)))^[q.2]
          (quadLiftList (scaleClearVec (conicDenom q.1.1 q.1.2.1 q.1.2.2) q.1.2.1))).getD 2 0) :=
      (Primrec.list_getD (0 : ℤ)).comp hzk (Primrec.const 2)
    have hDpow : Primrec (fun q : β => ((conicDenom q.1.1 q.1.2.1 q.1.2.2 : ℤ) ^ (2 * q.2 + 2))) :=
      (primrec_int_natCast.comp (primrec_nat_pow.comp (hD.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
          (Primrec.const 2)))).of_eq fun q => rfl
    exact Primrec.to₂ <|
      primrec_int_add.comp
        (primrec_int_add.comp
          (primrec_int_add.comp (primrec_int_mul.comp hc0 hzk0) (primrec_int_mul.comp hc1 hzk1))
          (primrec_int_mul.comp hc2 hzk2))
        (primrec_int_mul.comp hc3 hDpow)
  exact (Primrec.list_map (Primrec.const (List.range 4)) hk_term).of_eq fun _ => rfl

lemma primrec_compileConic2D :
    Primrec (fun p : RatMatCode 2 × RatVecCode 2 × RatVecCode 4 =>
      compileConic2D p.1 p.2.1 p.2.2) :=
  Primrec.pair primrec_compileConic2D_fst primrec_compileConic2D_snd

lemma compileConic2D_spec (Mc : RatMatCode 2) (xc : RatVecCode 2) (cc : RatVecCode 4)
    (hdet : Mc.toMatrix.det ≠ 0) :
    let res := compileConic2D Mc xc cc
    IsRecList res.1 res.2 ∧ res.1.length ≤ 5 ∧
      ∀ k : ℕ, 0 ≤ listRecurrence res.1 res.2 k ↔
        0 ≤ conicEval cc.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec) := by
  set D := matDenom Mc * vecDenom xc * vecDenom cc
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (matDenom_pos Mc) (vecDenom_pos xc)) (vecDenom_pos cc)
  set M_int := scaleClearMat D Mc
  set x_int := scaleClearVec D xc
  set c_int := scaleClearVec D cc
  set S_int := sym2MatrixList M_int
  have hM_len : M_int.length = 2 := by simp [M_int, scaleClearMat]
  have hx_len : x_int.length = 2 := by simp [x_int, scaleClearVec]
  have hc_len : c_int.length = 4 := by simp [c_int, scaleClearVec]
  have hS_len : S_int.length = 3 := by simp [S_int, sym2MatrixList]
  have hS_rows : ∀ r ∈ S_int, r.length = 3 := by
    intro r hr
    simp only [S_int, sym2MatrixList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl
  set M_mat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (M_int.getD i.val []).getD j.val 0
  set x_vec : Fin 2 → ℤ := fun i => x_int.getD i.val 0
  set c_vec : Fin 4 → ℤ := fun i => c_int.getD i.val 0
  set S_mat : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => (S_int.getD i.val []).getD j.val 0
  have hS_eq : S_mat = sym2Matrix M_mat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S_mat, M_mat, S_int, sym2MatrixList, sym2Matrix]
  have hM_cast : M_mat.map (Int.castRingHom ℚ) = (D : ℚ) • Mc.toMatrix := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, M_mat, Matrix.smul_apply, smul_eq_mul]
    exact scaleClearMat_cast D Mc
      (fun a b => dvd_trans (dvd_matDenom Mc a b) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))) i j
  have hx_cast : (fun i => (x_vec i : ℚ)) = (D : ℚ) • xc.toVec := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, x_vec]
    exact scaleClearVec_cast D xc
      (fun a => dvd_trans (dvd_vecDenom xc a) (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))) i
  have hc_cast : (fun i => (c_vec i : ℚ)) = (D : ℚ) • cc.toVec := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, c_vec]
    exact scaleClearVec_cast D cc (fun a => dvd_trans (dvd_vecDenom cc a) (dvd_mul_left _ _)) i
  set Q_list := intPolyMul (charpolyList S_int) [-(D : ℤ) ^ 2, 1]
  set Q_poly : Polynomial ℤ := S_mat.charpoly * (Polynomial.X - Polynomial.C ((D : ℤ) ^ 2))
  have hQ_poly_eq : intPolyOfList Q_list = Q_poly := by
    dsimp only [Q_list, Q_poly]
    rw [intPolyOfList_intPolyMul, intPolyOfList_charpolyList S_int hS_len]
    congr 1
    simp [intPolyOfList]
    ring
  have hQ_monic : Q_poly.Monic :=
    S_mat.charpoly_monic.mul (Polynomial.monic_X_sub_C _)
  have hQ_deg : Q_poly.natDegree = 4 := by
    rw [Polynomial.natDegree_mul S_mat.charpoly_monic.ne_zero (Polynomial.monic_X_sub_C _).ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_X_sub_C]
  set a_conic := (compileConic2D Mc xc cc).1
  set u0_conic := (compileConic2D Mc xc cc).2
  have ha_len : a_conic.length = 4 := by simp [a_conic, compileConic2D, conicCoeffs]
  have hu0_len : u0_conic.length = 4 := by simp [u0_conic, compileConic2D, conicInit]
  have ha_char : intRecCharPoly (fun i : Fin a_conic.length => a_conic.get i) = Q_poly := by
    ext k
    by_cases hk : k < 4
    · have hk' : k < a_conic.length := ha_len ▸ hk
      rw [intRecCharPoly_coeff_lt _ hk']
      have hget : a_conic.get ⟨k, hk'⟩ = -(Q_list.getD k 0) := by
        have hd : a_conic.get ⟨k, hk'⟩ = a_conic.getD k 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
        rw [hd]
        dsimp only [a_conic, compileConic2D, conicCoeffs, conicDenom]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        rfl
      rw [hget, neg_neg, ← intPolyOfList_coeff, hQ_poly_eq]
    · have hge : 4 ≤ k := Nat.le_of_not_gt hk
      by_cases heq : k = 4
      · subst heq
        have h1 : (intRecCharPoly (fun i : Fin a_conic.length => a_conic.get i)).coeff 4 = 1 := by
          have hdeg4 : (intRecCharPoly (fun i : Fin a_conic.length => a_conic.get i)).natDegree = 4 := by
            rw [intRecCharPoly_natDegree, ha_len]
          have hlc := (intRecCharPoly_monic (fun i : Fin a_conic.length => a_conic.get i)).leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg4] at hlc
        have h2 : Q_poly.coeff 4 = 1 := by
          rw [← hQ_deg]
          exact hQ_monic.leadingCoeff
        rw [h1, h2]
      · have hgt : 4 < k := lt_of_le_of_ne hge (Ne.symm heq)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [intRecCharPoly_natDegree, ha_len]; exact hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg]; exact hgt)]
  have ha_rat_char : recurrenceCharPoly (fun i : Fin a_conic.length => a_conic.get i) =
      Q_poly.map (Int.castRingHom ℚ) := by
    rw [← intRecCharPoly_map_cast, ha_char]
  have hc0_ne : (recurrenceCharPoly (fun i : Fin a_conic.length => a_conic.get i)).coeff 0 ≠ 0 := by
    rw [ha_rat_char, Polynomial.coeff_map]
    dsimp only [Q_poly]
    rw [Polynomial.mul_coeff_zero]
    have hS_c0 : ((S_mat.charpoly.coeff 0 : ℤ) : ℚ) = -(S_mat.map (Int.castRingHom ℚ)).det := by
      change (Int.castRingHom ℚ) (S_mat.charpoly.coeff 0) = _
      rw [← Polynomial.coeff_map, ← Matrix.charpoly_map,
        Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly, map_zero, zero_sub,
        Matrix.det_neg, Fintype.card_fin]
      norm_num
    have hS_det_val : (S_mat.map (Int.castRingHom ℚ)).det = ((D : ℚ) ^ 2 * Mc.toMatrix.det) ^ 3 := by
      rw [hS_eq, sym2Matrix_map, hM_cast, sym2Matrix_det, Matrix.det_smul, Fintype.card_fin]
    simp only [Int.coe_castRingHom, Int.cast_mul]
    rw [hS_c0, hS_det_val]
    have hD_q : (D : ℚ) ≠ 0 := by positivity
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      Int.cast_neg, Int.cast_pow, Int.cast_natCast, mul_neg, neg_mul, neg_neg]
    exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 2 hD_q) hdet)) (pow_ne_zero 2 hD_q)
  let u_sym : ℕ → ℤ := fun k =>
    ∑ i : Fin 3, (![c_vec 0, c_vec 1, c_vec 2] i) * (S_mat ^ k *ᵥ quadLift x_vec) i
  let u_const : ℕ → ℤ := fun k => c_vec 3 * (D : ℤ) ^ (2 * k + 2)
  have hu_sym_rec : ∀ m, applyPolyShift S_mat.charpoly u_sym m = 0 := by
    intro m
    rw [← intRecCharPoly_neg_charpoly S_mat]
    exact (applyPolyShift_intRecCharPoly_eq_zero_iff _ _).mpr
      (linearFunc_isLinearRecurrence S_mat (quadLift x_vec) ![c_vec 0, c_vec 1, c_vec 2]) m
  have hu_const_rec : ∀ m, applyPolyShift (Polynomial.X - Polynomial.C ((D : ℤ) ^ 2)) u_const m = 0 := by
    intro m
    have hdeg : (Polynomial.X - Polynomial.C ((D : ℤ) ^ 2)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    rw [applyPolyShift, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero, one_mul, u_const]
    have hexp : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
    rw [hexp, pow_add]
    ring
  have hQ_rec : ∀ m, applyPolyShift Q_poly (fun k => u_sym k + u_const k) m = 0 := by
    intro m
    have hadd : applyPolyShift Q_poly (fun k => u_sym k + u_const k) m =
        applyPolyShift Q_poly u_sym m + applyPolyShift Q_poly u_const m := by
      dsimp only [applyPolyShift]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hadd, applyPolyShift_dvd S_mat.charpoly Q_poly (dvd_mul_right _ _) u_sym hu_sym_rec m,
      applyPolyShift_dvd (Polynomial.X - Polynomial.C ((D : ℤ) ^ 2)) Q_poly (dvd_mul_left _ _)
        u_const hu_const_rec m, add_zero]
  rw [← ha_char] at hQ_rec
  have hu_seq : ∀ k : ℕ, listRecurrence a_conic u0_conic k = u_sym k + u_const k := by
    refine listRecurrence_eq_of_recurrence a_conic u0_conic (hu0_len.trans ha_len.symm)
      (fun k => u_sym k + u_const k) (fun j => ?_)
      ((applyPolyShift_intRecCharPoly_eq_zero_iff _ _).mp hQ_rec)
    have hj : j.val < 4 := ha_len ▸ j.isLt
    have hu_j : u0_conic.getD j.val 0 =
        let zk := (matVecMulList S_int)^[j.val] (quadLiftList x_int)
        c_int.getD 0 0 * zk.getD 0 0 + c_int.getD 1 0 * zk.getD 1 0 +
          c_int.getD 2 0 * zk.getD 2 0 + c_int.getD 3 0 * (D : ℤ) ^ (2 * j.val + 2) := by
      dsimp only [u0_conic, compileConic2D, conicInit, conicDenom]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
      rfl
    rw [hu_j]
    have hquad_len : (quadLiftList x_int).length = 3 := rfl
    have hquad_eq : (fun i : Fin 3 => (quadLiftList x_int).getD i.val 0) = quadLift x_vec := by
      ext i; fin_cases i <;> simp [quadLiftList, quadLift, x_vec]
    obtain ⟨_, hzk_eq⟩ := matVecMulList_iterate_eq S_int (quadLiftList x_int) hS_len hS_rows hquad_len j.val
    have hzk0 := hzk_eq 0
    have hzk1 := hzk_eq 1
    have hzk2 := hzk_eq 2
    rw [hquad_eq] at hzk0 hzk1 hzk2
    dsimp only [u_sym, u_const]
    rw [Fin.sum_univ_three]
    have hcv : (![c_vec 0, c_vec 1, c_vec 2] (0 : Fin 3) = c_vec 0) ∧
        (![c_vec 0, c_vec 1, c_vec 2] (1 : Fin 3) = c_vec 1) ∧
        (![c_vec 0, c_vec 1, c_vec 2] (2 : Fin 3) = c_vec 2) := ⟨rfl, rfl, rfl⟩
    rw [hcv.1, hcv.2.1, hcv.2.2]
    have hzk0' : ((matVecMulList S_int)^[j.val] (quadLiftList x_int)).getD 0 0 =
        (S_mat ^ j.val *ᵥ quadLift x_vec) 0 := hzk0
    have hzk1' : ((matVecMulList S_int)^[j.val] (quadLiftList x_int)).getD 1 0 =
        (S_mat ^ j.val *ᵥ quadLift x_vec) 1 := hzk1
    have hzk2' : ((matVecMulList S_int)^[j.val] (quadLiftList x_int)).getD 2 0 =
        (S_mat ^ j.val *ᵥ quadLift x_vec) 2 := hzk2
    rw [hzk0', hzk1', hzk2']
    change c_vec 0 * _ + c_vec 1 * _ + c_vec 2 * _ + c_vec 3 * _ =
      c_vec 0 * _ + c_vec 1 * _ + c_vec 2 * _ + c_vec 3 * _
    ring
  refine ⟨⟨hu0_len.trans ha_len.symm, hc0_ne⟩, by rw [ha_len]; decide, fun k => ?_⟩
  rw [hu_seq k]
  have hcast_iff : 0 ≤ u_sym k + u_const k ↔ (0 : ℚ) ≤ ((u_sym k + u_const k : ℤ) : ℚ) := by
    constructor <;> intro h <;> exact_mod_cast h
  rw [hcast_iff]
  have hpow_M : (M_mat.map (Int.castRingHom ℚ)) ^ k *ᵥ (fun i => (x_vec i : ℚ)) =
      (D : ℚ) ^ (k + 1) • (Mc.toMatrix ^ k *ᵥ xc.toVec) := by
    rw [hM_cast, hx_cast, smul_pow, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, ← pow_succ]
  have hpow_S : ((S_mat ^ k *ᵥ quadLift x_vec) 0 : ℚ) =
      (D : ℚ) ^ (2 * k + 2) * (Mc.toMatrix ^ k *ᵥ xc.toVec) 0 ^ 2 ∧
      ((S_mat ^ k *ᵥ quadLift x_vec) 1 : ℚ) =
      (D : ℚ) ^ (2 * k + 2) * ((Mc.toMatrix ^ k *ᵥ xc.toVec) 0 * (Mc.toMatrix ^ k *ᵥ xc.toVec) 1) ∧
      ((S_mat ^ k *ᵥ quadLift x_vec) 2 : ℚ) =
      (D : ℚ) ^ (2 * k + 2) * (Mc.toMatrix ^ k *ᵥ xc.toVec) 1 ^ 2 := by
    have hvec_pow := intMat_pow_mulVec_cast S_mat (quadLift x_vec) k
    have hql : (fun i : Fin 3 => ((quadLift x_vec i : ℤ) : ℚ)) =
        quadLift (fun i => (x_vec i : ℚ)) := by
      ext i; fin_cases i <;> simp [quadLift]
    have hvecR : (S_mat.map (Int.castRingHom ℚ)) ^ k *ᵥ quadLift (fun i => (x_vec i : ℚ)) =
        quadLift ((D : ℚ) ^ (k + 1) • (Mc.toMatrix ^ k *ᵥ xc.toVec)) := by
      rw [hS_eq, sym2Matrix_map, sym2Matrix_pow_mulVec, hpow_M]
    have hvec : (fun i : Fin 3 => ((S_mat ^ k *ᵥ quadLift x_vec) i : ℚ)) =
        quadLift ((D : ℚ) ^ (k + 1) • (Mc.toMatrix ^ k *ᵥ xc.toVec)) :=
      hvec_pow.trans (by rw [hql, hvecR])
    have h0 := congrFun hvec 0
    have h1 := congrFun hvec 1
    have h2 := congrFun hvec 2
    simp only [quadLift, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [quadLift] at h0 ⊢; rw [h0]; ring
    · dsimp only [quadLift] at h1 ⊢; rw [h1]; ring
    · dsimp only [quadLift] at h2 ⊢; rw [h2]; ring
  have hc0 : (c_vec 0 : ℚ) = (D : ℚ) * cc.toVec 0 := congrFun hc_cast 0
  have hc1 : (c_vec 1 : ℚ) = (D : ℚ) * cc.toVec 1 := congrFun hc_cast 1
  have hc2 : (c_vec 2 : ℚ) = (D : ℚ) * cc.toVec 2 := congrFun hc_cast 2
  have hc3 : (c_vec 3 : ℚ) = (D : ℚ) * cc.toVec 3 := congrFun hc_cast 3
  have hval_q : ((u_sym k + u_const k : ℤ) : ℚ) =
      (D : ℚ) ^ (2 * k + 3) * conicEval cc.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec) := by
    dsimp only [u_sym, u_const, conicEval]
    rw [Fin.sum_univ_three]
    have hcv : (![c_vec 0, c_vec 1, c_vec 2] (0 : Fin 3) = c_vec 0) ∧
        (![c_vec 0, c_vec 1, c_vec 2] (1 : Fin 3) = c_vec 1) ∧
        (![c_vec 0, c_vec 1, c_vec 2] (2 : Fin 3) = c_vec 2) := ⟨rfl, rfl, rfl⟩
    rw [hcv.1, hcv.2.1, hcv.2.2]
    push_cast
    rw [hpow_S.1, hpow_S.2.1, hpow_S.2.2, hc0, hc1, hc2, hc3]
    have hpow3 : (D : ℚ) ^ (2 * k + 3) = (D : ℚ) * (D : ℚ) ^ (2 * k + 2) := pow_succ' _ _
    rw [hpow3]
    ring
  rw [hval_q]
  have hDpow_pos : 0 < (D : ℚ) ^ (2 * k + 3) := by positivity
  exact mul_nonneg_iff_of_pos_left hDpow_pos

end Conic2DCompilation

section Conic2DDecidabilityTheorems

/-- **Unrestricted 2D Conic / Ellipsoid Invariance Decidability (Jordan Blocks Allowed)**:
Assuming `Alpoge.SkolemPositivity.PositivityOrderFive`, for ANY `M : Matrix (Fin 2) (Fin 2) ℚ`
with `M.det ≠ 0` (NO `Separable` hypothesis!), `x : Fin 2 → ℚ`, and centered quadratic form
`q(y) = c₀ y₀² + c₁ y₀ y₁ + c₂ y₁² + c₃`, it is `Computable`-decidable whether
`∀ k, 0 ≤ q (M ^ k *ᵥ x)`. -/
theorem conic2D_invariance_decidable (hOrder5 : PositivityOrderFive) :
    ∃ h : RatMatCode 2 × RatVecCode 2 × RatVecCode 4 → Bool, Computable h ∧
      ∀ (Mc : RatMatCode 2) (xc : RatVecCode 2) (cc : RatVecCode 4),
        Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, cc) = true ↔
          ∀ k : ℕ, 0 ≤ conicEval cc.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) := by
  rcases hOrder5 with ⟨f, g, hf_comp, _, hspec⟩
  refine ⟨fun p => f (compileConic2D p.1 p.2.1 p.2.2),
    hf_comp.comp primrec_compileConic2D.to_comp, ?_⟩
  intro Mc xc cc hdet
  obtain ⟨hrec, hlen, hiff⟩ := compileConic2D_spec Mc xc cc hdet
  rw [(hspec _ _ hrec hlen).1]
  exact forall_congr' fun k => hiff k

/-- **Unrestricted 2D Conic / Ellipsoid Ultimate Trapping Decidability (Jordan Blocks Allowed)**:
Assuming `Alpoge.SkolemPositivity.PositivityOrderFive`, for ANY `M : Matrix (Fin 2) (Fin 2) ℚ`
with `M.det ≠ 0` (NO `Separable` hypothesis!), `x : Fin 2 → ℚ`, and centered quadratic form
`q(y) = c₀ y₀² + c₁ y₀ y₁ + c₂ y₁² + c₃`, it is `Computable`-decidable whether
`∀ᶠ k in Filter.atTop, 0 ≤ q (M ^ k *ᵥ x)`. -/
theorem conic2D_ultimate_trapping_decidable (hOrder5 : PositivityOrderFive) :
    ∃ h : RatMatCode 2 × RatVecCode 2 × RatVecCode 4 → Bool, Computable h ∧
      ∀ (Mc : RatMatCode 2) (xc : RatVecCode 2) (cc : RatVecCode 4),
        Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, cc) = true ↔
          ∀ᶠ k in Filter.atTop, 0 ≤ conicEval cc.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) := by
  rcases hOrder5 with ⟨f, g, _, hg_comp, hspec⟩
  refine ⟨fun p => g (compileConic2D p.1 p.2.1 p.2.2),
    hg_comp.comp primrec_compileConic2D.to_comp, ?_⟩
  intro Mc xc cc hdet
  obtain ⟨hrec, hlen, hiff⟩ := compileConic2D_spec Mc xc cc hdet
  rw [(hspec _ _ hrec hlen).2]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun k => hiff k)

/-- **Unrestricted 2D Conic Escape Decidability**:
Assuming `Alpoge.SkolemPositivity.PositivityOrderFive`, it is `Computable`-decidable whether
`∃ k, conicEval c (M ^ k *ᵥ x) < 0`. -/
theorem conic2D_escape_decidable (hOrder5 : PositivityOrderFive) :
    ∃ h : RatMatCode 2 × RatVecCode 2 × RatVecCode 4 → Bool, Computable h ∧
      ∀ (Mc : RatMatCode 2) (xc : RatVecCode 2) (cc : RatVecCode 4),
        Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, cc) = true ↔
          ∃ k : ℕ, conicEval cc.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec) < 0) := by
  obtain ⟨hinv, hinv_comp, hinv_spec⟩ := conic2D_invariance_decidable hOrder5
  have hnot : Computable not :=
    ((Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq
      fun b => by cases b <;> rfl).to_comp
  refine ⟨fun p => !(hinv p), hnot.comp hinv_comp, ?_⟩
  intro Mc xc cc hdet
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hinv_spec Mc xc cc hdet, not_forall]
  simp only [not_le]

/-- **Unrestricted 2D Conic Infinite Escape Decidability**:
Assuming `Alpoge.SkolemPositivity.PositivityOrderFive`, it is `Computable`-decidable whether
`{k : ℕ | conicEval c (M ^ k *ᵥ x) < 0}.Infinite`. -/
theorem conic2D_infinite_escape_decidable (hOrder5 : PositivityOrderFive) :
    ∃ h : RatMatCode 2 × RatVecCode 2 × RatVecCode 4 → Bool, Computable h ∧
      ∀ (Mc : RatMatCode 2) (xc : RatVecCode 2) (cc : RatVecCode 4),
        Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, cc) = true ↔
          {k : ℕ | conicEval cc.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec) < 0}.Infinite) := by
  obtain ⟨hult, hult_comp, hult_spec⟩ := conic2D_ultimate_trapping_decidable hOrder5
  have hnot : Computable not :=
    ((Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq
      fun b => by cases b <;> rfl).to_comp
  refine ⟨fun p => !(hult p), hnot.comp hult_comp, ?_⟩
  intro Mc xc cc hdet
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hult_spec Mc xc cc hdet,
    Nat.frequently_atTop_iff_infinite.symm, Filter.not_eventually]
  simp only [not_le]

end Conic2DDecidabilityTheorems

end Part3Conic2D

end TensorConsequences.PolytopeAndConicInvariance


