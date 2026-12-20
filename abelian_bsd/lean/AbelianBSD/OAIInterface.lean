import Mathlib
import AbelianBSD.Assembly

/-!
# Exact Interface to `openai/math` Family 386 (`WeakBSD.lean`)

Reproduces the exact public definitions `HasseWeil.HasMeromorphicContinuation` and
`WeierstrassCurve.Affine.NumberField.WeakBSD` from `openai/math/lean/OAI/NumberTheory/BSD/WeakBSD.lean`
so that `AbelianBSD` is 100% type-compatible with OpenAI's Family 386 Lean statements.
-/

set_option autoImplicit false

namespace AbelianBSD.OAIInterface

section CompatDefs

variable {K : Type*} [Field K] [NumberField K]

/-- Exact match to `HasseWeil.HasMeromorphicContinuation` in `openai/math/.../WeakBSD.lean`. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Exact match to `WeierstrassCurve.Affine.NumberField.WeakBSD` in `openai/math/.../WeakBSD.lean`. -/
def WeakBSD [DecidableEq K] (E : WeierstrassCurve.Affine K) : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

end CompatDefs

/-- Convenience bridge: if `E` over a number field `K` admits an entire L-function `L`
agreeing with `E.LSeries` on `Re s > 3/2` whose finite analytic order at `s = 1` equals
`Module.finrank ℤ E.Point`, then `WeakBSD E` holds (exact same deduction as `WeakBSD.lean` L96–104). -/
theorem weakBSD_of_entire_rank_eq {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K)
    (L : ℂ → ℂ)
    (hdiff : Differentiable ℂ L)
    (hser : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)
    (a : ℕ)
    (hord : analyticOrderAt L 1 = (a : ℕ∞))
    (hrank : Module.finrank ℤ E.Point = a) :
    WeakBSD E := by
  refine ⟨L, ⟨fun z => (hdiff.analyticAt z).meromorphicAt, hser⟩, ?_⟩
  rw [(hdiff.analyticAt 1).meromorphicOrderAt_eq, hord, ENat.map_natCast, hrank]
  rfl

end AbelianBSD.OAIInterface
