import ComparatorChallenges.PadicLogarithms
import TensorConsequences.PadicLindemannBaker

/-!
# Bridge: `ComparatorChallenges.PadicLogarithms` → `PadicLindemannBaker`

Separated into a submodule of `Bridge` because `ComparatorChallenges.PadicLogarithms`
and `ComparatorChallenges.PadicSchanuel` both declare `PadicComplex.expRadius` at the
same root path. Built automatically as part of `lake build Bridge`.
-/

namespace Bridge.PadicLogarithms

open TensorConsequences

private theorem isLog_eq (p : ℕ) [Fact p.Prime] :
    (PadicComplex.IsLog p (K := ℂ_[p])) =
      (PadicLindemannBaker.OAI.IsLog p (K := ℂ_[p])) := by
  funext f
  apply propext
  exact ⟨fun h => ⟨h.at_zero, h.mul, h.at_p, h.series⟩,
         fun h => ⟨h.at_zero, h.mul, h.at_p, h.series⟩⟩

private theorem padicLog_eq (p : ℕ) [Fact p.Prime] :
    (PadicComplex.log (p := p)) = (PadicLindemannBaker.OAI.padicLog (p := p)) := by
  unfold PadicComplex.log PadicLindemannBaker.OAI.padicLog
  rw [isLog_eq]

/-- Kernel-checked bridge from `ComparatorChallenges.PadicLogarithms.algebraicIndependent_logarithms`
to `TensorConsequences.PadicLindemannBaker.OAI.algebraicIndependent_logarithms`. -/
theorem padicAlgebraicIndependentLogarithms_bridge :
    PadicLindemannBaker.OAI.algebraicIndependent_logarithms := by
  intro p hp ι a ha0 halg hlin
  rw [← padicLog_eq p] at hlin ⊢
  exact OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms
    p ι a ha0 halg hlin

/-! ## Instantiated Headline Theorem -/

theorem verified_padic_lindemann_weierstrass_baker {p : ℕ} [Fact p.Prime]
    (hPS : PadicLindemannBaker.OAI.trdeg_ge_rationalRank)
    {r s : ℕ} (α : Fin r → ℂ_[p])
    (hα_alg : ∀ i, IsAlgebraic ℚ (α i))
    (hα_rad : ∀ i, ‖α i‖ < PadicLindemannBaker.OAI.expRadius p)
    (hα_lin : LinearIndependent ℚ α)
    (β : Fin s → ℂ_[p])
    (hβ_ne : ∀ j, β j ≠ 0)
    (hβ_alg : ∀ j, IsAlgebraic ℚ (β j))
    (hβ_lin : LinearIndependent ℚ (PadicLindemannBaker.OAI.padicLog ∘ β)) :
    AlgebraicIndependent (PadicLindemannBaker.OAI.cpAlg p)
      (Sum.elim (PadicLindemannBaker.OAI.padicExp ∘ α)
        (PadicLindemannBaker.OAI.padicLog ∘ β)) :=
  PadicLindemannBaker.padic_lindemann_weierstrass_baker
    hPS padicAlgebraicIndependentLogarithms_bridge α hα_alg hα_rad hα_lin β hβ_ne hβ_alg hβ_lin

end Bridge.PadicLogarithms
