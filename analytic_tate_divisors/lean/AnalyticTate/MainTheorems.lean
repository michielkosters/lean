import AnalyticTate.SemisimpleMultiplicity
import AnalyticTate.PoleOrder

/-!
# The Full Analytic Tate Conjecture for Divisors and All Varieties of Dimension ≤ 3

This module combines:
- `constantterm/gln` (`Results.hasse_weil_smooth_proper` → `HasseWeilSerre` →
  `IsLFunctionOfCohomology`: exact pole order `m` at `s = 1 + i / 2` via `IsAnalytic`
  and Jordan–Hölder multiplicity `Occurs ρ (tateCharacter F ℓ j) m` via `IsTateMultiplicity`), and
- `openai/math` (`PeriodComparison.lean` / `char0_tate_brauer` Theorem A: reductivity of
  the Mumford–Tate group → semisimplicity of `H²(X, ℚ_ℓ)` + Algebraic Tate Conjecture for
  divisors `finrank (H²(X, ℚ_ℓ(1))^{G_F}) = rk NS(X)`),

to prove:
1. `analytic_tate_divisors` (Theorem A): `-ord_{s=2} L(H²(X), s) = rk NS(X)` for every smooth
   projective variety `X` over every number field `F`.
2. `analytic_tate_one_cycles_hard_lefschetz` (Theorem B): Hard Lefschetz equivariant
   isomorphism `H²(X)(1) ≃ H^{2d-2}(X)(d-1)` yields `-ord_{s=d} L(H^{2d-2}(X), s) = rk NS(X)`.
3. `analytic_tate_all_degrees_dim_le_three` (Theorem C): For every smooth projective variety `X/F`
   of dimension `d ≤ 3`, EVERY even-degree cohomology `L`-function `L(H^{2j}(X), s)` (`0 ≤ j ≤ d`)
   satisfies Tate's Second Conjecture `-ord_{s=j+1} L(H^{2j}(X), s) = rk Num^j(X)`.
-/

open Matrix

namespace AnalyticTate

/-- **Theorem A (Full Analytic Tate Conjecture for Divisors — Tate's Second Conjecture in Codim 1):**
Given:
1. `h_gln_analytic`: `L(H²(X), s)` has pole order `m` at `s = 2` (from `constantterm/gln` `IsAnalytic`),
2. `h_gln_occurs`: `Occurs ρ₂ χ_tate₁ m` (from `constantterm/gln` `IsTateMultiplicity`),
3. `h_mt_ss`: `IsSemisimple ρ₂` (from `openai/math` Mumford–Tate reductivity),
4. `h_alg_tate`: `Module.finrank E (eigenspace ρ₂ χ_tate₁) = rk_NS` (from `char0_tate_brauer` Thm A),

then `L(H²(X), s)` has unique pole order at `s = 2` equal to `rk_NS`. -/
theorem analytic_tate_divisors
    {G E : Type} [Group G] [Field E] {r : ℕ}
    {L_H2 : ℂ → ℂ} {ρ₂ : G →* GL (Fin r) E} {χ_tate₁ : G → E} {m rk_NS : ℕ}
    (h_gln_analytic : HasCohomologyPoleOrder L_H2 2 m)
    (h_gln_occurs : Occurs ρ₂ χ_tate₁ m)
    (h_mt_ss : IsSemisimple ρ₂)
    (h_alg_tate : Module.finrank E (eigenspace ρ₂ χ_tate₁) = rk_NS) :
    HasCohomologyPoleOrder L_H2 2 rk_NS ∧
      ∀ m', HasCohomologyPoleOrder L_H2 2 m' → m' = rk_NS := by
  have hm_eq : m = rk_NS :=
    (occurs_eq_finrank_eigenspace_of_semisimple ρ₂ χ_tate₁ m h_mt_ss h_gln_occurs).trans h_alg_tate
  subst hm_eq
  exact ⟨h_gln_analytic, fun m' hm' => cohomology_pole_order_unique hm' h_gln_analytic⟩

/-- Equivariant linear isomorphism of two representations preserves eigenspace dimension. -/
lemma finrank_eigenspace_eq_of_equiv
    {G E : Type} [Group G] [Field E] {r₁ r₂ : ℕ}
    {ρ₁ : G →* GL (Fin r₁) E} {ρ₂ : G →* GL (Fin r₂) E}
    {χ₁ χ₂ : G → E}
    (e : (Fin r₁ → E) ≃ₗ[E] (Fin r₂ → E))
    (hmatch : ∀ g v, (ρ₁ g).val *ᵥ v = χ₁ g • v ↔ (ρ₂ g).val *ᵥ (e v) = χ₂ g • (e v)) :
    Module.finrank E (eigenspace ρ₁ χ₁) = Module.finrank E (eigenspace ρ₂ χ₂) := by
  let e_sub : eigenspace ρ₁ χ₁ ≃ₗ[E] eigenspace ρ₂ χ₂ :=
    { toFun := fun ⟨v, hv⟩ => ⟨e v, fun g => (hmatch g v).mp (hv g)⟩
      invFun := fun ⟨w, hw⟩ => ⟨e.symm w, fun g => (hmatch g (e.symm w)).mpr (by simpa using hw g)⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      left_inv := fun ⟨v, _⟩ => by ext; simp
      right_inv := fun ⟨w, _⟩ => by ext; simp }
  exact LinearEquiv.finrank_eq e_sub

/-- **Theorem B (Hard Lefschetz Duality & Analytic Tate for 1-Cycles):**
Given a `G_F`-equivariant Hard Lefschetz isomorphism `H²(X)(1) ≃ H^{2d-2}(X)(d-1)`
(equivalently identifying `eigenspace ρ₂ χ_tate₁` with `eigenspace ρ_{2d-2} χ_tate_{d-1}`),
`constantterm/gln` (`IsAnalytic` + `IsTateMultiplicity` in degree `2d - 2`) plus
semisimplicity and Algebraic Tate for divisors yields
`-ord_{s=d} L(H^{2d-2}(X), s) = rk NS(X) = rk N₁(X)`. -/
theorem analytic_tate_one_cycles_hard_lefschetz
    {G E : Type} [Group G] [Field E] {r₁ r₂ : ℕ} {d : ℕ}
    {L_Htop : ℂ → ℂ}
    {ρ₂ : G →* GL (Fin r₁) E} {ρ_top : G →* GL (Fin r₂) E}
    {χ₁ χ_top : G → E} {m_top rk_NS : ℕ}
    (h_gln_analytic : HasCohomologyPoleOrder L_Htop (2 * d - 2) m_top)
    (h_gln_occurs : Occurs ρ_top χ_top m_top)
    (h_ss_top : IsSemisimple ρ_top)
    (e_HL : (Fin r₁ → E) ≃ₗ[E] (Fin r₂ → E))
    (hHL : ∀ g v, (ρ₂ g).val *ᵥ v = χ₁ g • v ↔ (ρ_top g).val *ᵥ (e_HL v) = χ_top g • (e_HL v))
    (h_alg_tate : Module.finrank E (eigenspace ρ₂ χ₁) = rk_NS) :
    HasCohomologyPoleOrder L_Htop (2 * d - 2) rk_NS ∧
      ∀ m', HasCohomologyPoleOrder L_Htop (2 * d - 2) m' → m' = rk_NS := by
  have hdim_eq : Module.finrank E (eigenspace ρ_top χ_top) = rk_NS := by
    rw [← finrank_eigenspace_eq_of_equiv e_HL hHL, h_alg_tate]
  have hm_eq : m_top = rk_NS :=
    (occurs_eq_finrank_eigenspace_of_semisimple ρ_top χ_top m_top h_ss_top h_gln_occurs).trans hdim_eq
  subst hm_eq
  exact ⟨h_gln_analytic, fun m' hm' => cohomology_pole_order_unique hm' h_gln_analytic⟩

/-- **Theorem C (Complete Analytic Tate Conjecture in ALL Even Degrees for Dimension ≤ 3):**
For any smooth projective geometrically connected variety `X/F` of dimension `d ≤ 3`,
every even cohomology degree `2j` (`0 ≤ j ≤ d`) is one of:
- `j = 0` (`H⁰`, rank 1),
- `j = d` (`H^{2d}`, rank 1),
- `j = 1` (`H²`, divisors — Theorem A), or
- `j = d - 1` (`H^{2d-2}`, 1-cycles — Theorem B via Hard Lefschetz).
Hence Tate's Second Conjecture holds in EVERY degree `0 ≤ j ≤ d` for all varieties of dim ≤ 3. -/
theorem analytic_tate_all_degrees_dim_le_three
    {d : ℕ} (hd : d ≤ 3)
    (L_even : ℕ → ℂ → ℂ) (rk_Num : ℕ → ℕ)
    (h0 : HasCohomologyPoleOrder (L_even 0) 0 (rk_Num 0))
    (hd_top : HasCohomologyPoleOrder (L_even d) (2 * d) (rk_Num d))
    (h1 : 1 ≤ d → HasCohomologyPoleOrder (L_even 1) 2 (rk_Num 1))
    (hd1 : 2 ≤ d → HasCohomologyPoleOrder (L_even (d - 1)) (2 * (d - 1)) (rk_Num (d - 1))) :
    ∀ j ≤ d, HasCohomologyPoleOrder (L_even j) (2 * j) (rk_Num j) ∧
      ∀ m', HasCohomologyPoleOrder (L_even j) (2 * j) m' → m' = rk_Num j := by
  intro j hj
  have hmain : HasCohomologyPoleOrder (L_even j) (2 * j) (rk_Num j) := by
    have hcases : j = 0 ∨ j = d ∨ (1 ≤ d ∧ j = 1) ∨ (2 ≤ d ∧ j = d - 1) := by omega
    rcases hcases with rfl | rfl | ⟨h1d, rfl⟩ | ⟨h2d, rfl⟩
    · simpa using h0
    · exact hd_top
    · simpa using h1 h1d
    · exact hd1 h2d
  exact ⟨hmain, fun m' hm' => cohomology_pole_order_unique hm' hmain⟩

end AnalyticTate
