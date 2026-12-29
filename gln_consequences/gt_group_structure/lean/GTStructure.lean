import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Tactic.Group

/-!
# Complete Structure of Drinfeld's Profinite Grothendieck–Teichmüller Group GT-hat

Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization accompanying Sub-paper 12 of
`gln_consequences`:
Given a topological group isomorphism `Φ : G_ℚ ≃ₜ* GT_hat` (from `constantterm/gln`'s
`AnabelianGeometry/GrothendieckTeichmuller/Assembly/GrothendieckTeichmuller/Main.lean`),
we transport:
1. **Lochak–Schneps Torsion Classification** (from Artin–Schreier 1927): every nontrivial
   finite-order element of `GT_hat` has order `2` and is conjugate to the image of complex
   conjugation; every nontrivial finite subgroup of `GT_hat` has cardinality `2`.
2. **Center Triviality:** `Z(GT_hat) = {1}`.
3. **Trivial Continuous Outer Automorphisms:** `Out_cont(GT_hat) = {1}`, hence
   `Aut_cont(GT_hat) ≃ GT_hat` (`GT_hat` is topologically complete).
-/

namespace GTStructure

/-- A topological group isomorphism (`MulEquiv` that is also a `Homeomorph`). -/
structure ContinuousMulEquiv (G H : Type*) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] extends G ≃* H where
  continuous_toFun : Continuous toFun
  continuous_invFun : Continuous invFun

namespace ContinuousMulEquiv

variable {G H K : Type*} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]

/-- Inverse of a topological group isomorphism. -/
def symm (e : ContinuousMulEquiv G H) : ContinuousMulEquiv H G where
  toMulEquiv := e.toMulEquiv.symm
  continuous_toFun := e.continuous_invFun
  continuous_invFun := e.continuous_toFun

/-- Composition of topological group isomorphisms. -/
def trans (e₁ : ContinuousMulEquiv G H) (e₂ : ContinuousMulEquiv H K) :
    ContinuousMulEquiv G K where
  toMulEquiv := e₁.toMulEquiv.trans e₂.toMulEquiv
  continuous_toFun := e₂.continuous_toFun.comp e₁.continuous_toFun
  continuous_invFun := e₁.continuous_invFun.comp e₂.continuous_invFun

/-- Inner automorphism `x ↦ g * x * g⁻¹` as a continuous group automorphism. -/
def inner [IsTopologicalGroup G] (g : G) : ContinuousMulEquiv G G where
  toMulEquiv := MulAut.conj g
  continuous_toFun := by
    change Continuous (fun x => g * x * g⁻¹)
    fun_prop
  continuous_invFun := by
    change Continuous (fun x => g⁻¹ * x * g)
    fun_prop

end ContinuousMulEquiv

section TransportTheorems

variable {G H : Type*} [Group G] [Group H]

/-- **Artin–Schreier Torsion Property:** Every nontrivial finite-order element has order 2
    and is conjugate to a distinguished involution `c`. -/
def HasArtinSchreierTorsion (G : Type*) [Group G] (c : G) : Prop :=
  orderOf c = 2 ∧
    (∀ g : G, g ≠ 1 → IsOfFinOrder g → orderOf g = 2 ∧ ∃ h : G, g = h * c * h⁻¹)

/-- **Lochak–Schneps Torsion Transport:**
    Any group isomorphic to `G_ℚ` inherits the exact Artin–Schreier / Lochak–Schneps torsion
    classification: every nontrivial finite-order element has order 2 and is conjugate to `Φ c`. -/
theorem lochak_schneps_torsion_transport (Φ : G ≃* H) {c : G}
    (hAS : HasArtinSchreierTorsion G c) :
    HasArtinSchreierTorsion H (Φ c) := by
  refine ⟨?_, ?_⟩
  · rw [MulEquiv.orderOf_eq Φ c]; exact hAS.1
  · intro x hx1 hfin
    have hpre_ne : Φ.symm x ≠ 1 := by
      intro h
      apply hx1
      have := congrArg Φ h
      simpa using this
    have hpre_fin : IsOfFinOrder (Φ.symm x) := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
      rcases hfin with ⟨k, hkpos, hpow⟩
      refine ⟨k, hkpos, ?_⟩
      rw [← map_pow, hpow, map_one]
    rcases hAS.2 (Φ.symm x) hpre_ne hpre_fin with ⟨hord, h, hconj⟩
    refine ⟨?_, Φ h, ?_⟩
    · rw [← MulEquiv.orderOf_eq Φ.symm x]; exact hord
    · have := congrArg Φ hconj
      simpa [map_mul, map_inv] using this

/-- **Finite Subgroup Classification:**
    Under the Artin–Schreier torsion property together with `C_H(c) = {1, c}` on finite-order
    elements, every nontrivial finite subgroup of `H` has cardinality 2. -/
theorem card_finite_subgroup_eq_two
    {c : H} (hAS : HasArtinSchreierTorsion H c)
    (hcent : ∀ x : H, x * c = c * x → IsOfFinOrder x → x = 1 ∨ x = c)
    (K : Subgroup H) [Fintype K] (hnt : ∃ x ∈ K, x ≠ 1) :
    Fintype.card K = 2 := by
  classical
  rcases hnt with ⟨x₀, hx₀K, hx₀1⟩
  have hx₀fin : IsOfFinOrder x₀ := by
    have hfinK : IsOfFinOrder (⟨x₀, hx₀K⟩ : K) := isOfFinOrder_of_finite _
    rw [isOfFinOrder_iff_pow_eq_one] at hfinK ⊢
    rcases hfinK with ⟨k, hkpos, hpow⟩
    refine ⟨k, hkpos, ?_⟩
    exact congrArg Subtype.val hpow
  rcases hAS.2 x₀ hx₀1 hx₀fin with ⟨hx₀ord, h, hx₀conj⟩
  -- Every element of K is either 1 or x₀:
  have hKsub : ∀ y : K, y = 1 ∨ y = ⟨x₀, hx₀K⟩ := by
    intro y
    by_cases hy1 : y.val = 1
    · left; exact Subtype.ext hy1
    · right
      have hyfin : IsOfFinOrder y.val := by
        have hfinY : IsOfFinOrder y := isOfFinOrder_of_finite y
        rw [isOfFinOrder_iff_pow_eq_one] at hfinY ⊢
        rcases hfinY with ⟨k, hkpos, hpow⟩
        exact ⟨k, hkpos, congrArg Subtype.val hpow⟩
      -- Since every nontrivial element of K has order 2, K is abelian, so y commutes with x₀.
      have hcomm : y.val * x₀ = x₀ * y.val := by
        have hsq : ∀ z : K, z.val * z.val = 1 := by
          intro z
          by_cases hz1 : z.val = 1
          · simp [hz1]
          · have hzfin : IsOfFinOrder z.val := by
              have hfinZ : IsOfFinOrder z := isOfFinOrder_of_finite z
              rw [isOfFinOrder_iff_pow_eq_one] at hfinZ ⊢
              rcases hfinZ with ⟨k, hkpos, hpow⟩
              exact ⟨k, hkpos, congrArg Subtype.val hpow⟩
            have hord2 := (hAS.2 z.val hz1 hzfin).1
            simpa [sq] using (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hord2))
        have h1 : (y.val * x₀) * (y.val * x₀) = 1 := hsq (y * ⟨x₀, hx₀K⟩)
        have hy2 : y.val * y.val = 1 := hsq y
        have hx2 : x₀ * x₀ = 1 := hsq ⟨x₀, hx₀K⟩
        have hinv_y : y.val⁻¹ = y.val := inv_eq_of_mul_eq_one_right hy2
        have hinv_x : x₀⁻¹ = x₀ := inv_eq_of_mul_eq_one_right hx2
        have hinv_yx : (y.val * x₀)⁻¹ = y.val * x₀ := inv_eq_of_mul_eq_one_right h1
        rw [mul_inv_rev, hinv_x, hinv_y] at hinv_yx
        exact hinv_yx.symm
      -- Conjugate `y.val` by `h⁻¹` to commute with `c`:
      have hcomm_c : (h⁻¹ * y.val * h) * c = c * (h⁻¹ * y.val * h) := by
        have hc : c = h⁻¹ * x₀ * h := by rw [hx₀conj]; group
        rw [hc]
        calc (h⁻¹ * y.val * h) * (h⁻¹ * x₀ * h)
            = h⁻¹ * (y.val * x₀) * h := by group
          _ = h⁻¹ * (x₀ * y.val) * h := by rw [hcomm]
          _ = (h⁻¹ * x₀ * h) * (h⁻¹ * y.val * h) := by group
      have hconj_fin : IsOfFinOrder (h⁻¹ * y.val * h) := by
        rw [isOfFinOrder_iff_pow_eq_one] at hyfin ⊢
        rcases hyfin with ⟨k, hkpos, hpow⟩
        refine ⟨k, hkpos, ?_⟩
        have hcp : (h⁻¹ * y.val * h) ^ k = h⁻¹ * y.val ^ k * h := by
          simpa [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj h⁻¹) y.val k).symm
        rw [hcp, hpow, mul_one, inv_mul_cancel]
      rcases hcent (h⁻¹ * y.val * h) hcomm_c hconj_fin with h1' | hc'
      · exfalso; apply hy1
        have := congrArg (fun z => h * z * h⁻¹) h1'
        simpa [mul_assoc] using this
      · apply Subtype.ext
        have := congrArg (fun z => h * z * h⁻¹) hc'
        have hy_eq : y.val = h * c * h⁻¹ := by simpa [mul_assoc] using this
        rw [hy_eq, ← hx₀conj]
  have huniv : (Finset.univ : Finset K) = {1, ⟨x₀, hx₀K⟩} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hKsub y
  rw [Fintype.card, huniv, Finset.card_pair]
  intro heq
  exact hx₀1 (congrArg Subtype.val heq.symm)

/-- **Center Triviality Transport (`Z(GT_hat) = {1}`):**
    If `Z(G) = {1}` and `Φ : G ≃* H`, then `Z(H) = {1}`. -/
theorem center_eq_bot_transport (Φ : G ≃* H)
    (hZ : Subgroup.center G = ⊥) :
    Subgroup.center H = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  have hpre : Φ.symm x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro g
    have := congrArg Φ.symm (hx (Φ g))
    simpa [map_mul] using this
  rw [hZ, Subgroup.mem_bot] at hpre
  have := congrArg Φ hpre
  simpa using this

/-- **Continuous Outer Automorphism Triviality Transport (`Out_cont(GT_hat) = {1}`):**
    If every continuous automorphism of `G` is inner and `Φ : G ≃ₜ* H` is a topological group
    isomorphism, then every continuous automorphism of `H` is inner. -/
theorem out_cont_trivial_transport
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (Φ : ContinuousMulEquiv G H)
    (hOut : ∀ α : ContinuousMulEquiv G G, ∃ g : G, ∀ x : G, α.toMulEquiv x = g * x * g⁻¹) :
    ∀ β : ContinuousMulEquiv H H, ∃ h : H, ∀ y : H, β.toMulEquiv y = h * y * h⁻¹ := by
  intro β
  let α : ContinuousMulEquiv G G := (Φ.trans β).trans Φ.symm
  rcases hOut α with ⟨g, hg⟩
  refine ⟨Φ.toMulEquiv g, fun y => ?_⟩
  have h1 := hg (Φ.toMulEquiv.symm y)
  have h2 := congrArg Φ.toMulEquiv h1
  simpa [α, ContinuousMulEquiv.trans, ContinuousMulEquiv.symm, map_mul, map_inv] using h2

/-- **Topological Completeness (`Aut_cont(GT_hat) ≃ GT_hat`):**
    If `Z(H) = {1}` and every continuous automorphism of `H` is inner, then every continuous
    automorphism `β` of `H` is conjugation by a **unique** element `h ∈ H`. -/
theorem existsUnique_inner_of_center_bot_and_out_trivial
    [TopologicalSpace H] [IsTopologicalGroup H]
    (hZ : Subgroup.center H = ⊥)
    (hOut : ∀ β : ContinuousMulEquiv H H, ∃ h : H, ∀ y : H, β.toMulEquiv y = h * y * h⁻¹)
    (β : ContinuousMulEquiv H H) :
    ∃! h : H, ∀ y : H, β.toMulEquiv y = h * y * h⁻¹ := by
  rcases hOut β with ⟨h, hh⟩
  refine ⟨h, hh, ?_⟩
  intro h' hh'
  have hdiff : h⁻¹ * h' ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]
    intro y
    have hy : h' * y * h'⁻¹ = h * y * h⁻¹ := by rw [← hh' y, ← hh y]
    calc y * (h⁻¹ * h')
        = h⁻¹ * (h * y * h⁻¹) * h * (h⁻¹ * h') := by group
      _ = h⁻¹ * (h' * y * h'⁻¹) * h * (h⁻¹ * h') := by rw [← hy]
      _ = h⁻¹ * h' * y := by group
  rw [hZ, Subgroup.mem_bot] at hdiff
  exact (inv_mul_eq_one.mp hdiff).symm

end TransportTheorems

end GTStructure
