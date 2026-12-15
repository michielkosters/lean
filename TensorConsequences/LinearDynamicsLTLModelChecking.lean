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
public import TensorConsequences.EffectiveDynamicalMordellLang

@[expose] public section

/-!
# Decidability of Full LTL & Büchi ω-Regular Model Checking for Linear Dynamical Systems

Assuming `Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet` (reused from
`TensorConsequences.EffectiveDynamicalMordellLang`), this module proves decidability of full
Linear Temporal Logic (`LTLFormula`) and Nondeterministic Büchi Automaton (`BuchiAutomaton`)
model checking for arbitrary rational linear dynamical systems `(M, x₀)` (`M : Matrix (Fin n) (Fin n) ℚ`,
`x₀ : Fin n → ℚ`, arbitrary Jordan structure, singular or invertible) observed through any finite
list of constructible predicates `ps : List (ConstructibleFormula n)`:

1. **Computable Ultimately-Periodic Lasso Compiler (`orbitTrace_lasso_computable`)**:
   Maps `(Mc, xc, ps)` computably to a finite lasso `(u, v)` with `v ≠ []` whose infinite
   periodic word `lassoWord u v` equals `orbitTrace Mc.toMatrix xc.toVec ps` at every step `k : ℕ`.
2. **Full LTL Syntax, Trace Semantics & Decidability (`ltlModelChecking_decidable`)**:
   Defines `LTLFormula` (`atom`, `tt`, `neg`, `and`, `next`, `until`, plus derived `ff`, `or`,
   `imp`, `eventually`, `globally`, `release`), infinite-trace semantics `LTLFormula.Holds`,
   a primitive recursive lasso evaluator `evalLTLLasso`, and `ComputablePred` decidability of
   `φ.Holds (orbitTrace M x₀ ps) 0`.
3. **Nondeterministic Büchi Automaton Acceptance & Decidability (`buchiModelChecking_decidable`)**:
   Defines `BuchiAutomaton` with standard ω-acceptance `BuchiAutomaton.Accepts`, a primitive
   recursive product-graph accepting-cycle checker `acceptsBuchiLasso`, and `ComputablePred`
   decidability of `A.Accepts (orbitTrace M x₀ ps)`.
-/

namespace TensorConsequences.LinearDynamicsLTLModelChecking

open TensorConsequences.EffectiveDynamicalMordellLang
open Alpoge.SkolemProblem.Arithmetic.Roth.Subspace
open scoped Matrix

/-! ## 1. Primitive Recursive & Computable Helpers -/

section Helpers

private lemma primrec_semilinear_B : Primrec CanonicalSemilinear.B :=
  (Primrec.fst.comp
    ((Primrec.subtype_val (hp := primrecPred_semilinearSubtype)).comp
      (Primrec.of_equiv (e := semilinearEquiv)))).of_eq fun _ => rfl

private lemma primrec_semilinear_L : Primrec CanonicalSemilinear.L :=
  (Primrec.fst.comp (Primrec.snd.comp
    ((Primrec.subtype_val (hp := primrecPred_semilinearSubtype)).comp
      (Primrec.of_equiv (e := semilinearEquiv))))).of_eq fun _ => rfl

private lemma primrec_list_replicate {α : Type} [Primcodable α] :
    Primrec₂ (@List.replicate α) :=
  (Primrec.nat_iterate Primrec.fst (Primrec.const ([] : List α))
    (Primrec.to₂ (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq
    fun ⟨n, a⟩ => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', List.replicate_succ, ih]

private lemma primrec_list_contains_nat :
    Primrec₂ (fun (l : List ℕ) (k : ℕ) => l.contains k) :=
  (Primrec.list_any (Primrec.fst : Primrec (fun p : List ℕ × ℕ => p.1))
    (Primrec.to₂ <| Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).of_eq
    fun ⟨l, k⟩ => by
      induction l with
      | nil => rfl
      | cons a as ih =>
        rcases eq_or_ne k a with rfl | hne
        · simp [List.any_cons]
        · simp [List.any_cons, ih, hne, hne.symm]

private lemma primrec_beq_listBool : Primrec₂ (fun (a b : List Bool) => a == b) := by
  have h : Primrec (fun p : List Bool × List Bool => decide (p.1 = p.2)) :=
    PrimrecPred.decide (Primrec.eq : PrimrecPred (fun p : List Bool × List Bool => p.1 = p.2))
  show Primrec (fun p : List Bool × List Bool => p.1 == p.2)
  refine h.of_eq fun p => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]

private lemma primrec_beq_transEdge :
    Primrec₂ (fun (x y : ℕ × List Bool × ℕ) => x == y) := by
  have h : Primrec (fun p : (ℕ × List Bool × ℕ) × (ℕ × List Bool × ℕ) =>
      (p.1.1 == p.2.1) && ((p.1.2.1 == p.2.2.1) && (p.1.2.2 == p.2.2.2))) :=
    Primrec.and.comp
      (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.and.comp
        (primrec_beq_listBool.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.beq.comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  show Primrec (fun p : (ℕ × List Bool × ℕ) × (ℕ × List Bool × ℕ) => p.1 == p.2)
  refine h.of_eq fun p => ?_
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff]

private lemma primrec_list_contains_trans :
    Primrec₂ (fun (l : List (ℕ × List Bool × ℕ)) (x : ℕ × List Bool × ℕ) => l.contains x) := by
  have hany : Primrec (fun p : List (ℕ × List Bool × ℕ) × (ℕ × List Bool × ℕ) =>
      p.1.any fun y => p.2 == y) :=
    Primrec.list_any (Primrec.fst : Primrec (fun p : List (ℕ × List Bool × ℕ) × (ℕ × List Bool × ℕ) => p.1))
      (Primrec.to₂ <| primrec_beq_transEdge.comp
        (Primrec.snd.comp (Primrec.fst : Primrec (fun q : (List (ℕ × List Bool × ℕ) × (ℕ × List Bool × ℕ)) × (ℕ × List Bool × ℕ) => q.1)))
        (Primrec.snd : Primrec (fun q : (List (ℕ × List Bool × ℕ) × (ℕ × List Bool × ℕ)) × (ℕ × List Bool × ℕ) => q.2)))
  show Primrec (fun p : List (ℕ × List Bool × ℕ) × (ℕ × List Bool × ℕ) => p.1.contains p.2)
  refine hany.of_eq fun p => ?_
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  simp only [beq_iff_eq]
  exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨p.2, hx, rfl⟩⟩

private lemma list_filterMap_ite_eq_filter {α : Type*} (l : List α) (p : α → Bool) :
    l.filterMap (fun x => if p x = true then some x else none) = l.filter p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases p a <;> simp [ih]

private lemma primrec_list_filter_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) :=
  (Primrec.listFilterMap hf (Primrec.to₂ <|
    Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
    fun _ => list_filterMap_ite_eq_filter _ _

private lemma list_take_succ_eq_append {α : Type*} (l : List α) (k : ℕ) :
    l.take (k + 1) = l.take k ++ (l[k]?).toList := by
  induction l generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k => simp [ih k]

lemma computable_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have hlen : Computable (fun a => (f a).length) := Primrec.list_length.to_comp.comp hf
  have hget : Computable (fun q : α × ℕ × List σ => (f q.1)[q.2.1]?) :=
    Primrec.list_getElem?.to_comp.comp
      (hf.comp (Computable.fst : Computable (fun q : α × ℕ × List σ => q.1)))
      (Computable.fst.comp (Computable.snd : Computable (fun q : α × ℕ × List σ => q.2)))
  have hmapOpt : Computable (fun q : α × ℕ × List σ => ((f q.1)[q.2.1]?).map (g q.1)) :=
    Computable.option_map hget (Computable.to₂ <| hg.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hstep : Computable₂ fun a (p : ℕ × List σ) =>
      p.2 ++ (((f a)[p.1]?).map (g a)).toList :=
    Computable.to₂ <|
      Primrec.list_append.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (Primrec.optionToList.to_comp.comp hmapOpt)
  have hrec : Computable fun a =>
      Nat.rec (motive := fun _ => List σ) ([] : List σ)
        (fun i acc => acc ++ (((f a)[i]?).map (g a)).toList) (f a).length :=
    Computable.nat_rec hlen (Computable.const []) hstep
  refine hrec.of_eq fun a => ?_
  have htake : ∀ k, Nat.rec (motive := fun _ => List σ) ([] : List σ)
      (fun i acc => acc ++ (((f a)[i]?).map (g a)).toList) k = ((f a).take k).map (g a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [ih, list_take_succ_eq_append, List.map_append]
      cases (f a)[k]? <;> simp
  rw [htake (f a).length, List.take_length]

end Helpers

/-! ## 2. Ultimately-Periodic Lasso Compiler for Constructible Orbit Traces -/

section LassoCompiler

/-- Computable Boolean evaluator for `ConstructibleFormula n` at `y : Fin n → ℚ`. -/
def evalConstructibleBool {n : ℕ} (y : Fin n → ℚ) : ConstructibleFormula n → Bool
  | .atom P => decide (P.evalRing y = 0)
  | .neg Φ => !evalConstructibleBool y Φ
  | .and Φ₁ Φ₂ => evalConstructibleBool y Φ₁ && evalConstructibleBool y Φ₂
  | .or Φ₁ Φ₂ => evalConstructibleBool y Φ₁ || evalConstructibleBool y Φ₂

lemma evalConstructibleBool_eq_true {n : ℕ} (y : Fin n → ℚ) (Φ : ConstructibleFormula n) :
    evalConstructibleBool y Φ = true ↔ Φ.Eval y := by
  induction Φ with
  | atom P =>
    simp [evalConstructibleBool, ConstructibleFormula.Eval, PolyExpr.evalRing_eq_mvPoly]
  | neg Φ ih =>
    dsimp only [evalConstructibleBool, ConstructibleFormula.Eval]
    rw [← ih]
    cases evalConstructibleBool y Φ <;> simp
  | and Φ₁ Φ₂ ih₁ ih₂ => simp [evalConstructibleBool, ConstructibleFormula.Eval, ih₁, ih₂]
  | or Φ₁ Φ₂ ih₁ ih₂ => simp [evalConstructibleBool, ConstructibleFormula.Eval, ih₁, ih₂]

/-- Exact truth-vector trace `ℕ → List Bool` of `ps : List (ConstructibleFormula n)`
along the rational linear orbit `k ↦ M ^ k *ᵥ x₀`. -/
def orbitTrace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (x₀ : Fin n → ℚ)
    (ps : List (ConstructibleFormula n)) (k : ℕ) : List Bool :=
  ps.map fun Φ => evalConstructibleBool (M ^ k *ᵥ x₀) Φ

lemma orbitTrace_getD_eq_true {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (x₀ : Fin n → ℚ)
    (ps : List (ConstructibleFormula n)) (k j : ℕ) :
    (orbitTrace M x₀ ps k).getD j false = true ↔
      ∃ Φ, ps[j]? = some Φ ∧ Φ.Eval (M ^ k *ᵥ x₀) := by
  dsimp only [orbitTrace]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hj : ps[j]? with
  | none => simp
  | some Φ =>
    simp [evalConstructibleBool_eq_true]

/-- Infinite word `ℕ → α` determined by a lasso `(u, v)` (`u` prefix, `v` repeating loop). -/
def lassoWord {α : Type*} [Inhabited α] (u v : List α) (k : ℕ) : α :=
  if k < u.length then u.getD k default
  else v.getD ((k - u.length) % v.length) default

lemma lassoWord_lt {α : Type*} [Inhabited α] (u v : List α) {k : ℕ} (hk : k < u.length) :
    lassoWord u v k = u.getD k default := by
  simp [lassoWord, hk]

lemma lassoWord_ge {α : Type*} [Inhabited α] (u v : List α) {k : ℕ} (hk : u.length ≤ k) :
    lassoWord u v k = v.getD ((k - u.length) % v.length) default := by
  have hnot : ¬ k < u.length := Nat.not_lt_of_le hk
  simp [lassoWord, hnot]

lemma lassoWord_add_length {α : Type*} [Inhabited α] (u v : List α)
    {k : ℕ} (hk : u.length ≤ k) :
    lassoWord u v (k + v.length) = lassoWord u v k := by
  have hge : u.length ≤ k + v.length := le_trans hk (Nat.le_add_right _ _)
  rw [lassoWord_ge u v hge, lassoWord_ge u v hk]
  have hsub : k + v.length - u.length = (k - u.length) + v.length := by omega
  rw [hsub, Nat.add_mod_right]

lemma lassoWord_add_mul_length {α : Type*} [Inhabited α] (u v : List α)
    {k : ℕ} (hk : u.length ≤ k) (q : ℕ) :
    lassoWord u v (k + q * v.length) = lassoWord u v k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc, lassoWord_add_length u v (le_trans hk (Nat.le_add_right _ _)), ih]

/-- Common transient threshold `B = max_{S ∈ SLs} S.B`. -/
def lassoThreshold (SLs : List CanonicalSemilinear) : ℕ :=
  SLs.foldl (fun acc S => max acc S.B) 0

/-- Common period `L = ∏_{S ∈ SLs} S.L > 0`. -/
def lassoPeriod (SLs : List CanonicalSemilinear) : ℕ :=
  SLs.foldl (fun acc S => acc * S.L) 1

lemma lassoThreshold_ge (SLs : List CanonicalSemilinear) :
    ∀ S ∈ SLs, S.B ≤ lassoThreshold SLs := by
  have h : ∀ (l : List CanonicalSemilinear) (acc : ℕ),
      acc ≤ l.foldl (fun a S => max a S.B) acc ∧
      ∀ S ∈ l, S.B ≤ l.foldl (fun a S => max a S.B) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons S₀ l ih =>
      intro acc
      simp only [List.foldl_cons]
      have hrec := ih (max acc S₀.B)
      refine ⟨le_trans (le_max_left _ _) hrec.1, fun S hS => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hmem
      · exact le_trans (le_max_right _ _) hrec.1
      · exact hrec.2 S hmem
  exact (h SLs 0).2

lemma lassoPeriod_pos (SLs : List CanonicalSemilinear) : 0 < lassoPeriod SLs := by
  have h : ∀ (l : List CanonicalSemilinear) (acc : ℕ), 0 < acc →
      0 < l.foldl (fun a S => a * S.L) acc := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons S₀ l ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih (acc * S₀.L) (Nat.mul_pos hacc S₀.hL)
  exact h SLs 1 Nat.zero_lt_one

lemma dvd_lassoPeriod (SLs : List CanonicalSemilinear) :
    ∀ S ∈ SLs, S.L ∣ lassoPeriod SLs := by
  have h : ∀ (l : List CanonicalSemilinear) (acc : ℕ),
      acc ∣ l.foldl (fun a S => a * S.L) acc ∧
      ∀ S ∈ l, S.L ∣ l.foldl (fun a S => a * S.L) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons S₀ l ih =>
      intro acc
      simp only [List.foldl_cons]
      have hrec := ih (acc * S₀.L)
      refine ⟨dvd_trans (dvd_mul_right _ _) hrec.1, fun S hS => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hmem
      · exact dvd_trans (dvd_mul_left _ _) hrec.1
      · exact hrec.2 S hmem
  exact (h SLs 1).2

/-- Compiles a list of `CanonicalSemilinear` sets into a finite lasso `(u, v)` of truth vectors. -/
def compileLassoFromSemilinear (SLs : List CanonicalSemilinear) :
    List (List Bool) × List (List Bool) :=
  let B := lassoThreshold SLs
  let L := lassoPeriod SLs
  let u := (List.range B).map fun k => SLs.map fun S => S.memBool k
  let v := (List.range L).map fun r => SLs.map fun S => S.memBool (B + r)
  (u, v)

lemma primrec_compileLassoFromSemilinear : Primrec compileLassoFromSemilinear := by
  have hB : Primrec lassoThreshold :=
    Primrec.list_foldl Primrec.id (Primrec.const 0) <| Primrec.to₂ <|
      Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (primrec_semilinear_B.comp (Primrec.snd.comp Primrec.snd))
  have hL : Primrec lassoPeriod :=
    Primrec.list_foldl Primrec.id (Primrec.const 1) <| Primrec.to₂ <|
      Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_semilinear_L.comp (Primrec.snd.comp Primrec.snd))
  have hletter : Primrec₂ (fun (SLs : List CanonicalSemilinear) (k : ℕ) =>
      SLs.map fun S => S.memBool k) :=
    Primrec.to₂ <| Primrec.list_map Primrec.fst <| Primrec.to₂ <|
      primrec_semilinear_memBool.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hu : Primrec (fun SLs : List CanonicalSemilinear =>
      (List.range (lassoThreshold SLs)).map fun k => SLs.map fun S => S.memBool k) :=
    Primrec.list_map (Primrec.list_range.comp hB) hletter
  have hv : Primrec (fun SLs : List CanonicalSemilinear =>
      (List.range (lassoPeriod SLs)).map fun r => SLs.map fun S => S.memBool (lassoThreshold SLs + r)) :=
    Primrec.list_map (Primrec.list_range.comp hL) <| Primrec.to₂ <|
      hletter.comp Primrec.fst (Primrec.nat_add.comp (hB.comp Primrec.fst) Primrec.snd)
  exact Primrec.pair hu hv

lemma compileLassoFromSemilinear_spec (SLs : List CanonicalSemilinear) :
    let (u, v) := compileLassoFromSemilinear SLs
    v ≠ [] ∧ ∀ k : ℕ, lassoWord u v k = SLs.map (fun S => S.memBool k) := by
  dsimp only [compileLassoFromSemilinear]
  have hL_pos : 0 < lassoPeriod SLs := lassoPeriod_pos SLs
  have hv_ne : ((List.range (lassoPeriod SLs)).map fun r =>
      SLs.map fun S => S.memBool (lassoThreshold SLs + r)) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_range, List.length_nil] at hlen
    omega
  refine ⟨hv_ne, fun k => ?_⟩
  by_cases hk : k < lassoThreshold SLs
  · have hult : k < ((List.range (lassoThreshold SLs)).map fun k =>
        SLs.map fun S => S.memBool k).length := by
      simpa using hk
    rw [lassoWord_lt _ _ hult, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk]
    rfl
  · have hkge : lassoThreshold SLs ≤ k := Nat.le_of_not_lt hk
    have huge : ((List.range (lassoThreshold SLs)).map fun k =>
        SLs.map fun S => S.memBool k).length ≤ k := by
      simpa using hkge
    have hulen : ((List.range (lassoThreshold SLs)).map fun k =>
        SLs.map fun S => S.memBool k).length = lassoThreshold SLs := by
      simp
    have hvlen : ((List.range (lassoPeriod SLs)).map fun r =>
        SLs.map fun S => S.memBool (lassoThreshold SLs + r)).length = lassoPeriod SLs := by
      simp
    rw [lassoWord_ge _ _ huge, hulen, hvlen]
    set r := (k - lassoThreshold SLs) % lassoPeriod SLs
    have hr_lt : r < lassoPeriod SLs := Nat.mod_lt _ hL_pos
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr_lt]
    simp only [Option.map_some, Option.getD_some]
    refine List.map_congr_left fun S hS => ?_
    have hSB : S.B ≤ lassoThreshold SLs := lassoThreshold_ge SLs S hS
    have hSdvd : S.L ∣ lassoPeriod SLs := dvd_lassoPeriod SLs S hS
    have hmod_eq : (lassoThreshold SLs + r) % S.L = k % S.L := by
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hSdvd, ← Nat.add_mod,
        Nat.add_sub_cancel' hkge]
    have h1 : ¬ lassoThreshold SLs + r < S.B := by omega
    have h2 : ¬ k < S.B := by omega
    have h1' : S.B ≤ lassoThreshold SLs + r := by omega
    have h2' : S.B ≤ k := by omega
    simp only [CanonicalSemilinear.memBool, h1, h2, h1', h2', decide_false, decide_true,
      Bool.false_and, Bool.false_or, Bool.true_and, hmod_eq]

/-- **Headline Theorem 1 (`orbitTrace_lasso_computable`)**:
Assuming `Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet`, there is a `Computable`
function mapping any `(Mc, xc, ps)` (`Mc : RatMatCode n`, `xc : RatVecCode n`,
`ps : List (ConstructibleFormula n)`) to a finite lasso `(u, v)` with `v ≠ []` such that
`lassoWord u v k = orbitTrace Mc.toMatrix xc.toVec ps k` for all `k : ℕ`. -/
theorem orbitTrace_lasso_computable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ∃ compile : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) →
        List (List Bool) × List (List Bool),
      Computable compile ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (ps : List (ConstructibleFormula n)),
        let (u, v) := compile (Mc, xc, ps)
        v ≠ [] ∧ ∀ k : ℕ, lassoWord u v k = orbitTrace Mc.toMatrix xc.toVec ps k := by
  rcases hSkolem with ⟨Z, hZ_comp, hZ_spec⟩
  let α := RatMatCode n × RatVecCode n × List (ConstructibleFormula n)
  let mapSL (p : α) : List CanonicalSemilinear :=
    p.2.2.map fun Φ => orbitReturnCanonicalOfZ Z p.1 p.2.1 Φ
  have hps : Computable (fun p : α => p.2.2) :=
    Computable.snd.comp (Computable.snd : Computable (fun p : α => p.2))
  have harg : Computable (fun q : α × ConstructibleFormula n => (q.1.1, q.1.2.1, q.2)) :=
    (Computable.fst.comp (Computable.fst : Computable (fun q : α × ConstructibleFormula n => q.1))).pair
      ((Computable.fst.comp (Computable.snd.comp
        (Computable.fst : Computable (fun q : α × ConstructibleFormula n => q.1)))).pair
        (Computable.snd : Computable (fun q : α × ConstructibleFormula n => q.2)))
  have horb : Computable₂ (fun p : α => fun Φ : ConstructibleFormula n =>
      orbitReturnCanonicalOfZ Z p.1 p.2.1 Φ) :=
    Computable.to₂ <| (computable_orbitReturnCanonicalOfZ Z hZ_comp).comp harg
  have hmapSL : Computable mapSL := computable_list_map hps horb
  let compile (p : α) : List (List Bool) × List (List Bool) :=
    compileLassoFromSemilinear (mapSL p)
  refine ⟨compile, primrec_compileLassoFromSemilinear.to_comp.comp hmapSL, ?_⟩
  intro Mc xc ps
  have hspec := compileLassoFromSemilinear_spec (mapSL (Mc, xc, ps))
  refine ⟨hspec.1, fun k => ?_⟩
  rw [hspec.2 k]
  dsimp only [mapSL, orbitTrace]
  rw [List.map_map]
  refine List.map_congr_left fun Φ _ => ?_
  dsimp only [Function.comp_def]
  rw [Bool.eq_iff_iff, CanonicalSemilinear.memBool_eq_true,
    mem_orbitReturnCanonicalOfZ_iff Z hZ_spec, evalConstructibleBool_eq_true]

/-- Existence corollary for arbitrary `M : Matrix (Fin n) (Fin n) ℚ`, `x₀ : Fin n → ℚ`, and
`ps : List (ConstructibleFormula n)`. -/
theorem orbitTrace_lasso_exists (n : ℕ) (hSkolem : SkolemZeroSet)
    (M : Matrix (Fin n) (Fin n) ℚ) (x₀ : Fin n → ℚ) (ps : List (ConstructibleFormula n)) :
    ∃ u v : List (List Bool), v ≠ [] ∧ ∀ k : ℕ, lassoWord u v k = orbitTrace M x₀ ps k := by
  obtain ⟨compile, _, hspec⟩ := orbitTrace_lasso_computable n hSkolem
  have h := hspec (Matrix.toRatMatCode M) (Vec.toRatVecCode x₀) ps
  refine ⟨(compile (Matrix.toRatMatCode M, Vec.toRatVecCode x₀, ps)).1,
    (compile (Matrix.toRatMatCode M, Vec.toRatVecCode x₀, ps)).2, h.1, fun k => ?_⟩
  simpa using h.2 k

end LassoCompiler

/-! ## 3. Full Linear Temporal Logic (`LTLFormula`), Semantics & Decidability -/

section LTLModelChecking

/-- Standard Linear Temporal Logic formulas over indexed atomic predicates. -/
inductive LTLFormula : Type
  | atom : ℕ → LTLFormula
  | tt : LTLFormula
  | neg : LTLFormula → LTLFormula
  | and : LTLFormula → LTLFormula → LTLFormula
  | next : LTLFormula → LTLFormula
  | until : LTLFormula → LTLFormula → LTLFormula
  deriving DecidableEq, Repr

namespace LTLFormula

/-- Derived false (`⊥`). -/
def ff : LTLFormula := .neg .tt

/-- Derived disjunction (`φ ∨ ψ`). -/
def or (φ ψ : LTLFormula) : LTLFormula := .neg (.and (.neg φ) (.neg ψ))

/-- Derived implication (`φ → ψ`). -/
def imp (φ ψ : LTLFormula) : LTLFormula := or (.neg φ) ψ

/-- Derived eventually (`F φ = tt U φ`). -/
def eventually (φ : LTLFormula) : LTLFormula := .until .tt φ

/-- Derived globally (`G φ = ¬ F ¬ φ`). -/
def globally (φ : LTLFormula) : LTLFormula := .neg (eventually (.neg φ))

/-- Derived release (`φ R ψ = ¬ (¬ φ U ¬ ψ)`). -/
def release (φ ψ : LTLFormula) : LTLFormula := .neg (.until (.neg φ) (.neg ψ))

/-- Standard ω-trace semantics `φ.Holds w k` at position `k : ℕ` on `w : ℕ → List Bool`. -/
def Holds (w : ℕ → List Bool) : ℕ → LTLFormula → Prop
  | k, .atom j => (w k).getD j false = true
  | _, .tt => True
  | k, .neg φ => ¬ φ.Holds w k
  | k, .and φ ψ => φ.Holds w k ∧ ψ.Holds w k
  | k, .next φ => φ.Holds w (k + 1)
  | k, .until φ ψ => ∃ m : ℕ, ψ.Holds w (k + m) ∧ ∀ i < m, φ.Holds w (k + i)

@[simp]
lemma holds_ff (w : ℕ → List Bool) (k : ℕ) : ¬ Holds w k ff := by
  simp [ff, Holds]

@[simp]
lemma holds_or (w : ℕ → List Bool) (k : ℕ) (φ ψ : LTLFormula) :
    Holds w k (or φ ψ) ↔ Holds w k φ ∨ Holds w k ψ := by
  simp only [or, Holds, not_and, not_not]
  tauto

@[simp]
lemma holds_imp (w : ℕ → List Bool) (k : ℕ) (φ ψ : LTLFormula) :
    Holds w k (imp φ ψ) ↔ (Holds w k φ → Holds w k ψ) := by
  simp only [imp, holds_or, Holds]
  tauto

@[simp]
lemma holds_eventually (w : ℕ → List Bool) (k : ℕ) (φ : LTLFormula) :
    Holds w k (eventually φ) ↔ ∃ m : ℕ, φ.Holds w (k + m) := by
  simp [eventually, Holds]

@[simp]
lemma holds_globally (w : ℕ → List Bool) (k : ℕ) (φ : LTLFormula) :
    Holds w k (globally φ) ↔ ∀ m : ℕ, φ.Holds w (k + m) := by
  simp [globally, holds_eventually, Holds]

lemma holds_release (w : ℕ → List Bool) (k : ℕ) (φ ψ : LTLFormula) :
    Holds w k (release φ ψ) ↔
      (∀ m : ℕ, ψ.Holds w (k + m)) ∨ ∃ m : ℕ, φ.Holds w (k + m) ∧ ∀ i ≤ m, ψ.Holds w (k + i) := by
  simp only [release, Holds, not_exists, not_and, not_forall, not_not]
  constructor
  · intro h
    by_cases hall : ∀ m : ℕ, ψ.Holds w (k + m)
    · exact Or.inl hall
    · classical
      have hex : ∃ m : ℕ, ¬ ψ.Holds w (k + m) := by
        by_contra hnone
        exact hall fun m => by_contra fun hn => hnone ⟨m, hn⟩
      let m₀ := Nat.find hex
      have hm₀ : ¬ ψ.Holds w (k + m₀) := Nat.find_spec hex
      have hmin : ∀ j < m₀, ψ.Holds w (k + j) := fun j hj => by
        by_contra hn
        exact Nat.find_min hex hj hn
      obtain ⟨i, hi, hφi⟩ := h m₀ hm₀
      exact Or.inr ⟨i, hφi, fun j hj => hmin j (lt_of_le_of_lt hj hi)⟩
  · rintro (hall | ⟨i, hφi, hψ⟩) m hm
    · exact absurd (hall m) hm
    · by_contra hno
      have him : i < m := by
        by_contra hle
        exact hm (hψ m (Nat.le_of_not_lt hle))
      exact hno ⟨i, him, hφi⟩

end LTLFormula

section LTLPrimcodable

/-- Computable natural-number encoding of `LTLFormula`. -/
def encodeLTLFormula : LTLFormula → ℕ
  | .atom j => 6 * j
  | .tt => 1
  | .neg φ => 6 * encodeLTLFormula φ + 2
  | .and φ ψ => 6 * Nat.pair (encodeLTLFormula φ) (encodeLTLFormula ψ) + 3
  | .next φ => 6 * encodeLTLFormula φ + 4
  | .until φ ψ => 6 * Nat.pair (encodeLTLFormula φ) (encodeLTLFormula ψ) + 5

/-- Fuel-based computable decoder for `LTLFormula`. -/
def decodeLTLFormulaFuel : ℕ → ℕ → Option LTLFormula
  | 0, _ => none
  | fuel + 1, m =>
    if m % 6 = 0 then some (.atom (m / 6))
    else if m % 6 = 1 then if m = 1 then some .tt else none
    else if m % 6 = 2 then (decodeLTLFormulaFuel fuel (m / 6)).map .neg
    else if m % 6 = 3 then
      let ab := (m / 6).unpair
      match decodeLTLFormulaFuel fuel ab.1, decodeLTLFormulaFuel fuel ab.2 with
      | some φ, some ψ => some (.and φ ψ)
      | _, _ => none
    else if m % 6 = 4 then (decodeLTLFormulaFuel fuel (m / 6)).map .next
    else
      let ab := (m / 6).unpair
      match decodeLTLFormulaFuel fuel ab.1, decodeLTLFormulaFuel fuel ab.2 with
      | some φ, some ψ => some (.until φ ψ)
      | _, _ => none

/-- Computable decoder for `LTLFormula`. -/
def decodeLTLFormula (m : ℕ) : Option LTLFormula :=
  decodeLTLFormulaFuel (m + 1) m

private lemma decodeLTLFormulaFuel_mono (fuel₁ fuel₂ m : ℕ) (hm : m < fuel₁) (hle : fuel₁ ≤ fuel₂) :
    decodeLTLFormulaFuel fuel₁ m = decodeLTLFormulaFuel fuel₂ m := by
  induction fuel₁ generalizing fuel₂ m with
  | zero => omega
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => omega
    | succ fuel₂ =>
      have hle' : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
      dsimp only [decodeLTLFormulaFuel]
      by_cases h0 : m % 6 = 0
      · simp only [h0, ↓reduceIte]
      · by_cases h1 : m % 6 = 1
        · simp only [h0, ↓reduceIte]
          simp only [h1, ↓reduceIte]
        · by_cases h2 : m % 6 = 2
          · have ha : m / 6 < fuel₁ := by omega
            simp only [h0, h1, ↓reduceIte]
            simp only [h2, ↓reduceIte, ih _ _ ha hle']
          · by_cases h3 : m % 6 = 3
            · have ha : (m / 6).unpair.1 < fuel₁ := by have := Nat.unpair_left_le (m / 6); omega
              have hb : (m / 6).unpair.2 < fuel₁ := by have := Nat.unpair_right_le (m / 6); omega
              simp only [h0, h1, h2, ↓reduceIte]
              simp only [h3, ↓reduceIte, ih _ _ ha hle', ih _ _ hb hle']
            · by_cases h4 : m % 6 = 4
              · have ha : m / 6 < fuel₁ := by omega
                simp only [h0, h1, h2, h3, ↓reduceIte]
                simp only [h4, ↓reduceIte, ih _ _ ha hle']
              · have ha : (m / 6).unpair.1 < fuel₁ := by have := Nat.unpair_left_le (m / 6); omega
                have hb : (m / 6).unpair.2 < fuel₁ := by have := Nat.unpair_right_le (m / 6); omega
                simp only [h0, h1, h2, h3, h4, ↓reduceIte, ih _ _ ha hle', ih _ _ hb hle']

private lemma decodeLTLFormula_eq_step (m : ℕ) :
    decodeLTLFormula m =
      if m % 6 = 0 then some (.atom (m / 6))
      else if m % 6 = 1 then if m = 1 then some .tt else none
      else if m % 6 = 2 then (decodeLTLFormula (m / 6)).map .neg
      else if m % 6 = 3 then
        let ab := (m / 6).unpair
        match decodeLTLFormula ab.1, decodeLTLFormula ab.2 with
        | some φ, some ψ => some (.and φ ψ)
        | _, _ => none
      else if m % 6 = 4 then (decodeLTLFormula (m / 6)).map .next
      else
        let ab := (m / 6).unpair
        match decodeLTLFormula ab.1, decodeLTLFormula ab.2 with
        | some φ, some ψ => some (.until φ ψ)
        | _, _ => none := by
  dsimp only [decodeLTLFormula]
  rw [decodeLTLFormulaFuel]
  by_cases h0 : m % 6 = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : m % 6 = 1
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : m % 6 = 2
      · have hle : m / 6 + 1 ≤ m := by omega
        simp only [h0, h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        rw [decodeLTLFormulaFuel_mono (m / 6 + 1) m (m / 6) (Nat.lt_succ_self _) hle]
      · by_cases h3 : m % 6 = 3
        · have ha : (m / 6).unpair.1 + 1 ≤ m := by have := Nat.unpair_left_le (m / 6); omega
          have hb : (m / 6).unpair.2 + 1 ≤ m := by have := Nat.unpair_right_le (m / 6); omega
          simp only [h0, h1, h2, ↓reduceIte]
          simp only [h3, ↓reduceIte]
          have h1' := decodeLTLFormulaFuel_mono ((m / 6).unpair.1 + 1) m (m / 6).unpair.1 (Nat.lt_succ_self _) ha
          have h2' := decodeLTLFormulaFuel_mono ((m / 6).unpair.2 + 1) m (m / 6).unpair.2 (Nat.lt_succ_self _) hb
          rw [h1', h2']
          rfl
        · by_cases h4 : m % 6 = 4
          · have hle : m / 6 + 1 ≤ m := by omega
            simp only [h0, h1, h2, h3, ↓reduceIte]
            simp only [h4, ↓reduceIte]
            rw [decodeLTLFormulaFuel_mono (m / 6 + 1) m (m / 6) (Nat.lt_succ_self _) hle]
          · have ha : (m / 6).unpair.1 + 1 ≤ m := by have := Nat.unpair_left_le (m / 6); omega
            have hb : (m / 6).unpair.2 + 1 ≤ m := by have := Nat.unpair_right_le (m / 6); omega
            simp only [h0, h1, h2, h3, h4, ↓reduceIte]
            have h1' := decodeLTLFormulaFuel_mono ((m / 6).unpair.1 + 1) m (m / 6).unpair.1 (Nat.lt_succ_self _) ha
            have h2' := decodeLTLFormulaFuel_mono ((m / 6).unpair.2 + 1) m (m / 6).unpair.2 (Nat.lt_succ_self _) hb
            rw [h1', h2']
            rfl

lemma decodeLTLFormula_encode (φ : LTLFormula) :
    decodeLTLFormula (encodeLTLFormula φ) = some φ := by
  induction φ with
  | atom j =>
    rw [encodeLTLFormula, decodeLTLFormula_eq_step]
    have hm : (6 * j) % 6 = 0 := by omega
    have hd : (6 * j) / 6 = j := by omega
    simp [hm, hd]
  | tt =>
    rw [encodeLTLFormula, decodeLTLFormula_eq_step]
    simp
  | neg φ ih =>
    rw [encodeLTLFormula, decodeLTLFormula_eq_step]
    have hm : (6 * encodeLTLFormula φ + 2) % 6 = 2 := by omega
    have hd : (6 * encodeLTLFormula φ + 2) / 6 = encodeLTLFormula φ := by omega
    simp [hm, hd, ih]
  | and φ ψ ih₁ ih₂ =>
    rw [encodeLTLFormula, decodeLTLFormula_eq_step]
    have hm : (6 * Nat.pair (encodeLTLFormula φ) (encodeLTLFormula ψ) + 3) % 6 = 3 := by omega
    have hd : (6 * Nat.pair (encodeLTLFormula φ) (encodeLTLFormula ψ) + 3) / 6 =
        Nat.pair (encodeLTLFormula φ) (encodeLTLFormula ψ) := by omega
    simp [hm, hd, ih₁, ih₂]
  | next φ ih =>
    rw [encodeLTLFormula, decodeLTLFormula_eq_step]
    have hm : (6 * encodeLTLFormula φ + 4) % 6 = 4 := by omega
    have hd : (6 * encodeLTLFormula φ + 4) / 6 = encodeLTLFormula φ := by omega
    simp [hm, hd, ih]
  | «until» φ ψ ih₁ ih₂ =>
    rw [encodeLTLFormula, decodeLTLFormula_eq_step]
    have hm : (6 * Nat.pair (encodeLTLFormula φ) (encodeLTLFormula ψ) + 5) % 6 = 5 := by omega
    have hd : (6 * Nat.pair (encodeLTLFormula φ) (encodeLTLFormula ψ) + 5) / 6 =
        Nat.pair (encodeLTLFormula φ) (encodeLTLFormula ψ) := by omega
    simp [hm, hd, ih₁, ih₂]

lemma encode_decodeLTLFormula_eq (m : ℕ) :
    ∀ φ, decodeLTLFormula m = some φ → encodeLTLFormula φ = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro φ hφ
    rw [decodeLTLFormula_eq_step] at hφ
    by_cases h0 : m % 6 = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hφ
      subst hφ
      change 6 * (m / 6) = m
      omega
    · by_cases h1 : m % 6 = 1
      · simp only [h0, ↓reduceIte] at hφ
        simp only [h1, ↓reduceIte] at hφ
        split_ifs at hφ with hm1
        simp only [Option.some.injEq] at hφ
        subst hφ
        exact hm1.symm
      · by_cases h2 : m % 6 = 2
        · simp only [h0, h1, ↓reduceIte] at hφ
          simp only [h2, ↓reduceIte] at hφ
          cases hd : decodeLTLFormula (m / 6) with
          | none => simp [hd] at hφ
          | some φ₁ =>
            simp only [hd, Option.map_some, Option.some.injEq] at hφ
            subst hφ
            rw [encodeLTLFormula, ih _ (by omega) φ₁ hd]
            omega
        · by_cases h3 : m % 6 = 3
          · simp only [h0, h1, h2, ↓reduceIte] at hφ
            simp only [h3, ↓reduceIte] at hφ
            cases hd1 : decodeLTLFormula (m / 6).unpair.1 with
            | none => simp [hd1] at hφ
            | some φ₁ =>
              cases hd2 : decodeLTLFormula (m / 6).unpair.2 with
              | none => simp [hd1, hd2] at hφ
              | some φ₂ =>
                simp only [hd1, hd2, Option.some.injEq] at hφ
                subst hφ
                have ha : (m / 6).unpair.1 < m := by have := Nat.unpair_left_le (m / 6); omega
                have hb : (m / 6).unpair.2 < m := by have := Nat.unpair_right_le (m / 6); omega
                rw [encodeLTLFormula, ih _ ha φ₁ hd1, ih _ hb φ₂ hd2, Nat.pair_unpair]
                omega
          · by_cases h4 : m % 6 = 4
            · simp only [h0, h1, h2, h3, ↓reduceIte] at hφ
              simp only [h4, ↓reduceIte] at hφ
              cases hd : decodeLTLFormula (m / 6) with
              | none => simp [hd] at hφ
              | some φ₁ =>
                simp only [hd, Option.map_some, Option.some.injEq] at hφ
                subst hφ
                rw [encodeLTLFormula, ih _ (by omega) φ₁ hd]
                omega
            · simp only [h0, h1, h2, h3, h4, ↓reduceIte] at hφ
              cases hd1 : decodeLTLFormula (m / 6).unpair.1 with
              | none => simp [hd1] at hφ
              | some φ₁ =>
                cases hd2 : decodeLTLFormula (m / 6).unpair.2 with
                | none => simp [hd1, hd2] at hφ
                | some φ₂ =>
                  simp only [hd1, hd2, Option.some.injEq] at hφ
                  subst hφ
                  have ha : (m / 6).unpair.1 < m := by have := Nat.unpair_left_le (m / 6); omega
                  have hb : (m / 6).unpair.2 < m := by have := Nat.unpair_right_le (m / 6); omega
                  have h5 : m % 6 = 5 := by
                    have hlt := Nat.mod_lt m (by omega : 0 < 6)
                    omega
                  rw [encodeLTLFormula, ih _ ha φ₁ hd1, ih _ hb φ₂ hd2, Nat.pair_unpair]
                  omega

instance instEncodableLTLFormula : Encodable LTLFormula where
  encode := encodeLTLFormula
  decode := decodeLTLFormula
  encodek := decodeLTLFormula_encode

lemma primrec_encode_decodeLTLFormula :
    Nat.Primrec (fun m : ℕ => Encodable.encode (decodeLTLFormula m)) := by
  let tag (m : ℕ) : ℕ := if (decodeLTLFormula m).isSome then m + 1 else 0
  have htag_eq : ∀ m, Encodable.encode (decodeLTLFormula m) = tag m := by
    intro m
    cases hd : decodeLTLFormula m with
    | none => simp [tag, hd]
    | some φ =>
      have henc : Encodable.encode φ = encodeLTLFormula φ := rfl
      simp [tag, hd, henc, encode_decodeLTLFormula_eq m φ hd]
  have hstep : Primrec₂ (fun (_ : Unit) (prev : List ℕ) =>
      let m := prev.length
      let q := m / 6
      let r := m % 6
      some <|
        if r = 0 then m + 1
        else if r = 1 then if m = 1 then m + 1 else 0
        else if r = 2 || r = 4 then if prev.getD q 0 ≠ 0 then m + 1 else 0
        else if prev.getD q.unpair.1 0 ≠ 0 ∧ prev.getD q.unpair.2 0 ≠ 0 then m + 1 else 0) := by
    have hm : Primrec (fun p : Unit × List ℕ => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hq : Primrec (fun p : Unit × List ℕ => p.2.length / 6) :=
      Primrec.nat_div.comp hm (Primrec.const 6)
    have hr : Primrec (fun p : Unit × List ℕ => p.2.length % 6) :=
      Primrec.nat_mod.comp hm (Primrec.const 6)
    have h1 : Primrec (fun p : Unit × List ℕ => p.2.getD (p.2.length / 6) (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd hq
    have h2a : Primrec (fun p : Unit × List ℕ => p.2.getD (p.2.length / 6).unpair.1 (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq))
    have h2b : Primrec (fun p : Unit × List ℕ => p.2.getD (p.2.length / 6).unpair.2 (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq))
    have hboth : PrimrecPred (fun p : Unit × List ℕ =>
        p.2.getD (p.2.length / 6).unpair.1 0 ≠ 0 ∧ p.2.getD (p.2.length / 6).unpair.2 0 ≠ 0) :=
      PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp h2a (Primrec.const 0)))
        (PrimrecPred.not (Primrec.eq.comp h2b (Primrec.const 0)))
    have hr24 : PrimrecPred (fun p : Unit × List ℕ =>
        (p.2.length % 6 == 2 || p.2.length % 6 == 4) = true) :=
      Primrec.eq.comp
        (Primrec.or.comp (Primrec.beq.comp hr (Primrec.const 2))
          (Primrec.beq.comp hr (Primrec.const 4)))
        (Primrec.const true)
    exact Primrec.to₂ <| Primrec.option_some.comp <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.succ.comp hm)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
          (Primrec.ite (Primrec.eq.comp hm (Primrec.const 1)) (Primrec.succ.comp hm) (Primrec.const 0))
          (Primrec.ite hr24
            (Primrec.ite (PrimrecPred.not (Primrec.eq.comp h1 (Primrec.const 0)))
              (Primrec.succ.comp hm) (Primrec.const 0))
            (Primrec.ite hboth (Primrec.succ.comp hm) (Primrec.const 0))))
  have hprim : Primrec tag := by
    have h2 := Primrec.nat_strong_rec (fun (_ : Unit) m => tag m) hstep fun _ m => by
      simp only [List.length_map, List.length_range]
      have hget : ∀ k, k < m → ((List.range m).map tag).getD k 0 = tag k := by
        intro k hk
        simp [List.getD_eq_getElem?_getD, hk]
      dsimp only [tag]
      rw [decodeLTLFormula_eq_step]
      by_cases h0 : m % 6 = 0
      · simp [h0]
      · by_cases h1 : m % 6 = 1
        · simp only [h0, ↓reduceIte]
          simp only [h1, ↓reduceIte]
          by_cases hm1 : m = 1 <;> simp [hm1]
        · by_cases h2 : m % 6 = 2
          · have ha : m / 6 < m := by omega
            simp only [h0, h1, ↓reduceIte]
            simp only [h2, ↓reduceIte, hget _ ha, tag]
            cases decodeLTLFormula (m / 6) <;> simp
          · by_cases h3 : m % 6 = 3
            · have ha : (m / 6).unpair.1 < m := by have := Nat.unpair_left_le (m / 6); omega
              have hb : (m / 6).unpair.2 < m := by have := Nat.unpair_right_le (m / 6); omega
              have h24 : (m % 6 == 2 || m % 6 == 4) = false := by
                have hne4 : m % 6 ≠ 4 := by omega
                simp [h2, hne4]
              simp only [h0, h1, h2, ↓reduceIte]
              simp only [h3, ↓reduceIte, hget _ ha, hget _ hb, tag]
              cases decodeLTLFormula (m / 6).unpair.1 <;>
                cases decodeLTLFormula (m / 6).unpair.2 <;> simp
            · by_cases h4 : m % 6 = 4
              · have ha : m / 6 < m := by omega
                simp only [h0, h1, h2, h3, ↓reduceIte]
                simp only [h4, ↓reduceIte, hget _ ha, tag]
                cases decodeLTLFormula (m / 6) <;> simp
              · have ha : (m / 6).unpair.1 < m := by have := Nat.unpair_left_le (m / 6); omega
                have hb : (m / 6).unpair.2 < m := by have := Nat.unpair_right_le (m / 6); omega
                have h24 : (m % 6 == 2 || m % 6 == 4) = false := by simp [h2, h4]
                simp only [h0, h1, h2, h3, h4, ↓reduceIte,
                  hget _ ha, hget _ hb, tag]
                cases decodeLTLFormula (m / 6).unpair.1 <;>
                  cases decodeLTLFormula (m / 6).unpair.2 <;> simp
    exact h2.comp (Primrec.const ()) Primrec.id
  exact Primrec.nat_iff.1 (hprim.of_eq fun m => (htag_eq m).symm)

instance instPrimcodableLTLFormula : Primcodable LTLFormula where
  prim := primrec_encode_decodeLTLFormula

end LTLPrimcodable

/-- Canonical index in `{0, ..., B + L - 1}` corresponding to step `k` on a `(B, L)`-lasso. -/
def lassoIndex (B L k : ℕ) : ℕ :=
  if k < B then k else B + (k - B) % L

lemma lassoIndex_lt (B L k : ℕ) (hL : 0 < L) : lassoIndex B L k < B + L := by
  dsimp only [lassoIndex]
  split_ifs
  · omega
  · have := Nat.mod_lt (k - B) hL
    omega

lemma LTLFormula.holds_lassoWord_periodic (u v : List (List Bool)) (φ : LTLFormula) :
    ∀ k : ℕ, u.length ≤ k →
      (φ.Holds (lassoWord u v) (k + v.length) ↔ φ.Holds (lassoWord u v) k) := by
  induction φ with
  | atom j =>
    intro k hk
    simp only [LTLFormula.Holds, lassoWord_add_length u v hk]
  | tt =>
    intro _ _
    simp [LTLFormula.Holds]
  | neg φ ih =>
    intro k hk
    simp only [LTLFormula.Holds, ih k hk]
  | and φ ψ ih₁ ih₂ =>
    intro k hk
    simp only [LTLFormula.Holds, ih₁ k hk, ih₂ k hk]
  | next φ ih =>
    intro k hk
    simp only [LTLFormula.Holds]
    have h1 : k + 1 + v.length = k + v.length + 1 := by omega
    rw [← h1]
    exact ih (k + 1) (by omega)
  | «until» φ ψ ih₁ ih₂ =>
    intro k hk
    simp only [LTLFormula.Holds]
    constructor <;> rintro ⟨m, hm, hi⟩
    · refine ⟨m, ?_, fun i hil => ?_⟩
      · have h1 : k + v.length + m = k + m + v.length := by omega
        rw [h1] at hm
        exact (ih₂ (k + m) (by omega)).mp hm
      · have h1 : k + v.length + i = k + i + v.length := by omega
        have hii := hi i hil
        rw [h1] at hii
        exact (ih₁ (k + i) (by omega)).mp hii
    · refine ⟨m, ?_, fun i hil => ?_⟩
      · have h1 : k + v.length + m = k + m + v.length := by omega
        rw [h1]
        exact (ih₂ (k + m) (by omega)).mpr hm
      · have h1 : k + v.length + i = k + i + v.length := by omega
        rw [h1]
        exact (ih₁ (k + i) (by omega)).mpr (hi i hil)

lemma LTLFormula.holds_lassoWord_add_mul (u v : List (List Bool))
    (φ : LTLFormula) (k : ℕ) (hk : u.length ≤ k) (q : ℕ) :
    φ.Holds (lassoWord u v) (k + q * v.length) ↔ φ.Holds (lassoWord u v) k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc,
      LTLFormula.holds_lassoWord_periodic u v φ _ (le_trans hk (Nat.le_add_right _ _)), ih]

lemma LTLFormula.holds_lassoWord_eq_lassoIndex (u v : List (List Bool))
    (φ : LTLFormula) (k : ℕ) :
    φ.Holds (lassoWord u v) k ↔ φ.Holds (lassoWord u v) (lassoIndex u.length v.length k) := by
  dsimp only [lassoIndex]
  split_ifs with hk
  · rfl
  · have hkge : u.length ≤ k := Nat.le_of_not_lt hk
    set r := (k - u.length) % v.length
    set q := (k - u.length) / v.length
    have hdiv := Nat.div_add_mod (k - u.length) v.length
    have hmul_comm : q * v.length = v.length * q := mul_comm _ _
    have hsub : k - u.length = q * v.length + r := by
      dsimp only [q, r] at hdiv hmul_comm ⊢
      rw [hmul_comm]
      exact hdiv.symm
    have hk_eq : k = (u.length + r) + q * v.length := by omega
    conv_lhs => rw [hk_eq]
    exact LTLFormula.holds_lassoWord_add_mul u v φ (u.length + r) (Nat.le_add_right _ _) q

/-- Computes the length-`(u.length + v.length)` truth table of `φ` at positions
`0, ..., u.length + v.length - 1` along `lassoWord u v`. -/
def evalLTLTable (u v : List (List Bool)) : LTLFormula → List Bool
  | .atom j =>
    (List.range (u.length + v.length)).map fun k => (lassoWord u v k).getD j false
  | .tt => List.replicate (u.length + v.length) true
  | .neg φ => (evalLTLTable u v φ).map (!·)
  | .and φ ψ =>
    let t₁ := evalLTLTable u v φ
    let t₂ := evalLTLTable u v ψ
    (List.range (u.length + v.length)).map fun k => t₁.getD k false && t₂.getD k false
  | .next φ =>
    let t := evalLTLTable u v φ
    (List.range (u.length + v.length)).map fun k =>
      t.getD (lassoIndex u.length v.length (k + 1)) false
  | .until φ ψ =>
    let N := u.length + v.length
    let t₁ := evalLTLTable u v φ
    let t₂ := evalLTLTable u v ψ
    (List.range N).map fun k =>
      (List.range N).any fun m =>
        t₂.getD (lassoIndex u.length v.length (k + m)) false &&
          (List.range m).all fun i => t₁.getD (lassoIndex u.length v.length (k + i)) false

/-- Computable LTL model checker on a finite lasso `(u, v)`. -/
def evalLTLLasso (u v : List (List Bool)) (φ : LTLFormula) : Bool :=
  if v.isEmpty then false else (evalLTLTable u v φ).getD 0 false

lemma evalLTLTable_length (u v : List (List Bool)) (φ : LTLFormula) :
    (evalLTLTable u v φ).length = u.length + v.length := by
  induction φ with
  | atom j => simp [evalLTLTable]
  | tt => simp [evalLTLTable]
  | neg φ ih => simp [evalLTLTable, ih]
  | and φ ψ _ _ => simp [evalLTLTable]
  | next φ _ => simp [evalLTLTable]
  | «until» φ ψ _ _ => simp [evalLTLTable]

lemma evalLTLTable_getD_eq_true (u v : List (List Bool)) (hv : v ≠ []) (φ : LTLFormula) :
    ∀ k < u.length + v.length,
      (evalLTLTable u v φ).getD k false = true ↔ φ.Holds (lassoWord u v) k := by
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  induction φ with
  | atom j =>
    intro k hk
    simp [evalLTLTable, List.getD_eq_getElem?_getD, hk, LTLFormula.Holds]
  | tt =>
    intro k hk
    simp [evalLTLTable, List.getD_eq_getElem?_getD, hk, LTLFormula.Holds]
  | neg φ ih =>
    intro k hk
    have hk' : k < (evalLTLTable u v φ).length := by rw [evalLTLTable_length]; exact hk
    simp only [evalLTLTable, List.getD_eq_getElem?_getD, List.getElem?_map, LTLFormula.Holds]
    cases he : (evalLTLTable u v φ)[k]? with
    | none =>
      exfalso
      have hnone : (evalLTLTable u v φ)[k]? = none := he
      rw [List.getElem?_eq_none_iff] at hnone
      omega
    | some b =>
      have hget : (evalLTLTable u v φ).getD k false = b := by
        simp [List.getD_eq_getElem?_getD, he]
      rw [← ih k hk, hget]
      cases b <;> simp
  | and φ ψ ih₁ ih₂ =>
    intro k hk
    simp only [evalLTLTable, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some, Bool.and_eq_true]
    rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, ih₁ k hk, ih₂ k hk]
    rfl
  | next φ ih =>
    intro k hk
    have hidx := lassoIndex_lt u.length v.length (k + 1) hvpos
    simp only [evalLTLTable, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, ih _ hidx, LTLFormula.Holds,
      ← LTLFormula.holds_lassoWord_eq_lassoIndex u v φ (k + 1)]
  | «until» φ ψ ih₁ ih₂ =>
    intro k hk
    simp only [evalLTLTable, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨m, _, hm, hi⟩
      refine ⟨m, ?_, fun i hil => ?_⟩
      · have hidx := lassoIndex_lt u.length v.length (k + m) hvpos
        rw [LTLFormula.holds_lassoWord_eq_lassoIndex u v ψ (k + m), ← ih₂ _ hidx]
        simpa [List.getD_eq_getElem?_getD] using hm
      · have hidx := lassoIndex_lt u.length v.length (k + i) hvpos
        rw [LTLFormula.holds_lassoWord_eq_lassoIndex u v φ (k + i), ← ih₁ _ hidx]
        simpa [List.getD_eq_getElem?_getD] using hi i hil
    · rintro ⟨m, hm, hi⟩
      have hex_bounded : ∀ m₀ : ℕ, ψ.Holds (lassoWord u v) (k + m₀) →
          (∀ i < m₀, φ.Holds (lassoWord u v) (k + i)) →
          ∃ m₁ < u.length + v.length,
            ψ.Holds (lassoWord u v) (k + m₁) ∧ ∀ i < m₁, φ.Holds (lassoWord u v) (k + i) := by
        intro m₀
        induction m₀ using Nat.strong_induction_on with
        | ind m₀ ih_m =>
          intro hm₀ hi₀
          by_cases hlt : m₀ < u.length + v.length
          · exact ⟨m₀, hlt, hm₀, hi₀⟩
          · have hm₀_ge : u.length + v.length ≤ m₀ := Nat.le_of_not_lt hlt
            let m' := m₀ - v.length
            have hm'_lt : m' < m₀ := by omega
            have hkm'_ge : u.length ≤ k + m' := by omega
            have hsum : k + m' + v.length = k + m₀ := by omega
            have hm' : ψ.Holds (lassoWord u v) (k + m') := by
              rw [← LTLFormula.holds_lassoWord_periodic u v ψ (k + m') hkm'_ge, hsum]
              exact hm₀
            have hi' : ∀ i < m', φ.Holds (lassoWord u v) (k + i) :=
              fun i hil => hi₀ i (lt_trans hil hm'_lt)
            exact ih_m m' hm'_lt hm' hi'
      obtain ⟨m₁, hm₁_lt, hm₁, hi₁⟩ := hex_bounded m hm hi
      refine ⟨m₁, hm₁_lt, ?_, fun i hil => ?_⟩
      · have hidx := lassoIndex_lt u.length v.length (k + m₁) hvpos
        rw [LTLFormula.holds_lassoWord_eq_lassoIndex u v ψ (k + m₁)] at hm₁
        simpa [List.getD_eq_getElem?_getD] using (ih₂ _ hidx).mpr hm₁
      · have hidx := lassoIndex_lt u.length v.length (k + i) hvpos
        have hii := hi₁ i hil
        rw [LTLFormula.holds_lassoWord_eq_lassoIndex u v φ (k + i)] at hii
        simpa [List.getD_eq_getElem?_getD] using (ih₁ _ hidx).mpr hii

theorem evalLTLLasso_eq_true_iff (u v : List (List Bool)) (hv : v ≠ []) (φ : LTLFormula) :
    evalLTLLasso u v φ = true ↔ φ.Holds (lassoWord u v) 0 := by
  have hv_empty : v.isEmpty = false := by cases v <;> simp at hv ⊢
  have h0_lt : 0 < u.length + v.length := by
    have := List.length_pos_of_ne_nil hv
    omega
  simp only [evalLTLLasso, hv_empty, Bool.false_eq_true, ↓reduceIte]
  exact evalLTLTable_getD_eq_true u v hv φ 0 h0_lt

private def ltlTableNonAtom (u v : List (List Bool)) (prev : List (List Bool)) : List Bool :=
  let m := prev.length
  let q := m / 6
  let r := m % 6
  let N := u.length + v.length
  if r = 1 then
    if m = 1 then List.replicate N true else []
  else if r = 2 then
    if (decodeLTLFormula q).isSome then (prev.getD q []).map (!·) else []
  else if r = 3 then
    if (decodeLTLFormula q.unpair.1).isSome && (decodeLTLFormula q.unpair.2).isSome then
      let t₁ := prev.getD q.unpair.1 []
      let t₂ := prev.getD q.unpair.2 []
      (List.range N).map fun k => t₁.getD k false && t₂.getD k false
    else []
  else if r = 4 then
    if (decodeLTLFormula q).isSome then
      let t := prev.getD q []
      (List.range N).map fun k => t.getD (lassoIndex u.length v.length (k + 1)) false
    else []
  else
    if (decodeLTLFormula q.unpair.1).isSome && (decodeLTLFormula q.unpair.2).isSome then
      let t₁ := prev.getD q.unpair.1 []
      let t₂ := prev.getD q.unpair.2 []
      (List.range N).map fun k =>
        (List.range N).any fun d =>
          t₂.getD (lassoIndex u.length v.length (k + d)) false &&
            (List.range d).all fun i => t₁.getD (lassoIndex u.length v.length (k + i)) false
    else []

private lemma primrec_lassoIndex : Primrec (fun p : ℕ × ℕ × ℕ => lassoIndex p.1 p.2.1 p.2.2) := by
  have hcond : PrimrecPred (fun p : ℕ × ℕ × ℕ => p.2.2 < p.1) :=
    Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  exact (Primrec.ite hcond (Primrec.snd.comp Primrec.snd)
    (Primrec.nat_add.comp Primrec.fst
      (Primrec.nat_mod.comp
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
        (Primrec.fst.comp Primrec.snd)))).of_eq fun _ => rfl

private lemma primrec_lassoWord_bool :
    Primrec (fun p : List (List Bool) × List (List Bool) × ℕ => lassoWord p.1 p.2.1 p.2.2) := by
  let α := List (List Bool) × List (List Bool) × ℕ
  have hcond : PrimrecPred (fun p : α => p.2.2 < p.1.length) :=
    Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst)
  have ht : Primrec (fun p : α => p.1.getD p.2.2 ([] : List Bool)) :=
    (Primrec.list_getD ([] : List Bool)).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hf : Primrec (fun p : α =>
      p.2.1.getD ((p.2.2 - p.1.length) % p.2.1.length) ([] : List Bool)) :=
    (Primrec.list_getD ([] : List Bool)).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mod.comp
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst))
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.ite hcond ht hf).of_eq fun _ => rfl

private lemma primrec_ltlTableNonAtom :
    Primrec (fun p : List (List Bool) × List (List Bool) × List (List Bool) =>
      ltlTableNonAtom p.1 p.2.1 p.2.2) := by
  let β := List (List Bool) × List (List Bool) × List (List Bool)
  have hN : Primrec (fun p : β => p.1.length + p.2.1.length) :=
    Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
  have hm : Primrec (fun p : β => p.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec (fun p : β => p.2.2.length / 6) :=
    Primrec.nat_div.comp hm (Primrec.const 6)
  have hr : Primrec (fun p : β => p.2.2.length % 6) :=
    Primrec.nat_mod.comp hm (Primrec.const 6)
  have hq1 : Primrec (fun p : β => (p.2.2.length / 6).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  have hq2 : Primrec (fun p : β => (p.2.2.length / 6).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  have hdecq : Primrec (fun p : β => (decodeLTLFormula (p.2.2.length / 6)).isSome) :=
    (Primrec.option_isSome.comp (Primrec.decode.comp hq)).of_eq fun _ => rfl
  have hdec1 : Primrec (fun p : β => (decodeLTLFormula (p.2.2.length / 6).unpair.1).isSome) :=
    (Primrec.option_isSome.comp (Primrec.decode.comp hq1)).of_eq fun _ => rfl
  have hdec2 : Primrec (fun p : β => (decodeLTLFormula (p.2.2.length / 6).unpair.2).isSome) :=
    (Primrec.option_isSome.comp (Primrec.decode.comp hq2)).of_eq fun _ => rfl
  have hboth : PrimrecPred (fun p : β =>
      ((decodeLTLFormula (p.2.2.length / 6).unpair.1).isSome &&
        (decodeLTLFormula (p.2.2.length / 6).unpair.2).isSome) = true) :=
    Primrec.eq.comp (Primrec.and.comp hdec1 hdec2) (Primrec.const true)
  have htq : Primrec (fun p : β => p.2.2.getD (p.2.2.length / 6) ([] : List Bool)) :=
    (Primrec.list_getD ([] : List Bool)).comp (Primrec.snd.comp Primrec.snd) hq
  have ht1 : Primrec (fun p : β => p.2.2.getD (p.2.2.length / 6).unpair.1 ([] : List Bool)) :=
    (Primrec.list_getD ([] : List Bool)).comp (Primrec.snd.comp Primrec.snd) hq1
  have ht2 : Primrec (fun p : β => p.2.2.getD (p.2.2.length / 6).unpair.2 ([] : List Bool)) :=
    (Primrec.list_getD ([] : List Bool)).comp (Primrec.snd.comp Primrec.snd) hq2
  have h1 : Primrec (fun p : β =>
      if p.2.2.length = 1 then List.replicate (p.1.length + p.2.1.length) true else []) :=
    Primrec.ite (Primrec.eq.comp hm (Primrec.const 1))
      (primrec_list_replicate.comp hN (Primrec.const true)) (Primrec.const [])
  have h2 : Primrec (fun p : β =>
      if (decodeLTLFormula (p.2.2.length / 6)).isSome = true
      then (p.2.2.getD (p.2.2.length / 6) ([] : List Bool)).map (!·) else []) :=
    Primrec.ite (Primrec.eq.comp hdecq (Primrec.const true))
      (Primrec.list_map htq (Primrec.to₂ (Primrec.not.comp Primrec.snd))) (Primrec.const [])
  have h3body : Primrec (fun p : β =>
      (List.range (p.1.length + p.2.1.length)).map fun k =>
        (p.2.2.getD (p.2.2.length / 6).unpair.1 []).getD k false &&
          (p.2.2.getD (p.2.2.length / 6).unpair.2 []).getD k false) :=
    Primrec.list_map (Primrec.list_range.comp hN) <| Primrec.to₂ <|
      Primrec.and.comp
        ((Primrec.list_getD false).comp (ht1.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD false).comp (ht2.comp Primrec.fst) Primrec.snd)
  have h3 : Primrec (fun p : β =>
      if ((decodeLTLFormula (p.2.2.length / 6).unpair.1).isSome &&
          (decodeLTLFormula (p.2.2.length / 6).unpair.2).isSome) = true
      then (List.range (p.1.length + p.2.1.length)).map fun k =>
        (p.2.2.getD (p.2.2.length / 6).unpair.1 []).getD k false &&
          (p.2.2.getD (p.2.2.length / 6).unpair.2 []).getD k false
      else []) :=
    Primrec.ite hboth h3body (Primrec.const [])
  have h4body : Primrec (fun p : β =>
      (List.range (p.1.length + p.2.1.length)).map fun k =>
        (p.2.2.getD (p.2.2.length / 6) []).getD
          (lassoIndex p.1.length p.2.1.length (k + 1)) false) :=
    Primrec.list_map (Primrec.list_range.comp hN) <| Primrec.to₂ <|
      (Primrec.list_getD false).comp (htq.comp Primrec.fst)
        (primrec_lassoIndex.comp <|
          Primrec.pair (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst : Primrec (fun q : β × ℕ => q.1))))
            (Primrec.pair (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp
              (Primrec.fst : Primrec (fun q : β × ℕ => q.1)))))
              (Primrec.succ.comp Primrec.snd)))
  have h4 : Primrec (fun p : β =>
      if (decodeLTLFormula (p.2.2.length / 6)).isSome = true
      then (List.range (p.1.length + p.2.1.length)).map fun k =>
        (p.2.2.getD (p.2.2.length / 6) []).getD
          (lassoIndex p.1.length p.2.1.length (k + 1)) false
      else []) :=
    Primrec.ite (Primrec.eq.comp hdecq (Primrec.const true)) h4body (Primrec.const [])
  have h5_all : Primrec (fun q : (β × ℕ) × ℕ =>
      (List.range q.2).all fun i =>
        (q.1.1.2.2.getD (q.1.1.2.2.length / 6).unpair.1 []).getD
          (lassoIndex q.1.1.1.length q.1.1.2.1.length (q.1.2 + i)) false) := by
    let γ := ((β × ℕ) × ℕ) × ℕ
    have hq1_γ : Primrec (fun r : γ => r.1.1.1.2.2.getD (r.1.1.1.2.2.length / 6).unpair.1 []) :=
      ht1.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hB_γ : Primrec (fun r : γ => r.1.1.1.1.length) :=
      Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hL_γ : Primrec (fun r : γ => r.1.1.1.2.1.length) :=
      Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    have hki_γ : Primrec (fun r : γ => r.1.1.2 + r.2) :=
      Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    have hidx_γ : Primrec (fun r : γ =>
        lassoIndex r.1.1.1.1.length r.1.1.1.2.1.length (r.1.1.2 + r.2)) :=
      primrec_lassoIndex.comp (Primrec.pair hB_γ (Primrec.pair hL_γ hki_γ))
    exact Primrec.list_all (Primrec.list_range.comp Primrec.snd) <| Primrec.to₂ <|
      (Primrec.list_getD false).comp hq1_γ hidx_γ
  have h5_any : Primrec (fun q : β × ℕ =>
      (List.range (q.1.1.length + q.1.2.1.length)).any fun d =>
        (q.1.2.2.getD (q.1.2.2.length / 6).unpair.2 []).getD
          (lassoIndex q.1.1.length q.1.2.1.length (q.2 + d)) false &&
          (List.range d).all fun i =>
            (q.1.2.2.getD (q.1.2.2.length / 6).unpair.1 []).getD
              (lassoIndex q.1.1.length q.1.2.1.length (q.2 + i)) false) := by
    let δ := (β × ℕ) × ℕ
    have hq2_δ : Primrec (fun r : δ => r.1.1.2.2.getD (r.1.1.2.2.length / 6).unpair.2 []) :=
      ht2.comp (Primrec.fst.comp Primrec.fst)
    have hB_δ : Primrec (fun r : δ => r.1.1.1.length) :=
      Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hL_δ : Primrec (fun r : δ => r.1.1.2.1.length) :=
      Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have hkd_δ : Primrec (fun r : δ => r.1.2 + r.2) :=
      Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hidx_δ : Primrec (fun r : δ =>
        lassoIndex r.1.1.1.length r.1.1.2.1.length (r.1.2 + r.2)) :=
      primrec_lassoIndex.comp (Primrec.pair hB_δ (Primrec.pair hL_δ hkd_δ))
    exact Primrec.list_any (Primrec.list_range.comp (hN.comp Primrec.fst)) <| Primrec.to₂ <|
      Primrec.and.comp ((Primrec.list_getD false).comp hq2_δ hidx_δ) h5_all
  have h5body : Primrec (fun p : β =>
      (List.range (p.1.length + p.2.1.length)).map fun k =>
        (List.range (p.1.length + p.2.1.length)).any fun d =>
          (p.2.2.getD (p.2.2.length / 6).unpair.2 []).getD
            (lassoIndex p.1.length p.2.1.length (k + d)) false &&
            (List.range d).all fun i =>
              (p.2.2.getD (p.2.2.length / 6).unpair.1 []).getD
                (lassoIndex p.1.length p.2.1.length (k + i)) false) :=
    Primrec.list_map (Primrec.list_range.comp hN) (Primrec.to₂ h5_any)
  have h5 : Primrec (fun p : β =>
      if ((decodeLTLFormula (p.2.2.length / 6).unpair.1).isSome &&
          (decodeLTLFormula (p.2.2.length / 6).unpair.2).isSome) = true
      then (List.range (p.1.length + p.2.1.length)).map fun k =>
        (List.range (p.1.length + p.2.1.length)).any fun d =>
          (p.2.2.getD (p.2.2.length / 6).unpair.2 []).getD
            (lassoIndex p.1.length p.2.1.length (k + d)) false &&
            (List.range d).all fun i =>
              (p.2.2.getD (p.2.2.length / 6).unpair.1 []).getD
                (lassoIndex p.1.length p.2.1.length (k + i)) false
      else []) :=
    Primrec.ite hboth h5body (Primrec.const [])
  exact (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) h1
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) h2
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) h3
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4)) h4 h5)))).of_eq fun p => by
    dsimp only [ltlTableNonAtom]

theorem primrec_evalLTLLasso :
    Primrec (fun p : List (List Bool) × List (List Bool) × LTLFormula =>
      evalLTLLasso p.1 p.2.1 p.2.2) := by
  let F (uv : List (List Bool) × List (List Bool)) (m : ℕ) : List Bool :=
    match decodeLTLFormula m with
    | none => []
    | some φ => evalLTLTable uv.1 uv.2 φ
  let step (uv : List (List Bool) × List (List Bool)) (prev : List (List Bool)) :
      Option (List Bool) :=
    let m := prev.length
    some <|
      if m % 6 = 0 then
        (List.range (uv.1.length + uv.2.length)).map fun k =>
          (lassoWord uv.1 uv.2 k).getD (m / 6) false
      else ltlTableNonAtom uv.1 uv.2 prev
  have hstep : Primrec₂ step := by
    let β := (List (List Bool) × List (List Bool)) × List (List Bool)
    have hcond : PrimrecPred (fun p : β => p.2.length % 6 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 6))
        (Primrec.const 0)
    have hN : Primrec (fun p : β => p.1.1.length + p.1.2.length) :=
      Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
    have hatom : Primrec (fun p : β =>
        (List.range (p.1.1.length + p.1.2.length)).map fun k =>
          (lassoWord p.1.1 p.1.2 k).getD (p.2.length / 6) false) :=
      Primrec.list_map (Primrec.list_range.comp hN) <| Primrec.to₂ <|
        (Primrec.list_getD false).comp
          (primrec_lassoWord_bool.comp <|
            Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
          (Primrec.nat_div.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 6))
    have hnon : Primrec (fun p : β => ltlTableNonAtom p.1.1 p.1.2 p.2) :=
      primrec_ltlTableNonAtom.comp <|
        Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
    exact Primrec.to₂ <| Primrec.option_some.comp <| Primrec.ite hcond hatom hnon
  have hF : Primrec₂ F := by
    refine Primrec.nat_strong_rec F hstep fun uv m => ?_
    have hget : ∀ k, k < m → ((List.range m).map (F uv)).getD k [] = F uv k := by
      intro k hk
      simp [List.getD_eq_getElem?_getD, hk]
    dsimp only [step, ltlTableNonAtom]
    simp only [List.length_map, List.length_range]
    by_cases h0 : m % 6 = 0
    · dsimp only [F]
      conv_rhs => rw [decodeLTLFormula_eq_step]
      simp [h0, evalLTLTable]
    · by_cases h1 : m % 6 = 1
      · dsimp only [F]
        conv_rhs => rw [decodeLTLFormula_eq_step]
        simp only [h0, ↓reduceIte]
        simp only [h1, ↓reduceIte]
        by_cases hm1 : m = 1 <;> simp [hm1, evalLTLTable]
      · by_cases h2 : m % 6 = 2
        · have ha : m / 6 < m := by omega
          rw [hget _ ha]
          dsimp only [F]
          conv_rhs => rw [decodeLTLFormula_eq_step]
          simp only [h0, h1, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          cases decodeLTLFormula (m / 6) <;> simp [evalLTLTable]
        · by_cases h3 : m % 6 = 3
          · have ha : (m / 6).unpair.1 < m := by have := Nat.unpair_left_le (m / 6); omega
            have hb : (m / 6).unpair.2 < m := by have := Nat.unpair_right_le (m / 6); omega
            rw [hget _ ha, hget _ hb]
            dsimp only [F]
            conv_rhs => rw [decodeLTLFormula_eq_step]
            simp only [h0, h1, h2, ↓reduceIte]
            simp only [h3, ↓reduceIte]
            cases decodeLTLFormula (m / 6).unpair.1 <;>
              cases decodeLTLFormula (m / 6).unpair.2 <;>
              simp [evalLTLTable]
          · by_cases h4 : m % 6 = 4
            · have ha : m / 6 < m := by omega
              rw [hget _ ha]
              dsimp only [F]
              conv_rhs => rw [decodeLTLFormula_eq_step]
              simp only [h0, h1, h2, h3, ↓reduceIte]
              simp only [h4, ↓reduceIte]
              cases decodeLTLFormula (m / 6) <;> simp [evalLTLTable]
            · have ha : (m / 6).unpair.1 < m := by have := Nat.unpair_left_le (m / 6); omega
              have hb : (m / 6).unpair.2 < m := by have := Nat.unpair_right_le (m / 6); omega
              rw [hget _ ha, hget _ hb]
              dsimp only [F]
              conv_rhs => rw [decodeLTLFormula_eq_step]
              simp only [h0, h1, h2, h3, h4, ↓reduceIte]
              cases decodeLTLFormula (m / 6).unpair.1 <;>
                cases decodeLTLFormula (m / 6).unpair.2 <;>
                simp [evalLTLTable]
  have htab : Primrec (fun p : List (List Bool) × List (List Bool) × LTLFormula =>
      evalLTLTable p.1 p.2.1 p.2.2) := by
    refine (hF.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))).of_eq fun p => ?_
    have hdec : decodeLTLFormula (Encodable.encode p.2.2) = some p.2.2 := decodeLTLFormula_encode p.2.2
    simp [F, hdec]
  have hvis : PrimrecPred (fun p : List (List Bool) × List (List Bool) × LTLFormula =>
      p.2.1.length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0)
  exact (Primrec.ite hvis (Primrec.const false)
    ((Primrec.list_getD false).comp htab (Primrec.const 0))).of_eq fun p => by
      dsimp only [evalLTLLasso]
      cases p.2.1 <;> simp

/-- **Headline Theorem 2 (`ltlModelChecking_decidable`)**:
Assuming `Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet`, full LTL model checking
over rational linear dynamical systems with constructible state predicates is `ComputablePred`. -/
theorem ltlModelChecking_decidable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ComputablePred fun p : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × LTLFormula =>
      p.2.2.2.Holds (orbitTrace p.1.toMatrix p.2.1.toVec p.2.2.1) 0 := by
  classical
  obtain ⟨compile, hcomp, hspec⟩ := orbitTrace_lasso_computable n hSkolem
  let γ := RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × LTLFormula
  have harg : Computable (fun p : γ => (p.1, p.2.1, p.2.2.1)) :=
    (Computable.fst : Computable (fun p : γ => p.1)).pair
      ((Computable.fst.comp (Computable.snd : Computable (fun p : γ => p.2))).pair
        (Computable.fst.comp (Computable.snd.comp (Computable.snd : Computable (fun p : γ => p.2)))))
  have huv : Computable (fun p : γ => compile (p.1, p.2.1, p.2.2.1)) := hcomp.comp harg
  have hφ : Computable (fun p : γ => p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd : Computable (fun p : γ => p.2)))
  let dec (p : γ) : Bool :=
    let uv := compile (p.1, p.2.1, p.2.2.1)
    evalLTLLasso uv.1 uv.2 p.2.2.2
  have hdec : Computable dec :=
    primrec_evalLTLLasso.to_comp.comp
      ((Computable.fst.comp huv).pair ((Computable.snd.comp huv).pair hφ))
  refine Computable.computablePred (hdec.of_eq fun p => ?_)
  have hs := hspec p.1 p.2.1 p.2.2.1
  have htr : lassoWord (compile (p.1, p.2.1, p.2.2.1)).1 (compile (p.1, p.2.1, p.2.2.1)).2 =
      orbitTrace p.1.toMatrix p.2.1.toVec p.2.2.1 := funext hs.2
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  dsimp only [dec]
  rw [evalLTLLasso_eq_true_iff _ _ hs.1, htr]

/-- Explicit `Computable` decision procedure `decideLTL` realizing `ltlModelChecking_decidable`. -/
theorem decideLTL_computable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ∃ decideLTL : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × LTLFormula → Bool,
      Computable decideLTL ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (ps : List (ConstructibleFormula n)) (φ : LTLFormula),
        decideLTL (Mc, xc, ps, φ) = true ↔ φ.Holds (orbitTrace Mc.toMatrix xc.toVec ps) 0 := by
  have h := ltlModelChecking_decidable n hSkolem
  classical
  refine ⟨fun p => decide (p.2.2.2.Holds (orbitTrace p.1.toMatrix p.2.1.toVec p.2.2.1) 0), h.decide, ?_⟩
  intro Mc xc ps φ
  simp

end LTLModelChecking

/-! ## 4. Nondeterministic Büchi Automaton (ω-Regular) Acceptance & Decidability -/

section BuchiModelChecking

/-- Finite-state Nondeterministic Büchi Automaton over alphabet `List Bool`.
States are indices `q < numStates`. -/
structure BuchiAutomaton where
  numStates : ℕ
  init : List ℕ
  accept : List ℕ
  trans : List (ℕ × List Bool × ℕ)
  deriving DecidableEq

def buchiEquiv : BuchiAutomaton ≃ ℕ × List ℕ × List ℕ × List (ℕ × List Bool × ℕ) where
  toFun A := (A.numStates, A.init, A.accept, A.trans)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv A := by cases A; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

instance instPrimcodableBuchiAutomaton : Primcodable BuchiAutomaton :=
  Primcodable.ofEquiv (ℕ × List ℕ × List ℕ × List (ℕ × List Bool × ℕ)) buchiEquiv

namespace BuchiAutomaton

def IsInit (A : BuchiAutomaton) (q : ℕ) : Prop :=
  q < A.numStates ∧ q ∈ A.init

def IsAccept (A : BuchiAutomaton) (q : ℕ) : Prop :=
  q < A.numStates ∧ q ∈ A.accept

def Step (A : BuchiAutomaton) (q : ℕ) (a : List Bool) (q' : ℕ) : Prop :=
  q < A.numStates ∧ q' < A.numStates ∧ (q, a, q') ∈ A.trans

/-- Standard ω-regular acceptance: existence of an infinite run starting in `init`
and visiting `accept` infinitely often. -/
def Accepts (A : BuchiAutomaton) (w : ℕ → List Bool) : Prop :=
  ∃ run : ℕ → ℕ,
    A.IsInit (run 0) ∧
    (∀ k : ℕ, A.Step (run k) (w k) (run (k + 1))) ∧
    (∀ N : ℕ, ∃ k ≥ N, A.IsAccept (run k))

end BuchiAutomaton

/-- States reachable from `A.init` after reading finite prefix `u`. -/
def buchiPrefixReach (A : BuchiAutomaton) (u : List (List Bool)) : List ℕ :=
  u.foldl
    (fun S a => (List.range A.numStates).filter fun q' =>
      S.any fun q => A.trans.contains (q, a, q'))
    ((List.range A.numStates).filter fun q => A.init.contains q)

/-- Directed edge relation on the product graph `{0, ..., A.numStates * v.length - 1}`
encoding `(q, r) ↦ (q', (r + 1) % v.length)` along `v[r]`. -/
def buchiLoopEdge (A : BuchiAutomaton) (v : List (List Bool)) (x y : ℕ) : Bool :=
  let L := v.length
  let q := x / L
  let r := x % L
  let q' := y / L
  let r' := y % L
  decide (q < A.numStates) && decide (q' < A.numStates) &&
    decide (r < L) && decide (r' = (r + 1) % L) &&
    A.trans.contains (q, v.getD r [], q')

/-- Single breadth-first expansion step on `{0, ..., N - 1}`. -/
def stepGraphReach (N : ℕ) (edge : ℕ → ℕ → Bool) (S : List ℕ) : List ℕ :=
  (List.range N).filter fun y => S.contains y || S.any fun x => edge x y

/-- Vertices reachable from `start` in `≥ 0` steps in `{0, ..., N - 1}`. -/
def graphReach0 (N : ℕ) (edge : ℕ → ℕ → Bool) (start : ℕ) : List ℕ :=
  if start < N then (stepGraphReach N edge)^[N] [start] else []

/-- Vertices reachable from `start` in `≥ 1` steps in `{0, ..., N - 1}`. -/
def graphReach1 (N : ℕ) (edge : ℕ → ℕ → Bool) (start : ℕ) : List ℕ :=
  if start < N then
    (stepGraphReach N edge)^[N] ((List.range N).filter fun y => edge start y)
  else []

/-- Computable Büchi acceptance check on a finite lasso `(u, v)`. -/
def acceptsBuchiLasso (A : BuchiAutomaton) (u v : List (List Bool)) : Bool :=
  if v.isEmpty then false
  else
    let L := v.length
    let N := A.numStates * L
    let edge := buchiLoopEdge A v
    let pref := buchiPrefixReach A u
    pref.any fun q₀ =>
      let r0 := graphReach0 N edge (q₀ * L)
      (List.range N).any fun y =>
        A.accept.contains (y / L) && r0.contains y && (graphReach1 N edge y).contains y

lemma mem_buchiPrefixReach_iff (A : BuchiAutomaton) (u : List (List Bool)) (q : ℕ) :
    q ∈ buchiPrefixReach A u ↔
      ∃ run : ℕ → ℕ, A.IsInit (run 0) ∧
        (∀ k < u.length, A.Step (run k) (u.getD k []) (run (k + 1))) ∧
        run u.length = q := by
  have hinv : ∀ (w : List (List Bool)) (q : ℕ),
      q ∈ w.foldl
        (fun S a => (List.range A.numStates).filter fun q' =>
          S.any fun q => A.trans.contains (q, a, q'))
        ((List.range A.numStates).filter fun q => A.init.contains q) ↔
      ∃ run : ℕ → ℕ, A.IsInit (run 0) ∧
        (∀ k < w.length, A.Step (run k) (w.getD k []) (run (k + 1))) ∧
        run w.length = q := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro q
      simp only [List.foldl_nil, List.mem_filter, List.mem_range, List.contains_iff_mem,
        List.length_nil]
      constructor
      · rintro ⟨hq, hinit⟩
        exact ⟨fun _ => q, ⟨hq, hinit⟩, fun k hk => by omega, rfl⟩
      · rintro ⟨run, hinit, _, rfl⟩
        exact hinit
    | append_singleton w a ih =>
      intro q
      simp only [List.foldl_concat, List.mem_filter, List.mem_range, List.any_eq_true,
        List.contains_iff_mem, List.length_append, List.length_singleton]
      constructor
      · rintro ⟨hq_lt, qprev, hprev, htrans⟩
        obtain ⟨run, hinit, hstep, hrun⟩ := (ih qprev).mp hprev
        refine ⟨fun k => if k ≤ w.length then run k else q, ?_, ?_, ?_⟩
        · simpa using hinit
        · intro k hk
          by_cases hkw : k < w.length
          · have h1 : k ≤ w.length := hkw.le
            have h2 : k + 1 ≤ w.length := by omega
            simp only [h1, h2, ↓reduceIte]
            have hget : (w ++ [a]).getD k [] = w.getD k [] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkw]
            rw [hget]
            exact hstep k hkw
          · have hkw_eq : k = w.length := by omega
            subst hkw_eq
            have h1 : w.length ≤ w.length := le_rfl
            have h2 : ¬ (w.length + 1 ≤ w.length) := by omega
            simp only [h1, h2, ↓reduceIte, hrun]
            have hget : (w ++ [a]).getD w.length [] = a := by
              simp [List.getD_eq_getElem?_getD]
            rw [hget]
            have hqprev_lt : qprev < A.numStates := by
              cases w with
              | nil =>
                simp only [List.length_nil] at hrun
                rw [← hrun]
                exact hinit.1
              | cons b bs =>
                have hlt := (hstep bs.length (by simp)).2.1
                have hlen : (b :: bs).length = bs.length + 1 := rfl
                rw [← hlen, hrun] at hlt
                exact hlt
            exact ⟨hqprev_lt, hq_lt, htrans⟩
        · simp
      · rintro ⟨run, hinit, hstep, rfl⟩
        have hprev : run w.length ∈ w.foldl
            (fun S a => (List.range A.numStates).filter fun q' =>
              S.any fun q => A.trans.contains (q, a, q'))
            ((List.range A.numStates).filter fun q => A.init.contains q) := by
          refine (ih (run w.length)).mpr ⟨run, hinit, fun k hk => ?_, rfl⟩
          have hget : (w ++ [a]).getD k [] = w.getD k [] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
          rw [← hget]
          exact hstep k (Nat.lt_succ_of_lt hk)
        have hlast := hstep w.length (Nat.lt_succ_self w.length)
        have hget : (w ++ [a]).getD w.length [] = a := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget] at hlast
        exact ⟨hlast.2.1, run w.length, hprev, hlast.2.2⟩
  exact hinv u q

/-- A finite path of length `d` in `{0, ..., N - 1}` with respect to `edge`. -/
def GraphPath (N : ℕ) (edge : ℕ → ℕ → Bool) (d start target : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, p 0 = start ∧ p d = target ∧
    (∀ i ≤ d, p i < N) ∧ ∀ i < d, edge (p i) (p (i + 1)) = true

private lemma graphPath_shorten_ordered (N : ℕ) (edge : ℕ → ℕ → Bool)
    (d start target : ℕ) (p : ℕ → ℕ) (hp0 : p 0 = start) (hpd : p d = target)
    (hplt : ∀ k ≤ d, p k < N) (hedge : ∀ k < d, edge (p k) (p (k + 1)) = true)
    (a b : ℕ) (hab : a < b) (hbd : b < d) (hp_eq : p (a + 1) = p (b + 1)) :
    d - (b - a) < d ∧ 1 ≤ d - (b - a) ∧ GraphPath N edge (d - (b - a)) start target := by
  have hlt : d - (b - a) < d := Nat.sub_lt (by omega) (by omega)
  have hpos : 1 ≤ d - (b - a) := by omega
  refine ⟨hlt, hpos, fun k => if k ≤ a + 1 then p k else p (k + (b - a)), ?_, ?_, ?_, ?_⟩
  · simp [hp0]
  · by_cases hnot : d - (b - a) ≤ a + 1
    · have hle : a + 1 = d - (b - a) := by omega
      have hbd' : b + 1 = d := by omega
      simp [← hle, hp_eq, hbd', hpd]
    · have hsum : d - (b - a) + (b - a) = d := by omega
      simp [hnot, hsum, hpd]
  · intro k hk
    dsimp only
    split_ifs
    · exact hplt k (by omega)
    · exact hplt _ (by omega)
  · intro k hk
    by_cases hk1 : k + 1 ≤ a + 1
    · have hk0 : k ≤ a + 1 := by omega
      simp only [hk0, hk1, ↓reduceIte]
      exact hedge k (by omega)
    · by_cases hk0 : k ≤ a + 1
      · have hkeq : k = a + 1 := by omega
        subst hkeq
        have hnot : ¬ (a + 1 + 1 ≤ a + 1) := by omega
        have hsum : a + 1 + 1 + (b - a) = b + 1 + 1 := by omega
        simp only [le_rfl, hnot, ↓reduceIte, hsum, hp_eq]
        exact hedge (b + 1) (by omega)
      · have hnot1 : ¬ (k + 1 ≤ a + 1) := hk1
        have hsum : k + 1 + (b - a) = k + (b - a) + 1 := by omega
        simp only [hk0, hnot1, ↓reduceIte, hsum]
        exact hedge (k + (b - a)) (by omega)

private lemma graphPath_shortenable (N : ℕ) (edge : ℕ → ℕ → Bool) (d start target : ℕ) :
    GraphPath N edge d start target →
    ∃ d' ≤ N, (1 ≤ d → 1 ≤ d') ∧ GraphPath N edge d' start target := by
  induction d using Nat.strong_induction_on generalizing start with
  | ind d ih =>
    intro hp
    by_cases hdN : d ≤ N
    · exact ⟨d, hdN, id, hp⟩
    · have hN_lt_d : N < d := Nat.lt_of_not_le hdN
      rcases hp with ⟨p, hp0, hpd, hplt, hedge⟩
      by_cases h1 : 1 ≤ d
      · have hcard : Fintype.card (Fin N) < Fintype.card (Fin d) := by simp [hN_lt_d]
        let f : Fin d → Fin N := fun i => ⟨p (i.val + 1), hplt (i.val + 1) (by omega)⟩
        obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        have hij_lt : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij)
        have hp_eq : p (i.val + 1) = p (j.val + 1) := by
          have := congrArg Fin.val hfeq
          simpa [f] using this
        rcases hij_lt with hij' | hji'
        · obtain ⟨hd₁_lt, hd₁_pos, hp'⟩ := graphPath_shorten_ordered N edge d start target
            p hp0 hpd hplt hedge i.val j.val hij' j.isLt hp_eq
          obtain ⟨d', hd'N, hd'pos, hp''⟩ := ih (d - (j.val - i.val)) hd₁_lt start hp'
          exact ⟨d', hd'N, fun _ => hd'pos hd₁_pos, hp''⟩
        · obtain ⟨hd₁_lt, hd₁_pos, hp'⟩ := graphPath_shorten_ordered N edge d start target
            p hp0 hpd hplt hedge j.val i.val hji' i.isLt hp_eq.symm
          obtain ⟨d', hd'N, hd'pos, hp''⟩ := ih (d - (i.val - j.val)) hd₁_lt start hp'
          exact ⟨d', hd'N, fun _ => hd'pos hd₁_pos, hp''⟩
      · omega

private lemma mem_stepGraphReach_iterate_iff (N : ℕ) (edge : ℕ → ℕ → Bool) (S₀ : List ℕ)
    (hS₀ : ∀ x ∈ S₀, x < N) (k y : ℕ) :
    y ∈ (stepGraphReach N edge)^[k] S₀ ↔
      ∃ x ∈ S₀, ∃ d ≤ k, GraphPath N edge d x y := by
  induction k generalizing y with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.le_zero]
    constructor
    · intro hy
      exact ⟨y, hy, 0, rfl, fun _ => y, rfl, rfl, fun _ _ => hS₀ y hy, fun _ h => by omega⟩
    · rintro ⟨x, hx, d, rfl, p, rfl, rfl, _, _⟩
      exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [stepGraphReach, List.mem_filter, List.mem_range, Bool.or_eq_true,
      List.contains_iff_mem, List.any_eq_true]
    constructor
    · rintro ⟨hyN, hy | ⟨z, hz, hedge⟩⟩
      · obtain ⟨x, hx, d, hdk, hp⟩ := (ih y).mp hy
        exact ⟨x, hx, d, Nat.le_succ_of_le hdk, hp⟩
      · obtain ⟨x, hx, d, hdk, p, hp0, hpd, hplt, hpedge⟩ := (ih z).mp hz
        refine ⟨x, hx, d + 1, Nat.succ_le_succ hdk,
          fun i => if i ≤ d then p i else y, ?_, ?_, ?_, ?_⟩
        · simp [hp0]
        · simp
        · intro i hi
          dsimp only
          split_ifs
          · exact hplt i (by omega)
          · exact hyN
        · intro i hi
          by_cases hid : i + 1 ≤ d
          · have hid0 : i ≤ d := by omega
            simp only [hid0, hid, ↓reduceIte]
            exact hpedge i (by omega)
          · have hieq : i = d := by omega
            subst hieq
            simp [hpd, hedge]
    · rintro ⟨x, hx, d, hdk, p, hp0, hpd, hplt, hpedge⟩
      have hyN : y < N := hpd ▸ hplt d (le_rfl)
      refine ⟨hyN, ?_⟩
      by_cases hdk' : d ≤ k
      · exact Or.inl ((ih y).mpr ⟨x, hx, d, hdk', p, hp0, hpd, hplt, hpedge⟩)
      · have hd_eq : d = k + 1 := by omega
        subst hd_eq
        refine Or.inr ⟨p k, (ih (p k)).mpr ⟨x, hx, k, le_rfl, p, hp0, rfl,
          fun i hi => hplt i (Nat.le_succ_of_le hi), fun i hi => hpedge i (Nat.lt_succ_of_lt hi)⟩, ?_⟩
        simpa [hpd] using hpedge k (Nat.lt_succ_self k)

lemma mem_graphReach0_iff (N : ℕ) (edge : ℕ → ℕ → Bool) (start y : ℕ) :
    y ∈ graphReach0 N edge start ↔ ∃ d : ℕ, GraphPath N edge d start y := by
  dsimp only [graphReach0]
  split_ifs with hstart
  · rw [mem_stepGraphReach_iterate_iff N edge [start] (by simpa using hstart)]
    constructor
    · rintro ⟨x, hx, d, _, hp⟩
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨d, hp⟩
    · rintro ⟨d, hp⟩
      obtain ⟨d', hd'N, _, hp'⟩ := graphPath_shortenable N edge d start y hp
      exact ⟨start, by simp, d', hd'N, hp'⟩
  · constructor
    · intro hy; simp at hy
    · rintro ⟨d, p, hp0, _, hplt, _⟩
      exact absurd (hp0 ▸ hplt 0 (Nat.zero_le d)) hstart

lemma mem_graphReach1_iff (N : ℕ) (edge : ℕ → ℕ → Bool) (start y : ℕ) :
    y ∈ graphReach1 N edge start ↔ ∃ d : ℕ, 1 ≤ d ∧ GraphPath N edge d start y := by
  dsimp only [graphReach1]
  split_ifs with hstart
  · rw [mem_stepGraphReach_iterate_iff N edge ((List.range N).filter fun z => edge start z)
      (by intro z hz; simp only [List.mem_filter, List.mem_range] at hz; exact hz.1)]
    constructor
    · rintro ⟨z, hz, d, _, p, hp0, hpd, hplt, hpedge⟩
      simp only [List.mem_filter, List.mem_range] at hz
      refine ⟨d + 1, Nat.succ_le_succ (Nat.zero_le d),
        fun i => match i with | 0 => start | i + 1 => p i, rfl, hpd, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hstart
        | succ i => exact hplt i (by omega)
      · intro i hi
        cases i with
        | zero => simpa [hp0] using hz.2
        | succ i => exact hpedge i (by omega)
    · rintro ⟨d, hdpos, hp⟩
      obtain ⟨d', hd'N, hd'pos, p, hp0, hpd, hplt, hpedge⟩ :=
        graphPath_shortenable N edge d start y hp
      have hd'1 : 1 ≤ d' := hd'pos hdpos
      refine ⟨p 1, ?_, d' - 1, by omega, fun i => p (i + 1), rfl, ?_, ?_, ?_⟩
      · simp only [List.mem_filter, List.mem_range]
        refine ⟨hplt 1 hd'1, ?_⟩
        simpa [hp0] using hpedge 0 hd'1
      · dsimp only
        have h1 : d' - 1 + 1 = d' := by omega
        rw [h1, hpd]
      · intro i hi; exact hplt (i + 1) (by omega)
      · intro i hi; exact hpedge (i + 1) (by omega)
  · constructor
    · intro hy; simp at hy
    · rintro ⟨d, _, p, hp0, _, hplt, _⟩
      exact absurd (hp0 ▸ hplt 0 (Nat.zero_le d)) hstart

lemma buchiLoopEdge_eq_true_iff (A : BuchiAutomaton) (v : List (List Bool)) (hv : v ≠ [])
    (x y : ℕ) :
    buchiLoopEdge A v x y = true ↔
      x < A.numStates * v.length ∧ y < A.numStates * v.length ∧
      A.Step (x / v.length) (v.getD (x % v.length) []) (y / v.length) ∧
      y % v.length = (x % v.length + 1) % v.length := by
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  dsimp only [buchiLoopEdge, BuchiAutomaton.Step]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨⟨hxq, hyq⟩, hxr⟩, hyr⟩, htr⟩
    have hx_lt : x < A.numStates * v.length := by
      have hdiv := Nat.div_add_mod x v.length
      nlinarith
    have hy_lt : y < A.numStates * v.length := by
      have hdiv := Nat.div_add_mod y v.length
      have hyr_lt : y % v.length < v.length := Nat.mod_lt y hvpos
      nlinarith
    exact ⟨hx_lt, hy_lt, ⟨hxq, hyq, htr⟩, hyr⟩
  · rintro ⟨hx_lt, hy_lt, ⟨hxq, hyq, htr⟩, hyr⟩
    exact ⟨⟨⟨⟨hxq, hyq⟩, Nat.mod_lt x hvpos⟩, hyr⟩, htr⟩

private lemma buchiLoopEdge_mod_step (A : BuchiAutomaton) (v : List (List Bool)) (hv : v ≠ [])
    (p : ℕ → ℕ) (d : ℕ) (r₀ : ℕ) (hr₀ : r₀ < v.length)
    (hmod0 : p 0 % v.length = r₀)
    (hedge : ∀ i < d, buchiLoopEdge A v (p i) (p (i + 1)) = true) :
    ∀ i ≤ d, p i % v.length = (r₀ + i) % v.length := by
  intro i hi
  induction i with
  | zero => simpa [Nat.mod_eq_of_lt hr₀] using hmod0
  | succ i ih =>
    have hstep := (buchiLoopEdge_eq_true_iff A v hv _ _).mp (hedge i (by omega))
    rw [hstep.2.2.2, ih (by omega), Nat.mod_add_mod, Nat.add_assoc]

theorem acceptsBuchiLasso_eq_true_iff (A : BuchiAutomaton) (u v : List (List Bool)) (hv : v ≠ []) :
    acceptsBuchiLasso A u v = true ↔ A.Accepts (lassoWord u v) := by
  have hv_empty : v.isEmpty = false := by cases v <;> simp at hv ⊢
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  set L := v.length
  set N := A.numStates * L
  set edge := buchiLoopEdge A v
  simp only [acceptsBuchiLasso, hv_empty, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨q₀, hq₀_pref, y, hyN, ⟨⟨hyacc, hyr0⟩, hyr1⟩⟩
    obtain ⟨runP, hP_init, hP_step, hP_end⟩ := (mem_buchiPrefixReach_iff A u q₀).mp hq₀_pref
    obtain ⟨d₁, p₁, hp₁0, hp₁d, hp₁lt, hp₁edge⟩ :=
      (mem_graphReach0_iff N edge (q₀ * L) y).mp hyr0
    obtain ⟨d₂, hd₂pos, p₂, hp₂0, hp₂d, hp₂lt, hp₂edge⟩ :=
      (mem_graphReach1_iff N edge y y).mp hyr1
    have hq₀_lt : q₀ < A.numStates := by
      have h0 := hp₁lt 0 (Nat.zero_le d₁)
      rw [hp₁0] at h0
      by_contra hge
      have hge' : A.numStates ≤ q₀ := Nat.le_of_not_lt hge
      have : A.numStates * L ≤ q₀ * L := Nat.mul_le_mul_right L hge'
      omega
    have hy_acc : A.IsAccept (y / L) := ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), hyacc⟩
    have hp₁_mod : ∀ i ≤ d₁, p₁ i % L = i % L := by
      intro i hi
      simpa using buchiLoopEdge_mod_step A v hv p₁ d₁ 0 hvpos
        (by rw [hp₁0]; exact Nat.mul_mod_left q₀ L) hp₁edge i hi
    have hy_mod : y % L = d₁ % L := by
      rw [← hp₁d, hp₁_mod d₁ le_rfl]
    have hp₂_mod : ∀ i ≤ d₂, p₂ i % L = (d₁ + i) % L := by
      intro i hi
      have h := buchiLoopEdge_mod_step A v hv p₂ d₂ (y % L) (Nat.mod_lt y hvpos)
        (by rw [hp₂0]) hp₂edge i hi
      rw [h, hy_mod, Nat.mod_add_mod]
    let run : ℕ → ℕ := fun k =>
      if k < u.length then runP k
      else
        let t := k - u.length
        if t < d₁ then p₁ t / L
        else p₂ ((t - d₁) % d₂) / L
    refine ⟨run, ?_, ?_, ?_⟩
    · by_cases hu0 : 0 < u.length
      · simpa [run, hu0] using hP_init
      · have hu_eq : u.length = 0 := by omega
        have hrunP0 : q₀ = runP 0 := by simpa [hu_eq] using hP_end.symm
        by_cases hd₁0 : 0 < d₁
        · simp only [run, hu0, ↓reduceIte, Nat.zero_sub, hd₁0, hp₁0, Nat.mul_div_cancel _ hvpos]
          rw [hrunP0]; exact hP_init
        · have hd₁_eq : d₁ = 0 := by omega
          have hy_eq : q₀ * L = y := by rw [← hp₁0, ← hp₁d, hd₁_eq]
          simp only [run, hu0, ↓reduceIte, Nat.zero_sub, hd₁0, Nat.zero_mod, hp₂0, ← hy_eq,
            Nat.mul_div_cancel _ hvpos]
          rw [hrunP0]; exact hP_init
    · intro k
      by_cases hk_pref : k + 1 < u.length
      · have hk_lt : k < u.length := by omega
        have hrun1 : run k = runP k := by simp [run, hk_lt]
        have hrun2 : run (k + 1) = runP (k + 1) := by simp [run, hk_pref]
        rw [hrun1, hrun2, lassoWord_lt u v hk_lt]
        exact hP_step k hk_lt
      · by_cases hk_lt : k < u.length
        · have hk_eq : k + 1 = u.length := by omega
          have hrun1 : run k = runP k := by simp [run, hk_lt]
          have hrun2 : run (k + 1) = q₀ := by
            by_cases hd₁0 : 0 < d₁
            · simp [run, hk_eq, hd₁0, hp₁0, Nat.mul_div_cancel _ hvpos]
            · have hd₁_eq : d₁ = 0 := by omega
              have hy_eq : q₀ * L = y := by rw [← hp₁0, ← hp₁d, hd₁_eq]
              simp [run, hk_eq, hd₁0, hp₂0, ← hy_eq, Nat.mul_div_cancel _ hvpos]
          rw [hrun1, hrun2, lassoWord_lt u v hk_lt, ← hP_end, ← hk_eq]
          exact hP_step k hk_lt
        · have hk_ge : u.length ≤ k := Nat.le_of_not_lt hk_lt
          have ht_not1 : ¬ k + 1 < u.length := by omega
          set t := k - u.length
          have ht1 : k + 1 - u.length = t + 1 := by omega
          rw [lassoWord_ge u v hk_ge]
          change A.Step (run k) (v.getD (t % L) []) (run (k + 1))
          by_cases ht_d1 : t + 1 < d₁
          · have ht_d1' : t < d₁ := by omega
            have hrun1 : run k = p₁ t / L := by
              dsimp only [run]; simp only [hk_lt, ↓reduceIte]; simp only [t, ht_d1', ↓reduceIte]
            have hrun2 : run (k + 1) = p₁ (t + 1) / L := by
              dsimp only [run]; simp only [ht_not1, ht1, ht_d1, ↓reduceIte]
            rw [hrun1, hrun2]
            have hstep := ((buchiLoopEdge_eq_true_iff A v hv _ _).mp (hp₁edge t ht_d1')).2.2.1
            change A.Step (p₁ t / L) (v.getD (p₁ t % L) []) (p₁ (t + 1) / L) at hstep
            rwa [hp₁_mod t ht_d1'.le] at hstep
          · by_cases ht_d1' : t < d₁
            · have ht_eq : t + 1 = d₁ := by omega
              have hrun1 : run k = p₁ t / L := by
                dsimp only [run]; simp only [hk_lt, ↓reduceIte]; simp only [t, ht_d1', ↓reduceIte]
              have hrun2 : run (k + 1) = p₂ 0 / L := by
                dsimp only [run]; simp only [ht_not1, ht1, ht_eq, lt_irrefl, ↓reduceIte,
                  Nat.sub_self, Nat.zero_mod]
              rw [hrun1, hrun2, hp₂0, ← hp₁d]
              have hstep := ((buchiLoopEdge_eq_true_iff A v hv _ _).mp (hp₁edge t ht_d1')).2.2.1
              change A.Step (p₁ t / L) (v.getD (p₁ t % L) []) (p₁ (t + 1) / L) at hstep
              rw [ht_eq, hp₁_mod t ht_d1'.le] at hstep
              exact hstep
            · have hrun1 : run k = p₂ ((t - d₁) % d₂) / L := by
                dsimp only [run]; simp only [hk_lt, ↓reduceIte]; simp only [t, ht_d1', ↓reduceIte]
              have hrun2 : run (k + 1) = p₂ ((t + 1 - d₁) % d₂) / L := by
                dsimp only [run]; simp only [ht_not1, ht1, ht_d1, ↓reduceIte]
              rw [hrun1, hrun2]
              set m := (t - d₁) % d₂
              have hm_lt : m < d₂ := Nat.mod_lt _ hd₂pos
              have hm_mod : (d₁ + m) % L = t % L := by
                have hd₂_mod : d₂ % L = 0 := by
                  have h := hp₂_mod d₂ le_rfl
                  rw [hp₂d, hy_mod] at h
                  have h1 : (d₁ + d₂) % L = d₁ % L := h.symm
                  have hadd : ∀ a b : ℕ, 0 < L → (a + b) % L = a % L → b % L = 0 := by
                    intro a b _ hab
                    have h3 : (a % L + b % L) % L = a % L := by
                      simpa [Nat.add_mod, Nat.mod_mod] using hab
                    have hlt1 := Nat.mod_lt a hvpos
                    have hlt2 := Nat.mod_lt b hvpos
                    by_cases hsum : a % L + b % L < L
                    · rw [Nat.mod_eq_of_lt hsum] at h3; omega
                    · have : a % L + b % L = (a % L + b % L - L) + 1 * L := by omega
                      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h3
                      omega
                  exact hadd d₁ d₂ hvpos h1
                have hmul_mod : ((t - d₁) / d₂ * d₂) % L = 0 := by
                  rw [Nat.mul_mod, hd₂_mod, mul_zero, Nat.zero_mod]
                have hdiv := Nat.div_add_mod (t - d₁) d₂
                have hmul_comm : d₂ * ((t - d₁) / d₂) = (t - d₁) / d₂ * d₂ := mul_comm _ _
                have ht_ge : d₁ ≤ t := Nat.le_of_not_lt ht_d1'
                have hsub_eq : (t - d₁) / d₂ * d₂ + m = t - d₁ := by
                  dsimp only [m]
                  rw [← hmul_comm]
                  exact hdiv
                have hdecomp : t = d₁ + ((t - d₁) / d₂ * d₂ + m) := by omega
                conv_rhs =>
                  rw [hdecomp, Nat.add_mod d₁, Nat.add_mod ((t - d₁) / d₂ * d₂) m,
                    hmul_mod, Nat.zero_add, Nat.mod_mod, ← Nat.add_mod]
              have hstep : A.Step (p₂ m / L) (v.getD (p₂ m % L) []) (p₂ (m + 1) / L) :=
                ((buchiLoopEdge_eq_true_iff A v hv _ _).mp (hp₂edge m hm_lt)).2.2.1
              have hp₂_m_mod : p₂ m % L = t % L := by
                rw [hp₂_mod m hm_lt.le, hm_mod]
              rw [hp₂_m_mod] at hstep
              by_cases hm_next : m + 1 < d₂
              · have h1mod : 1 % d₂ = 1 := Nat.mod_eq_of_lt (by omega)
                have hnext_mod : (t + 1 - d₁) % d₂ = m + 1 := by
                  have hsub : t + 1 - d₁ = t - d₁ + 1 := by omega
                  rw [hsub, Nat.add_mod]
                  change (m + 1 % d₂) % d₂ = m + 1
                  rw [h1mod, Nat.mod_eq_of_lt hm_next]
                rwa [hnext_mod]
              · have hm_eq : m + 1 = d₂ := by omega
                have hnext_mod : (t + 1 - d₁) % d₂ = 0 := by
                  have hsub : t + 1 - d₁ = t - d₁ + 1 := by omega
                  rw [hsub, ← Nat.mod_add_mod]
                  change (m + 1) % d₂ = 0
                  rw [hm_eq, Nat.mod_self]
                rw [hnext_mod, hp₂0]
                rwa [hm_eq, hp₂d] at hstep
    · intro M
      let m := M + 1
      let k := u.length + d₁ + m * d₂
      have hmul_ge : M + 1 ≤ m * d₂ := Nat.le_mul_of_pos_right m hd₂pos
      refine ⟨k, by omega, ?_⟩
      have hku : ¬ k < u.length := by omega
      have hkd : ¬ (k - u.length < d₁) := by omega
      have hkmod : (k - u.length - d₁) % d₂ = 0 := by
        have hsub : k - u.length - d₁ = m * d₂ := by omega
        rw [hsub, Nat.mul_mod_left]
      simpa [run, hku, hkd, hkmod, hp₂0] using hy_acc
  · rintro ⟨run, hinit, hstep, hinf⟩
    have hrun_pref : run u.length ∈ buchiPrefixReach A u := by
      refine (mem_buchiPrefixReach_iff A u (run u.length)).mpr ⟨run, hinit, fun k hk => ?_, rfl⟩
      have hs := hstep k
      rw [lassoWord_lt u v hk] at hs
      exact hs
    refine ⟨run u.length, hrun_pref, ?_⟩
    let p : ℕ → ℕ := fun t => run (u.length + t) * L + t % L
    have hp_lt : ∀ t : ℕ, p t < N := by
      intro t
      have hrt : run (u.length + t) < A.numStates := (hstep (u.length + t)).1
      have hmod : t % L < L := Nat.mod_lt t hvpos
      dsimp only [p, N]
      nlinarith
    have hp_edge : ∀ t : ℕ, edge (p t) (p (t + 1)) = true := by
      intro t
      have hst := hstep (u.length + t)
      rw [lassoWord_ge u v (Nat.le_add_right u.length t), Nat.add_sub_cancel_left] at hst
      change A.Step (run (u.length + t)) (v.getD (t % L) []) (run (u.length + t + 1)) at hst
      have hdiv1 : p t / L = run (u.length + t) := by
        dsimp only [p]
        rw [mul_comm _ L, Nat.mul_add_div hvpos, Nat.div_eq_of_lt (Nat.mod_lt t hvpos), add_zero]
      have hmod1 : p t % L = t % L := by
        dsimp only [p]
        rw [mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt t hvpos)]
      have hdiv2 : p (t + 1) / L = run (u.length + t + 1) := by
        dsimp only [p]
        have hsum : u.length + (t + 1) = u.length + t + 1 := by omega
        rw [hsum, mul_comm _ L, Nat.mul_add_div hvpos, Nat.div_eq_of_lt (Nat.mod_lt (t + 1) hvpos), add_zero]
      have hmod2 : p (t + 1) % L = (t + 1) % L := by
        dsimp only [p]
        rw [mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt (t + 1) hvpos)]
      refine (buchiLoopEdge_eq_true_iff A v hv (p t) (p (t + 1))).mpr ⟨hp_lt t, hp_lt (t + 1), ?_, ?_⟩
      · change A.Step (p t / L) (v.getD (p t % L) []) (p (t + 1) / L)
        simpa [hdiv1, hmod1, hdiv2] using hst
      · change p (t + 1) % L = (p t % L + 1) % L
        rw [hmod1, hmod2, Nat.mod_add_mod]
    have hinf_t : Set.Infinite {t : ℕ | A.IsAccept (run (u.length + t))} := by
      rw [Set.infinite_iff_exists_gt]
      intro M
      obtain ⟨k, hk_ge, hk_acc⟩ := hinf (u.length + M + 1)
      refine ⟨k - u.length, ?_, by omega⟩
      have hsum : u.length + (k - u.length) = k := by omega
      simpa [hsum] using hk_acc
    have hex_inf : ∃ y : Fin N,
        Set.Infinite {t : ℕ | A.IsAccept (run (u.length + t)) ∧ p t = y.val} := by
      by_contra hnone
      push Not at hnone
      have hsub : {t : ℕ | A.IsAccept (run (u.length + t))} ⊆
          ⋃ y : Fin N, {t : ℕ | A.IsAccept (run (u.length + t)) ∧ p t = y.val} := by
        intro t ht
        exact Set.mem_iUnion.mpr ⟨⟨p t, hp_lt t⟩, ht, rfl⟩
      exact hinf_t ((Set.finite_iUnion fun y => hnone y).subset hsub)
    obtain ⟨yfin, hy_inf⟩ := hex_inf
    obtain ⟨t₁, ht₁_acc, hp_t₁⟩ := hy_inf.nonempty
    obtain ⟨t₂, ⟨ht₂_acc, hp_t₂⟩, ht₂_gt⟩ := hy_inf.exists_gt t₁
    have hy_div : yfin.val / L = run (u.length + t₁) := by
      rw [← hp_t₁]
      dsimp only [p]
      rw [mul_comm _ L, Nat.mul_add_div hvpos, Nat.div_eq_of_lt (Nat.mod_lt t₁ hvpos), add_zero]
    refine ⟨yfin.val, yfin.isLt, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [hy_div]
      exact ht₁_acc.2
    · refine (mem_graphReach0_iff N edge (run u.length * L) yfin.val).mpr ?_
      refine ⟨t₁, p, ?_, hp_t₁, fun i _ => hp_lt i, fun i _ => hp_edge i⟩
      simp [p]
    · refine (mem_graphReach1_iff N edge yfin.val yfin.val).mpr ?_
      refine ⟨t₂ - t₁, by omega, fun i => p (t₁ + i), ?_, ?_,
        fun i _ => hp_lt _, fun i _ => by simpa [add_assoc] using hp_edge (t₁ + i)⟩
      · simpa using hp_t₁
      · dsimp only
        have hsum : t₁ + (t₂ - t₁) = t₂ := by omega
        rw [hsum, hp_t₂]

private lemma primrec_buchi_numStates : Primrec (fun A : BuchiAutomaton => A.numStates) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := buchiEquiv))).of_eq fun _ => rfl

private lemma primrec_buchi_init : Primrec (fun A : BuchiAutomaton => A.init) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := buchiEquiv)))).of_eq fun _ => rfl

private lemma primrec_buchi_accept : Primrec (fun A : BuchiAutomaton => A.accept) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := buchiEquiv))))).of_eq fun _ => rfl

private lemma primrec_buchi_trans : Primrec (fun A : BuchiAutomaton => A.trans) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := buchiEquiv))))).of_eq fun _ => rfl

private lemma primrec_buchiPrefixReach :
    Primrec (fun p : BuchiAutomaton × List (List Bool) => buchiPrefixReach p.1 p.2) := by
  have hinit : Primrec (fun p : BuchiAutomaton × List (List Bool) =>
      (List.range p.1.numStates).filter fun q => p.1.init.contains q) :=
    primrec_list_filter_bool
      (Primrec.list_range.comp (primrec_buchi_numStates.comp Primrec.fst))
      (Primrec.to₂ <| primrec_list_contains_nat.comp
        (primrec_buchi_init.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  let γ := (BuchiAutomaton × List (List Bool)) × (List ℕ × List Bool)
  have hstep_mem : Primrec (fun q : (γ × ℕ) × ℕ =>
      q.1.1.1.1.trans.contains (q.2, q.1.1.2.2, q.1.2)) := by
    let δ := (γ × ℕ) × ℕ
    have hd1 : Primrec (fun q : δ => q.1) := Primrec.fst
    have hd2 : Primrec (fun q : δ => q.1.1) := Primrec.fst.comp hd1
    have hd3 : Primrec (fun q : δ => q.1.1.1) := Primrec.fst.comp hd2
    have hA : Primrec (fun q : δ => q.1.1.1.1) := Primrec.fst.comp hd3
    have htr : Primrec (fun q : δ => q.1.1.1.1.trans) := primrec_buchi_trans.comp hA
    have ha : Primrec (fun q : δ => q.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hd2)
    have hq' : Primrec (fun q : δ => q.1.2) := Primrec.snd.comp hd1
    have hq : Primrec (fun q : δ => q.2) := Primrec.snd
    exact primrec_list_contains_trans.comp htr (Primrec.pair hq (Primrec.pair ha hq'))
  have hstep_any : Primrec₂ (fun (r : γ) (q' : ℕ) =>
      r.2.1.any fun q => r.1.1.trans.contains (q, r.2.2, q')) :=
    Primrec.to₂ <| Primrec.list_any
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst : Primrec (fun p : γ × ℕ => p.1))))
      (Primrec.to₂ hstep_mem)
  have hstep : Primrec (fun q : γ =>
      (List.range q.1.1.numStates).filter fun q' =>
        q.2.1.any fun x => q.1.1.trans.contains (x, q.2.2, q')) :=
    primrec_list_filter_bool
      (Primrec.list_range.comp (primrec_buchi_numStates.comp
        (Primrec.fst.comp (Primrec.fst : Primrec (fun q : γ => q.1)))))
      hstep_any
  exact (Primrec.list_foldl (Primrec.snd : Primrec (fun p : BuchiAutomaton × List (List Bool) => p.2))
    hinit (Primrec.to₂ hstep)).of_eq fun _ => rfl

private lemma primrec_buchiLoopEdge :
    Primrec (fun p : BuchiAutomaton × List (List Bool) × ℕ × ℕ =>
      buchiLoopEdge p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let α := BuchiAutomaton × List (List Bool) × ℕ × ℕ
  have hL : Primrec (fun p : α => p.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hx : Primrec (fun p : α => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hy : Primrec (fun p : α => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec (fun p : α => p.2.2.1 / p.2.1.length) := Primrec.nat_div.comp hx hL
  have hr : Primrec (fun p : α => p.2.2.1 % p.2.1.length) := Primrec.nat_mod.comp hx hL
  have hq' : Primrec (fun p : α => p.2.2.2 / p.2.1.length) := Primrec.nat_div.comp hy hL
  have hr' : Primrec (fun p : α => p.2.2.2 % p.2.1.length) := Primrec.nat_mod.comp hy hL
  have hQ : Primrec (fun p : α => p.1.numStates) := primrec_buchi_numStates.comp Primrec.fst
  have h1 : Primrec (fun p : α => decide (p.2.2.1 / p.2.1.length < p.1.numStates)) :=
    PrimrecPred.decide (Primrec.nat_lt.comp hq hQ)
  have h2 : Primrec (fun p : α => decide (p.2.2.2 / p.2.1.length < p.1.numStates)) :=
    PrimrecPred.decide (Primrec.nat_lt.comp hq' hQ)
  have h3 : Primrec (fun p : α => decide (p.2.2.1 % p.2.1.length < p.2.1.length)) :=
    PrimrecPred.decide (Primrec.nat_lt.comp hr hL)
  have h4 : Primrec (fun p : α =>
      decide (p.2.2.2 % p.2.1.length = (p.2.2.1 % p.2.1.length + 1) % p.2.1.length)) :=
    PrimrecPred.decide (Primrec.eq.comp hr' (Primrec.nat_mod.comp (Primrec.succ.comp hr) hL))
  have htr : Primrec (fun p : α => p.1.trans) := primrec_buchi_trans.comp Primrec.fst
  have hlet : Primrec (fun p : α => p.2.1.getD (p.2.2.1 % p.2.1.length) []) :=
    (Primrec.list_getD ([] : List Bool)).comp (Primrec.fst.comp Primrec.snd) hr
  have hmem : Primrec (fun p : α =>
      p.1.trans.contains (p.2.2.1 / p.2.1.length, p.2.1.getD (p.2.2.1 % p.2.1.length) [],
        p.2.2.2 / p.2.1.length)) :=
    primrec_list_contains_trans.comp htr (Primrec.pair hq (Primrec.pair hlet hq'))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) hmem).of_eq
    fun p => by simp [buchiLoopEdge, Bool.and_assoc]

private lemma primrec_stepGraphReach {α : Type*} [Primcodable α]
    {fN : α → ℕ} {fedge : α → ℕ → ℕ → Bool} {fS : α → List ℕ}
    (hN : Primrec fN)
    (hedge : Primrec (fun q : α × ℕ × ℕ => fedge q.1 q.2.1 q.2.2))
    (hS : Primrec fS) :
    Primrec (fun a => stepGraphReach (fN a) (fedge a) (fS a)) := by
  have hcon : Primrec (fun q : α × ℕ => (fS q.1).contains q.2) :=
    primrec_list_contains_nat.comp (hS.comp Primrec.fst) Primrec.snd
  have hedge' : Primrec (fun r : (α × ℕ) × ℕ => fedge r.1.1 r.2 r.1.2) :=
    hedge.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))
  have hany : Primrec (fun q : α × ℕ => (fS q.1).any fun x => fedge q.1 x q.2) :=
    Primrec.list_any (hS.comp Primrec.fst) (Primrec.to₂ hedge')
  exact primrec_list_filter_bool (Primrec.list_range.comp hN)
    (Primrec.to₂ <| Primrec.or.comp hcon hany)

private lemma primrec_graphReach0 {α : Type*} [Primcodable α]
    {fN : α → ℕ} {fedge : α → ℕ → ℕ → Bool} {fstart : α → ℕ}
    (hN : Primrec fN)
    (hedge : Primrec (fun q : α × ℕ × ℕ => fedge q.1 q.2.1 q.2.2))
    (hstart : Primrec fstart) :
    Primrec (fun a => graphReach0 (fN a) (fedge a) (fstart a)) := by
  have hcond : PrimrecPred (fun a => fstart a < fN a) := Primrec.nat_lt.comp hstart hN
  have hedgeStep : Primrec (fun q : (α × List ℕ) × ℕ × ℕ => fedge q.1.1 q.2.1 q.2.2) :=
    hedge.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst : Primrec (fun q : (α × List ℕ) × ℕ × ℕ => q.1)))
      (Primrec.snd : Primrec (fun q : (α × List ℕ) × ℕ × ℕ => q.2)))
  have hstep : Primrec₂ (fun (a : α) (S : List ℕ) => stepGraphReach (fN a) (fedge a) S) :=
    Primrec.to₂ <| primrec_stepGraphReach (fedge := fun p : α × List ℕ => fedge p.1)
      (hN.comp Primrec.fst) hedgeStep Primrec.snd
  have hiter : Primrec (fun a => (stepGraphReach (fN a) (fedge a))^[fN a] [fstart a]) :=
    Primrec.nat_iterate hN (Primrec.list_cons.comp hstart (Primrec.const [])) hstep
  exact (Primrec.ite hcond hiter (Primrec.const [])).of_eq fun _ => rfl

private lemma primrec_graphReach1 {α : Type*} [Primcodable α]
    {fN : α → ℕ} {fedge : α → ℕ → ℕ → Bool} {fstart : α → ℕ}
    (hN : Primrec fN)
    (hedge : Primrec (fun q : α × ℕ × ℕ => fedge q.1 q.2.1 q.2.2))
    (hstart : Primrec fstart) :
    Primrec (fun a => graphReach1 (fN a) (fedge a) (fstart a)) := by
  have hcond : PrimrecPred (fun a => fstart a < fN a) := Primrec.nat_lt.comp hstart hN
  have hedge1 : Primrec (fun q : α × ℕ => fedge q.1 (fstart q.1) q.2) :=
    hedge.comp (Primrec.pair Primrec.fst (Primrec.pair (hstart.comp Primrec.fst) Primrec.snd))
  have hinit1 : Primrec (fun a => (List.range (fN a)).filter fun y => fedge a (fstart a) y) :=
    primrec_list_filter_bool (Primrec.list_range.comp hN) (Primrec.to₂ hedge1)
  have hedgeStep : Primrec (fun q : (α × List ℕ) × ℕ × ℕ => fedge q.1.1 q.2.1 q.2.2) :=
    hedge.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst : Primrec (fun q : (α × List ℕ) × ℕ × ℕ => q.1)))
      (Primrec.snd : Primrec (fun q : (α × List ℕ) × ℕ × ℕ => q.2)))
  have hstep : Primrec₂ (fun (a : α) (S : List ℕ) => stepGraphReach (fN a) (fedge a) S) :=
    Primrec.to₂ <| primrec_stepGraphReach (fedge := fun p : α × List ℕ => fedge p.1)
      (hN.comp Primrec.fst) hedgeStep Primrec.snd
  have hiter : Primrec (fun a =>
      (stepGraphReach (fN a) (fedge a))^[fN a]
        ((List.range (fN a)).filter fun y => fedge a (fstart a) y)) :=
    Primrec.nat_iterate hN hinit1 hstep
  exact (Primrec.ite hcond hiter (Primrec.const [])).of_eq fun _ => rfl

private lemma primrec_buchiReach0 :
    Primrec (fun q : (BuchiAutomaton × List (List Bool)) × ℕ =>
      graphReach0 (q.1.1.numStates * q.1.2.length) (buchiLoopEdge q.1.1 q.1.2)
        (q.2 * q.1.2.length)) := by
  let β := (BuchiAutomaton × List (List Bool)) × ℕ
  have hL : Primrec (fun q : β => q.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)
  have hN : Primrec (fun q : β => q.1.1.numStates * q.1.2.length) :=
    Primrec.nat_mul.comp (primrec_buchi_numStates.comp (Primrec.fst.comp Primrec.fst)) hL
  have hedge : Primrec (fun r : β × ℕ × ℕ => buchiLoopEdge r.1.1.1 r.1.1.2 r.2.1 r.2.2) :=
    primrec_buchiLoopEdge.comp
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
  exact primrec_graphReach0 (fedge := fun q : β => buchiLoopEdge q.1.1 q.1.2)
    hN hedge (Primrec.nat_mul.comp Primrec.snd hL)

private lemma primrec_buchiReach1 :
    Primrec (fun q : (BuchiAutomaton × List (List Bool)) × ℕ =>
      graphReach1 (q.1.1.numStates * q.1.2.length) (buchiLoopEdge q.1.1 q.1.2) q.2) := by
  let β := (BuchiAutomaton × List (List Bool)) × ℕ
  have hL : Primrec (fun q : β => q.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)
  have hN : Primrec (fun q : β => q.1.1.numStates * q.1.2.length) :=
    Primrec.nat_mul.comp (primrec_buchi_numStates.comp (Primrec.fst.comp Primrec.fst)) hL
  have hedge : Primrec (fun r : β × ℕ × ℕ => buchiLoopEdge r.1.1.1 r.1.1.2 r.2.1 r.2.2) :=
    primrec_buchiLoopEdge.comp
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
  exact primrec_graphReach1 (fedge := fun q : β => buchiLoopEdge q.1.1 q.1.2)
    hN hedge Primrec.snd

private lemma primrec_buchiInnerPred :
    Primrec (fun r : ((BuchiAutomaton × List (List Bool)) × ℕ) × ℕ =>
      r.1.1.1.accept.contains (r.2 / r.1.1.2.length) &&
        (graphReach0 (r.1.1.1.numStates * r.1.1.2.length) (buchiLoopEdge r.1.1.1 r.1.1.2)
          (r.1.2 * r.1.1.2.length)).contains r.2 &&
        (graphReach1 (r.1.1.1.numStates * r.1.1.2.length) (buchiLoopEdge r.1.1.1 r.1.1.2)
          r.2).contains r.2) := by
  let β := (BuchiAutomaton × List (List Bool)) × ℕ
  let δ := β × ℕ
  have hr1 : Primrec (fun r : δ => r.1) := Primrec.fst
  have hAv : Primrec (fun r : δ => r.1.1) := Primrec.fst.comp hr1
  have hA : Primrec (fun r : δ => r.1.1.1) := Primrec.fst.comp hAv
  have hv : Primrec (fun r : δ => r.1.1.2) := Primrec.snd.comp hAv
  have hL : Primrec (fun r : δ => r.1.1.2.length) := Primrec.list_length.comp hv
  have hy : Primrec (fun r : δ => r.2) := Primrec.snd
  have haccList : Primrec (fun r : δ => r.1.1.1.accept) := primrec_buchi_accept.comp hA
  have haccDiv : Primrec (fun r : δ => r.2 / r.1.1.2.length) := Primrec.nat_div.comp hy hL
  have hr0 : Primrec (fun r : δ =>
      graphReach0 (r.1.1.1.numStates * r.1.1.2.length) (buchiLoopEdge r.1.1.1 r.1.1.2)
        (r.1.2 * r.1.1.2.length)) :=
    primrec_buchiReach0.comp hr1
  have hr1' : Primrec (fun r : δ =>
      graphReach1 (r.1.1.1.numStates * r.1.1.2.length) (buchiLoopEdge r.1.1.1 r.1.1.2) r.2) :=
    primrec_buchiReach1.comp (Primrec.pair hAv hy)
  exact Primrec.and.comp
    (Primrec.and.comp
      (primrec_list_contains_nat.comp haccList haccDiv)
      (primrec_list_contains_nat.comp hr0 hy))
    (primrec_list_contains_nat.comp hr1' hy)

private lemma primrec_buchiInner :
    Primrec (fun q : (BuchiAutomaton × List (List Bool)) × ℕ =>
      (List.range (q.1.1.numStates * q.1.2.length)).any fun y =>
        q.1.1.accept.contains (y / q.1.2.length) &&
          (graphReach0 (q.1.1.numStates * q.1.2.length) (buchiLoopEdge q.1.1 q.1.2)
            (q.2 * q.1.2.length)).contains y &&
          (graphReach1 (q.1.1.numStates * q.1.2.length) (buchiLoopEdge q.1.1 q.1.2) y).contains y) := by
  let β := (BuchiAutomaton × List (List Bool)) × ℕ
  have hL : Primrec (fun q : β => q.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)
  have hN : Primrec (fun q : β => q.1.1.numStates * q.1.2.length) :=
    Primrec.nat_mul.comp (primrec_buchi_numStates.comp (Primrec.fst.comp Primrec.fst)) hL
  exact Primrec.list_any (Primrec.list_range.comp hN) (Primrec.to₂ primrec_buchiInnerPred)

theorem primrec_acceptsBuchiLasso :
    Primrec (fun p : BuchiAutomaton × List (List Bool) × List (List Bool) =>
      acceptsBuchiLasso p.1 p.2.1 p.2.2) := by
  let α := BuchiAutomaton × List (List Bool) × List (List Bool)
  have hL : Primrec (fun p : α => p.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd : Primrec (fun p : α => p.2)))
  have hpref : Primrec (fun p : α => buchiPrefixReach p.1 p.2.1) :=
    primrec_buchiPrefixReach.comp
      (Primrec.pair (Primrec.fst : Primrec (fun p : α => p.1))
        (Primrec.fst.comp (Primrec.snd : Primrec (fun p : α => p.2))))
  have hinner : Primrec (fun q : α × ℕ =>
      (List.range (q.1.1.numStates * q.1.2.2.length)).any fun y =>
        q.1.1.accept.contains (y / q.1.2.2.length) &&
          (graphReach0 (q.1.1.numStates * q.1.2.2.length) (buchiLoopEdge q.1.1 q.1.2.2)
            (q.2 * q.1.2.2.length)).contains y &&
          (graphReach1 (q.1.1.numStates * q.1.2.2.length) (buchiLoopEdge q.1.1 q.1.2.2) y).contains y) := by
    have hq1 : Primrec (fun q : α × ℕ => q.1) := Primrec.fst
    have hA : Primrec (fun q : α × ℕ => q.1.1) := Primrec.fst.comp hq1
    have hv : Primrec (fun q : α × ℕ => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hq1)
    exact primrec_buchiInner.comp (Primrec.pair (Primrec.pair hA hv) (Primrec.snd : Primrec (fun q : α × ℕ => q.2)))
  have hbody : Primrec (fun p : α =>
      (buchiPrefixReach p.1 p.2.1).any fun q₀ =>
        (List.range (p.1.numStates * p.2.2.length)).any fun y =>
          p.1.accept.contains (y / p.2.2.length) &&
            (graphReach0 (p.1.numStates * p.2.2.length) (buchiLoopEdge p.1 p.2.2)
              (q₀ * p.2.2.length)).contains y &&
            (graphReach1 (p.1.numStates * p.2.2.length) (buchiLoopEdge p.1 p.2.2) y).contains y) :=
    Primrec.list_any hpref (Primrec.to₂ hinner)
  have hvis : PrimrecPred (fun p : α => p.2.2.length = 0) :=
    Primrec.eq.comp hL (Primrec.const 0)
  exact (Primrec.ite hvis (Primrec.const false) hbody).of_eq fun p => by
    dsimp only [acceptsBuchiLasso]
    cases hv : p.2.2 with
    | nil => simp only [List.length_nil, ↓reduceIte, List.isEmpty_nil]
    | cons a as =>
      simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, List.isEmpty_cons,
        Bool.false_eq_true]

/-- **Headline Theorem 3 (`buchiModelChecking_decidable`)**:
Assuming `Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet`, Nondeterministic Büchi
Automaton (`ω`-regular) model checking over rational linear dynamical systems with constructible
state predicates is `ComputablePred`. -/
theorem buchiModelChecking_decidable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ComputablePred fun p : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × BuchiAutomaton =>
      p.2.2.2.Accepts (orbitTrace p.1.toMatrix p.2.1.toVec p.2.2.1) := by
  classical
  obtain ⟨compile, hcomp, hspec⟩ := orbitTrace_lasso_computable n hSkolem
  let γ := RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × BuchiAutomaton
  have harg : Computable (fun p : γ => (p.1, p.2.1, p.2.2.1)) :=
    (Computable.fst : Computable (fun p : γ => p.1)).pair
      ((Computable.fst.comp (Computable.snd : Computable (fun p : γ => p.2))).pair
        (Computable.fst.comp (Computable.snd.comp (Computable.snd : Computable (fun p : γ => p.2)))))
  have huv : Computable (fun p : γ => compile (p.1, p.2.1, p.2.2.1)) := hcomp.comp harg
  have hA : Computable (fun p : γ => p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd : Computable (fun p : γ => p.2)))
  let dec (p : γ) : Bool :=
    let uv := compile (p.1, p.2.1, p.2.2.1)
    acceptsBuchiLasso p.2.2.2 uv.1 uv.2
  have hdec : Computable dec :=
    primrec_acceptsBuchiLasso.to_comp.comp
      (hA.pair ((Computable.fst.comp huv).pair (Computable.snd.comp huv)))
  refine Computable.computablePred (hdec.of_eq fun p => ?_)
  have hs := hspec p.1 p.2.1 p.2.2.1
  have htr : lassoWord (compile (p.1, p.2.1, p.2.2.1)).1 (compile (p.1, p.2.1, p.2.2.1)).2 =
      orbitTrace p.1.toMatrix p.2.1.toVec p.2.2.1 := funext hs.2
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  dsimp only [dec]
  rw [acceptsBuchiLasso_eq_true_iff _ _ _ hs.1, htr]

/-- Explicit `Computable` decision procedure `decideBuchi` realizing `buchiModelChecking_decidable`. -/
theorem decideBuchi_computable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ∃ decideBuchi : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × BuchiAutomaton → Bool,
      Computable decideBuchi ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (ps : List (ConstructibleFormula n))
        (A : BuchiAutomaton),
        decideBuchi (Mc, xc, ps, A) = true ↔ A.Accepts (orbitTrace Mc.toMatrix xc.toVec ps) := by
  have h := buchiModelChecking_decidable n hSkolem
  classical
  refine ⟨fun p => decide (p.2.2.2.Accepts (orbitTrace p.1.toMatrix p.2.1.toVec p.2.2.1)), h.decide, ?_⟩
  intro Mc xc ps A
  simp

end BuchiModelChecking

end TensorConsequences.LinearDynamicsLTLModelChecking
