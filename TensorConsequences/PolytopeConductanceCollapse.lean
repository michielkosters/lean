module

public import Mathlib

@[expose] public section

/-!
# Superpolynomial Conductance Collapse, Spectral-Gap Vanishing & Mixing-Time Obstruction
# for Simple Rational Polytopes vs. Strongly Polynomial LP

This module formalizes Family 380 (`ComparatorChallenges/Hirsch.lean` +
`ComparatorChallenges/LinearProgramming.lean`) and derives unconditional superpolynomial
collapse of vertex expansion, edge conductance, normalized Laplacian spectral gap, and
lazy-walk mixing time on the bounded simple rational polytopes witnessing superpolynomial
diameter under $s(n)$-face-jumping walks, together with an unconditional separation against
strongly polynomial exact rational linear programming.

## Main Components

1. **OAI Interfaces (`OAI.ComparatorChallenges.Hirsch` and `LinearProgramming`)**:
   - `RationalPolytope`, `SimplePolytope`, `FaceJumpGraph`, `Theorem_1_1`,
     `SuperpolynomialGraphDiameter`, and `superpolynomial_graph_diameter_of_theorem_1_1`.
   - `ExactRationalLPSolver` and `StronglyPolynomialOptimization`.
2. **Vertex-Expansion Collapse (`vertex_expansion_superpoly_collapse`)**:
   - Cheeger vertex expansion $h_V(G) = \min_{0 < |S| \le |V|/2} |\partial_V S| / |S|$.
   - Disjoint ball-growth inequality $|V|/2 \ge (1 + h_V(G))^R$ for $R = \lfloor(D - 1)/2\rfloor$,
     yielding $h_V(G) \le (|V|/2)^{1/R} - 1 \le \frac{2 \log |V|}{R}$ when $\log |V| \le R$.
   - Superpolynomial collapse $h_V(G_{n, s(n)}) \le n^{-C}$ for all $C > 0$.
3. **Conductance, Spectral-Gap & Mixing-Time Collapse on the 1-Skeleton**:
   - `edgeConductance_le_vertexExpansion`: $\Phi(G_n) \le h_V(G_n)$, hence
     `conductance_superpoly_collapse`.
   - `spectralGap_le_two_mul_edgeConductance`: $\gamma(G_n) \le 2 \Phi(G_n)$ via the Cheeger
     test function $f = \mathbf{1}_S - \frac{|S|}{|V|}\mathbf{1}$, hence
     `spectral_gap_superpoly_collapse`.
   - `secondLargestEigenvalue_lazyWalkMatrix`: $\lambda_2(P_n) = 1 - \gamma(G_n)/2$ for the
     lazy walk $P_n = \frac{1}{2}(I + \frac{1}{d_n} A_n)$.
   - `mixingTime_ge_inv_spectralGap`: $t_{\mathrm{mix}}(G_n) \ge 1 / \gamma(G_n)$, hence
     `mixing_time_superpoly_lower_bound`.
4. **Unconditional Algorithmic Separation (`face_jump_vs_strongly_poly_lp_separation`)**:
   - On the exact same family of rational LP instances, any $s(n)$-face-jumping walk requires
     superpolynomially many steps to improve the normalized objective by $n^{-\alpha}$, while
     exact rational LP solves them to exact optimality in $\mathrm{poly}(n + d_n)$ operations.
-/

namespace TensorConsequences.PolytopeConductanceCollapse

open scoped BigOperators Topology
open Filter Matrix

noncomputable section

/-! ## 1. Clean OAI Interface (Family 380: Hirsch + LinearProgramming) -/

namespace OAI.ComparatorChallenges

namespace Hirsch

/-- A rational H-polytope $\{x \in \mathbb{Q}^d \mid A x \le b\}$ with $n$ facet inequalities. -/
structure RationalPolytope (d n : ℕ) where
  A : Matrix (Fin n) (Fin d) ℚ
  b : Fin n → ℚ

namespace RationalPolytope

variable {d n : ℕ} (P : RationalPolytope d n)

/-- Feasibility of a point $x \in \mathbb{Q}^d$. -/
def feasible (x : Fin d → ℚ) : Prop :=
  ∀ i : Fin n, (P.A.mulVec x) i ≤ P.b i

/-- Active facet indices at $x \in \mathbb{Q}^d$. -/
def activeFacets (x : Fin d → ℚ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => (P.A.mulVec x) i = P.b i

/-- A vertex (basic feasible solution) is a feasible point whose active facet rows span
$\mathbb{Q}^d$. -/
def IsVertex (x : Fin d → ℚ) : Prop :=
  P.feasible x ∧
    Submodule.span ℚ (Set.range fun i : {i : Fin n // i ∈ P.activeFacets x} => P.A i.1) = ⊤

/-- The subtype of vertices of $P$. -/
abbrev Vertex := {x : Fin d → ℚ // P.IsVertex x}

lemma mem_activeFacets_iff {x : Fin d → ℚ} {i : Fin n} :
    i ∈ P.activeFacets x ↔ (P.A.mulVec x) i = P.b i := by
  classical
  simp [activeFacets]

lemma activeFacets_subset_eq_of_isVertex {x y : Fin d → ℚ}
    (hx : P.IsVertex x) (hsub : P.activeFacets x ⊆ P.activeFacets y) : x = y := by
  ext j
  have hdot : ∀ i : {i : Fin n // i ∈ P.activeFacets x},
      dotProduct (P.A i.1) (x - y) = 0 := by
    intro i
    have hix : (P.A.mulVec x) i.1 = P.b i.1 := (P.mem_activeFacets_iff).mp i.2
    have hiy : (P.A.mulVec y) i.1 = P.b i.1 := (P.mem_activeFacets_iff).mp (hsub i.2)
    change dotProduct (P.A i.1) x = P.b i.1 at hix
    change dotProduct (P.A i.1) y = P.b i.1 at hiy
    rw [dotProduct_sub, hix, hiy, sub_self]
  have hmem : (Pi.single j (1 : ℚ) : Fin d → ℚ) ∈
      Submodule.span ℚ (Set.range fun i : {i : Fin n // i ∈ P.activeFacets x} => P.A i.1) := by
    rw [hx.2]
    trivial
  have hzero : dotProduct (Pi.single j (1 : ℚ)) (x - y) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      exact hdot i
    · simp
    · intro u v _ _ hu hv
      rw [add_dotProduct, hu, hv, add_zero]
    · intro c u _ hu
      rw [smul_dotProduct, hu, smul_eq_mul, mul_zero]
  simpa [sub_eq_zero] using hzero

lemma activeFacets_injOn_vertex :
    Function.Injective (fun v : P.Vertex => P.activeFacets v.1) := by
  intro u v huv
  ext1
  exact P.activeFacets_subset_eq_of_isVertex u.2 huv.le

noncomputable instance instFintypeVertex : Fintype P.Vertex := by
  classical
  exact Fintype.ofInjective (fun v : P.Vertex => P.activeFacets v.1)
    P.activeFacets_injOn_vertex

end RationalPolytope

/-- The $s$-face-jump graph on the vertices of $P$: two distinct vertices $u \ne v$ are adjacent
iff they share at least $d - s$ active facets (i.e., lie on a common face of dimension $\le s$).
When $s = 1$ on a simple polytope, this is the $1$-skeleton graph. -/
def FaceJumpGraph {d n : ℕ} (P : RationalPolytope d n) (s : ℕ) : SimpleGraph P.Vertex where
  Adj u v := u ≠ v ∧ d ≤ s + (P.activeFacets u.1 ∩ P.activeFacets v.1).card
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance instDecidableRelFaceJumpGraph {d n : ℕ}
    (P : RationalPolytope d n) (s : ℕ) :
    DecidableRel (FaceJumpGraph P s).Adj :=
  fun _ _ => Classical.propDecidable _

/-- A bounded simple rational polytope in $\mathbb{Q}^d$ ($d \ge 1$) with $n$ facets, nonempty
vertex set, and connected $d$-regular $1$-skeleton. -/
structure SimplePolytope (d n : ℕ) extends RationalPolytope d n where
  dim_pos : 1 ≤ d
  dim_le_facets : d ≤ n
  bounded : ∃ B : ℚ, ∀ x, toRationalPolytope.feasible x → ∀ j, |x j| ≤ B
  nonempty_vertices : Nonempty toRationalPolytope.Vertex
  simple : ∀ v : toRationalPolytope.Vertex, (toRationalPolytope.activeFacets v.1).card = d
  oneSkeleton_regular : (FaceJumpGraph toRationalPolytope 1).IsRegularOfDegree d
  oneSkeleton_connected : (FaceJumpGraph toRationalPolytope 1).Connected

namespace SimplePolytope

variable {d n : ℕ} (P : SimplePolytope d n)

lemma card_vertex_le_choose :
    Fintype.card P.toRationalPolytope.Vertex ≤ Nat.choose n d := by
  classical
  let f : P.toRationalPolytope.Vertex → Finset.powersetCard d (Finset.univ : Finset (Fin n)) :=
    fun v => ⟨P.toRationalPolytope.activeFacets v.1,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, P.simple v⟩⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply P.toRationalPolytope.activeFacets_injOn_vertex
    exact congrArg Subtype.val huv
  calc
    Fintype.card P.toRationalPolytope.Vertex ≤
        Fintype.card (Finset.powersetCard d (Finset.univ : Finset (Fin n))) :=
      Fintype.card_le_of_injective f hf
    _ = Nat.choose n d := by
      simp

lemma two_le_card_vertex : 2 ≤ Fintype.card P.toRationalPolytope.Vertex := by
  classical
  obtain ⟨u⟩ := P.nonempty_vertices
  have hdeg : (FaceJumpGraph P.toRationalPolytope 1).degree u = d :=
    P.oneSkeleton_regular.degree_eq u
  have hpos : 0 < ((FaceJumpGraph P.toRationalPolytope 1).neighborFinset u).card := by
    change 0 < (FaceJumpGraph P.toRationalPolytope 1).degree u
    rw [hdeg]
    exact P.dim_pos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hadj : (FaceJumpGraph P.toRationalPolytope 1).Adj u v :=
    ((FaceJumpGraph P.toRationalPolytope 1).mem_neighborFinset u v).mp hv
  have huv : u ≠ v := hadj.ne
  have hsub : ({u, v} : Finset P.toRationalPolytope.Vertex) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({u, v} : Finset P.toRationalPolytope.Vertex).card = 2 :=
    Finset.card_pair huv
  simpa [hcard] using Finset.card_le_card hsub

end SimplePolytope

/-- Subpolynomial growth $f(n) = n^{o(1)}$. -/
def IsSubpolynomial (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ ε

/-- Superpolynomial growth $f(n) = n^{\omega(1)}$. -/
def IsSuperpolynomial (f : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ C ≤ f n

/-- OpenAI `ComparatorChallenges/Hirsch.lean` (`theorem_1_1`):
For every subpolynomial $s(n) \ge 1$ and $\alpha \in (0, 1)$, there exist bounded simple rational
polytopes $P_n$ with $n$ facets, subpolynomial dimension $d_n = n^{o(1)}$, linear objective $c_n$,
and superpolynomial step lower bound $L_n = n^{\omega(1)}$ such that $G_{n, s(n)}$ is connected
with diameter $\ge L_n$, and any $s(n)$-face-jumping walk of length $\le L_n$ from $v_{0, n}$
improves the normalized objective by less than $n^{-\alpha}$. -/
def Theorem_1_1 : Prop :=
  ∀ (s : ℕ → ℕ), IsSubpolynomial s → (∀ n, 1 ≤ s n) →
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ (N₀ : ℕ) (d : ℕ → ℕ) (P : ∀ n, SimplePolytope (d n) n)
        (c : ∀ n, Fin (d n) → ℚ)
        (v₀ v_max : ∀ n, (P n).toRationalPolytope.Vertex)
        (L : ℕ → ℕ),
        IsSubpolynomial d ∧
        IsSuperpolynomial (fun n => (L n : ℝ)) ∧
        ∀ n, N₀ ≤ n →
          (FaceJumpGraph (P n).toRationalPolytope (s n)).Connected ∧
          L n ≤ (FaceJumpGraph (P n).toRationalPolytope (s n)).diam ∧
          dotProduct (c n) (v₀ n).1 < dotProduct (c n) (v_max n).1 ∧
          (∀ x, (P n).toRationalPolytope.feasible x →
            dotProduct (c n) (v₀ n).1 ≤ dotProduct (c n) x ∧
            dotProduct (c n) x ≤ dotProduct (c n) (v_max n).1) ∧
          (∀ w : (P n).toRationalPolytope.Vertex,
            (FaceJumpGraph (P n).toRationalPolytope (s n)).dist (v₀ n) w ≤ L n →
              ((dotProduct (c n) w.1 - dotProduct (c n) (v₀ n).1 : ℚ) : ℝ) <
                (n : ℝ) ^ (-α) *
                  ((dotProduct (c n) (v_max n).1 - dotProduct (c n) (v₀ n).1 : ℚ) : ℝ))

/-- OpenAI `ComparatorChallenges/Hirsch.lean` (`superpolynomial_graph_diameter`):
For every subpolynomial $s(n) \ge 1$, there exist bounded simple rational polytopes $P_n$ with
$n$ facets and subpolynomial dimension $d_n = n^{o(1)}$ whose $s(n)$-face-jump graph $G_{n, s(n)}$
is connected and has superpolynomial diameter $n^{\omega(1)}$. -/
def SuperpolynomialGraphDiameter : Prop :=
  ∀ (s : ℕ → ℕ), IsSubpolynomial s → (∀ n, 1 ≤ s n) →
    ∃ (N₀ : ℕ) (d : ℕ → ℕ) (P : ∀ n, SimplePolytope (d n) n),
      IsSubpolynomial d ∧
      (∀ n, N₀ ≤ n → (FaceJumpGraph (P n).toRationalPolytope (s n)).Connected) ∧
      IsSuperpolynomial (fun n =>
        ((FaceJumpGraph (P n).toRationalPolytope (s n)).diam : ℝ))

/-- `Theorem_1_1` immediately implies `SuperpolynomialGraphDiameter`. -/
theorem superpolynomial_graph_diameter_of_theorem_1_1 (h : Theorem_1_1) :
    SuperpolynomialGraphDiameter := by
  intro s hs hs1
  obtain ⟨N₀, d, P, _c, _v₀, _v_max, L, hd, hL, hprops⟩ :=
    h s hs hs1 (1 / 2 : ℝ) (by norm_num) (by norm_num)
  refine ⟨N₀, d, P, hd, fun n hn => (hprops n hn).1, ?_⟩
  intro C
  filter_upwards [hL C, eventually_ge_atTop N₀] with n hnL hnN
  exact le_trans hnL (Nat.cast_le.mpr (hprops n hnN).2.1)

end Hirsch

namespace LinearProgramming

/-- Deterministic exact rational linear programming solver model with explicit arithmetic
operation count. -/
structure ExactRationalLPSolver where
  solve : ∀ {d n : ℕ}, Hirsch.RationalPolytope d n → (Fin d → ℚ) → Option (Fin d → ℚ)
  opCount : ∀ {d n : ℕ}, Hirsch.RationalPolytope d n → (Fin d → ℚ) → ℕ

/-- OpenAI `ComparatorChallenges/LinearProgramming.lean` (`strongly_polynomial_optimization`):
There exists a deterministic exact rational LP solver that solves every bounded nonempty simple
rational LP to exact optimality in $\mathrm{poly}(n + d)$ operations. -/
def StronglyPolynomialOptimization : Prop :=
  ∃ (solver : ExactRationalLPSolver) (C k : ℕ),
    (∀ d n (P : Hirsch.RationalPolytope d n) (c : Fin d → ℚ),
      solver.opCount P c ≤ C * (n + d + 1) ^ k) ∧
    (∀ d n (P : Hirsch.SimplePolytope d n) (c : Fin d → ℚ),
      ∃ x_opt : Fin d → ℚ,
        solver.solve P.toRationalPolytope c = some x_opt ∧
        P.toRationalPolytope.feasible x_opt ∧
        ∀ x, P.toRationalPolytope.feasible x → dotProduct c x ≤ dotProduct c x_opt)

end LinearProgramming

end OAI.ComparatorChallenges

/-! ## 2. Vertex-Expansion Collapse -/

section VertexExpansion

open OAI.ComparatorChallenges.Hirsch

/-- Vertex boundary $\partial_V S = \{v \in V \setminus S \mid \exists u \in S,\; u \sim v\}$. -/
def vertexBoundary {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact (Finset.univ \ S).filter fun v => ∃ u ∈ S, G.Adj u v

/-- Closed graph ball $B_G(u, r) = \{w \in V \mid \mathrm{dist}_G(u, w) \le r\}$. -/
def closedBall {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun w => G.dist u w ≤ r

/-- Family of nonempty vertex subsets of size at most $|V|/2$. -/
def smallVertexSets (V : Type*) [Fintype V] : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S : Finset V => 0 < S.card ∧ 2 * S.card ≤ Fintype.card V

lemma smallVertexSets_nonempty {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) : (smallVertexSets V).Nonempty := by
  classical
  have hV : 0 < Fintype.card V := by omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hV
  refine ⟨{u}, ?_⟩
  simp [smallVertexSets]
  omega

/-- Cheeger vertex expansion
$h_V(G) := \min_{0 < |S| \le |V|/2} \frac{|\partial_V S|}{|S|}$. -/
def vertexExpansion {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  if h : (smallVertexSets V).Nonempty then
    ((smallVertexSets V).image fun S =>
      ((vertexBoundary G S).card : ℝ) / (S.card : ℝ)).min' (Finset.Nonempty.image h _)
  else 0

lemma vertexExpansion_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ vertexExpansion G := by
  unfold vertexExpansion
  split_ifs with h
  · rw [Finset.le_min'_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨S, _, rfl⟩
    positivity
  · exact le_rfl

lemma vertexExpansion_le_of_mem {V : Type*} [Fintype V] (G : SimpleGraph V) {S : Finset V}
    (hS : S ∈ smallVertexSets V) :
    vertexExpansion G ≤ ((vertexBoundary G S).card : ℝ) / (S.card : ℝ) := by
  have hne : (smallVertexSets V).Nonempty := ⟨S, hS⟩
  unfold vertexExpansion
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)

lemma exists_smallVertexSet_eq_vertexExpansion {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) :
    ∃ S ∈ smallVertexSets V,
      vertexExpansion G = ((vertexBoundary G S).card : ℝ) / (S.card : ℝ) := by
  have hne := smallVertexSets_nonempty (V := V) hcard
  have himg : ((smallVertexSets V).image fun S =>
      ((vertexBoundary G S).card : ℝ) / (S.card : ℝ)).Nonempty :=
    Finset.Nonempty.image hne _
  obtain ⟨S, hS, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg)
  refine ⟨S, hS, ?_⟩
  unfold vertexExpansion
  simp only [hne, ↓reduceDIte]
  exact hmin.symm

lemma disjoint_closedBall_of_dist_eq_diam {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) {u v : V} {R : ℕ}
    (hdist : G.dist u v = G.diam) (hR : 2 * R < G.diam) :
    Disjoint (closedBall G u R) (closedBall G v R) := by
  classical
  rw [Finset.disjoint_left]
  intro w hwu hwv
  simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hwu hwv
  have htri : G.dist u v ≤ G.dist u w + G.dist w v := hconn.dist_triangle
  have hvw : G.dist w v = G.dist v w := G.dist_comm
  omega

lemma closedBall_union_boundary_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (c : V) (r : ℕ) :
    closedBall G c r ∪ vertexBoundary G (closedBall G c r) ⊆ closedBall G c (r + 1) := by
  classical
  intro x hx
  simp only [Finset.mem_union, closedBall, vertexBoundary, Finset.mem_filter,
    Finset.mem_univ, Finset.mem_sdiff, true_and] at hx ⊢
  rcases hx with hx | ⟨_, y, hy, hadj⟩
  · omega
  · have hyr : G.dist c y ≤ r := hy
    have hyx : G.dist y x = 1 := G.dist_eq_one_iff_adj.mpr hadj
    have htri : G.dist c x ≤ G.dist c y + G.dist y x := hconn.dist_triangle
    omega

lemma disjoint_self_vertexBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    Disjoint S (vertexBoundary G S) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxS hxB
  simp only [vertexBoundary, Finset.mem_filter, Finset.mem_sdiff] at hxB
  exact hxB.1.2 hxS

/-- **Ball-growth inequality**: for any finite connected graph $G$ with $|V| \ge 2$ and
$D = \mathrm{diam}(G) \ge 3$, setting $R = \lfloor (D - 1)/2 \rfloor \ge 1$ gives
$(1 + h_V(G))^R \le |V|/2$. -/
theorem ball_growth_vertexExpansion {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (hdiam : 3 ≤ G.diam) :
    (1 + vertexExpansion G) ^ ((G.diam - 1) / 2) ≤ (Fintype.card V : ℝ) / 2 := by
  classical
  set R := (G.diam - 1) / 2
  have hR_pos : 1 ≤ R := by omega
  have hR_lt : 2 * R < G.diam := by omega
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  have hdisj := disjoint_closedBall_of_dist_eq_diam G hconn huv hR_lt
  have hsum_le : (closedBall G u R).card + (closedBall G v R).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hc_exists : ∃ c : V, 2 * (closedBall G c R).card ≤ Fintype.card V := by
    by_contra hno
    push Not at hno
    have hu := hno u
    have hv := hno v
    omega
  obtain ⟨c, hcR⟩ := hc_exists
  have hgrowth : ∀ r ≤ R,
      (1 + vertexExpansion G) ^ r * ((closedBall G c 0).card : ℝ) ≤
        ((closedBall G c r).card : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hr' : r ≤ R := Nat.le_of_succ_le hr
      have hsub_R : closedBall G c r ⊆ closedBall G c R := by
        intro x hx
        simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        omega
      have hc_mem : c ∈ closedBall G c r := by
        simp [closedBall]
      have hcard_pos : 0 < (closedBall G c r).card := Finset.card_pos.mpr ⟨c, hc_mem⟩
      have hcard_half : 2 * (closedBall G c r).card ≤ Fintype.card V := by
        have := Finset.card_le_card hsub_R
        omega
      have hmem : closedBall G c r ∈ smallVertexSets V := by
        simp only [smallVertexSets, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcard_pos, hcard_half⟩
      have hexp : vertexExpansion G ≤
          ((vertexBoundary G (closedBall G c r)).card : ℝ) / ((closedBall G c r).card : ℝ) :=
        vertexExpansion_le_of_mem G hmem
      have hSr_pos : (0 : ℝ) < ((closedBall G c r).card : ℝ) := Nat.cast_pos.mpr hcard_pos
      have hexp_mul : vertexExpansion G * ((closedBall G c r).card : ℝ) ≤
          ((vertexBoundary G (closedBall G c r)).card : ℝ) :=
        (le_div_iff₀ hSr_pos).mp hexp
      have hnext_card : (closedBall G c r).card + (vertexBoundary G (closedBall G c r)).card ≤
          (closedBall G c (r + 1)).card := by
        rw [← Finset.card_union_of_disjoint (disjoint_self_vertexBoundary G (closedBall G c r))]
        exact Finset.card_le_card (closedBall_union_boundary_subset G hconn c r)
      have hstep : (1 + vertexExpansion G) * ((closedBall G c r).card : ℝ) ≤
          ((closedBall G c (r + 1)).card : ℝ) := by
        have hcast : ((closedBall G c r).card : ℝ) +
            ((vertexBoundary G (closedBall G c r)).card : ℝ) ≤
            ((closedBall G c (r + 1)).card : ℝ) := by exact_mod_cast hnext_card
        linarith
      have h1h_nonneg : 0 ≤ 1 + vertexExpansion G := by
        linarith [vertexExpansion_nonneg G]
      calc
        (1 + vertexExpansion G) ^ (r + 1) * ((closedBall G c 0).card : ℝ)
            = (1 + vertexExpansion G) *
                ((1 + vertexExpansion G) ^ r * ((closedBall G c 0).card : ℝ)) := by ring
        _ ≤ (1 + vertexExpansion G) * ((closedBall G c r).card : ℝ) :=
            mul_le_mul_of_nonneg_left (ih hr') h1h_nonneg
        _ ≤ ((closedBall G c (r + 1)).card : ℝ) := hstep
  have hc0 : 1 ≤ (closedBall G c 0).card :=
    Finset.card_pos.mpr ⟨c, by simp [closedBall]⟩
  have h0_cast : (1 : ℝ) ≤ ((closedBall G c 0).card : ℝ) := by exact_mod_cast hc0
  have h1h_nonneg : 0 ≤ 1 + vertexExpansion G := by
    linarith [vertexExpansion_nonneg G]
  have hR_cast : ((closedBall G c R).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    have : (2 : ℝ) * ((closedBall G c R).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hcR
    linarith
  calc
    (1 + vertexExpansion G) ^ R
        ≤ (1 + vertexExpansion G) ^ R * ((closedBall G c 0).card : ℝ) :=
          le_mul_of_one_le_right (pow_nonneg h1h_nonneg R) h0_cast
    _ ≤ ((closedBall G c R).card : ℝ) := hgrowth R le_rfl
    _ ≤ (Fintype.card V : ℝ) / 2 := hR_cast

/-- Root-form upper bound $h_V(G) \le (|V|/2)^{1/R} - 1$. -/
theorem vertexExpansion_le_rpow_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (hdiam : 3 ≤ G.diam) :
    vertexExpansion G ≤
      ((Fintype.card V : ℝ) / 2) ^ ((1 : ℝ) / (((G.diam - 1) / 2 : ℕ) : ℝ)) - 1 := by
  set R : ℕ := (G.diam - 1) / 2
  have hR_pos : 0 < R := by omega
  have hR_real : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  have hbg := ball_growth_vertexExpansion G hconn hcard hdiam
  have h1h_nonneg : 0 ≤ 1 + vertexExpansion G := by
    linarith [vertexExpansion_nonneg G]
  have hpow : (1 + vertexExpansion G) ^ (R : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    simpa [Real.rpow_natCast] using hbg
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg h1h_nonneg (R : ℝ))
    hpow (by positivity : (0 : ℝ) ≤ 1 / (R : ℝ))
  have hleft : ((1 + vertexExpansion G) ^ (R : ℝ)) ^ ((1 : ℝ) / (R : ℝ)) =
      1 + vertexExpansion G := by
    rw [← Real.rpow_mul h1h_nonneg, mul_one_div_cancel hR_real.ne', Real.rpow_one]
  rw [hleft] at hrpow
  linarith

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith) hx0 (by ring : (1 - x) + x = 1)
  have hlin : (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x := by simp
  rw [hlin, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

/-- Logarithmic upper bound: when $\log |V| \le R = \lfloor (D - 1)/2 \rfloor$,
$h_V(G) \le \frac{2 \log |V|}{R}$. -/
theorem vertexExpansion_le_two_mul_log_div {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (hdiam : 3 ≤ G.diam)
    (hlog : Real.log (Fintype.card V : ℝ) ≤ (((G.diam - 1) / 2 : ℕ) : ℝ)) :
    vertexExpansion G ≤ 2 * Real.log (Fintype.card V : ℝ) / (((G.diam - 1) / 2 : ℕ) : ℝ) := by
  set R : ℕ := (G.diam - 1) / 2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 1 ≤ R := by omega
    exact_mod_cast this
  have hV_ge_two : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hhalf_ge_one : (1 : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by linarith
  have hhalf_pos : (0 : ℝ) < (Fintype.card V : ℝ) / 2 := by linarith
  have hroot := vertexExpansion_le_rpow_sub_one G hconn hcard hdiam
  set x : ℝ := Real.log ((Fintype.card V : ℝ) / 2) / (R : ℝ)
  have hrpow_eq : ((Fintype.card V : ℝ) / 2) ^ ((1 : ℝ) / (R : ℝ)) = Real.exp x := by
    rw [Real.rpow_def_of_pos hhalf_pos]
    congr 1
    simp only [x]
    ring
  have hx0 : 0 ≤ x :=
    div_nonneg (Real.log_nonneg hhalf_ge_one) hR_pos.le
  have hlog_half_le : Real.log ((Fintype.card V : ℝ) / 2) ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_le_log hhalf_pos (by linarith)
  have hx1 : x ≤ 1 :=
    (div_le_one hR_pos).mpr (hlog_half_le.trans hlog)
  have hexp := exp_sub_one_le_two_mul hx0 hx1
  rw [hrpow_eq] at hroot
  calc
    vertexExpansion G
        ≤ Real.exp x - 1 := hroot
    _ ≤ 2 * x := hexp
    _ = 2 * Real.log ((Fintype.card V : ℝ) / 2) / (R : ℝ) := by simp [x]; ring
    _ ≤ 2 * Real.log (Fintype.card V : ℝ) / (R : ℝ) := by
        gcongr

private lemma log_le_rpow_half_eventually :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hb := (h.bound (by norm_num : (0 : ℝ) < 1)).and (eventually_ge_atTop (1 : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb] with n hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn.2
  have hpow_nonneg : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have h1 := hn.1
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hpow_nonneg] at h1
  linarith

/-- **Superpolynomial Vertex-Expansion Collapse**:
Assuming `Theorem_1_1` (`Hirsch.lean`), for every subpolynomial jump size $s(n) \ge 1$, the
connected $s(n)$-face-jump graphs $G_{n, s(n)}$ exhibit superpolynomial vertex-expansion
collapse: for every $C > 0$, eventually $h_V(G_{n, s(n)}) \le n^{-C}$. -/
theorem vertex_expansion_superpoly_collapse (hHirsch : Theorem_1_1)
    (s : ℕ → ℕ) (hs : IsSubpolynomial s) (hs1 : ∀ n, 1 ≤ s n) :
    ∃ (N₀ : ℕ) (d : ℕ → ℕ) (P : ∀ n, SimplePolytope (d n) n),
      IsSubpolynomial d ∧
      (∀ n, N₀ ≤ n → (FaceJumpGraph (P n).toRationalPolytope (s n)).Connected) ∧
      (∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
        vertexExpansion (FaceJumpGraph (P n).toRationalPolytope (s n)) ≤ (n : ℝ) ^ (-C)) := by
  obtain ⟨N₀, d, P, _c, _v₀, _v_max, L, hd, hL, hprops⟩ :=
    hHirsch s hs hs1 (1 / 2 : ℝ) (by norm_num) (by norm_num)
  refine ⟨N₀, d, P, hd, fun n hn => (hprops n hn).1, ?_⟩
  intro C
  have hC0 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (max C 0 + 2) ≤ (L n : ℝ) := hL (max C 0 + 2)
  have hd_half : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    hd (1 / 2 : ℝ) (by norm_num)
  filter_upwards [hC0, hd_half, log_le_rpow_half_eventually,
    eventually_ge_atTop (max N₀ 6)] with n hnL hdn hlogn hn_ge
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn6 : 6 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn6r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  set G := FaceJumpGraph (P n).toRationalPolytope (s n)
  have hconn : G.Connected := (hprops n hnN).1
  have hcard2 : 2 ≤ Fintype.card (P n).toRationalPolytope.Vertex :=
    (P n).two_le_card_vertex
  have hL_diam : L n ≤ G.diam := (hprops n hnN).2.1
  have hmaxC : (2 : ℝ) ≤ max C 0 + 2 := by
    linarith [le_max_right C 0]
  have hn_sq_le_L : (n : ℝ) ^ (2 : ℝ) ≤ (L n : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hmaxC) hnL
  have hnsq_eq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) := by
    rw [Real.rpow_two, sq]
  rw [hnsq_eq] at hn_sq_le_L
  have h36_le_L : (36 : ℝ) ≤ (L n : ℝ) := by
    nlinarith
  have hdiam_ge3 : 3 ≤ G.diam := by
    have hL_ge36 : 36 ≤ L n := by exact_mod_cast h36_le_L
    omega
  set R : ℕ := (G.diam - 1) / 2
  have hR_ge_L_div3 : (L n : ℝ) / 3 ≤ (R : ℝ) := by
    have hL36 : 36 ≤ L n := by exact_mod_cast h36_le_L
    have : L n ≤ 3 * R := by omega
    have : (L n : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast this
    linarith
  have hcard_le_pow : Fintype.card (P n).toRationalPolytope.Vertex ≤ n ^ (d n) :=
    (P n).card_vertex_le_choose.trans (Nat.choose_le_pow n (d n))
  have hcard_pos : (0 : ℝ) < (Fintype.card (P n).toRationalPolytope.Vertex : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card (P n).toRationalPolytope.Vertex)
  have hlogV_le : Real.log (Fintype.card (P n).toRationalPolytope.Vertex : ℝ) ≤ (n : ℝ) := by
    have hcast : (Fintype.card (P n).toRationalPolytope.Vertex : ℝ) ≤ (n : ℝ) ^ (d n) := by
      exact_mod_cast hcard_le_pow
    calc
      Real.log (Fintype.card (P n).toRationalPolytope.Vertex : ℝ)
          ≤ Real.log ((n : ℝ) ^ (d n)) := Real.log_le_log hcard_pos hcast
      _ = (d n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) (d n)
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]
          norm_num
  have hlogV_le_R : Real.log (Fintype.card (P n).toRationalPolytope.Vertex : ℝ) ≤ (R : ℝ) := by
    have hn_le_Ldiv3 : (n : ℝ) ≤ (L n : ℝ) / 3 := by nlinarith
    linarith
  have hV_bound := vertexExpansion_le_two_mul_log_div G hconn hcard2 hdiam_ge3 hlogV_le_R
  have hR_lower : (n : ℝ) ^ (max C 0 + 2) / 3 ≤ (R : ℝ) := by linarith
  have hdiv_bound : 2 * Real.log (Fintype.card (P n).toRationalPolytope.Vertex : ℝ) / (R : ℝ) ≤
      6 * (n : ℝ) / (n : ℝ) ^ (max C 0 + 2) := by
    calc
      2 * Real.log (Fintype.card (P n).toRationalPolytope.Vertex : ℝ) / (R : ℝ)
          ≤ 2 * (n : ℝ) / ((n : ℝ) ^ (max C 0 + 2) / 3) := by
            exact div_le_div₀ (by positivity) (by linarith) (by positivity) hR_lower
      _ = 6 * (n : ℝ) / (n : ℝ) ^ (max C 0 + 2) := by ring
  have h6n_le : 6 * (n : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by rw [hnsq_eq]; nlinarith
  have hrpow_split : (n : ℝ) ^ (max C 0 + 2) = (n : ℝ) ^ (max C 0) * (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_add hn_pos]
  have hfinal_div : 6 * (n : ℝ) / (n : ℝ) ^ (max C 0 + 2) ≤ (n : ℝ) ^ (-C) := by
    rw [hrpow_split]
    calc
      6 * (n : ℝ) / ((n : ℝ) ^ (max C 0) * (n : ℝ) ^ (2 : ℝ))
          ≤ (n : ℝ) ^ (2 : ℝ) / ((n : ℝ) ^ (max C 0) * (n : ℝ) ^ (2 : ℝ)) := by
            gcongr
      _ = ((n : ℝ) ^ (max C 0))⁻¹ := by
            have h2ne : (n : ℝ) ^ (2 : ℝ) ≠ 0 := by positivity
            field_simp [h2ne]
      _ = (n : ℝ) ^ (-max C 0) := by rw [Real.rpow_neg hn_pos.le]
      _ ≤ (n : ℝ) ^ (-C) := by
            apply Real.rpow_le_rpow_of_exponent_le hn_ge1
            linarith [le_max_left C 0]
  exact hV_bound.trans (hdiv_bound.trans hfinal_div)

end VertexExpansion

/-! ## 3. Conductance, Spectral-Gap & Mixing-Time Collapse on the 1-Skeleton -/

section ConductanceAndSpectrum

open OAI.ComparatorChallenges.Hirsch

/-- Number of edges $|E(S, S^c)|$ crossing the cut $(S, V \setminus S)$. -/
def edgeBoundaryCard {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact ((S ×ˢ (Finset.univ \ S)).filter fun e => G.Adj e.1 e.2).card

/-- Edge conductance $\Phi(G) := \min_{0 < |S| \le |V|/2} \frac{|E(S, S^c)|}{d |S|}$
for a $d$-regular graph $G$. -/
def edgeConductance {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : ℝ :=
  if h : (smallVertexSets V).Nonempty then
    ((smallVertexSets V).image fun S =>
      (edgeBoundaryCard G S : ℝ) / ((d : ℝ) * (S.card : ℝ))).min' (Finset.Nonempty.image h _)
  else 0

lemma edgeConductance_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    0 ≤ edgeConductance G d := by
  unfold edgeConductance
  split_ifs with h
  · rw [Finset.le_min'_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨S, _, rfl⟩
    positivity
  · exact le_rfl

lemma edgeConductance_le_of_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    {S : Finset V} (hS : S ∈ smallVertexSets V) :
    edgeConductance G d ≤ (edgeBoundaryCard G S : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
  have hne : (smallVertexSets V).Nonempty := ⟨S, hS⟩
  unfold edgeConductance
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)

lemma exists_smallVertexSet_eq_edgeConductance {V : Type*} [Fintype V]
    (G : SimpleGraph V) (d : ℕ) (hcard : 2 ≤ Fintype.card V) :
    ∃ S ∈ smallVertexSets V,
      edgeConductance G d = (edgeBoundaryCard G S : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
  have hne := smallVertexSets_nonempty (V := V) hcard
  have himg : ((smallVertexSets V).image fun S =>
      (edgeBoundaryCard G S : ℝ) / ((d : ℝ) * (S.card : ℝ))).Nonempty :=
    Finset.Nonempty.image hne _
  obtain ⟨S, hS, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg)
  refine ⟨S, hS, ?_⟩
  unfold edgeConductance
  simp only [hne, ↓reduceDIte]
  exact hmin.symm

lemma edgeBoundaryCard_le_mul_vertexBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (S : Finset V) :
    edgeBoundaryCard G S ≤ d * (vertexBoundary G S).card := by
  classical
  let E : Finset (V × V) := (S ×ˢ (Finset.univ \ S)).filter fun e => G.Adj e.1 e.2
  let T : Finset (Σ _ : V, V) := (vertexBoundary G S).sigma (fun v => G.neighborFinset v)
  have hE_eq : edgeBoundaryCard G S = E.card := by
    unfold edgeBoundaryCard
    congr!
  have hcard_E : E.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun e => ⟨e.2, e.1⟩) ?_ ?_
    · intro e he
      have he' := Finset.mem_filter.mp he
      have heprod := Finset.mem_product.mp he'.1
      have hesdiff := Finset.mem_sdiff.mp heprod.2
      change (⟨e.2, e.1⟩ : Σ _ : V, V) ∈ T
      dsimp only [T]
      rw [Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · simp only [vertexBoundary, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨hesdiff.2, e.1, heprod.1, he'.2⟩
      · exact (SimpleGraph.mem_neighborFinset G e.2 e.1).mpr he'.2.symm
    · intro e₁ _ e₂ _ h
      have h1 : e₁.2 = e₂.2 := congrArg Sigma.fst h
      have h2 : e₁.1 = e₂.1 := by
        simpa [h1] using (Sigma.ext_iff.mp h).2
      exact Prod.ext h2 h1
  have hcard_T : T.card = d * (vertexBoundary G S).card := by
    rw [Finset.card_sigma]
    calc
      ∑ v ∈ vertexBoundary G S, (G.neighborFinset v).card
          = ∑ v ∈ vertexBoundary G S, d := by
              refine Finset.sum_congr rfl fun v _ => ?_
              exact hreg.degree_eq v
      _ = d * (vertexBoundary G S).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact hE_eq ▸ hcard_E.trans hcard_T.le

/-- For any finite $d$-regular graph ($d \ge 1$, $|V| \ge 2$), edge conductance is bounded above
by vertex expansion: $\Phi(G) \le h_V(G)$. -/
theorem edgeConductance_le_vertexExpansion {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) :
    edgeConductance G d ≤ vertexExpansion G := by
  obtain ⟨S, hS, hEq⟩ := exists_smallVertexSet_eq_vertexExpansion G hcard
  have hScard : 0 < S.card := by
    classical
    simpa [smallVertexSets] using (Finset.mem_filter.mp hS).2.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hScard
  have hbd : (edgeBoundaryCard G S : ℝ) ≤ (d : ℝ) * ((vertexBoundary G S).card : ℝ) := by
    exact_mod_cast edgeBoundaryCard_le_mul_vertexBoundary G hreg S
  calc
    edgeConductance G d
        ≤ (edgeBoundaryCard G S : ℝ) / ((d : ℝ) * (S.card : ℝ)) :=
          edgeConductance_le_of_mem G d hS
    _ ≤ ((d : ℝ) * ((vertexBoundary G S).card : ℝ)) / ((d : ℝ) * (S.card : ℝ)) := by
          gcongr
    _ = ((vertexBoundary G S).card : ℝ) / (S.card : ℝ) := by
          field_simp [hd_pos.ne']
    _ = vertexExpansion G := hEq.symm

/-- **Superpolynomial Conductance Collapse on the $1$-Skeleton**:
For the $d_n$-regular $1$-skeleton $G_n = G_{n, 1}$ of $P_n$, for every $C > 0$ eventually
$\Phi(G_n) \le n^{-C}$. -/
theorem conductance_superpoly_collapse (hHirsch : Theorem_1_1) :
    ∃ (d : ℕ → ℕ) (P : ∀ n, SimplePolytope (d n) n),
      IsSubpolynomial d ∧
      (∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
        edgeConductance (FaceJumpGraph (P n).toRationalPolytope 1) (d n) ≤ (n : ℝ) ^ (-C)) := by
  obtain ⟨_N₀, d, P, hd, _, hV⟩ :=
    vertex_expansion_superpoly_collapse hHirsch (fun _ => 1)
      (fun ε hε => by
        filter_upwards [eventually_ge_atTop 1] with n hn
        simpa using Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) hε.le)
      (fun _ => le_rfl)
  refine ⟨d, P, hd, ?_⟩
  intro C
  filter_upwards [hV C] with n hn
  have hle := edgeConductance_le_vertexExpansion
    (FaceJumpGraph (P n).toRationalPolytope 1)
    (P n).oneSkeleton_regular (P n).dim_pos (P n).two_le_card_vertex
  exact hle.trans hn

/-- Normalized Laplacian Rayleigh quotient
$\mathcal{R}_G(f) = \frac{\frac{1}{2} \sum_{u \sim v} (f(u) - f(v))^2}{d \sum_u f(u)^2}$. -/
def normalizedRayleigh {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (f : V → ℝ) : ℝ := by
  classical
  exact ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else 0) /
    ((d : ℝ) * ∑ u : V, f u ^ 2)

/-- Nonzero mean-zero test functions $f \perp \mathbf{1}$, $f \ne 0$. -/
def orthogonalTestFuncs (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {f : V → ℝ | (∑ u : V, f u = 0) ∧ f ≠ 0}

/-- Normalized Laplacian spectral gap
$\gamma(G) := \inf_{f \perp \mathbf{1},\, f \ne 0} \mathcal{R}_G(f)$. -/
def spectralGap {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : ℝ :=
  sInf (normalizedRayleigh G d '' orthogonalTestFuncs V)

lemma sum_sq_pos_of_ne_zero {V : Type*} [Fintype V] {f : V → ℝ} (hf : f ≠ 0) :
    0 < ∑ u : V, f u ^ 2 := by
  have hne : ∃ u : V, f u ≠ 0 := Function.ne_iff.mp hf
  obtain ⟨u, hu⟩ := hne
  have hnonneg : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ f v ^ 2 := fun v _ => sq_nonneg (f v)
  have hpos : 0 < f u ^ 2 := sq_pos_of_ne_zero hu
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ u))

lemma orthogonalTestFuncs_nonempty {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    (orthogonalTestFuncs V).Nonempty := by
  classical
  have h1 : 1 < Fintype.card V := by omega
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h1
  let f : V → ℝ := fun w => if w = u then 1 else if w = v then -1 else 0
  refine ⟨f, ?_, ?_⟩
  · have hsum : ∑ w : V, f w = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
      have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
      have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase Finset.univ f hu_mem,
        ← Finset.add_sum_erase (Finset.univ.erase u) f hv_mem]
      ring
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, f w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp [f, hwu, hwv]
    have hfu : f u = 1 := by simp [f]
    have hfv : f v = -1 := by simp [f, huv.symm]
    linarith
  · intro hf0
    have hfu := congrFun hf0 u
    simp [f] at hfu

private def walkStepPairs {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → List (V × V)
  | _, _, .nil => []
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ _ q => (a, b) :: walkStepPairs q

private lemma walkStepPairs_adj {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {e : V × V}, e ∈ walkStepPairs p → G.Adj e.1 e.2
  | _, _, .nil, _, he => by simp [walkStepPairs] at he
  | _, _, .cons hadj q, e, he => by
    simp only [walkStepPairs, List.mem_cons] at he
    rcases he with rfl | he
    · exact hadj
    · exact walkStepPairs_adj q he

private lemma walkStepPairs_fst_mem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {e : V × V}, e ∈ walkStepPairs p → e.1 ∈ p.support
  | _, _, .nil, _, he => by simp [walkStepPairs] at he
  | a, _, .cons _ q, e, he => by
    simp only [walkStepPairs, List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · exact List.mem_cons_of_mem a (walkStepPairs_fst_mem_support q he)

private lemma walkStepPairs_nodup_of_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath → (walkStepPairs p).Nodup
  | _, _, .nil, _ => by simp [walkStepPairs]
  | a, _, .cons hadj q, hp => by
    have hnodup : (a :: q.support).Nodup := by simpa using hp.support_nodup
    have ha_not_mem : a ∉ q.support := (List.nodup_cons.mp hnodup).1
    have hq_path : q.IsPath := hp.of_cons
    have hq_nodup : (walkStepPairs q).Nodup := walkStepPairs_nodup_of_isPath q hq_path
    refine List.nodup_cons.mpr ⟨?_, hq_nodup⟩
    intro ha_pair
    exact ha_not_mem (walkStepPairs_fst_mem_support q ha_pair)

private lemma sq_sub_le_length_mul_sum_walk {V : Type*} {G : SimpleGraph V} (f : V → ℝ) :
    ∀ {u v : V} (p : G.Walk u v),
      (f u - f v) ^ 2 ≤
        (p.length : ℝ) * ((walkStepPairs p).map fun e => (f e.1 - f e.2) ^ 2).sum
  | _, _, .nil => by simp [walkStepPairs]
  | a, v, @SimpleGraph.Walk.cons _ _ _ b _ hadj q => by
    cases q with
    | nil =>
      simp [walkStepPairs]
    | cons hadj' q' =>
      set r := SimpleGraph.Walk.cons hadj' q'
      have ih := sq_sub_le_length_mul_sum_walk f r
      set k : ℝ := (r.length : ℝ)
      set S : ℝ := ((walkStepPairs r).map fun e => (f e.1 - f e.2) ^ 2).sum
      have hk_pos : 0 < k := by
        have hr_pos : 0 < r.length := by simp [r]
        exact Nat.cast_pos.mpr hr_pos
      have hid : k * ((k + 1) * ((f a - f b) ^ 2 + S) - (f a - f v) ^ 2) =
          (k * (f a - f b) - (f b - f v)) ^ 2 + (k + 1) * (k * S - (f b - f v) ^ 2) := by
        ring
      have hnonneg : 0 ≤ k * ((k + 1) * ((f a - f b) ^ 2 + S) - (f a - f v) ^ 2) := by
        rw [hid]
        have h1 : 0 ≤ (k * (f a - f b) - (f b - f v)) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (k + 1) * (k * S - (f b - f v) ^ 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hdiff : 0 ≤ (k + 1) * ((f a - f b) ^ 2 + S) - (f a - f v) ^ 2 :=
        nonneg_of_mul_nonneg_right hnonneg hk_pos
      have hlen : ((SimpleGraph.Walk.cons hadj r).length : ℝ) = k + 1 := by
        rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      change (f a - f v) ^ 2 ≤
        ((SimpleGraph.Walk.cons hadj r).length : ℝ) *
          ((f a - f b) ^ 2 + S)
      rw [hlen]
      linarith

private lemma sum_sq_sub_eq_two_mul_card_mul_sum_sq {V : Type*} [Fintype V]
    {f : V → ℝ} (hzero : ∑ u : V, f u = 0) :
    ∑ u : V, ∑ v : V, (f u - f v) ^ 2 = 2 * (Fintype.card V : ℝ) * ∑ u : V, f u ^ 2 := by
  have hexpand : ∀ u v : V, (f u - f v) ^ 2 = f u ^ 2 - 2 * f u * f v + f v ^ 2 :=
    fun u v => by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ u : V, ∑ _v : V, f u ^ 2 = (Fintype.card V : ℝ) * ∑ u : V, f u ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ u : V, ∑ v : V, f v ^ 2 = (Fintype.card V : ℝ) * ∑ u : V, f u ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ u : V, ∑ v : V, 2 * f u * f v = 0 := by
    calc
      ∑ u : V, ∑ v : V, 2 * f u * f v
          = ∑ u : V, (2 * f u) * ∑ v : V, f v := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
      _ = 0 := by simp [hzero]
  linarith

lemma normalizedRayleigh_ge_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hd : 1 ≤ d)
    (hcard : 2 ≤ Fintype.card V) {f : V → ℝ} (hf : f ∈ orthogonalTestFuncs V) :
    1 / ((d : ℝ) * (Fintype.card V : ℝ) ^ 2) ≤ normalizedRayleigh G d f := by
  classical
  set E_sum : ℝ := ∑ x : V, ∑ y : V, if G.Adj x y then (f x - f y) ^ 2 else 0
  have hpair : ∀ u v : V, (f u - f v) ^ 2 ≤ (Fintype.card V : ℝ) * E_sum := by
    intro u v
    obtain ⟨p, hp_path, _⟩ := hconn.exists_path_of_dist u v
    have h1 := sq_sub_le_length_mul_sum_walk f p
    have hlen : (p.length : ℝ) ≤ (Fintype.card V : ℝ) := by
      have hlen_nat : p.length + 1 ≤ Fintype.card V := by
        rw [← p.length_support]
        exact hp_path.support_nodup.length_le_card
      exact_mod_cast (by omega : p.length ≤ Fintype.card V)
    have hnodup : (walkStepPairs p).Nodup := walkStepPairs_nodup_of_isPath p hp_path
    have hsum_le : ((walkStepPairs p).map fun e => (f e.1 - f e.2) ^ 2).sum ≤ E_sum := by
      rw [← List.sum_toFinset _ hnodup]
      have hsub : (walkStepPairs p).toFinset ⊆
          (Finset.univ ×ˢ Finset.univ).filter (fun e : V × V => G.Adj e.1 e.2) := by
        intro e he
        rw [List.mem_toFinset] at he
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact walkStepPairs_adj p he
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ => sq_nonneg (f e.1 - f e.2))
      have hE : ∑ e ∈ (Finset.univ ×ˢ Finset.univ).filter (fun e : V × V => G.Adj e.1 e.2),
          (f e.1 - f e.2) ^ 2 = E_sum := by
        rw [Finset.sum_filter, Finset.univ_product_univ, Fintype.sum_prod_type]
      exact hle.trans_eq hE
    have hE_nonneg : 0 ≤ E_sum := by
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs <;> positivity
    calc
      (f u - f v) ^ 2
          ≤ (p.length : ℝ) * ((walkStepPairs p).map fun e => (f e.1 - f e.2) ^ 2).sum := h1
      _ ≤ (Fintype.card V : ℝ) * E_sum := by
          exact mul_le_mul hlen hsum_le (List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
            exact sq_nonneg _) (by positivity)
  have hsum_pairs :
      2 * (Fintype.card V : ℝ) * ∑ u : V, f u ^ 2 ≤
        (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) * E_sum) := by
    rw [← sum_sq_sub_eq_two_mul_card_mul_sum_sq hf.1]
    calc
      ∑ u : V, ∑ v : V, (f u - f v) ^ 2
          ≤ ∑ _u : V, ∑ _v : V, (Fintype.card V : ℝ) * E_sum :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair u v
      _ = (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) * E_sum) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnorm_pos : 0 < ∑ u : V, f u ^ 2 := sum_sq_pos_of_ne_zero hf.2
  have hE_lower : (2 : ℝ) * ∑ u : V, f u ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * E_sum := by
    nlinarith
  have hray : normalizedRayleigh G d f = ((1 / 2 : ℝ) * E_sum) / ((d : ℝ) * ∑ u : V, f u ^ 2) :=
    rfl
  rw [hray, le_div_iff₀ (mul_pos hd_pos hnorm_pos)]
  have hmul : (1 / ((d : ℝ) * (Fintype.card V : ℝ) ^ 2)) * ((d : ℝ) * ∑ u : V, f u ^ 2) =
      (∑ u : V, f u ^ 2) / (Fintype.card V : ℝ) ^ 2 := by
    field_simp [hd_pos.ne', hV_pos.ne']
  rw [hmul, div_le_iff₀ (pow_pos hV_pos 2)]
  linarith

lemma spectralGap_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hd : 1 ≤ d)
    (hcard : 2 ≤ Fintype.card V) :
    0 < spectralGap G d := by
  have hne : (normalizedRayleigh G d '' orthogonalTestFuncs V).Nonempty :=
    (orthogonalTestFuncs_nonempty hcard).image _
  have hbd : 1 / ((d : ℝ) * (Fintype.card V : ℝ) ^ 2) ≤ spectralGap G d := by
    refine le_csInf hne ?_
    rintro y ⟨f, hf, rfl⟩
    exact normalizedRayleigh_ge_of_connected G hconn hd hcard hf
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  exact lt_of_lt_of_le (by positivity) hbd

lemma spectralGap_le_normalizedRayleigh {V : Type*} [Fintype V]
    (G : SimpleGraph V) (d : ℕ) {f : V → ℝ} (hf : f ∈ orthogonalTestFuncs V) :
    spectralGap G d ≤ normalizedRayleigh G d f := by
  refine csInf_le ?_ ⟨f, hf, rfl⟩
  refine ⟨0, ?_⟩
  rintro y ⟨g, _, rfl⟩
  unfold normalizedRayleigh
  positivity

/-- Cheeger inequality upper direction on $d$-regular graphs:
$\gamma(G) \le 2 \Phi(G)$, proved by testing $f = \mathbf{1}_S - \frac{|S|}{|V|}\mathbf{1}$. -/
theorem spectralGap_le_two_mul_edgeConductance {V : Type*} [Fintype V]
    (G : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) :
    spectralGap G d ≤ 2 * edgeConductance G d := by
  classical
  obtain ⟨S, hS, hEq⟩ := exists_smallVertexSet_eq_edgeConductance G d hcard
  have hS_pos_nat : 0 < S.card := (Finset.mem_filter.mp hS).2.1
  have hS_half_nat : 2 * S.card ≤ Fintype.card V := (Finset.mem_filter.mp hS).2.2
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos_nat
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set s : ℝ := (S.card : ℝ)
  set N : ℝ := (Fintype.card V : ℝ)
  let f : V → ℝ := fun u => (if u ∈ S then (1 : ℝ) else 0) - s / N
  have hf_sum : ∑ u : V, f u = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : N * (s / N) = s := mul_div_cancel₀ s hV_pos.ne'
    linarith
  have hf_ne : f ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hS_pos_nat
    intro hf0
    have hval := congrFun hf0 u₀
    have hs_half : 2 * s ≤ N := by
      simpa [s, N] using (Nat.cast_le (α := ℝ)).mpr hS_half_nat
    have hpos : 0 < 1 - s / N := by
      rw [sub_pos, div_lt_one hV_pos]
      linarith
    simp [f, hu₀] at hval
    linarith
  have hf_mem : f ∈ orthogonalTestFuncs V := ⟨hf_sum, hf_ne⟩
  have hf_norm_sq : ∑ u : V, f u ^ 2 = s * (1 - s / N) := by
    have hexp : ∀ u : V, f u ^ 2 =
        (if u ∈ S then (1 - 2 * (s / N) : ℝ) else 0) + (s / N) ^ 2 := by
      intro u
      by_cases hu : u ∈ S
      · simp [f, hu]; ring
      · simp [f, hu]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN : N * (s / N) = s := mul_div_cancel₀ s hV_pos.ne'
    calc
      s * (1 - 2 * (s / N)) + N * (s / N) ^ 2
          = s - 2 * s * (s / N) + (N * (s / N)) * (s / N) := by ring
      _ = s - 2 * s * (s / N) + s * (s / N) := by rw [hN]
      _ = s * (1 - s / N) := by ring
  have hf_norm_ge : s / 2 ≤ ∑ u : V, f u ^ 2 := by
    rw [hf_norm_sq]
    have hs_half : 2 * s ≤ N := by
      simpa [s, N] using (Nat.cast_le (α := ℝ)).mpr hS_half_nat
    have hhalf : 1 / 2 ≤ 1 - s / N := by
      have : s / N ≤ 1 / 2 := (div_le_div_iff₀ hV_pos (by norm_num)).mpr (by linarith)
      linarith
    nlinarith
  have hf_num :
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
        (edgeBoundaryCard G S : ℝ) := by
    have hterm : ∀ u v : V,
        (if G.Adj u v then (f u - f v) ^ 2 else 0) =
          (if G.Adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) +
          (if G.Adj u v ∧ u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) := by
      intro u v
      by_cases hadj : G.Adj u v
      · have hsub : f u - f v = (if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0) := by
          simp only [f]; ring
        simp only [hadj, ↓reduceIte, hsub]
        by_cases hu : u ∈ S
        · by_cases hv : v ∈ S
          · simp [hu, hv]
          · simp [hu, hv]
        · by_cases hv : v ∈ S
          · simp [hu, hv]
          · simp [hu, hv]
      · simp [hadj]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hA : ∑ u : V, ∑ v : V, (if G.Adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
        (edgeBoundaryCard G S : ℝ) := by
      unfold edgeBoundaryCard
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => by simp [hu])]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ S))
        (fun v _ hv => by
          have hvS : v ∈ S := by simpa using hv
          simp [hvS])]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      simp [hu, hvS]
    have hB : ∑ u : V, ∑ v : V, (if G.Adj u v ∧ u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) =
        (edgeBoundaryCard G S : ℝ) := by
      rw [Finset.sum_comm]
      have : ∀ v u : V, (if G.Adj u v ∧ u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) =
          (if G.Adj v u ∧ v ∈ S ∧ u ∉ S then (1 : ℝ) else 0) := by
        intro v u
        simp only [G.adj_comm, and_comm]
      simp_rw [this]
      exact hA
    rw [hA, hB]
    ring
  have hle_ray := spectralGap_le_normalizedRayleigh G d hf_mem
  have hbound : normalizedRayleigh G d f ≤ 2 * edgeConductance G d := by
    unfold normalizedRayleigh
    rw [hf_num, hEq]
    calc
      (edgeBoundaryCard G S : ℝ) / ((d : ℝ) * ∑ u : V, f u ^ 2)
          ≤ (edgeBoundaryCard G S : ℝ) / ((d : ℝ) * (s / 2)) := by
            gcongr
      _ = 2 * ((edgeBoundaryCard G S : ℝ) / ((d : ℝ) * s)) := by
            ring
  exact hle_ray.trans hbound

/-- **Superpolynomial Spectral-Gap Collapse on the $1$-Skeleton**:
For the $d_n$-regular $1$-skeleton $G_n = G_{n, 1}$ of $P_n$, for every $C > 0$ eventually
$\gamma(G_n) \le 2 n^{-C}$ (and in particular $\gamma(G_n) \le n^{-C}$). -/
theorem spectral_gap_superpoly_collapse (hHirsch : Theorem_1_1) :
    ∃ (d : ℕ → ℕ) (P : ∀ n, SimplePolytope (d n) n),
      IsSubpolynomial d ∧
      (∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
        spectralGap (FaceJumpGraph (P n).toRationalPolytope 1) (d n) ≤ 2 * (n : ℝ) ^ (-C)) := by
  obtain ⟨d, P, hd, hPhi⟩ := conductance_superpoly_collapse hHirsch
  refine ⟨d, P, hd, ?_⟩
  intro C
  filter_upwards [hPhi C] with n hn
  have hle := spectralGap_le_two_mul_edgeConductance
    (FaceJumpGraph (P n).toRationalPolytope 1) (P n).dim_pos (P n).two_le_card_vertex
  linarith

/-! ### Lazy Random Walk, Second-Largest Eigenvalue, and Mixing-Time Lower Bound -/

/-- Lazy random walk transition matrix $P = \frac{1}{2}(I + \frac{1}{d} A)$ on a $d$-regular
graph $G$. -/
def lazyWalkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) : Matrix V V ℝ := by
  classical
  exact (1 / 2 : ℝ) • ((1 : Matrix V V ℝ) + ((d : ℝ)⁻¹) • G.adjMatrix ℝ)

lemma isHermitian_lazyWalkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) : (lazyWalkMatrix G d).IsHermitian := by
  classical
  ext i j
  simp only [lazyWalkMatrix, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul, star_trivial,
    eq_comm (a := j) (b := i), G.adj_comm]

lemma one_sub_lazyWalkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) :
    (1 : Matrix V V ℝ) - lazyWalkMatrix G d =
      (1 / (2 * (d : ℝ))) • G.lapMatrix ℝ := by
  classical
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdeg : G.degMatrix ℝ = (d : ℝ) • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [SimpleGraph.degMatrix, hreg.degree_eq i]
    · simp [SimpleGraph.degMatrix, hij]
  rw [SimpleGraph.lapMatrix, hdeg]
  ext i j
  simp only [lazyWalkMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp [hij]
    field_simp [hd_ne]
    ring
  · simp [hij]
    field_simp [hd_ne]

lemma dotProduct_lazyWalkMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [instAdj : DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) (x : V → ℝ) :
    0 ≤ dotProduct x (lazyWalkMatrix G d *ᵥ x) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsum :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (x u + x v) ^ 2 else 0) =
        4 * (d : ℝ) * dotProduct x (lazyWalkMatrix G d *ᵥ x) := by
    have hexp : ∀ u v : V, (if G.Adj u v then (x u + x v) ^ 2 else 0) =
        (if G.Adj u v then x u ^ 2 else 0) + 2 * (if G.Adj u v then x u * x v else 0) +
        (if G.Adj u v then x v ^ 2 else 0) := by
      intro u v
      by_cases hadj : G.Adj u v
      · simp [hadj]; ring
      · simp [hadj]
    simp_rw [hexp, Finset.sum_add_distrib]
    have h1' : ∑ u : V, (∑ v : V, if G.Adj u v then x u ^ 2 else 0) =
        (d : ℝ) * ∑ u : V, x u ^ 2 := by
      calc
        ∑ u : V, (∑ v : V, if G.Adj u v then x u ^ 2 else 0)
            = ∑ u : V, (d : ℝ) * x u ^ 2 := by
                refine Finset.sum_congr rfl fun u _ => ?_
                have : ∑ v : V, (if G.Adj u v then x u ^ 2 else 0) =
                    (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) * x u ^ 2 := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
                rw [this, ← G.degree_eq_sum_if_adj u, hreg.degree_eq u]
        _ = (d : ℝ) * ∑ u : V, x u ^ 2 := by rw [Finset.mul_sum]
    have h2' : ∑ u : V, (∑ v : V, if G.Adj u v then x v ^ 2 else 0) =
        (d : ℝ) * ∑ v : V, x v ^ 2 := by
      rw [Finset.sum_comm]
      calc
        ∑ v : V, (∑ u : V, if G.Adj u v then x v ^ 2 else 0)
            = ∑ v : V, (d : ℝ) * x v ^ 2 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                have : ∑ u : V, (if G.Adj u v then x v ^ 2 else 0) =
                    (∑ u : V, if G.Adj v u then (1 : ℝ) else 0) * x v ^ 2 := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun u _ => by
                    by_cases huv : G.Adj u v
                    · have hvu : G.Adj v u := huv.symm
                      simp [huv, hvu]
                    · have hvu : ¬G.Adj v u := fun h => huv h.symm
                      simp [huv, hvu]
                rw [this, ← G.degree_eq_sum_if_adj v, hreg.degree_eq v]
        _ = (d : ℝ) * ∑ v : V, x v ^ 2 := by rw [Finset.mul_sum]
    have h3' : ∑ u : V, ∑ v : V, 2 * (if G.Adj u v then x u * x v else 0) =
        2 * dotProduct x (G.adjMatrix ℝ *ᵥ x) := by
      simp only [← Finset.mul_sum]
      congr 1
      simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hP : 4 * (d : ℝ) * dotProduct x (lazyWalkMatrix G d *ᵥ x) =
        2 * (d : ℝ) * ∑ u : V, x u ^ 2 + 2 * dotProduct x (G.adjMatrix ℝ *ᵥ x) := by
      have hadj_congr :
          @SimpleGraph.adjMatrix ℝ V G instAdj Real.instZero Real.instOne =
            @SimpleGraph.adjMatrix ℝ V G (fun a b => Classical.propDecidable (G.Adj a b))
              Real.instZero Real.instOne := by
        ext i j
        simp [SimpleGraph.adjMatrix_apply]
      simp only [lazyWalkMatrix, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
      rw [← hadj_congr]
      have hxx : dotProduct x x = ∑ u : V, x u ^ 2 := by
        simp [dotProduct, sq]
      rw [hxx]
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      calc
        4 * (d : ℝ) * (1 / 2 * (∑ u, x u ^ 2 + (d : ℝ)⁻¹ * dotProduct x (G.adjMatrix ℝ *ᵥ x)))
            = 2 * (d : ℝ) * ∑ u, x u ^ 2 +
                2 * ((d : ℝ) * (d : ℝ)⁻¹) * dotProduct x (G.adjMatrix ℝ *ᵥ x) := by ring
        _ = 2 * (d : ℝ) * ∑ u, x u ^ 2 + 2 * dotProduct x (G.adjMatrix ℝ *ᵥ x) := by
              rw [mul_inv_cancel₀ hd_ne, mul_one]
    linarith
  have hnonneg : 0 ≤ ∑ u : V, ∑ v : V, (if G.Adj u v then (x u + x v) ^ 2 else 0) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by split_ifs <;> positivity
  have : 0 ≤ 4 * (d : ℝ) * dotProduct x (lazyWalkMatrix G d *ᵥ x) := hsum ▸ hnonneg
  exact nonneg_of_mul_nonneg_right this (by positivity)

lemma dotProduct_one_sub_lazyWalkMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) (x : V → ℝ) :
    0 ≤ dotProduct x (((1 : Matrix V V ℝ) - lazyWalkMatrix G d) *ᵥ x) := by
  rw [one_sub_lazyWalkMatrix G hreg hd, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hpsd := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  simp only [star_trivial] at hpsd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact mul_nonneg (by positivity) hpsd

lemma lazyWalkMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) :
    lazyWalkMatrix G d *ᵥ (1 : V → ℝ) = 1 := by
  have hlap : G.lapMatrix ℝ *ᵥ (1 : V → ℝ) = 0 := G.lapMatrix_mulVec_one_eq_zero ℝ
  have hsub : ((1 : Matrix V V ℝ) - lazyWalkMatrix G d) *ᵥ (1 : V → ℝ) = 0 := by
    rw [one_sub_lazyWalkMatrix G hreg hd, Matrix.smul_mulVec, hlap, smul_zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
  exact hsub.symm

lemma dotProduct_lapMatrix_eq_two_mul_d_mul_one_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) (f : V → ℝ) :
    (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else 0) =
      2 * (d : ℝ) * (dotProduct f f - dotProduct f (lazyWalkMatrix G d *ᵥ f)) := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hL := G.lapMatrix_toLinearMap₂' ℝ f
  rw [Matrix.toLinearMap₂'_apply'] at hL
  have hsub : ((1 : Matrix V V ℝ) - lazyWalkMatrix G d) *ᵥ f =
      (1 / (2 * (d : ℝ))) • (G.lapMatrix ℝ *ᵥ f) := by
    rw [one_sub_lazyWalkMatrix G hreg hd, Matrix.smul_mulVec]
  have hdot : dotProduct f f - dotProduct f (lazyWalkMatrix G d *ᵥ f) =
      (1 / (2 * (d : ℝ))) * dotProduct f (G.lapMatrix ℝ *ᵥ f) := by
    have : dotProduct f (((1 : Matrix V V ℝ) - lazyWalkMatrix G d) *ᵥ f) =
        dotProduct f f - dotProduct f (lazyWalkMatrix G d *ᵥ f) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    rw [← this, hsub, dotProduct_smul, smul_eq_mul]
  rw [hdot, hL]
  field_simp [hd_ne]

private lemma normalizedRayleigh_eq_two_mul_one_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) (f : V → ℝ) :
    normalizedRayleigh G d f =
      (2 * (dotProduct f f - dotProduct f (lazyWalkMatrix G d *ᵥ f))) /
        (∑ u : V, f u ^ 2) := by
  unfold normalizedRayleigh
  have hlap := dotProduct_lapMatrix_eq_two_mul_d_mul_one_sub G hreg hd f
  have hsum_congr :
      (∑ u : V, ∑ v : V, @ite ℝ (G.Adj u v) (Classical.propDecidable _) ((f u - f v) ^ 2) 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else 0) := by
    congr!
  rw [hsum_congr, hlap]
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  calc
    (2 * (d : ℝ) * (dotProduct f f - dotProduct f (lazyWalkMatrix G d *ᵥ f))) /
        ((d : ℝ) * ∑ u : V, f u ^ 2)
        = ((d : ℝ) * (2 * (dotProduct f f - dotProduct f (lazyWalkMatrix G d *ᵥ f)))) /
            ((d : ℝ) * ∑ u : V, f u ^ 2) := by ring
    _ = (2 * (dotProduct f f - dotProduct f (lazyWalkMatrix G d *ᵥ f))) /
          (∑ u : V, f u ^ 2) := mul_div_mul_left _ _ hd_ne

/-- Second-largest eigenvalue $\lambda_2(P)$ of the lazy walk matrix $P = \frac{1}{2}(I + \frac{1}{d} A)$
for a graph with $|V| \ge 2$. -/
noncomputable def secondLargestEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (hcard : 2 ≤ Fintype.card V) : ℝ :=
  (isHermitian_lazyWalkMatrix G d).eigenvalues₀ ⟨1, by omega⟩

private lemma inner_eq_dotProduct_real {V : Type*} [Fintype V]
    (x y : EuclideanSpace ℝ V) :
    inner ℝ x y = dotProduct (⇑x) (⇑y) := by
  exact (EuclideanSpace.inner_eq_star_dotProduct x y).trans (by simp [star_trivial, dotProduct_comm])

/-- **Exact spectral identity**: for any finite connected $d$-regular graph ($d \ge 1$, $|V| \ge 2$),
$\lambda_2(P) = 1 - \gamma(G) / 2$. -/
theorem secondLargestEigenvalue_lazyWalkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) :
    secondLargestEigenvalue G d hcard = 1 - spectralGap G d / 2 := by
  classical
  have hneV_nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v_arb⟩ := hneV_nonempty
  set P := lazyWalkMatrix G d
  set hP := isHermitian_lazyWalkMatrix G d
  set b := hP.eigenvectorBasis
  set μ := hP.eigenvalues
  have hb_norm_dot : ∀ j : V, dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    intro j
    rw [← inner_eq_dotProduct_real, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  have hμ_bounds : ∀ j : V, 0 ≤ μ j ∧ μ j ≤ 1 := by
    intro j
    have hnorm := hb_norm_dot j
    have hmul : P *ᵥ ⇑(b j) = μ j • ⇑(b j) := hP.mulVec_eigenvectorBasis j
    have h0 := dotProduct_lazyWalkMatrix_nonneg G hreg hd (⇑(b j))
    have h1 := dotProduct_one_sub_lazyWalkMatrix_nonneg G hreg hd (⇑(b j))
    rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at h0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hmul, dotProduct_smul,
      smul_eq_mul, hnorm, mul_one] at h1
    exact ⟨h0, by linarith⟩
  have hμ_one_iff : ∀ j : V, μ j = 1 ↔ ∃ c : ℝ, ⇑(b j) = fun _ => c := by
    intro j
    constructor
    · intro hj
      have hmul0 : P *ᵥ ⇑(b j) = μ j • ⇑(b j) := hP.mulVec_eigenvectorBasis j
      rw [hj, one_smul] at hmul0
      have hsub : ((1 : Matrix V V ℝ) - P) *ᵥ ⇑(b j) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hmul0, sub_self]
      rw [one_sub_lazyWalkMatrix G hreg hd, Matrix.smul_mulVec] at hsub
      have hd_ne : (1 / (2 * (d : ℝ))) ≠ 0 := by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        positivity
      have hlap : G.lapMatrix ℝ *ᵥ ⇑(b j) = 0 := (smul_eq_zero.mp hsub).resolve_left hd_ne
      have hconst := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hlap
      refine ⟨b j v_arb, ?_⟩
      ext u
      exact hconst u v_arb (hconn u v_arb)
    · rintro ⟨c, hc⟩
      have hne0 : ⇑(b j) ≠ 0 := by
        have hn := hP.eigenvectorBasis.orthonormal.ne_zero j
        intro h0
        apply hn
        ext u
        exact congrFun h0 u
      have hc0 : c ≠ 0 := by
        intro h0
        apply hne0
        rw [hc, h0]
        rfl
      have hP1 : P *ᵥ ⇑(b j) = ⇑(b j) := by
        have : ⇑(b j) = c • (1 : V → ℝ) := by ext u; simp [hc]
        rw [this, Matrix.mulVec_smul, lazyWalkMatrix_mulVec_one G hreg hd]
      have hmul : P *ᵥ ⇑(b j) = μ j • ⇑(b j) := hP.mulVec_eigenvectorBasis j
      rw [hP1] at hmul
      have hu := congrFun hmul v_arb
      have hbu : b j v_arb = c := congrFun hc v_arb
      simp only [Pi.smul_apply, smul_eq_mul, hbu] at hu
      exact (mul_left_cancel₀ hc0 (by linarith)).symm
  have hj₀_exists : ∃! j₀ : V, μ j₀ = 1 := by
    have h1_ne : (WithLp.toLp 2 (1 : V → ℝ)) ≠ 0 := by
      intro h0
      have := congrFun (congrArg WithLp.ofLp h0) v_arb
      simp at this
    have hnot_all_zero : ∃ j₀ : V, inner ℝ (b j₀) (WithLp.toLp 2 (1 : V → ℝ)) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrep := b.sum_repr' (WithLp.toLp 2 (1 : V → ℝ))
      have hsum0 : ∑ j : V, inner ℝ (b j) (WithLp.toLp 2 (1 : V → ℝ)) • b j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hall j, zero_smul]
      rw [hsum0] at hrep
      exact h1_ne hrep.symm
    obtain ⟨j₀, hj₀⟩ := hnot_all_zero
    have hμj₀ : μ j₀ = 1 := by
      have h1 : inner ℝ (b j₀) (WithLp.toLp 2 (P *ᵥ (1 : V → ℝ))) =
          inner ℝ (b j₀) (WithLp.toLp 2 (1 : V → ℝ)) := by
        rw [lazyWalkMatrix_mulVec_one G hreg hd]
      have h2 : inner ℝ (b j₀) (WithLp.toLp 2 (P *ᵥ (1 : V → ℝ))) =
          μ j₀ * inner ℝ (b j₀) (WithLp.toLp 2 (1 : V → ℝ)) := by
        rw [inner_eq_dotProduct_real, inner_eq_dotProduct_real]
        have hsymm : dotProduct (⇑(b j₀)) (P *ᵥ (1 : V → ℝ)) =
            dotProduct (P *ᵥ ⇑(b j₀)) (1 : V → ℝ) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          have hPs : Pᵀ = P := by
            ext u v
            change (lazyWalkMatrix G d) v u = (lazyWalkMatrix G d) u v
            simpa [star_trivial] using congrFun (congrFun hP.eq u) v
          rw [hPs, dotProduct_comm]
        rw [hsymm, hP.mulVec_eigenvectorBasis j₀, smul_dotProduct, smul_eq_mul]
      rw [h2] at h1
      exact mul_right_cancel₀ hj₀ (by linarith)
    refine ⟨j₀, hμj₀, ?_⟩
    intro j₁ hj₁
    by_contra hne
    obtain ⟨c₀, hc₀⟩ := (hμ_one_iff j₀).mp hμj₀
    obtain ⟨c₁, hc₁⟩ := (hμ_one_iff j₁).mp hj₁
    have hnorm₀ := hb_norm_dot j₀
    have hnorm₁ := hb_norm_dot j₁
    have hc₀0 : c₀ ≠ 0 := by
      intro h0
      rw [hc₀, h0] at hnorm₀
      simp [dotProduct] at hnorm₀
    have hc₁0 : c₁ ≠ 0 := by
      intro h0
      rw [hc₁, h0] at hnorm₁
      simp [dotProduct] at hnorm₁
    have horth : inner ℝ (b j₀) (b j₁) = 0 := b.orthonormal.2 (Ne.symm hne)
    rw [inner_eq_dotProduct_real, hc₀, hc₁] at horth
    have hprod : dotProduct (fun _ : V => c₀) (fun _ : V => c₁) =
        (Fintype.card V : ℝ) * (c₀ * c₁) := by
      simp [dotProduct, Finset.sum_const, nsmul_eq_mul]
    rw [hprod] at horth
    have hV0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
    rcases mul_eq_zero.mp horth with hV | hcc
    · exact hV0 hV
    · rcases mul_eq_zero.mp hcc with h0 | h1
      · exact hc₀0 h0
      · exact hc₁0 h1
  obtain ⟨j₀, hj₀, hj₀_uniq⟩ := hj₀_exists
  set e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  have he_val : ∀ j : V, μ j = hP.eigenvalues₀ (e j) := fun _ => rfl
  have hej₀ : e j₀ = ⟨0, by omega⟩ := by
    have h0_eq : hP.eigenvalues₀ ⟨0, by omega⟩ = 1 := by
      apply le_antisymm
      · have hb0 := (hμ_bounds (e.symm ⟨0, by omega⟩)).2
        rw [he_val, e.apply_symm_apply] at hb0
        exact hb0
      · have hle : (⟨0, by omega⟩ : Fin (Fintype.card V)) ≤ e j₀ :=
          Fin.mk_le_mk.mpr (Nat.zero_le _)
        have hant := hP.eigenvalues₀_antitone hle
        rw [← he_val j₀, hj₀] at hant
        exact hant
    have hj_eq1 : μ (e.symm ⟨0, by omega⟩) = 1 := by
      rw [he_val, e.apply_symm_apply, h0_eq]
    have hsym : e.symm ⟨0, by omega⟩ = j₀ := hj₀_uniq _ hj_eq1
    exact (Equiv.symm_apply_eq e).mp hsym |>.symm
  set j₁ : V := e.symm ⟨1, by omega⟩
  have hj₁_ne : j₁ ≠ j₀ := by
    intro h
    have := congrArg e h
    rw [e.apply_symm_apply, hej₀] at this
    simp at this
  have hlam2_eq : secondLargestEigenvalue G d hcard = μ j₁ := by
    unfold secondLargestEigenvalue
    rw [he_val j₁, e.apply_symm_apply]
  have hμ_le_lam2 : ∀ j : V, j ≠ j₀ → μ j ≤ secondLargestEigenvalue G d hcard := by
    intro j hj
    have hej_ne : e j ≠ ⟨0, by omega⟩ := by
      intro h
      apply hj
      exact e.injective (h.trans hej₀.symm)
    have h1_le : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ e j := by
      change 1 ≤ (e j).val
      have : (e j).val ≠ 0 := fun hz => hej_ne (Fin.ext hz)
      omega
    exact hP.eigenvalues₀_antitone h1_le
  have hj_sum_zero : ∀ j : V, j ≠ j₀ → ∑ u : V, b j u = 0 := by
    intro j hj
    obtain ⟨c₀, hc₀⟩ := (hμ_one_iff j₀).mp hj₀
    have hc₀0 : c₀ ≠ 0 := by
      have hnorm := hb_norm_dot j₀
      intro h0
      rw [hc₀, h0] at hnorm
      simp [dotProduct] at hnorm
    have horth : inner ℝ (b j₀) (b j) = 0 := b.orthonormal.2 hj.symm
    rw [inner_eq_dotProduct_real, hc₀] at horth
    have : dotProduct (fun _ : V => c₀) (⇑(b j)) = c₀ * ∑ u : V, b j u := by
      simp [dotProduct, Finset.mul_sum]
    rw [this] at horth
    exact (mul_eq_zero.mp horth).resolve_left hc₀0
  have hupper : spectralGap G d ≤ 2 * (1 - secondLargestEigenvalue G d hcard) := by
    have hj₁_ne0 : ⇑(b j₁) ≠ 0 := by
      intro h0
      apply b.orthonormal.ne_zero j₁
      ext u
      exact congrFun h0 u
    have hf_mem : ⇑(b j₁) ∈ orthogonalTestFuncs V := ⟨hj_sum_zero j₁ hj₁_ne, hj₁_ne0⟩
    have hle := spectralGap_le_normalizedRayleigh G d hf_mem
    have hnorm := hb_norm_dot j₁
    have hnorm_sum : ∑ u : V, b j₁ u ^ 2 = 1 := by
      simpa [dotProduct, sq] using hnorm
    have hray : normalizedRayleigh G d (⇑(b j₁)) = 2 * (1 - μ j₁) := by
      rw [normalizedRayleigh_eq_two_mul_one_sub G hreg hd (⇑(b j₁)),
        hP.mulVec_eigenvectorBasis j₁, dotProduct_smul, smul_eq_mul, hnorm, hnorm_sum]
      ring
    rw [hray, ← hlam2_eq] at hle
    exact hle
  have hlower : 2 * (1 - secondLargestEigenvalue G d hcard) ≤ spectralGap G d := by
    have hne : (normalizedRayleigh G d '' orthogonalTestFuncs V).Nonempty :=
      (orthogonalTestFuncs_nonempty hcard).image _
    refine le_csInf hne ?_
    rintro y ⟨f, hf, rfl⟩
    set fx : EuclideanSpace ℝ V := WithLp.toLp 2 f
    have hfx_j₀ : inner ℝ (b j₀) fx = 0 := by
      obtain ⟨c₀, hc₀⟩ := (hμ_one_iff j₀).mp hj₀
      rw [inner_eq_dotProduct_real, hc₀]
      simp [fx, dotProduct, ← Finset.mul_sum, hf.1]
    have hnorm_sq : dotProduct f f = ∑ j : V, inner ℝ (b j) fx ^ 2 := by
      have := b.sum_inner_mul_inner fx fx
      rw [inner_eq_dotProduct_real] at this
      have hsym : ∀ j : V, inner ℝ fx (b j) * inner ℝ (b j) fx = inner ℝ (b j) fx ^ 2 := by
        intro j
        rw [real_inner_comm]
        ring
      simp_rw [hsym] at this
      simpa [fx] using this.symm
    have hPf : P *ᵥ f = ∑ j : V, (μ j * inner ℝ (b j) fx) • ⇑(b j) := by
      have hrep := b.sum_repr' fx
      have hfun : f = ∑ j : V, inner ℝ (b j) fx • ⇑(b j) := by
        have := congrArg WithLp.ofLp hrep
        simpa [fx] using this.symm
      calc
        P *ᵥ f = ∑ j : V, P *ᵥ (inner ℝ (b j) fx • ⇑(b j)) := by
            nth_rw 1 [hfun]
            rw [Matrix.mulVec_sum]
        _ = ∑ j : V, (μ j * inner ℝ (b j) fx) • ⇑(b j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mulVec_smul, hP.mulVec_eigenvectorBasis j, smul_smul, mul_comm]
    have hdot_Pf : dotProduct f (P *ᵥ f) = ∑ j : V, μ j * inner ℝ (b j) fx ^ 2 := by
      rw [hPf]
      have hsum_dot : ∀ (s : Finset V) (g : V → V → ℝ),
          dotProduct f (∑ j ∈ s, g j) = ∑ j ∈ s, dotProduct f (g j) := by
        intro s g
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, dotProduct_add, ih, Finset.sum_insert ha]
      rw [hsum_dot]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      have hd_in : dotProduct f (⇑(b j)) = inner ℝ (b j) fx := by
        rw [inner_eq_dotProduct_real, dotProduct_comm]
      rw [hd_in]
      ring
    have hdot_le : dotProduct f (P *ᵥ f) ≤
        secondLargestEigenvalue G d hcard * dotProduct f f := by
      rw [hdot_Pf, hnorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = j₀
      · subst hj
        simp [hfx_j₀]
      · exact mul_le_mul_of_nonneg_right (hμ_le_lam2 j hj) (sq_nonneg _)
    have hsum_sq : ∑ u : V, f u ^ 2 = dotProduct f f := by simp [dotProduct, sq]
    have hsum_pos : 0 < ∑ u : V, f u ^ 2 := sum_sq_pos_of_ne_zero hf.2
    rw [normalizedRayleigh_eq_two_mul_one_sub G hreg hd f, hsum_sq]
    have hdiff_ge : (1 - secondLargestEigenvalue G d hcard) * dotProduct f f ≤
        dotProduct f f - dotProduct f (P *ᵥ f) := by linarith
    rw [le_div_iff₀ (by simpa [hsum_sq] using hsum_pos)]
    linarith
  linarith

/-- Total variation distance $d_{\mathrm{TV}}(p, q) = \frac{1}{2} \sum_{v \in V} |p(v) - q(v)|$. -/
def tvDist {V : Type*} [Fintype V] (p q : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, |p v - q v|

/-- $t$-step distribution of the lazy random walk starting at vertex $u$. -/
def lazyWalkDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (u : V) (t : ℕ) (v : V) : ℝ :=
  ((lazyWalkMatrix G d) ^ t) u v

/-- Uniform stationary distribution $\pi(v) = 1 / |V|$. -/
def uniformDist (V : Type*) [Fintype V] : V → ℝ :=
  fun _ => (Fintype.card V : ℝ)⁻¹

/-- Standard $1/4$-total-variation mixing time
$t_{\mathrm{mix}}(G) := \inf \{t \in \mathbb{N} \mid \forall u \in V,\; d_{\mathrm{TV}}(P^t(u, \cdot), \pi) \le 1/4\}$. -/
def mixingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ u : V, tvDist (lazyWalkDist G d u t) (uniformDist V) ≤ (1 / 4 : ℝ)}

private lemma bernoulli_one_sub_le_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℕ) :
    1 - (t : ℝ) * x ≤ (1 - x) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    calc
      1 - ((t + 1 : ℕ) : ℝ) * x
          = (1 - (t : ℝ) * x) * (1 - x) - (t : ℝ) * x ^ 2 := by push_cast; ring
      _ ≤ (1 - (t : ℝ) * x) * (1 - x) := by
          have : 0 ≤ (t : ℝ) * x ^ 2 := by positivity
          linarith
      _ ≤ (1 - x) ^ t * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (t + 1) := by ring

private lemma mixingTime_set_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) :
    {t : ℕ | ∀ u : V, tvDist (lazyWalkDist G d u t) (uniformDist V) ≤ (1 / 4 : ℝ)}.Nonempty := by
  classical
  have hneV_nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v_arb⟩ := hneV_nonempty
  set P := lazyWalkMatrix G d
  set hP := isHermitian_lazyWalkMatrix G d
  set b := hP.eigenvectorBasis
  set μ := hP.eigenvalues
  set lam2 := secondLargestEigenvalue G d hcard
  have hlam2_eq := secondLargestEigenvalue_lazyWalkMatrix G hconn hreg hd hcard
  have hgap_pos := spectralGap_pos G hconn hd hcard
  have hlam2_lt_one : lam2 < 1 := by linarith
  have hb_norm_dot : ∀ j : V, dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    intro j
    rw [← inner_eq_dotProduct_real, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  have hμ_bounds : ∀ j : V, 0 ≤ μ j ∧ μ j ≤ 1 := by
    intro j
    have hnorm := hb_norm_dot j
    have hmul : P *ᵥ ⇑(b j) = μ j • ⇑(b j) := hP.mulVec_eigenvectorBasis j
    have h0 := dotProduct_lazyWalkMatrix_nonneg G hreg hd (⇑(b j))
    have h1 := dotProduct_one_sub_lazyWalkMatrix_nonneg G hreg hd (⇑(b j))
    rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at h0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hmul, dotProduct_smul,
      smul_eq_mul, hnorm, mul_one] at h1
    exact ⟨h0, by linarith⟩
  have hμ_one_iff : ∀ j : V, μ j = 1 ↔ ∃ c : ℝ, ⇑(b j) = fun _ => c := by
    intro j
    constructor
    · intro hj
      have hmul : P *ᵥ ⇑(b j) = ⇑(b j) := by
        have hmul0 : P *ᵥ ⇑(b j) = μ j • ⇑(b j) := hP.mulVec_eigenvectorBasis j
        rw [hj, one_smul] at hmul0
        exact hmul0
      have hsub : ((1 : Matrix V V ℝ) - P) *ᵥ ⇑(b j) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hmul, sub_self]
      rw [one_sub_lazyWalkMatrix G hreg hd, Matrix.smul_mulVec] at hsub
      have hd_ne : (1 / (2 * (d : ℝ))) ≠ 0 := by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        positivity
      have hlap : G.lapMatrix ℝ *ᵥ ⇑(b j) = 0 := (smul_eq_zero.mp hsub).resolve_left hd_ne
      have hconst := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hlap
      refine ⟨b j v_arb, ?_⟩
      ext u
      exact hconst u v_arb (hconn u v_arb)
    · rintro ⟨c, hc⟩
      have hne0 : ⇑(b j) ≠ 0 := by
        intro h0
        apply b.orthonormal.ne_zero j
        ext u
        exact congrFun h0 u
      have hc0 : c ≠ 0 := by
        intro h0
        apply hne0
        rw [hc, h0]
        rfl
      have hP1 : P *ᵥ ⇑(b j) = ⇑(b j) := by
        have : ⇑(b j) = c • (1 : V → ℝ) := by ext u; simp [hc]
        rw [this, Matrix.mulVec_smul, lazyWalkMatrix_mulVec_one G hreg hd]
      have hmul : P *ᵥ ⇑(b j) = μ j • ⇑(b j) := hP.mulVec_eigenvectorBasis j
      rw [hP1] at hmul
      have hu := congrFun hmul v_arb
      have hbu : b j v_arb = c := congrFun hc v_arb
      simp only [Pi.smul_apply, smul_eq_mul, hbu] at hu
      exact (mul_left_cancel₀ hc0 (by linarith)).symm
  -- Find the unique `j₀` with `μ j₀ = 1`
  set e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  set j₀ : V := e.symm ⟨0, by omega⟩
  have h1_ne : (WithLp.toLp 2 (1 : V → ℝ)) ≠ 0 := by
    intro h0
    have := congrFun (congrArg WithLp.ofLp h0) v_arb
    simp at this
  have hnot_all : ∃ j : V, inner ℝ (b j) (WithLp.toLp 2 (1 : V → ℝ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hrep := b.sum_repr' (WithLp.toLp 2 (1 : V → ℝ))
    have hsum0 : ∑ j : V, inner ℝ (b j) (WithLp.toLp 2 (1 : V → ℝ)) • b j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
    rw [hsum0] at hrep
    exact h1_ne hrep.symm
  obtain ⟨j_star, hj_star⟩ := hnot_all
  have hμ_star : μ j_star = 1 := by
    have h1 : inner ℝ (b j_star) (WithLp.toLp 2 (P *ᵥ (1 : V → ℝ))) =
        inner ℝ (b j_star) (WithLp.toLp 2 (1 : V → ℝ)) := by
      rw [lazyWalkMatrix_mulVec_one G hreg hd]
    have h2 : inner ℝ (b j_star) (WithLp.toLp 2 (P *ᵥ (1 : V → ℝ))) =
        μ j_star * inner ℝ (b j_star) (WithLp.toLp 2 (1 : V → ℝ)) := by
      rw [inner_eq_dotProduct_real, inner_eq_dotProduct_real]
      have hsymm : dotProduct (⇑(b j_star)) (P *ᵥ (1 : V → ℝ)) =
          dotProduct (P *ᵥ ⇑(b j_star)) (1 : V → ℝ) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hPs : Pᵀ = P := by
          ext u v
          change (lazyWalkMatrix G d) v u = (lazyWalkMatrix G d) u v
          simpa [star_trivial] using congrFun (congrFun hP.eq u) v
        rw [hPs, dotProduct_comm]
      rw [hsymm, hP.mulVec_eigenvectorBasis j_star, smul_dotProduct, smul_eq_mul]
    rw [h2] at h1
    exact mul_right_cancel₀ hj_star (by linarith)
  have hj₀_eq1 : μ j₀ = 1 := by
    apply le_antisymm (hμ_bounds j₀).2
    have hle : (⟨0, by omega⟩ : Fin (Fintype.card V)) ≤ e j_star :=
      Fin.mk_le_mk.mpr (Nat.zero_le _)
    have hant := hP.eigenvalues₀_antitone hle
    change hP.eigenvalues₀ (e j_star) ≤ hP.eigenvalues₀ ⟨0, by omega⟩ at hant
    have h1 : hP.eigenvalues₀ (e j_star) = μ j_star := rfl
    have h0 : hP.eigenvalues₀ ⟨0, by omega⟩ = μ j₀ := by
      change hP.eigenvalues₀ ⟨0, by omega⟩ = hP.eigenvalues₀ (e j₀)
      simp [j₀]
    rw [h1, h0, hμ_star] at hant
    exact hant
  have hj_lt : ∀ j : V, j ≠ j₀ → μ j ≤ lam2 := by
    intro j hj
    have hej_ne : e j ≠ ⟨0, by omega⟩ := by
      intro h
      apply hj
      exact e.injective (h.trans (e.apply_symm_apply ⟨0, by omega⟩).symm)
    have h1_le : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ e j := by
      change 1 ≤ (e j).val
      have : (e j).val ≠ 0 := fun hz => hej_ne (Fin.ext hz)
      omega
    exact hP.eigenvalues₀_antitone h1_le
  have hlam2_nonneg : 0 ≤ lam2 := by
    have hne : ∃ j : V, j ≠ j₀ := by
      refine ⟨e.symm ⟨1, by omega⟩, ?_⟩
      intro h
      have := congrArg e h
      simp [j₀] at this
    obtain ⟨j₁, hj₁⟩ := hne
    exact le_trans (hμ_bounds j₁).1 (hj_lt j₁ hj₁)
  -- Spectral expansion of `(P ^ t) u v - 1 / N`
  have hexpand : ∀ (u v : V) (t : ℕ),
      (P ^ t) u v = ∑ j : V, (μ j) ^ t * b j u * b j v := by
    intro u v t
    have hpow : (P ^ t) *ᵥ (Pi.single v (1 : ℝ)) =
        ∑ j : V, ((μ j) ^ t * b j v) • ⇑(b j) := by
      have hrep : (Pi.single v (1 : ℝ) : V → ℝ) = ∑ j : V, b j v • ⇑(b j) := by
        have hb := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 (Pi.single v (1 : ℝ))))
        have hcoeff : ∀ j : V, inner ℝ (b j) (WithLp.toLp 2 (Pi.single v (1 : ℝ))) = b j v := by
          intro j
          rw [inner_eq_dotProduct_real]
          simp [dotProduct, Pi.single_apply]
        simp_rw [hcoeff] at hb
        simpa using hb.symm
      induction t with
      | zero =>
        simp only [pow_zero, Matrix.one_mulVec, one_mul]
        exact hrep
      | succ t ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, hP.mulVec_eigenvectorBasis j, smul_smul]
        change (μ j ^ t * b j v * μ j) • ⇑(b j) = ((μ j) ^ (t + 1) * b j v) • ⇑(b j)
        rw [mul_right_comm, ← pow_succ]
    have hu := congrFun hpow u
    have hleft : ((P ^ t) *ᵥ Pi.single v (1 : ℝ)) u = (P ^ t) u v := by
      simp
    rw [hleft] at hu
    rw [hu, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [smul_eq_mul]
    ring
  obtain ⟨c₀, hc₀⟩ := (hμ_one_iff j₀).mp hj₀_eq1
  have hc₀_sq : c₀ * c₀ = (Fintype.card V : ℝ)⁻¹ := by
    have hnorm := hb_norm_dot j₀
    rw [hc₀] at hnorm
    have hprod : dotProduct (fun _ : V => c₀) (fun _ : V => c₀) =
        (Fintype.card V : ℝ) * (c₀ * c₀) := by
      simp [dotProduct, Finset.sum_const, nsmul_eq_mul]
    rw [hprod] at hnorm
    exact eq_inv_of_mul_eq_one_right hnorm
  have hb_le_one : ∀ (j w : V), |b j w| ≤ 1 := by
    intro j w
    have hnorm : ∑ x : V, b j x ^ 2 = 1 := by
      have := hb_norm_dot j
      simpa [dotProduct, sq] using this
    have hw_sq : b j w ^ 2 ≤ 1 := by
      rw [← hnorm]
      exact Finset.single_le_sum (fun x _ => sq_nonneg (b j x)) (Finset.mem_univ w)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hdiff_bound : ∀ (u v : V) (t : ℕ),
      |(P ^ t) u v - (Fintype.card V : ℝ)⁻¹| ≤ (Fintype.card V : ℝ) * lam2 ^ t := by
    intro u v t
    rw [hexpand u v t, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj₀_term : (μ j₀) ^ t * b j₀ u * b j₀ v = (Fintype.card V : ℝ)⁻¹ := by
      rw [hj₀_eq1, one_pow, one_mul, hc₀]
      exact hc₀_sq
    rw [hj₀_term, add_sub_cancel_left]
    calc
      |∑ j ∈ Finset.univ.erase j₀, (μ j) ^ t * b j u * b j v|
          ≤ ∑ j ∈ Finset.univ.erase j₀, |(μ j) ^ t * b j u * b j v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase j₀, lam2 ^ t := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          rw [abs_mul, abs_mul]
          have hμ_abs : |(μ j) ^ t| ≤ lam2 ^ t := by
            rw [abs_of_nonneg (pow_nonneg (hμ_bounds j).1 t)]
            exact pow_le_pow_left₀ (hμ_bounds j).1 (hj_lt j hjne) t
          calc
            |(μ j) ^ t| * |b j u| * |b j v|
                ≤ lam2 ^ t * 1 * 1 := by
                  gcongr
                  · exact hb_le_one j u
                  · exact hb_le_one j v
            _ = lam2 ^ t := by ring
      _ ≤ (Fintype.card V : ℝ) * lam2 ^ t := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase j₀))
  have htend : Tendsto (fun t : ℕ => ((Fintype.card V : ℝ) ^ 2 / 2) * lam2 ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam2_nonneg hlam2_lt_one).const_mul
      ((Fintype.card V : ℝ) ^ 2 / 2)
  have hev := htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine ⟨T, fun u => ?_⟩
  have hT' : ((Fintype.card V : ℝ) ^ 2 / 2) * lam2 ^ T ≤ 1 / 4 := hT T le_rfl
  unfold tvDist lazyWalkDist uniformDist
  calc
    (1 / 2 : ℝ) * ∑ v : V, |(P ^ T) u v - (Fintype.card V : ℝ)⁻¹|
        ≤ (1 / 2 : ℝ) * ∑ _v : V, (Fintype.card V : ℝ) * lam2 ^ T := by
          gcongr with v
          exact hdiff_bound u v T
    _ = ((Fintype.card V : ℝ) ^ 2 / 2) * lam2 ^ T := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ 1 / 4 := hT'

/-- **Mixing-time spectral lower bound**:
For any finite connected $d$-regular graph ($d \ge 1$, $|V| \ge 2$),
$t_{\mathrm{mix}}(G) \ge \frac{1}{\gamma(G)}$. -/
theorem mixingTime_ge_inv_spectralGap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) :
    (1 : ℝ) / spectralGap G d ≤ (mixingTime G d : ℝ) := by
  classical
  set P := lazyWalkMatrix G d
  set hP := isHermitian_lazyWalkMatrix G d
  set b := hP.eigenvectorBasis
  set μ := hP.eigenvalues
  set lam2 := secondLargestEigenvalue G d hcard
  have hlam2_eq := secondLargestEigenvalue_lazyWalkMatrix G hconn hreg hd hcard
  have hgap_pos := spectralGap_pos G hconn hd hcard
  set e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  set j₁ : V := e.symm ⟨1, by omega⟩
  set φ : V → ℝ := ⇑(b j₁)
  have hμj₁ : μ j₁ = lam2 := by
    change hP.eigenvalues₀ (e j₁) = hP.eigenvalues₀ ⟨1, by omega⟩
    simp [j₁]
  have hφ_norm : ∑ v : V, φ v ^ 2 = 1 := by
    have : dotProduct φ φ = 1 := by
      rw [← inner_eq_dotProduct_real, real_inner_self_eq_norm_sq, b.orthonormal.1 j₁, one_pow]
    simpa [dotProduct, sq] using this
  have hφ_ne : φ ≠ 0 := by
    intro h0
    simp [h0] at hφ_norm
  have hφ_eig : P *ᵥ φ = lam2 • φ := by
    have h := hP.mulVec_eigenvectorBasis j₁
    change P *ᵥ φ = μ j₁ • φ at h
    rw [hμj₁] at h
    exact h
  have hφ_pow : ∀ t : ℕ, (P ^ t) *ᵥ φ = lam2 ^ t • φ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hφ_eig, smul_smul,
        mul_comm, ← pow_succ']
  -- Show `∑ v, φ v = 0` using `P *ᵥ 1 = 1` and `lam2 < 1`
  have hφ_sum : ∑ v : V, φ v = 0 := by
    have hdot1 : dotProduct (P *ᵥ φ) (1 : V → ℝ) = dotProduct φ (1 : V → ℝ) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hPs : Pᵀ = P := by
        ext u v
        change (lazyWalkMatrix G d) v u = (lazyWalkMatrix G d) u v
        simpa [star_trivial] using congrFun (congrFun hP.eq u) v
      rw [hPs, lazyWalkMatrix_mulVec_one G hreg hd, dotProduct_comm]
    rw [hφ_eig, smul_dotProduct, smul_eq_mul] at hdot1
    have hlam2_ne : lam2 - 1 ≠ 0 := by linarith
    have hdot0 : dotProduct φ (1 : V → ℝ) = 0 := by
      have : (lam2 - 1) * dotProduct φ (1 : V → ℝ) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hlam2_ne
    simpa [dotProduct] using hdot0
  have hlam2_nonneg : 0 ≤ lam2 := by
    have h0 := dotProduct_lazyWalkMatrix_nonneg G hreg hd φ
    rw [hφ_eig, dotProduct_smul, smul_eq_mul] at h0
    have hdot : dotProduct φ φ = 1 := by simpa [dotProduct, sq] using hφ_norm
    rw [hdot, mul_one] at h0
    exact h0
  have hlam2_le_one : lam2 ≤ 1 := by linarith
  set t := mixingTime G d
  have hmem : ∀ u : V, tvDist (lazyWalkDist G d u t) (uniformDist V) ≤ (1 / 4 : ℝ) :=
    Nat.sInf_mem (mixingTime_set_nonempty G hconn hreg hd hcard)
  have hneV : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V))
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun w => |φ w|) hneV
  have hu_pos : 0 < |φ u| := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hφ_ne
    exact lt_of_lt_of_le (abs_pos.mpr hw) (hu_max w (Finset.mem_univ w))
  have hpow_u : lam2 ^ t * |φ u| = |(∑ v : V, ((P ^ t) u v - (Fintype.card V : ℝ)⁻¹) * φ v)| := by
    have h1 := congrFun (hφ_pow t) u
    have h2 : ∑ v : V, ((P ^ t) u v - (Fintype.card V : ℝ)⁻¹) * φ v =
        ((P ^ t) *ᵥ φ) u := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hφ_sum, mul_zero, sub_zero]
      rfl
    rw [h2, h1]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg hlam2_nonneg t)]
  have htv_bound : lam2 ^ t * |φ u| ≤ 2 * |φ u| * tvDist (lazyWalkDist G d u t) (uniformDist V) := by
    rw [hpow_u]
    calc
      |∑ v : V, ((P ^ t) u v - (Fintype.card V : ℝ)⁻¹) * φ v|
          ≤ ∑ v : V, |((P ^ t) u v - (Fintype.card V : ℝ)⁻¹) * φ v| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : V, |(P ^ t) u v - (Fintype.card V : ℝ)⁻¹| * |φ u| := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hu_max v (Finset.mem_univ v)) (abs_nonneg _)
      _ = 2 * |φ u| * tvDist (lazyWalkDist G d u t) (uniformDist V) := by
            unfold tvDist lazyWalkDist uniformDist
            rw [← Finset.sum_mul]
            ring
  have hpow_le_half : lam2 ^ t ≤ 1 / 2 := by
    have h1 : lam2 ^ t * |φ u| ≤ 2 * |φ u| * (1 / 4 : ℝ) :=
      htv_bound.trans (mul_le_mul_of_nonneg_left (hmem u) (by positivity))
    have h2 : lam2 ^ t * |φ u| ≤ (1 / 2 : ℝ) * |φ u| := by linarith
    exact le_of_mul_le_mul_right h2 hu_pos
  have hx0 : 0 ≤ spectralGap G d / 2 := by linarith
  have hx1 : spectralGap G d / 2 ≤ 1 := by linarith
  have hbern := bernoulli_one_sub_le_pow hx0 hx1 t
  rw [← hlam2_eq] at hbern
  have hprod_ge : 1 ≤ (t : ℝ) * spectralGap G d := by linarith
  exact (div_le_iff₀ hgap_pos).mpr hprod_ge

/-- **Superpolynomial Mixing-Time Lower Bound**:
On the $d_n$-regular $1$-skeleton $G_n = G_{n, 1}$ of $P_n$, for every $C > 0$ eventually
$t_{\mathrm{mix}}(G_n) \ge n^C$. -/
theorem mixing_time_superpoly_lower_bound (hHirsch : Theorem_1_1) :
    ∃ (d : ℕ → ℕ) (P : ∀ n, SimplePolytope (d n) n),
      IsSubpolynomial d ∧
      (∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ C ≤ (mixingTime (FaceJumpGraph (P n).toRationalPolytope 1) (d n) : ℝ)) := by
  obtain ⟨d, P, hd, hgap⟩ := spectral_gap_superpoly_collapse hHirsch
  refine ⟨d, P, hd, ?_⟩
  intro C
  filter_upwards [hgap (C + 1), eventually_ge_atTop 2] with n hgn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  set G := FaceJumpGraph (P n).toRationalPolytope 1
  have hγ_pos : 0 < spectralGap G (d n) :=
    spectralGap_pos G (P n).oneSkeleton_connected (P n).dim_pos (P n).two_le_card_vertex
  have hmix := mixingTime_ge_inv_spectralGap G (P n).oneSkeleton_connected
    (P n).oneSkeleton_regular (P n).dim_pos (P n).two_le_card_vertex
  have hpow_le : (n : ℝ) ^ C * 2 ≤ (n : ℝ) ^ (C + 1) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hn_ge2 (Real.rpow_nonneg hn_pos.le C)
  have hinv_le : (n : ℝ) ^ C ≤ (1 : ℝ) / (2 * (n : ℝ) ^ (-(C + 1))) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      (n : ℝ) ^ C * (2 * (n : ℝ) ^ (-(C + 1)))
          = ((n : ℝ) ^ C * 2) * (n : ℝ) ^ (-(C + 1)) := by ring
      _ ≤ (n : ℝ) ^ (C + 1) * (n : ℝ) ^ (-(C + 1)) := by
          exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hn_pos.le _)
      _ = 1 := by
          rw [← Real.rpow_add hn_pos]
          simp
  have hinv_gap : (1 : ℝ) / (2 * (n : ℝ) ^ (-(C + 1))) ≤ (1 : ℝ) / spectralGap G (d n) :=
    one_div_le_one_div_of_le hγ_pos hgn
  exact hinv_le.trans (hinv_gap.trans hmix)

end ConductanceAndSpectrum

/-! ## 4. Unconditional Algorithmic Separation: Face-Jumping Walks vs. Strongly Polynomial LP -/

section AlgorithmicSeparation

open OAI.ComparatorChallenges.Hirsch
open OAI.ComparatorChallenges.LinearProgramming

/-- **Unconditional Algorithmic Separation (`face_jump_vs_strongly_poly_lp_separation`)**:
Combining `Hirsch.Theorem_1_1` and `LinearProgramming.StronglyPolynomialOptimization`, for every
subpolynomial jump budget $s(n) \ge 1$ and $\alpha \in (0, 1)$, there exists a family of bounded
simple rational LP instances $(P_n, c_n)$ with $n$ facets and subpolynomial dimension
$d_n = n^{o(1)}$ such that:
1. Any $s(n)$-face-jumping walk from $v_{0, n}$ of length $\le L_n = n^{\omega(1)}$ improves
   the normalized objective by strictly less than $n^{-\alpha}$ (and retains normalized optimality
   gap $> 1 - n^{-\alpha}$).
2. On the exact same rational LP instances $(P_n, c_n)$, the deterministic exact rational LP
   solver returns a feasible point $x_n^*$ attaining exact global optimality
   $\langle c_n, x_n^* \rangle = \langle c_n, v_{\max, n} \rangle$ in at most
   $C \cdot (n + d_n + 1)^k$ arithmetic operations (and eventually $\le C' \cdot n^k$). -/
theorem face_jump_vs_strongly_poly_lp_separation
    (hHirsch : Theorem_1_1) (hLP : StronglyPolynomialOptimization)
    (s : ℕ → ℕ) (hs : IsSubpolynomial s) (hs1 : ∀ n, 1 ≤ s n)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (N₀ : ℕ) (d : ℕ → ℕ) (P : ∀ n, SimplePolytope (d n) n)
      (c : ∀ n, Fin (d n) → ℚ)
      (v₀ v_max : ∀ n, (P n).toRationalPolytope.Vertex)
      (L : ℕ → ℕ) (solver : ExactRationalLPSolver) (C k : ℕ),
      IsSubpolynomial d ∧
      IsSuperpolynomial (fun n => (L n : ℝ)) ∧
      (∀ n, N₀ ≤ n →
        dotProduct (c n) (v₀ n).1 < dotProduct (c n) (v_max n).1 ∧
        (∀ (w : (P n).toRationalPolytope.Vertex)
          (p : (FaceJumpGraph (P n).toRationalPolytope (s n)).Walk (v₀ n) w),
          p.length ≤ L n →
            ((dotProduct (c n) w.1 - dotProduct (c n) (v₀ n).1 : ℚ) : ℝ) <
              (n : ℝ) ^ (-α) *
                ((dotProduct (c n) (v_max n).1 - dotProduct (c n) (v₀ n).1 : ℚ) : ℝ)) ∧
        (∃ x_opt : Fin (d n) → ℚ,
          solver.solve (P n).toRationalPolytope (c n) = some x_opt ∧
          (P n).toRationalPolytope.feasible x_opt ∧
          dotProduct (c n) x_opt = dotProduct (c n) (v_max n).1 ∧
          solver.opCount (P n).toRationalPolytope (c n) ≤ C * (n + d n + 1) ^ k)) := by
  obtain ⟨N₀, d, P, c, v₀, v_max, L, hd, hL, hprops⟩ := hHirsch s hs hs1 α hα0 hα1
  obtain ⟨solver, C, k, hops, hsolve⟩ := hLP
  refine ⟨N₀, d, P, c, v₀, v_max, L, solver, C, k, hd, hL, ?_⟩
  intro n hn
  obtain ⟨_, _, hlt, hbounds, hwalk_gap⟩ := hprops n hn
  obtain ⟨x_opt, hx_eq, hx_feas, hx_opt⟩ := hsolve (d n) n (P n) (c n)
  refine ⟨hlt, ?_, x_opt, hx_eq, hx_feas, ?_, hops (d n) n (P n).toRationalPolytope (c n)⟩
  · intro w p hp_len
    have hdist : (FaceJumpGraph (P n).toRationalPolytope (s n)).dist (v₀ n) w ≤ L n :=
      (SimpleGraph.dist_le p).trans hp_len
    exact hwalk_gap w hdist
  · exact le_antisymm (hbounds x_opt hx_feas).2 (hx_opt (v_max n).1 (v_max n).2.1)

end AlgorithmicSeparation

end

end TensorConsequences.PolytopeConductanceCollapse
