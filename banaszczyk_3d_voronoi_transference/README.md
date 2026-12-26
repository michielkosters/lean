# Exact Banaszczyk Transference and Ellipsoidal Flatness Through Dimension 5

This repository contains the paper ([`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf)), the machine-checked Lean 4 formalization (`lean/`), and the deterministic exact-rational verification and benchmark suite (`scripts/verify_banaszczyk_transference.py`) for:

> **Exact Banaszczyk Transference and Ellipsoidal Flatness Through Dimension 5**
> Michiel Kosters, December 26, 2026

## Main Results

Let $\Lambda = B\mathbb{Z}^n \subset \mathbb{R}^n$ be a full-rank $n$-dimensional lattice with covering radius $\mu(\Lambda)$, dual lattice $\Lambda^* = B^{-T}\mathbb{Z}^n$, and dual first successive minimum $\lambda_1(\Lambda^*)$. Define $c_n := \sup_{\dim \Lambda = n} \mu(\Lambda)\lambda_1(\Lambda^*)$ and the ellipsoidal flatness constant $\mathrm{Flt}(B_2^n) = 2 c_n$ (the supremum $\mathbb{Z}^n$-lattice width of a $\mathbb{Z}^n$-free ellipsoid, distinct from general convex-body flatness $\mathrm{Flt}(n)$).

We establish the **exact sharp all-dimension phase transition**:

$$c_n = \frac{\sqrt{n}}{2} \;\Longleftrightarrow\; \mathrm{Flt}(B_2^n) = \sqrt{n} \;\Longleftrightarrow\; n \le 5.$$

1. **Covering--Trace Method on Voronoi's First Cone $\mathcal{V}(A_n)$ (Theorem A):** For every $n$-dimensional lattice of Voronoi's first kind with obtuse superbase $(v_0, \dots, v_n)$, total conorm $S$, and support graph $H(\Lambda)$:
   - $\mu(\Lambda)^2 \le S/4$ (via exact finite circular-cut rounding), with equality iff $H(\Lambda)$ is bipartite; plus a one-line square-completion proof of Conway--Sloane's $\mu(A_n^*)^2 = \frac{n(n+2)}{12(n+1)}$.
   - $\lambda_1(\Lambda^*)^2 \le n/S$ (via Foster--trace $\sum p_{ij} R_{\mathrm{eff}}(i,j) = n$), with equality iff every positive-weight edge vector is a shortest nonzero vector of $\Lambda^*$ of squared norm $n/S$.
   - Combining both cancels $S$ to yield $\frac{1}{2} \le \mu(\Lambda)\lambda_1(\Lambda^*) \le \frac{\sqrt{n}}{2}$.
2. **General Rank-1 Foster--Trace, Voronoi's Second Cone $\mathcal{V}(D_n)$, and the Third 5D Cone $\mathcal{V}(A_5^2)$ (Theorem B):**
   - For any nonnegative integral rank-1 Gram decomposition $G = \sum_r w_r b_r b_r^T$, $\sum_r w_r \|B^{-T} b_r\|_2^2 = n$ and $\lambda_1(\Lambda^*)^2 \le n/S$.
   - A three-line two-coset randomized rounding identity on $D_n^* = \mathbb{Z}^n \cup (\mathbb{Z} + \tfrac{1}{2})^n$,
     $$\mathbb{E}\bigl[((u_i - W_i) \pm (u_j - W_j))^2\bigr] = \frac{1}{4} - \frac{1}{4}(\Delta_i \mp \Delta_j)^2 \le \frac{1}{4},$$
     yields $\mu(\Lambda)\lambda_1(\Lambda^*) \le \frac{\sqrt{n}}{2}$ for every $n$-dimensional lattice in $\mathcal{V}(D_n)$ ($n \ge 2$).
   - An explicit three-case simplex/cross-polytope rounding scheme on $A_5^3 = H_0 \cap (\mathbb{Z}^6 \cup (\mathbb{Z} + \tfrac{1}{2})^6)$ (via symmetry reduction to the fundamental polytope $P_-$ and the identity $D - s = \frac{1}{4} + \sum_{m=0}^4 t_m^2 \ge \frac{1}{4}$) certifies $\kappa(\mathcal{V}(A_5^2)) \le \frac{1}{4}$ and $\mu(\Lambda)\lambda_1(\Lambda^*) \le \frac{\sqrt{5}}{2}$ across $\mathcal{V}(A_5^2)$.
3. **Exact Self-Contained Phase Transition Through Dimension 5 (Theorem C):**
   - **Self-contained dimensions 1--5:** Selling reduction in 1D--3D, a ten-line Selling-potential proof of $\mathcal{S}^4_{>0} = \mathrm{GL}_4(\mathbb{Z})\cdot(\mathcal{V}(A_4) \cup \mathcal{V}(D_4))$, and an elementary, zero-Farkas six-wall-crossing trace-potential proof of Korkine--Zolotareff (1877) / Voronoi (1908) in dimension 5 (`exists_five_dim_perfect_cone`) prove $c_n = \frac{\sqrt{n}}{2}$ and $\mathrm{Flt}(B_2^n) = \sqrt{n}$ for every $n \in \{1, 2, 3, 4, 5\}$ (`banaszczyk_5D`, `ellipsoid_flatness_5D`) 100% self-contained in Lean 4 with zero external theorems.
   - **Universal $n \ge 6$ strict lower bound:** For every $n \ge 6$, the orthogonal direct sum $\Lambda_n = E_6 \oplus (\frac{\sqrt{3}}{2}\mathbb{Z})^{n-6}$ (`exists_lattice_beats_sqrt_n_div_2`, `exists_ellipsoid_flatness_gt_sqrt_n`) satisfies $\mu(\Lambda_n)^2\lambda_1(\Lambda_n^*)^2 \ge \frac{n}{4} + \frac{5}{18} > \frac{n}{4}$ (including $c_8 \ge \sqrt{41/18} \approx 1.5092 > \sqrt{2}$), proving $\Lambda_n \notin \mathcal{V}(A_n) \cup \mathcal{V}(D_n)$ and $\mathrm{Flt}(B_2^n) > \sqrt{n}$ for every $n \ge 6$.
   - **All-dimension sharp phase-transition equivalences:** `banaszczyk_phase_transition_iff` and `ellipsoid_flatness_phase_transition_iff` formalize $c_n = \frac{\sqrt{n}}{2} \iff \mathrm{Flt}(B_2^n) = \sqrt{n} \iff n \le 5$ unconditionally for all $n \ge 1$.
4. **Complete Rigidity in Dimensions 2, 3, and 4 (Theorem D):**
   - 2D: $\Lambda \sim \mathbb{Z}^2$ (`rigidity_2D`).
   - 3D: $\Lambda \sim \mathbb{Z}^3$ or $A_3$ (`rigidity_3D`).
   - 4D: $\Lambda \sim \mathbb{Z}^4$, $A_3 \oplus \frac{2}{\sqrt{3}}\mathbb{Z}$, $\Lambda(K_{2,3})$, or $D_4$ (`rigidity_4D`), pairwise non-similar via the similarity invariant $(\lambda_1(\Lambda^*)^2)^4 \det(G) \in \{1, \frac{27}{16}, \frac{64}{27}, 4\}$ (`extremals_4D_pairwise_not_similar`), with zero continuous families.
5. **Extremals, Counterexamples, and Algorithmic Rounding (Theorem E):**
   - Pure-algebra Cauchy--Schwarz dual-SVP bound $\|u\|_2^2 \ge 2/d > n/S$ for all non-edge dual vectors on connected unit-weighted $d$-regular graphs, giving infinite extremal families including all even cycles $C_{2k} \cong A_{2k-1}$ and all hypercubes $Q_d$.
   - Complete $K_{a,b}$ classification (extremal iff $\min(a,b) = 1$ or $|a-b| \le 1$), $K_{2,4}$ equi-resistant non-extremal counterexample, and non-regular 2-connected 5D extremal $\Theta(1,3,3)$.
   - Deterministic $O(n\log n + |E|)$ circular-cut CVP rounding beating Babai's nearest-plane guarantee on *every* basis of $A_3$.

## Lean 4 Formalization (`lean/`)

- **Toolchain:** `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0`
- **Size:** 16,272 lines across 10 files (`5,560` Lake build jobs)
- **Audit status:** 100 audited public `theorem` declarations (plus 182 supporting public lemmas), **0 external theorems**, **0 `sorry`s**, **0 warnings**, **0 `native_decide`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Self-contained scope:** 100% of the paper is self-contained and machine-checked in Lean 4, including the 4D cone classification, complete 4D rigidity, the elementary six-wall-crossing proof of the 5D Korkine--Zolotareff--Voronoi three-cone theorem (`Voronoi5D.lean`), unconditional `banaszczyk_5D` and `ellipsoid_flatness_5D`, the universal $n \ge 6$ strict lower bound, and the exact all-dimension phase-transition equivalences (`banaszczyk_phase_transition_iff`, `ellipsoid_flatness_phase_transition_iff`).

| File | Lines | Public Theorems | Main Declarations |
| :--- | ---: | ---: | :--- |
| `lean/BanaszczykTransference.lean` | 14 | — | Root umbrella import |
| `lean/BanaszczykTransference/Defs.lean` | 1,493 | 17 | `transferenceProduct_lower_bound`, `ellipsoid_flatness_eq_two_transference`, `ellipsoidLatticeWidth_le_two_transference`, `supportGraph_connected` |
| `lean/BanaszczykTransference/CircularCut.lean` | 1,203 | 8 | `circularCut_identity`, `exists_circularCut_le`, `coveringRadiusSq_le_totalConorm_div_four`, `coveringRadiusSq_eq_iff_bipartite`, `completeGraph_circular_energy_le`, `AnDual_coveringRadiusSq` |
| `lean/BanaszczykTransference/FosterTrace.lean` | 1,157 | 13 | `foster_trace_identity`, `dualLambda1Sq_le_div_totalConorm`, `dualLambda1Sq_eq_iff_equiResistant`, `voronoiFirstKind_transference_eq_iff`, `regular_nonedge_dual_norm_ge`, `regular_bipartite_equiresistant_extremal` |
| `lean/BanaszczykTransference/Selling3D.lean` | 392 | 9 | `exists_min_sellingPotential`, `exists_obtuseSuperbase_2D`, `exists_obtuseSuperbase_3D`, `banaszczyk_2D`, `banaszczyk_3D`, `ellipsoid_flatness_2D`, `ellipsoid_flatness_3D` |
| `lean/BanaszczykTransference/RigidityAndExtremals.lean` | 3,325 | 13 | `rigidity_2D`, `rigidity_3D`, `babai_A3_lower_bound`, `evenCycle_extremal`, `hypercube_extremal`, `completeBipartite_extremal_iff`, `K24_equiresistant_but_not_extremal`, `theta133_extremal`, `E6_beats_sqrt_n_div_2` |
| `lean/BanaszczykTransference/SecondConeAnd4D.lean` | 1,436 | 12 | `rankOne_trace_identity`, `rankOne_dualLambda1Sq_le`, `twoCoset_variance_identity`, `DnCone_coveringRadiusSq_le`, `DnCone_transference_le`, `exists_A4_or_D4_cone_4D`, `banaszczyk_4D`, `ellipsoid_flatness_4D`, `D4_extremal` |
| `lean/BanaszczykTransference/Rigidity4D.lean` | 3,359 | 6 | `A3PlusZ_extremal`, `K23_extremal`, `extremals_4D_pairwise_not_similar`, `DnCone_4D_extremal_dichotomy`, `voronoiFirstKind_4D_rigidity`, `rigidity_4D` |
| `lean/BanaszczykTransference/ThirdCone5D.lean` | 1,425 | 12 | `exists_A53_reduced_Pminus`, `exists_A53_rounding_var_le_quarter`, `A52Cone_coveringRadiusSq_le`, `A52Cone_dualLambda1Sq_le`, `A52Cone_transference_le`, `banaszczyk_5D_of_three_cones`, `ellipsoid_flatness_5D_of_three_cones`, `exists_lattice_beats_sqrt_n_div_2`, `exists_ellipsoid_flatness_gt_sqrt_n` |
| `lean/BanaszczykTransference/Voronoi5D.lean` | 2,468 | 10 | `exists_five_dim_perfect_cone`, `banaszczyk_5D`, `banaszczyk_transferenceProduct_5D`, `ellipsoid_flatness_5D`, `banaszczyk_1D`, `ellipsoid_flatness_1D`, `banaszczyk_phase_transition_iff`, `ellipsoid_flatness_phase_transition_iff` |

### Building and Auditing the Lean Proof

```bash
cd lean
lake build
```

To verify that every main theorem depends strictly on `[propext, Classical.choice, Quot.sound]`:

```bash
cd lean
lake env lean --stdin <<'EOF'
import BanaszczykTransference
open BanaszczykTransference
open BanaszczykTransference.ObtuseSuperbase
#print axioms banaszczyk_2D
#print axioms banaszczyk_3D
#print axioms banaszczyk_4D
#print axioms ellipsoid_flatness_2D
#print axioms ellipsoid_flatness_3D
#print axioms ellipsoid_flatness_4D
#print axioms rigidity_2D
#print axioms rigidity_3D
#print axioms rigidity_4D
#print axioms A3PlusZ_extremal
#print axioms K23_extremal
#print axioms D4_extremal
#print axioms extremals_4D_pairwise_not_similar
#print axioms DnCone_4D_extremal_dichotomy
#print axioms voronoiFirstKind_4D_rigidity
#print axioms DnCone_transference_le
#print axioms exists_A4_or_D4_cone_4D
#print axioms exists_A53_reduced_Pminus
#print axioms exists_A53_rounding_var_le_quarter
#print axioms A52Cone_transference_le
#print axioms banaszczyk_5D_of_three_cones
#print axioms ellipsoid_flatness_5D_of_three_cones
#print axioms exists_five_dim_perfect_cone
#print axioms banaszczyk_5D
#print axioms ellipsoid_flatness_5D
#print axioms banaszczyk_phase_transition_iff
#print axioms ellipsoid_flatness_phase_transition_iff
#print axioms exists_lattice_beats_sqrt_n_div_2
#print axioms exists_ellipsoid_flatness_gt_sqrt_n
#print axioms AnDual_coveringRadiusSq
#print axioms regular_bipartite_equiresistant_extremal
#print axioms evenCycle_extremal
#print axioms hypercube_extremal
#print axioms completeBipartite_extremal_iff
#print axioms K24_equiresistant_but_not_extremal
#print axioms theta133_extremal
#print axioms babai_A3_lower_bound
#print axioms E6_beats_sqrt_n_div_2
EOF
```

## Exact Python Verification & Benchmarks (`scripts/`)

Run the zero-dependency (Python standard library only, deterministic seed `20261226`) verification suite:

```bash
python3 scripts/verify_banaszczyk_transference.py
```

This executes all 10 exact-rational and empirical verification parts in ~1.4s:
1. Exact `Fraction` circular-cut, Foster--trace, and $K_{n+1}$ complete-the-square identities (120 graphs across dims 1--8, 360 targets, 0 discrepancy).
2. Exhaustive $K_3$/$K_4$ bipartite subgraph audit and exact `Fraction` 3D Selling descent on 500 bases.
3. Exact rational transference invariants across 37 lattices in dimensions 1--8 and 24.
4. Comparison of 3D transference bounds.
5. Deterministic $O(n\log n + |E|)$ circular-cut rounding vs. LLL-Babai benchmark across 9 lattices and universal $A_3$ Babai lower-bound audit.
6. 10,000-tuple 3D Selling stress sweep and 180-perturbation 4D local search around $D_4$.
7. Exact $15 \times 15$ `Fraction` dual spectrum of the 4D hypercube $Q_4$ ($n = 15$, $d = 4$, $S = 32$).
8. Exact `Fraction` $\mathcal{V}(D_n)$ two-coset variance identity across 1,260 pairs (dims 2--8), exact $M_4$ bijection audit, and 1,000 random 4D $\Phi_4$-descents into $\mathcal{V}(A_4) \cup \mathcal{V}(D_4)$.
9. Exhaustive 4D rigidity audit: all $2^{10} = 1{,}024$ subgraphs of $K_5$ ($5$ $S_5$-isomorphism classes of connected bipartite subgraphs), exact `simInv4` separation $\{1, \frac{27}{16}, \frac{64}{27}, 4\}$, and exact `Fraction` Part A algebra ($H_4$ Hadamard involution, $L_1/L_2$ bijections, $K_{2,3}$ Schur-complement inverse).
10. Exact 5D $\mathcal{V}(A_5^2)$ three-case rounding verification (200 exact `Fraction` points in $P_-$ + 10,000 random $H_0$ points), exact perfection determinant $\det(P_{A_5^2}) = -2$, and exact universal $n \ge 6$ dichotomy $\Lambda_n = E_6 \oplus (\frac{\sqrt{3}}{2}\mathbb{Z})^{n-6}$.

## Compiling the Paper

```bash
pdflatex paper.tex && pdflatex paper.tex && pdflatex paper.tex
```
