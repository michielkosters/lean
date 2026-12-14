# Consequences of Tensor Geometry (`TensorConsequences`)

Zero-`sorry`, warning-free Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`) formalizations of **35 consequences** of OpenAI's **Euclidean Tensor Geometry** ([Family 379](https://github.com/openai/math/blob/main/lean/docs/379.md), Nov 24, 2026), **LP & Polytope Diameter** ([Family 380](https://github.com/openai/math/blob/main/lean/docs/380.md), Nov 24, 2026), and **Arithmetic Tensor Geometry** ([Family 382](https://github.com/openai/math/blob/main/lean/docs/382.md), [Family 383](https://github.com/openai/math/blob/main/lean/docs/383.md), [Family 384](https://github.com/openai/math/blob/main/lean/docs/384.md), Dec 12, 2026), authored and verified using **Gemini Neon**.

Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`. Each module is self-contained on Mathlib `v4.36.0` and takes its [`openai/math`](https://github.com/openai/math) hypothesis explicitly as a `Prop` parameter (verbatim `ComparatorChallenges` interfaces, or explicitly documented adapted/abstracted wrappers noted in each entry below).

---

## Part I: Unstated Consequences of OpenAI's Tensor Breakthroughs

Theorems not previously stated in `openai/math`, arXiv, Hexagon, or Palomar — derived by cross-pollinating or extending OpenAI's tensor machinery.

### 1. Valiant's 1977 Constant-Depth Linear Circuit Program Realized
**File:** [`DepthDLinearCircuits.lean`](DepthDLinearCircuits.lean) (1,247 lines) · **Ref:** [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) · [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean)

Assuming OpenAI's `BatchedFourierComplexityTheorem`, for every constant depth $d \ge 2$, any unbounded-fan-in acyclic layered linear circuit of depth $\le d$ (allowing arbitrary skip wires across all layer pairs) computing Walsh–Hadamard $H_{2^k}$ ($\mathrm{char}(K) \neq 2$), DFT $F_n$, Chirp-Toeplitz / Chirp-Hankel over $\mathbb{C}$, or the unnormalized Real Discrete Hartley matrix $H_n^{\mathrm{DHT}}$ over $\mathbb{R}$ requires wire count

$$
E \ge c_d \cdot n \cdot 2^{\frac{\sqrt{\log_2 n}}{8d}}.
$$

For Walsh–Hadamard, DFT, Chirp-Toeplitz, and Chirp-Hankel, the bound also holds in the **Zariski border** with unbounded internal layer sizes. Combines Valiant's (1977) degree-cut decomposition (`LayeredLinearCircuit.valiant_degree_cut`) with OpenAI's Fourier rigidity bounds.

### 2. Real, Integer-Coefficient Lang–Waldschmidt Lower Bounds
**File:** [`LangWaldschmidt.lean`](LangWaldschmidt.lean) (1,082 lines) · **Ref:** [Baker's theorem (Wikipedia)](https://en.wikipedia.org/wiki/Baker%27s_theorem) · [`Schanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Schanuel.lean) · [`CurvePeriodSubspace.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodSubspace.lean)

Assuming `CurvePeriodSubspace.integer_subspace` (and `SchanuelConjecture` for the inhomogeneous $+\pi$ case), strong dimension-reduction induction over all exceptional subspaces proves sharp Schmidt-exponent linear-form bounds for integer coefficients $b \in \mathbb{Z}^m$ and positive real algebraic $\alpha_1, \dots, \alpha_m \in \mathbb{R}_{>0}$:

$$
\left|\sum_{j=1}^m b_j \log \alpha_j\right| \ge \|b\|_\infty^{-(m - 1) - \varepsilon}, \qquad \left|b_0 + b_1 \pi + \sum_{j=1}^m b_{j+1} \log \alpha_j\right| \ge \|b\|_\infty^{-(m + 1) - \varepsilon},
$$

plus optimal exponential Diophantine gaps $`\left|\prod \alpha_j^{b_j} - 1\right| \ge \|b\|_\infty^{-(m-1)-\varepsilon}`$. *(Scope note: integer coefficients $b_j \in \mathbb{Z}$ and positive real algebraic $\alpha_j$; algebraic coefficients $\beta_j \in \overline{\mathbb{Q}}$ and non-real complex $\alpha_j$ are not covered.)*

### 3. Exact Diophantine Architecture for Real L(χ, 1) & Odd ζ(2k+3)
**File:** [`DirichletAndOddZetaDiophantine.lean`](DirichletAndOddZetaDiophantine.lean) (21 theorems) · **Ref:** [Apéry's constant (Wikipedia)](https://en.wikipedia.org/wiki/Ap%C3%A9ry%27s_constant) · [`CurvePeriodApproximation.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodApproximation.lean) · [`HoffmanBasis.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/HoffmanBasis.lean)

- Proves directly from the definition of `OAI.curvePeriodField` that every nontrivial primitive $L(\chi, 1) \in \mathrm{curvePeriodField}$.
- **Conditional on OpenAI's `CurvePeriodApproximation`, `CurvePeriodSubspace`, and `ComplexLogarithms`:** every real nontrivial primitive $L(\chi, 1)$ has **exact irrationality exponent $\mu = 2$**, **Mahler $S$-number Type 1**, and **Wirsing's degree-$d$ bound**; and across any distinct **real primitive even** characters (`PrimitiveEvenChar`), **Joint Multiplicative Littlewood** and **Sharp Schmidt Linear Forms** (with $\pi$) hold.
- **Conditional additionally on `OddZetaInCurvePeriodField`** (implied by OpenAI's internal `JointCurve.assembled` + `PeriodMZV.assembled` + `MZVSeries.assembled`) **and `HoffmanBasis.algebraicIndependent_pi_oddZeta`:** every odd zeta value $\zeta(2k+3)$ (in particular $\zeta(3)$) has **$\mu(\zeta(2k+3)) = 2$**, **Mahler $S$-number Type 1**, **Wirsing's degree-$d$ bound**, and **Joint Multiplicative Littlewood & Sharp Linear Forms** with $\pi$.

### 4. Catalan's Constant G: μ(G) = 2, Mahler Type 1, Wirsing & Joint Littlewood
**File:** [`CatalanDiophantine.lean`](CatalanDiophantine.lean) (410 lines) · **Ref:** [Catalan's constant (Wikipedia)](https://en.wikipedia.org/wiki/Catalan%27s_constant)

Conditional on synthesized interfaces `CatalanInCurvePeriodField` and `CatalanAlgIndepOverPiOddZeta` (implied by OpenAI's internal `PeriodDirichlet.assembled`, `MTCurve.assembled`, `WithDirichlet.assembled`/`DirichletOverOne.assembled`, and `HoffmanBasis`) together with `CurvePeriodApproximation` and `CurvePeriodSubspace`: proves **$\mu(G) = 2$**, **Mahler $S$-number Type 1**, **Wirsing degree-$d$ bound**, and **Joint Multiplicative Littlewood & Sharp Schmidt Linear Forms** for $(G, \pi, \zeta(3), \dots, \zeta(2m+1))$. *(Note: transcendence of $G$ and joint algebraic independence over $F_1 \ni \pi$ are already proved internally in `openai/math` via `DirichletBounds.catalan` and `WithDirichlet.assembled`; the new contributions here are the Diophantine approximation bounds.)*

### 5. 2^(Ω(√(log n))) Systematic Data Structure Lower Bounds
**File:** [`SystematicDataStructures.lean`](SystematicDataStructures.lean) (30 theorems) · **Ref:** [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) · [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean)

Assuming `BatchedFourierComplexityTheorem`, proves average query-probe lower bounds $\bar{t} > \eta \cdot 2^{\sqrt{\log_2 n}/8}$ for Walsh–Hadamard, DFT, Chirp-Toeplitz/Hankel, and Real Discrete Hartley across three **non-adaptive** systematic models with $r \le \beta n$ redundant cells: (1) **Systematic linear** data structures over any admissible field $K$, (2) **Feedback-augmented & Zariski-border** systematic data structures, and (3) **$C^1$ / Fréchet-differentiable non-linear** systematic data structures over infinite normed fields (`ℝ`, `ℂ`) via Mathlib's Chain Rule. *(Scope note: does not address arbitrary non-linear discrete/Boolean cell-probe data structures.)*

### 6. Asymptotic Rank of Odd Complete Graph Tensors & Balanced 3-Join Graphs
**File:** [`OddCompleteGraphRank.lean`](OddCompleteGraphRank.lean) (581 lines) · **Ref:** [Zhou (arXiv:2610.34273)](https://arxiv.org/abs/2610.34273) · [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean)

Assuming `RectangularExponentFormula` (and an axiomatic `AsymptoticRankSpec` linking restriction/grouping monotonicity and `MatMulTensor` rank to `formalOmega`), proves the lower bound $\frac{N^2}{4} \le \log_q \widetilde{\mathrm{R}}_F(\mathsf{GT}_q(G))$ for every $N$-vertex balanced 3-join graph $G \supseteq K_{A,B,C}$ ($\max(A,B,C) \le N/2$), and in particular for all odd complete graphs $K_{2k+1}$. Combined with Zhou's upper bound (`arXiv:2610.34273`, Lemma 5.1, passed as hypothesis `hZhou`), this yields $\widetilde{\mathrm{R}}_F(\mathsf{GT}_q(K_n)) = q^{n^2/4}$ for all $n \ge 2$ *(noting that Tejasvi Singh Tomar, `hexagon:2612.00226`, previously resolved $K_5$; $n = 2k+1 \ge 7$ and general balanced 3-joins are new)*.

### 7. Multiplicative Littlewood & S-Unit Ridout–Littlewood for (π, log p₁, …, log pₖ)
**File:** [`MultiplicativeLittlewood.lean`](MultiplicativeLittlewood.lean) (941 lines) · **Ref:** [Littlewood conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Littlewood_conjecture) · [`CurvePeriodSubspace.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodSubspace.lean)

Reproves $\pi, \log p \in \mathrm{curvePeriodField}$ directly from the `ComparatorChallenges` definition (using `Algebra.Smooth` and `Module.rankAtStalk` on $\overline{\mathbb{Q}}[t, t^{-1}]$), and assuming `CurvePeriodSubspace.integer_subspace` + `ComplexLogarithms.algebraicIndependent_pi_primeLogs` proves $`q \cdot \|q\pi\|_{\mathbb{Z}} \cdot \prod_{j=1}^k \|q \log p_j\|_{\mathbb{Z}} > q^{-\varepsilon}`$ and $`\|2^a 3^b \pi\|_{\mathbb{Z}} > (2^a 3^b)^{-\varepsilon}`$.

### 8. Exact k-Mode Tucker Tensor-Matrix Contraction Exponent
**File:** [`TuckerExponent.lean`](TuckerExponent.lean) · **Ref:** [Matrix multiplication (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_multiplication_algorithm) · [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean)

Proves $\tau_k(F) = \omega(F; 1, 1, k - 1)$ for contracting $1 \le m \le k$ modes of an equal-side $N^{\times k}$ tensor with square $N \times N$ matrices in division-free straight-line circuits, and assuming `RectangularExponentFormula` pins $\tau_k(F) = k + \frac{1}{4(k-1)}$ ($\tau_2 = 9/4$, $\tau_3 = 25/8$, $\tau_4 = 49/12$, $\dots$).

### 9. Super-Polylogarithmic Matrix Rigidity & Zariski Border Rigidity
**File:** [`MatrixRigidity.lean`](MatrixRigidity.lean) · **Ref:** [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) · [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean)

Assuming `BatchedFourierComplexityTheorem`, proves $R_K(M, \beta n) > \eta n \cdot 2^{\frac{1}{8}\sqrt{\log_2 n}}$ for **Chirp-Toeplitz**, **Chirp-Hankel** (via Bluestein's factorization $F_n = D T_n D$), **Real Discrete Hartley** $H_n^{\mathrm{DHT}}$ (unnormalized), **Walsh–Hadamard** $H_{2^k}$, and **DFT** $F_n$, plus **Zariski border rigidity** for WH, DFT, Chirp-Toeplitz, and Chirp-Hankel. *(Note: the core WH/DFT bound is implicit at $S=0$ in `ExactFourier.lean`; the Bluestein Toeplitz/Hankel, Real Hartley, and standalone rigidity formalizations are new.)*

### 10. Superpolynomial Conductance Collapse, Spectral-Gap Vanishing & Mixing-Time Obstruction for Simple Rational Polytopes vs. Strongly Poly LP
**File:** [`PolytopeConductanceCollapse.lean`](PolytopeConductanceCollapse.lean) (1,941 lines) · **Ref:** [Hirsch conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Hirsch_conjecture) · [`Hirsch.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Hirsch.lean) · [`LinearProgramming.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/LinearProgramming.lean)

Formalizes the ball-growth Cheeger inequality $(1 + h_V(G))^R \le |V|/2$, $\Phi(G) \le h_V(G)$, $\gamma(G) \le 2\Phi(G)$, lazy random walk $\lambda_2(P) = 1 - \gamma(G)/2$, and $t_{\mathrm{mix}}(G) \ge 1/\gamma(G)$ on Mathlib's `SimpleGraph`/`Matrix.IsHermitian`. Applying these to Family 380's simple rational polytopes yields superpolynomial collapse of Cheeger vertex expansion $h_V(G_{n, s(n)}) \le n^{-C}$ for every subpolynomial face-jump $s(n) \ge 1$, superpolynomial collapse of 1-skeleton edge conductance $\Phi(G_{n,1}) \le n^{-C}$, normalized Laplacian spectral gap $\gamma(G_{n,1}) \le 2 n^{-C}$, and lazy-walk mixing time $t_{\mathrm{mix}}(G_{n,1}) \ge n^C$, plus the separation against strongly polynomial LP (`face_jump_vs_strongly_poly_lp_separation`). *(Interface note: uses abstracted `SimplePolytope` / `ExactRationalLPSolver` wrappers rather than OpenAI's verbatim real-space polytope and register-RAM bit-length definitions; conductance, spectral gap, and mixing time apply to the 1-skeleton $G_{n,1}$.)*

### 11. Universal Complex & p-Adic Exponential-Graph Transversality + Canonical Splitting of Der_ℚ(ℂ)
**File:** [`ExponentialGraphTransversality.lean`](ExponentialGraphTransversality.lean) (709 lines) · **Ref:** [Schanuel's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Schanuel%27s_conjecture) · [`SchanuelDiscrepancies.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SchanuelDiscrepancies.lean) · [`PadicSchanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicSchanuel.lean)

Assuming `OAI.FinrankSpanDiscrepancy` (resp. `OAI.PadicFinrankSpanDiscrepancy` on `ℂ_[p]`), proves via Mathlib's `KaehlerDifferential` that for every $n \ge 1$, every $\mathbb{Q}$-linearly independent $z \in \mathbb{C}^n$ (resp. $z \in D_p^n$), and every smooth algebraic hypersurface $P(X, Y) = 0$ over $\overline{\mathbb{Q}}$ passing through $(z, e^z)$ (resp. $(z, \exp_p(z))$), the exponential graph intersects $V(P)$ **transversely** ($\exists i, \, P_{X_i} + e^{z_i} P_{Y_i} \ne 0$; in 1D, no smooth $\overline{\mathbb{Q}}$-curve can be tangent to $y = e^x$ at any $z \ne 0$). Also proves injectivity of $\Psi : \mathbb{C} \otimes_{\mathbb{Q}} \mathbb{C} \hookrightarrow \Omega^1_{\mathbb{C}/\mathbb{Q}}$ and the canonical $\mathbb{C}$-linear splitting $\mathrm{Der}_{\mathbb{Q}}(\mathbb{C}) \cong \mathrm{Der}_{\exp}(\mathbb{C}) \oplus \mathrm{Hom}_{\mathbb{Q}}(\mathbb{C}, \mathbb{C})$. *(Interface note: `FinrankSpanDiscrepancy` specializes OpenAI's statement to `Fin n` with `LinearIndependent ℚ z`, and `padicExpDiscrepancy` uses the negated sign, both mathematically equivalent to OpenAI's statements.)*

### 12. Simple Roots of Squarefree Exponential & Logarithmic Polynomial Equations
**File:** [`ExpPolySimpleRoots.lean`](ExpPolySimpleRoots.lean) (973 lines) · **Ref:** [Lindemann–Weierstrass theorem (Wikipedia)](https://en.wikipedia.org/wiki/Lindemann%E2%80%93Weierstrass_theorem) · [`SchanuelDiscrepancies.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SchanuelDiscrepancies.lean) · [`PadicSchanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicSchanuel.lean)

Drops the smoothness assumption completely: for any nonzero squarefree $P \in \overline{\mathbb{Q}}[X, Y]$ (allowing singular curves $P(x, y) = 0$), proves `padic_exp_poly_no_repeated_root` ($P(z_0, \exp_p(z_0)) = 0 \implies P_X + \exp_p(z_0) P_Y \ne 0$ for $z_0 \in D_p \setminus \{0\}$, **genuinely open unconditionally** since $p$-adic Lindemann–Weierstrass is open) as well as the complex and logarithmic versions `exp_poly_no_repeated_root`, `log_poly_no_repeated_root`, and `real_log_poly_no_repeated_root` (`deriv ≠ 0` at $z_0 \ne 0$ / $w_0 \ne 0, 1$). *(Honesty note: mathematically, the complex 1D simple-roots statement is unconditionally true classically via resultants + Lindemann–Weierstrass 1882; here `FinrankSpanDiscrepancy` + `SchanuelConjecture` provide a short Kähler-differential proof, while the $p$-adic theorem is genuinely open unconditionally.)*

### 13. Universal Transcendence of Leopoldt & Gross–Kuz'min p-Adic Regulators + Joint Algebraic Independence of Real Quadratic Regulators
**File:** [`PadicRegulatorTranscendence.lean`](PadicRegulatorTranscendence.lean) (2,890 lines) · **Ref:** [Leopoldt's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Leopoldt%27s_conjecture) · [`PadicLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicLogarithms.lean)

Constructs `isLog_padicLog` on `PadicAlgCl p` unconditionally and proves: (1) assuming `OAI.LogarithmRelationIdeal` + `OAI.Leopoldt`, every nonzero $k \times k$ minor ($k \ge 1$) of the $p$-adic regulator matrix — and in particular Leopoldt's $p$-adic regulator $R_p(F)$ — is transcendental over $\mathbb{Q}$ for every number field $F$ with unit rank $r \ge 1$; (2) assuming `OAI.GrossKuzminLocalNormLog`, the $(s-1) \times (s-1)$ Gross–Kuz'min regulator is nonzero and transcendental for every $F$ with $s \ge 2$ primes above $p$; (3) **unconditionally**, $\log_p(\varepsilon_{d_1}), \dots, \log_p(\varepsilon_{d_k})$ are $\mathbb{Q}$-linearly independent for distinct squarefree $d_i > 1$ (via Besicovitch prime towers & Walsh–Hadamard orthogonality), upgrading under `LogarithmRelationIdeal` / `LogarithmMeasure` to joint algebraic independence over $\overline{\mathbb{Q}}$ and a quantitative transcendence measure. *(Interface & novelty note: adapts OpenAI's `ℂ_[p]` statements to `PadicAlgCl p` with re-packaged `Leopoldt`/`GrossKuzmin`/`Measure` interfaces; conditional transcendence of $R_p(F)$ from $p$-adic Schanuel is folklore and $k = 1$ of Part 3a is classical Ax–Brumer 1967, while multi-field joint independence and the quantitative measure are new.)*

### 14. Over-ℚ̄ MZV Weight-Grading Direct Sum, Universal Multi-Index MZV & Ratio Transcendence
**File:** [`MZVTranscendence.lean`](MZVTranscendence.lean) (1,421 lines) · **Ref:** [Multiple zeta function (Wikipedia)](https://en.wikipedia.org/wiki/Multiple_zeta_function) · [`HoffmanBasis.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/HoffmanBasis.lean)

Proves unconditionally convergence and positivity of every admissible multiple zeta value `mzv s` and $\pi^{2m} \in \mathcal{Z}_{\mathbb{Q}, 2m}$, plus the Padovan recurrence and plastic-number growth $\lim d_n^{1/n} = \rho$ (`zagierDim_tendsto_plasticNumber`). Assuming `OAI.HoffmanBasisAlg` (the 2-conjunct linear-independence + weight-span subset strictly implied by OpenAI's `hoffman_basis_alg`), proves: internal direct sum $\mathcal{Z}_{\overline{\mathbb{Q}}} = \bigoplus_n \mathcal{Z}_{\overline{\mathbb{Q}}, n}$ (`mzvSpace_qbar_iSupIndep`), linear disjointness $\mathcal{Z}_{\mathbb{Q}} \cap \overline{\mathbb{Q}} = \mathbb{Q}$ (`mzvSpace_rat_inter_qbar`), generation of $\overline{\mathbb{Q}}$-relations by weight-homogeneous $\mathbb{Q}$-relations, universal transcendence of **every** non-empty admissible multi-index MZV `mzv s`, universal transcendence of **every** distinct-weight ratio $\zeta(\mathbf{s})/\zeta(\mathbf{t})$, and $\zeta(\mathbf{s}) \notin \overline{\mathbb{Q}}[\pi^2]$ for every odd-weight admissible $\mathbf{s}$. *(Honesty note: Padovan/plastic-number asymptotics and single-zeta $\zeta(k)$ transcendence are classical/already covered by `HoffmanBasis`; the new results here are the over-$\overline{\mathbb{Q}}$ direct sum, linear disjointness, and universal multi-index MZV & ratio transcendence.)*

### 15. Joint Algebraic Independence of Shannon Binary Entropies {H₂(1/p)} & π
**File:** [`ShannonEntropyIndependence.lean`](ShannonEntropyIndependence.lean) (850 lines) · **Ref:** [Binary entropy function (Wikipedia)](https://en.wikipedia.org/wiki/Binary_entropy_function) · [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean)

Assuming verbatim `ComplexLogarithms.algebraicIndependent_pi_primeLogs`, proves joint algebraic independence over $\overline{\mathbb{Q}}$ of $\{\pi\} \cup \{\log_b(p) : p \text{ prime}, \, p \nmid b\}$ for every base $b \ge 2$, and via an explicit invertible lower-unitriangular polynomial automorphism proves **joint algebraic independence over $\overline{\mathbb{Q}}$** of $\{\pi\} \cup \{H_2(1/p) : p \text{ odd prime}\}$ (`algebraicIndependent_pi_shannonEntropy_oddPrimes`). *(Honesty note: the 1-variable corollaries `transcendental_shannonEntropy_inv_oddPrime` and `transcendental_shannonEntropy_third_add_fifth` are unconditionally known classically via Gelfond–Schneider 1934; the genuinely open new results are the joint algebraic independence theorems.)*

### 16. Virtual Artin L-Function Homomorphism & Unconditional Off-Line Dedekind Conjecture
**File:** [`VirtualArtinDedekind.lean`](VirtualArtinDedekind.lean) (1,716 lines) · **Ref:** [Artin L-function (Wikipedia)](https://en.wikipedia.org/wiki/Artin_L-function) · [`HeckeArtin.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/HeckeArtin.lean)

Proves isomorphism invariance and direct-sum multiplicativity of Artin $L$-functions on $\mathrm{Re}(s) > 1$ directly from `LinearMap.det_prodMap` and `HasProd.mul`, extends them across $\{0 < \mathrm{Re}(s)\}$ via the meromorphic identity principle, and constructs the group homomorphism `virtualArtinL_hom` from virtual representations $R(\mathrm{Gal}(F/K))$ to holomorphic units on $\Omega_{\mathrm{off}} = \{0 < \mathrm{Re}(s) < 1, \, \mathrm{Re}(s) \ne 1/2\}$. Via `IntermediateField.normalClosure` and explicit Maschke averaging, deduces the **Off-Line Dedekind Conjecture** (`dedekind_quotient_regularOffCriticalLine`: $\zeta_E/\zeta_K$ is holomorphic and nonvanishing on $\Omega_{\mathrm{off}}$ for *every* finite, including non-Galois, extension $E/K$), holomorphic continuation of $-L_S'/L_S$ on $\{1/2 < \mathrm{Re}(s) < 1\} \cup \{\mathrm{Re}(s) > 1\}$, and full-strip holomorphy + critical-line zeros for monomial representations. *(Interface & novelty note: Parts 1 and 4 use only `exists_artinLFunction`-faithful fields, whereas Parts 2 and 3 additionally depend on synthesized `OAI.HeckeArtinPackage` fields bundling Artin induction, Artin reciprocity, and `HeckeChar`; full-strip holomorphy for monomial reps is classical Artin 1923–1930 / Hecke 1917, while the virtual Artin homomorphism and off-line non-Galois Dedekind conjecture are new.)*

### 17. Decidability of Special-Point Existence & Uniform Computable André–Oort Bounds on Mixed Shimura Varieties
**File:** [`MixedShimuraDecidability.lean`](MixedShimuraDecidability.lean) (946 lines) · **Ref:** [André–Oort conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Andr%C3%A9%E2%80%93Oort_conjecture) · [`EffectiveZilberPink.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveZilberPink.lean)

Proves the exact bijection `maxSpec_iff_optimal_defect_zero` ($\mathrm{MaxSpec}(X) = \{Z \in \mathrm{Opt}(X) : \mathrm{defect}(Z) = 0\}$) and deduces uniform computable André–Oort / maximal-special cardinality bounds (`uniform_computable_maxSpec_bound`, `uniform_computable_specialPoints_bound`) plus genuine Mathlib `Primrec`/`Computable` decision procedures (`hasSpecial_computable`, `maxSpecCount_computable`, `hasAtypicalDefectLt_computable`, `minDefect_computable`). *(Interface note: uses an abstracted `OAI.MixedShimuraModel` over `Projectivization` and `[Primcodable]` codings rather than OpenAI's `AlgebraicGeometry.Scheme`/`Variety` and concrete `ListCode`.)*

### 18. Exact Piecewise-Exponential Structure, Log-Convexity & K(ε) = 2^(-ε) Law of the Best abc Constant
**File:** [`BestABCConstant.lean`](BestABCConstant.lean) (854 lines) · **Ref:** [abc conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Abc_conjecture) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean)

Directly importing verbatim `EffectiveRoth.OAI.ExplicitABCBound`, proves that the exact best $abc$ constant $K(\varepsilon) := \sup\{c/\mathrm{rad}(abc)^{1+\varepsilon}\}$ has a uniform finite champion set on every $[\varepsilon_0, \infty)$ (`exists_finite_champion_set`, `bestABCConst_attained`), is continuous, strictly decreasing, log-convex, and piecewise exponential with convex champion intervals, diverges to $+\infty$ as $\varepsilon \to 0^+$ (via $1 + (3^{2^k} - 1) = 3^{2^k}$), converges to $0$ as $\varepsilon \to \infty$, and satisfies **$K(\varepsilon) = 2^{-\varepsilon}$ exactly** (uniquely attained by $1 + 1 = 2$, using unconditional $\mathrm{rad}(abc) \ge 6$ for all other coprime triples) for all $\varepsilon > \log_3(6 K(1))$. *(Note: `bestABCConst` via `sSup` and the exact threshold $\log_3(6 K(1))$ are `noncomputable` in Lean.)*

---

## Part II: First Lean 4 Formalizations of Famous Classical Implications

Classical conditional implications (or theorems explicitly flagged as *unformalized* in `openai/math`), given their first verified Lean 4 formalizations here.

### 19. Valiant's Permanent vs. Determinant over Every Field of char ≠ 2
**File:** [`PermVsDet.lean`](PermVsDet.lean) (1,249 lines) · **Ref:** [VP (complexity) (Wikipedia)](https://en.wikipedia.org/wiki/VP_(complexity)) · [`Separation.lean`](https://github.com/openai/math/blob/main/lean/OAI/Computability/VPVNP/Separation.lean)

Formalizes **Berkowitz's 1984 division-free $O(n^4)$ Toeplitz algorithm** over every commutative ring (`det_circuit_size_le`, `detFamily_in_VP` over every field $F$) and deduces `¬ HasPolyDetComplexity F` (no polynomial-size affine determinantal representation of $\mathrm{Perm}_n$ for all $n$) over every field of $\mathrm{char}(F) \neq 2$ from `PermanentNotInVP` (implied by OpenAI's `Separation.corollary12`).

### 20. Exact Ω(J n √(log n)) Lower Bound for Bilinear Polynomial Multiplication over ℂ
**File:** [`PolyMultLowerBound.lean`](PolyMultLowerBound.lean) (1,341 lines) · **Ref:** [Multiplication algorithm (Wikipedia)](https://en.wikipedia.org/wiki/Multiplication_algorithm#Fourier_transform_methods) · [`379.md`](https://github.com/openai/math/blob/main/lean/docs/379.md)

Formalizes the lower bound **explicitly flagged as unformalized** in OpenAI's `lean/docs/379.md`: assuming `BatchedFourierComplexityTheorem`, via Bluestein's cyclic chirp factorization (even and odd $n$), every structured `BilinearCircuit` over $\mathbb{C}$ computing $J \ge 1$ independent polynomial products or cyclic convolutions requires $\mathrm{size}(C) \ge c \cdot J n \sqrt{\log_2 n}$.

### 21. Chowla & Gun–Murty–Rath Conjectures: Joint Algebraic Independence of {π} ∪ {L(χ, 1)}
**File:** [`DirichletLIndependence.lean`](DirichletLIndependence.lean) (1,279 lines) · **Ref:** [Dirichlet L-function (Wikipedia)](https://en.wikipedia.org/wiki/Dirichlet_L-function) · [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean)

Assuming `ComplexLogarithms.algebraicIndependent_logarithms`, proves **joint algebraic independence over $\overline{\mathbb{Q}}$** of $\{\pi\} \cup \{L(\chi, 1) : \chi \text{ primitive even},\; q_\chi > 1\}$ across all moduli simultaneously (Gun–Murty–Rath 2011), **Chowla's Conjecture** (Baker–Birch–Wirsing 1973), and **transcendence of $L(\chi, 1)$** for every nontrivial primitive $\chi$ (unconditionally known since Baker 1966).

### 22. Full 1981 Erdős–Woods Conjecture & Finiteness of Erdős #850
**File:** [`ErdosWoods.lean`](ErdosWoods.lean) (276 lines) · **Ref:** [Erdős–Woods number (Wikipedia)](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Woods_number) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean)

Assuming `ExplicitABCBound`, proves Langevin's effective $k=3$ bound $y < (\mathrm{cutoff}(1/2))^2$ (finiteness of the set in Erdős #850; note upstream `ErdosProblems/850.lean` asks for existence, not finiteness) and the **full 1981 Erdős–Woods Conjecture (zero exceptions)** with explicit threshold $K = 2(\mathrm{cutoff}(1/2))^2 + 3$ via Bertrand's postulate.

### 23. Effective Granville–Langevin Conjecture
**File:** [`EffectiveGranvilleLangevin.lean`](EffectiveGranvilleLangevin.lean) · **Ref:** [abc conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Abc_conjecture) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean)

Assuming `ExplicitABCBound`, reuses `EffectiveRoth.Belyi` and `EffectiveRoth.RadicalBound` to prove $\mathrm{rad}(|F(x,y)|) \ge C_{\mathrm{eff}}(F, \varepsilon)\max(|x|,|y|)^{d-2-\varepsilon}$ for every squarefree binary form of degree $d \ge 3$ with an explicit positive constant (defined over $\mathbb{R}$, `noncomputable` in Lean).

### 24. Effective Thue–Mahler, Coprime Effective Thue & Effective Mordell
**File:** [`EffectiveThueMahler.lean`](EffectiveThueMahler.lean) · **Ref:** [Thue–Mahler equation (Wikipedia)](https://en.wikipedia.org/wiki/Thue%E2%80%93Mahler_equation) · [Mordell's equation (Wikipedia)](https://en.wikipedia.org/wiki/Mordell_curve)

Assuming `ExplicitABCBound`, proves explicit (real-valued, `noncomputable` in Lean) bounds and finiteness for coprime **Thue–Mahler** solutions $F(x,y) = m \prod_{p \in S} p^{z_p}$, coprime **Thue** solutions $F(x,y) = m$, **Mordell** solutions $y^2 = x^3 + k$ ($|x| \le C_\varepsilon |k|^{2+\varepsilon}$, no coprimality required), and coprime integer solutions to $y^2 = x^3 + k u$ ($u > 0$ an $S$-unit, bounding $|x|$).

### 25. Effective Semistable Szpiro over ℚ
**File:** [`EffectiveSzpiro.lean`](EffectiveSzpiro.lean) (1,183 lines) · **Ref:** [Szpiro's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Szpiro%27s_conjecture) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean)

Formalized natively on Mathlib's `WeierstrassCurve`: assuming `ExplicitABCBound`, proves **Effective Semistable Szpiro over $\mathbb{Q}$** ($|\Delta|$ and $\max(|c_4|^3, |c_6|^2, 1728|\Delta|) \le C_\varepsilon \mathrm{rad}(|\Delta|)^{6+\varepsilon}$ when $\gcd(c_4, \Delta) = 1$), plus a $p \ge 5$-minimal conductor version (retaining an explicit `{2,3}`-primary factor `gcdTwoThreePart W`) and a direct `number_field_abc` specialization to $c_4^3 - c_6^2 = 1728\Delta$ over number fields $K$ (which retains $c_4, c_6$ inside `OAI.radical`).

### 26. Waldschmidt's Three & Strong Five Exponentials Conjectures
**File:** [`FiveExponentials.lean`](FiveExponentials.lean) (632 lines) · **Ref:** [Four exponentials conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Four_exponentials_conjecture) · [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean)

Assuming `ComplexLogarithms.algebraicIndependent_logarithms` (and `SchanuelConjecture`), proves Waldschmidt's Three Exponentials Conjecture, Strong Five Exponentials Conjecture, transcendence of $\alpha^{\log\beta}$ and $e^{\pi^2}$, and joint algebraic independence of $\{e, \pi, \log p_1, \dots, \log p_k\}$ over $\overline{\mathbb{Q}}$.

### 27. Determinant Has No Polynomial-Size Arithmetic Formulas (Det ∉ VF)
**File:** [`DetNotInVF.lean`](DetNotInVF.lean) (625 lines) · **Ref:** [VP (complexity) (Wikipedia)](https://en.wikipedia.org/wiki/VP_(complexity)) · [`ArithmeticHierarchy.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ArithmeticHierarchy.lean)

Formalizes Valiant's (1979) ABP-to-Det reduction and deduces `detFamily F ∉ VF F` over every field $F$ from `VF F ⊂ VBP F`.

### 28. Mahler S-Number Classification of π (Type 1) & Wirsing Bound
**File:** [`MahlerClassificationPi.lean`](MahlerClassificationPi.lean) (807 lines) · **Ref:** [Mahler's classification (Wikipedia)](https://en.wikipedia.org/wiki/Transcendental_number#Mahler's_classification) · [`PiPolynomialApproximation.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PiPolynomialApproximation.lean)

Assuming `PiPolynomialApproximation` / `CurvePeriodApproximation`, proves $\pi$ (and every transcendental real curve period) has $w_d = d$, `mahlerType = 1`, `mahlerClass = .S` (not Liouville, $T$-, or $U$-number), and obeys Wirsing's degree-$d$ bound $|\xi - \alpha| \ge H(\alpha)^{-(d+1)-\varepsilon}$.

### 29. Unified p-adic Lindemann–Weierstrass–Baker Theorem
**File:** [`PadicLindemannBaker.lean`](PadicLindemannBaker.lean) (2,075 lines) · **Ref:** [Lindemann–Weierstrass theorem (Wikipedia)](https://en.wikipedia.org/wiki/Lindemann%E2%80%93Weierstrass_theorem) · [`PadicSchanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicSchanuel.lean)

Proves `isLog_exists` via `Module.Baer.of_divisible` and, assuming `PadicSchanuel` + `PadicLogarithms`, proves standalone $p$-adic Lindemann–Weierstrass and joint algebraic independence of $\exp_p(\alpha_i), \log_p(\beta_j)$ over $\overline{\mathbb{Q}}$.

### 30. Asymptotic Fermat's Last Theorem over Every Number Field & Vojta's Uniform S-Unit Bound
**File:** [`NumberFieldFLTAndVojta.lean`](NumberFieldFLTAndVojta.lean) · **Ref:** [Vojta's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vojta%27s_conjecture) · [`SharpHigherABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean)

Assuming `SharpHigherABCStatement` at $n=2$ ($P=1$), proves Asymptotic FLT over every number field $K$ (excluding solutions where both $x/z$ and $y/z$ are roots of unity, via Northcott) and Vojta's uniform bounded-degree $S$-unit and exceptional-unit height bounds.

### 31. Exact Two-Sided Exponent ω_det = ω_inv = ω_solve = 9/4 over Every Field
**File:** [`BaurStrassenDetInv.lean`](BaurStrassenDetInv.lean) (8,432 lines) · **Ref:** [Baur–Strassen theorem (Wikipedia)](https://en.wikipedia.org/wiki/Baur%E2%80%93Strassen_theorem) · [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean)

Over **every field $F$** (including all finite fields and $\mathrm{char}(F) = 2$), proves **unconditionally** the two-sided asymptotic complexity equivalences `omega_eq_omegaInv`, `omega_eq_omegaSolve`, and `omega_eq_omegaDet` ($\omega_{\mathrm{inv}}(F) = \omega_{\mathrm{solve}}(F) = \omega_{\det}(F) = \omega(F)$) by formalizing Strassen's (1969) block Schur-complement recursion (upper bounds), Baur–Strassen's (1983) reverse-mode differentiation ($\nabla \det(X) = \det(X)(X^{-1})^T$), and Strassen's (1973) degree-2 division elimination over finite extensions (`AlgebraicClosure F` + descent). Assuming OpenAI's `SquareExponentFormula` or `RectangularExponentFormula`, deduces $\omega_{\det}(F) = \omega_{\mathrm{inv}}(F) = \omega_{\mathrm{solve}}(F) = 9/4$. *(Scope note: `DivProgram` counts total arithmetic gates `{+, -, *, /}` at cost 1 matching `OAI.MatrixAlgorithm.cost`, and `NoDivZero` / `FormalCorrect` are formulated over the rational function field $F(X)$ at generic points.)*

### 32. Littlewood's L(1, χ) Bounds, Dirichlet Class Number Formula & Gauss's h(-D) ≫ √D / log log D
**File:** [`LittlewoodGaussClassNumber.lean`](LittlewoodGaussClassNumber.lean) (4,130 lines) · **Ref:** [Class number problem (Wikipedia)](https://en.wikipedia.org/wiki/Class_number_problem) · [`ExtendedRiemannHypothesis.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean)

Assuming strip nonvanishing `GRH` (`DirichletCharacter.LFunction χ s ≠ 0` on $1/2 < \mathrm{Re}(s) < 1$ for primitive $\chi$, which is strictly weaker than and implied by `OAI.GeneralizedRiemannHypothesis`), proves from scratch:
- **Littlewood's (1928) effective bounds**: $C_1 / \log\log q \le \|L(1, \chi)\| \le C_2 \log\log q$ for all $q \ge 3$ and nontrivial $\chi \neq 1$ (via Borel–Carathéodory, Hadamard three-circles, Chebyshev $\psi$, and Mertens estimates).
- **Dedekind zeta factorization & Dirichlet class number formula**: $\zeta_K(s) = \zeta(s) L(s, \chi_{-D})$ (via Kummer–Dedekind splitting) and $\frac{2\pi h(K)}{w_K \sqrt{D}} = \|L(1, \chi_{-D})\|$ for every imaginary quadratic number field $K$.
- **Gauss's effective class number lower bound & effective class number problem**: $h(K) \ge c \frac{\sqrt{D}}{\log\log D}$ over all imaginary quadratic fields $K$ (instantiated on `NumberField.classNumber` and `NumberField.discr`), with an explicit closed-form cutoff $D_0(h_0)$ (`noncomputable` in Lean due to real arithmetic).

### 33. Miller's Deterministic Primality Test, Ankeny–Montgomery & Titchmarsh–Linnik under GRH
**File:** [`MillerAnkenyLinnik.lean`](MillerAnkenyLinnik.lean) (2,940 lines) · **Ref:** [Miller–Rabin primality test (Wikipedia)](https://en.wikipedia.org/wiki/Miller%E2%80%93Rabin_primality_test) · [`ExtendedRiemannHypothesis.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean)

Assuming the verbatim `OAI.GeneralizedRiemannHypothesis` from `ExtendedRiemannHypothesis.lean`, proves:
- **Ankeny–Montgomery & least quadratic nonresidue**: for every $q \ge 2$ and nontrivial primitive $\chi \pmod q$, there exists $a \ge 1$ with $\chi(a) \notin \{0, 1\}$ and $a \le 2^{60} (\log q)^2 (\log\log(q+16))^4$ (with corollary for odd primes $p$).
- **Miller's (1976) deterministic primality test**: defines a genuinely computable `millerTest` (verified by `#eval`), proving `miller_test_iff_prime : millerTest (2^60) n = true ↔ Nat.Prime n` for all $n \in \mathbb{N}$ alongside the unconditional poly-log base bound `millerBound_le` *(note: formalizes an explicit computable poly-time decision procedure rather than a formal Turing-machine `PRIMES ∈ P` predicate, with certified constant $2^{60}$)*.
- **Titchmarsh–Linnik under GRH**: for every $q \ge 2$ and $\gcd(a, q) = 1$, there exists a prime $p \equiv a \pmod q$ with $p \le 2^{64} \varphi(q)^2 (\log q)^6$.

### 34. Silverman's Quantitative Non-Wieferich & Non-Wall–Sun–Sun Primes
**File:** [`SilvermanNonWieferich.lean`](SilvermanNonWieferich.lean) (1,922 lines) · **Ref:** [Wieferich prime (Wikipedia)](https://en.wikipedia.org/wiki/Wieferich_prime) · [Wall–Sun–Sun prime (Wikipedia)](https://en.wikipedia.org/wiki/Wall%E2%80%93Sun%E2%80%93Sun_prime) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean)

Directly importing `EffectiveRoth.OAI.ExplicitABCBound`, proves Silverman's (1988) quantitative non-Wieferich prime bound $\pi_{\mathrm{NW}}(a; X) \ge c(a) \log X$ for every integer $a \ge 2$ (and infinitude of non-Wieferich primes base $a$), and the quantitative non-Wall–Sun–Sun (Fibonacci–Wieferich) prime bound $\pi_{\mathrm{NWSS}}(X) \ge c \log X$ via $L_n^2 + 4 = 5 F_n^2$ (using the exact standard definitions `¬ p ∣ a ∧ ¬ p^2 ∣ a^(p-1) - 1` and `p ≠ 2, 5 ∧ ¬ p^2 ∣ F_{p - (p/5)}`). *(Note: theorem signatures existentially quantify $c > 0$ and $X_0$, constructed explicitly inside the proofs from `OAI.cutoff (1/7)` and `OAI.cutoff (1/15)`.)*

### 35. Constant-Base C_b^k Exact k-Hitting-Set Kernelization, Minimal-Transversal Support & Monotone k-DNF Compression
**File:** [`SunflowerKernelization.lean`](SunflowerKernelization.lean) (1,191 lines) · **Ref:** [Sunflower (mathematics) (Wikipedia)](https://en.wikipedia.org/wiki/Sunflower_(mathematics)) · [`Sunflower.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Sunflower.lean)

Assuming verbatim `OAI.ErdosRadoSunflower`, upgrades three classical sunflower reductions from $k! b^k$ to constant-base $C_b^k$ (unstated in `openai/math`, first Lean 4 formalizations here): (1) combinatorial existence of an exact $b$-hitting-set kernel $H^* \subseteq H$ of size $\le C_b^k$ for every $k$-uniform hypergraph (`exact_hittingSet_kernel_const_base`); (2) universal minimal-transversal vertex support $\le k C_b^k$ and LYM enumeration bound $\le \binom{k C_b^k}{b} \le (k C_b^k)^b$ (`minimal_hittingSet_union_card_le`, `minimal_hittingSet_count_le`); and (3) constant-base one-sided monotone $(\le k)$-DNF compression (`monotone_kDNF_const_base_compression_biased`, `monotone_kDNF_const_base_compression`) with `Bernoulli(p)^n` false-positive bound $\le \frac{|F|}{r-1}(1 - p^k)^r$. *(Scope note: proves combinatorial kernel existence rather than a poly-time algorithm, and the DNF base $B = 2C(r)$ depends on $r$.)*
