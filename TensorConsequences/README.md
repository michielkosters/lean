# Consequences of Tensor Geometry (`TensorConsequences`)

Zero-`sorry`, warning-free Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`) formalizations of **25 consequences** of OpenAI's **Euclidean Tensor Geometry** ([Family 379](https://github.com/openai/math/blob/main/lean/docs/379.md), Nov 24, 2026) and **Arithmetic Tensor Geometry** ([Family 382](https://github.com/openai/math/blob/main/lean/docs/382.md), [Family 383](https://github.com/openai/math/blob/main/lean/docs/383.md), [Family 384](https://github.com/openai/math/blob/main/lean/docs/384.md), Dec 12, 2026), authored and verified using **Gemini Neon**.

Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`. Each module is self-contained on Mathlib `v4.36.0` and takes its [`openai/math`](https://github.com/openai/math) hypothesis explicitly as a `Prop` parameter (verbatim `ComparatorChallenges` interfaces, except for the 4 explicitly noted wrappers implied by internal `openai/math` proofs: `PermanentNotInVP`, `OddZetaInCurvePeriodField`, `CatalanInCurvePeriodField`, `CatalanAlgIndepOverPiOddZeta`).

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

---

## Part II: First Lean 4 Formalizations of Famous Classical Implications

Classical conditional implications (or theorems explicitly flagged as *unformalized* in `openai/math`), given their first verified Lean 4 formalizations here.

### 10. Valiant's Permanent vs. Determinant over Every Field of char ≠ 2
**File:** [`PermVsDet.lean`](PermVsDet.lean) (1,249 lines) · **Ref:** [VP (complexity) (Wikipedia)](https://en.wikipedia.org/wiki/VP_(complexity)) · [`Separation.lean`](https://github.com/openai/math/blob/main/lean/OAI/Computability/VPVNP/Separation.lean)

Formalizes **Berkowitz's 1984 division-free $O(n^4)$ Toeplitz algorithm** over every commutative ring (`det_circuit_size_le`, `detFamily_in_VP` over every field $F$) and deduces `¬ HasPolyDetComplexity F` (no polynomial-size affine determinantal representation of $\mathrm{Perm}_n$ for all $n$) over every field of $\mathrm{char}(F) \neq 2$ from `PermanentNotInVP` (implied by OpenAI's `Separation.corollary12`).

### 11. Exact Ω(J n √(log n)) Lower Bound for Bilinear Polynomial Multiplication over ℂ
**File:** [`PolyMultLowerBound.lean`](PolyMultLowerBound.lean) (1,341 lines) · **Ref:** [Multiplication algorithm (Wikipedia)](https://en.wikipedia.org/wiki/Multiplication_algorithm#Fourier_transform_methods) · [`379.md`](https://github.com/openai/math/blob/main/lean/docs/379.md)

Formalizes the lower bound **explicitly flagged as unformalized** in OpenAI's `lean/docs/379.md`: assuming `BatchedFourierComplexityTheorem`, via Bluestein's cyclic chirp factorization (even and odd $n$), every structured `BilinearCircuit` over $\mathbb{C}$ computing $J \ge 1$ independent polynomial products or cyclic convolutions requires $\mathrm{size}(C) \ge c \cdot J n \sqrt{\log_2 n}$.

### 12. Chowla & Gun–Murty–Rath Conjectures: Joint Algebraic Independence of {π} ∪ {L(χ, 1)}
**File:** [`DirichletLIndependence.lean`](DirichletLIndependence.lean) (1,279 lines) · **Ref:** [Dirichlet L-function (Wikipedia)](https://en.wikipedia.org/wiki/Dirichlet_L-function) · [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean)

Assuming `ComplexLogarithms.algebraicIndependent_logarithms`, proves **joint algebraic independence over $\overline{\mathbb{Q}}$** of $\{\pi\} \cup \{L(\chi, 1) : \chi \text{ primitive even},\; q_\chi > 1\}$ across all moduli simultaneously (Gun–Murty–Rath 2011), **Chowla's Conjecture** (Baker–Birch–Wirsing 1973), and **transcendence of $L(\chi, 1)$** for every nontrivial primitive $\chi$ (unconditionally known since Baker 1966).

### 13. Full 1981 Erdős–Woods Conjecture & Finiteness of Erdős #850
**File:** [`ErdosWoods.lean`](ErdosWoods.lean) (276 lines) · **Ref:** [Erdős–Woods number (Wikipedia)](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Woods_number) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean)

Assuming `ExplicitABCBound`, proves Langevin's effective $k=3$ bound $y < (\mathrm{cutoff}(1/2))^2$ (finiteness of the set in Erdős #850; note upstream `ErdosProblems/850.lean` asks for existence, not finiteness) and the **full 1981 Erdős–Woods Conjecture (zero exceptions)** with explicit threshold $K = 2(\mathrm{cutoff}(1/2))^2 + 3$ via Bertrand's postulate.

### 14. Effective Granville–Langevin Conjecture
**File:** [`EffectiveGranvilleLangevin.lean`](EffectiveGranvilleLangevin.lean) · **Ref:** [abc conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Abc_conjecture) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean)

Assuming `ExplicitABCBound`, reuses `EffectiveRoth.Belyi` and `EffectiveRoth.RadicalBound` to prove $\mathrm{rad}(|F(x,y)|) \ge C_{\mathrm{eff}}(F, \varepsilon)\max(|x|,|y|)^{d-2-\varepsilon}$ for every squarefree binary form of degree $d \ge 3$ with an explicit positive constant (defined over $\mathbb{R}$, `noncomputable` in Lean).

### 15. Effective Thue–Mahler, Coprime Effective Thue & Effective Mordell
**File:** [`EffectiveThueMahler.lean`](EffectiveThueMahler.lean) · **Ref:** [Thue–Mahler equation (Wikipedia)](https://en.wikipedia.org/wiki/Thue%E2%80%93Mahler_equation) · [Mordell's equation (Wikipedia)](https://en.wikipedia.org/wiki/Mordell_curve)

Assuming `ExplicitABCBound`, proves explicit (real-valued, `noncomputable` in Lean) bounds and finiteness for coprime **Thue–Mahler** solutions $F(x,y) = m \prod_{p \in S} p^{z_p}$, coprime **Thue** solutions $F(x,y) = m$, **Mordell** solutions $y^2 = x^3 + k$ ($|x| \le C_\varepsilon |k|^{2+\varepsilon}$, no coprimality required), and coprime integer solutions to $y^2 = x^3 + k u$ ($u > 0$ an $S$-unit, bounding $|x|$).

### 16. Effective Semistable Szpiro over ℚ
**File:** [`EffectiveSzpiro.lean`](EffectiveSzpiro.lean) (1,183 lines) · **Ref:** [Szpiro's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Szpiro%27s_conjecture) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean)

Formalized natively on Mathlib's `WeierstrassCurve`: assuming `ExplicitABCBound`, proves **Effective Semistable Szpiro over $\mathbb{Q}$** ($|\Delta|$ and $\max(|c_4|^3, |c_6|^2, 1728|\Delta|) \le C_\varepsilon \mathrm{rad}(|\Delta|)^{6+\varepsilon}$ when $\gcd(c_4, \Delta) = 1$), plus a $p \ge 5$-minimal conductor version (retaining an explicit `{2,3}`-primary factor `gcdTwoThreePart W`) and a direct `number_field_abc` specialization to $c_4^3 - c_6^2 = 1728\Delta$ over number fields $K$ (which retains $c_4, c_6$ inside `OAI.radical`).

### 17. Waldschmidt's Three & Strong Five Exponentials Conjectures
**File:** [`FiveExponentials.lean`](FiveExponentials.lean) (632 lines) · **Ref:** [Four exponentials conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Four_exponentials_conjecture) · [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean)

Assuming `ComplexLogarithms.algebraicIndependent_logarithms` (and `SchanuelConjecture`), proves Waldschmidt's Three Exponentials Conjecture, Strong Five Exponentials Conjecture, transcendence of $\alpha^{\log\beta}$ and $e^{\pi^2}$, and joint algebraic independence of $\{e, \pi, \log p_1, \dots, \log p_k\}$ over $\overline{\mathbb{Q}}$.

### 18. Determinant Has No Polynomial-Size Arithmetic Formulas (Det ∉ VF)
**File:** [`DetNotInVF.lean`](DetNotInVF.lean) (625 lines) · **Ref:** [VP (complexity) (Wikipedia)](https://en.wikipedia.org/wiki/VP_(complexity)) · [`ArithmeticHierarchy.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ArithmeticHierarchy.lean)

Formalizes Valiant's (1979) ABP-to-Det reduction and deduces `detFamily F ∉ VF F` over every field $F$ from `VF F ⊂ VBP F`.

### 19. Mahler S-Number Classification of π (Type 1) & Wirsing Bound
**File:** [`MahlerClassificationPi.lean`](MahlerClassificationPi.lean) (807 lines) · **Ref:** [Mahler's classification (Wikipedia)](https://en.wikipedia.org/wiki/Transcendental_number#Mahler's_classification) · [`PiPolynomialApproximation.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PiPolynomialApproximation.lean)

Assuming `PiPolynomialApproximation` / `CurvePeriodApproximation`, proves $\pi$ (and every transcendental real curve period) has $w_d = d$, `mahlerType = 1`, `mahlerClass = .S` (not Liouville, $T$-, or $U$-number), and obeys Wirsing's degree-$d$ bound $|\xi - \alpha| \ge H(\alpha)^{-(d+1)-\varepsilon}$.

### 20. Unified p-adic Lindemann–Weierstrass–Baker Theorem
**File:** [`PadicLindemannBaker.lean`](PadicLindemannBaker.lean) (2,075 lines) · **Ref:** [Lindemann–Weierstrass theorem (Wikipedia)](https://en.wikipedia.org/wiki/Lindemann%E2%80%93Weierstrass_theorem) · [`PadicSchanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicSchanuel.lean)

Proves `isLog_exists` via `Module.Baer.of_divisible` and, assuming `PadicSchanuel` + `PadicLogarithms`, proves standalone $p$-adic Lindemann–Weierstrass and joint algebraic independence of $\exp_p(\alpha_i), \log_p(\beta_j)$ over $\overline{\mathbb{Q}}$.

### 21. Asymptotic Fermat's Last Theorem over Every Number Field & Vojta's Uniform S-Unit Bound
**File:** [`NumberFieldFLTAndVojta.lean`](NumberFieldFLTAndVojta.lean) · **Ref:** [Vojta's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vojta%27s_conjecture) · [`SharpHigherABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean)

Assuming `SharpHigherABCStatement` at $n=2$ ($P=1$), proves Asymptotic FLT over every number field $K$ (excluding solutions where both $x/z$ and $y/z$ are roots of unity, via Northcott) and Vojta's uniform bounded-degree $S$-unit and exceptional-unit height bounds.

### 22. Exact Two-Sided Exponent ω_det = ω_inv = ω_solve = 9/4 over Every Field
**File:** [`BaurStrassenDetInv.lean`](BaurStrassenDetInv.lean) (8,432 lines) · **Ref:** [Baur–Strassen theorem (Wikipedia)](https://en.wikipedia.org/wiki/Baur%E2%80%93Strassen_theorem) · [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean)

Over **every field $F$** (including all finite fields and $\mathrm{char}(F) = 2$), proves **unconditionally** the two-sided asymptotic complexity equivalences `omega_eq_omegaInv`, `omega_eq_omegaSolve`, and `omega_eq_omegaDet` ($\omega_{\mathrm{inv}}(F) = \omega_{\mathrm{solve}}(F) = \omega_{\det}(F) = \omega(F)$) by formalizing Strassen's (1969) block Schur-complement recursion (upper bounds), Baur–Strassen's (1983) reverse-mode differentiation ($\nabla \det(X) = \det(X)(X^{-1})^T$), and Strassen's (1973) degree-2 division elimination over finite extensions (`AlgebraicClosure F` + descent). Assuming OpenAI's `SquareExponentFormula` or `RectangularExponentFormula`, deduces $\omega_{\det}(F) = \omega_{\mathrm{inv}}(F) = \omega_{\mathrm{solve}}(F) = 9/4$. *(Scope note: `DivProgram` counts total arithmetic gates `{+, -, *, /}` at cost 1 matching `OAI.MatrixAlgorithm.cost`, and `NoDivZero` / `FormalCorrect` are formulated over the rational function field $F(X)$ at generic points.)*

### 23. Littlewood's L(1, χ) Bounds, Dirichlet Class Number Formula & Gauss's h(-D) ≫ √D / log log D
**File:** [`LittlewoodGaussClassNumber.lean`](LittlewoodGaussClassNumber.lean) (4,130 lines) · **Ref:** [Class number problem (Wikipedia)](https://en.wikipedia.org/wiki/Class_number_problem) · [`ExtendedRiemannHypothesis.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean)

Assuming strip nonvanishing `GRH` (`DirichletCharacter.LFunction χ s ≠ 0` on $1/2 < \mathrm{Re}(s) < 1$ for primitive $\chi$, which is strictly weaker than and implied by `OAI.GeneralizedRiemannHypothesis`), proves from scratch:
- **Littlewood's (1928) effective bounds**: $C_1 / \log\log q \le \|L(1, \chi)\| \le C_2 \log\log q$ for all $q \ge 3$ and nontrivial $\chi \neq 1$ (via Borel–Carathéodory, Hadamard three-circles, Chebyshev $\psi$, and Mertens estimates).
- **Dedekind zeta factorization & Dirichlet class number formula**: $\zeta_K(s) = \zeta(s) L(s, \chi_{-D})$ (via Kummer–Dedekind splitting) and $\frac{2\pi h(K)}{w_K \sqrt{D}} = \|L(1, \chi_{-D})\|$ for every imaginary quadratic number field $K$.
- **Gauss's effective class number lower bound & effective class number problem**: $h(K) \ge c \frac{\sqrt{D}}{\log\log D}$ over all imaginary quadratic fields $K$ (instantiated on `NumberField.classNumber` and `NumberField.discr`), with an explicit closed-form cutoff $D_0(h_0)$ (`noncomputable` in Lean due to real arithmetic).

### 24. Miller's Deterministic Primality Test, Ankeny–Montgomery & Titchmarsh–Linnik under GRH
**File:** [`MillerAnkenyLinnik.lean`](MillerAnkenyLinnik.lean) (2,940 lines) · **Ref:** [Miller–Rabin primality test (Wikipedia)](https://en.wikipedia.org/wiki/Miller%E2%80%93Rabin_primality_test) · [`ExtendedRiemannHypothesis.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean)

Assuming the verbatim `OAI.GeneralizedRiemannHypothesis` from `ExtendedRiemannHypothesis.lean`, proves:
- **Ankeny–Montgomery & least quadratic nonresidue**: for every $q \ge 2$ and nontrivial primitive $\chi \pmod q$, there exists $a \ge 1$ with $\chi(a) \notin \{0, 1\}$ and $a \le 2^{60} (\log q)^2 (\log\log(q+16))^4$ (with corollary for odd primes $p$).
- **Miller's (1976) deterministic primality test**: defines a genuinely computable `millerTest` (verified by `#eval`), proving `miller_test_iff_prime : millerTest (2^60) n = true ↔ Nat.Prime n` for all $n \in \mathbb{N}$ alongside the unconditional poly-log base bound `millerBound_le` *(note: formalizes an explicit computable poly-time decision procedure rather than a formal Turing-machine `PRIMES ∈ P` predicate, with certified constant $2^{60}$)*.
- **Titchmarsh–Linnik under GRH**: for every $q \ge 2$ and $\gcd(a, q) = 1$, there exists a prime $p \equiv a \pmod q$ with $p \le 2^{64} \varphi(q)^2 (\log q)^6$.

### 25. Silverman's Quantitative Non-Wieferich & Non-Wall–Sun–Sun Primes
**File:** [`SilvermanNonWieferich.lean`](SilvermanNonWieferich.lean) (1,922 lines) · **Ref:** [Wieferich prime (Wikipedia)](https://en.wikipedia.org/wiki/Wieferich_prime) · [Wall–Sun–Sun prime (Wikipedia)](https://en.wikipedia.org/wiki/Wall%E2%80%93Sun%E2%80%93Sun_prime) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean)

Directly importing `EffectiveRoth.OAI.ExplicitABCBound`, proves Silverman's (1988) quantitative non-Wieferich prime bound $\pi_{\mathrm{NW}}(a; X) \ge c(a) \log X$ for every integer $a \ge 2$ (and infinitude of non-Wieferich primes base $a$), and the quantitative non-Wall–Sun–Sun (Fibonacci–Wieferich) prime bound $\pi_{\mathrm{NWSS}}(X) \ge c \log X$ via $L_n^2 + 4 = 5 F_n^2$ (using the exact standard definitions `¬ p ∣ a ∧ ¬ p^2 ∣ a^(p-1) - 1` and `p ≠ 2, 5 ∧ ¬ p^2 ∣ F_{p - (p/5)}`). *(Note: theorem signatures existentially quantify $c > 0$ and $X_0$, constructed explicitly inside the proofs from `OAI.cutoff (1/7)` and `OAI.cutoff (1/15)`.)*
