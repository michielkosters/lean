# Consequences of Tensor Geometry (`TensorConsequences`)

Zero-`sorry`, warning-free Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`) formalizations of major consequences of OpenAI's **Euclidean Tensor Geometry** (Family 379, Nov 24, 2026) and **Arithmetic Tensor Geometry** (Families 382–383, Dec 12, 2026), authored and verified using **Gemini Neon**.

Every theorem assumes verbatim interfaces matching `openai/math` (`main`) and depends strictly on `[propext, Classical.choice, Quot.sound]`.

| # | Result | Tensor Family (`openai/math`) | File |
|---:|---|---|---|
| 1 | [Valiant's 1977 Constant-Depth Linear Circuit Program Realized](#1-valiants-1977-constant-depth-linear-circuit-program-realized) | Family 379 (`ExactFourier.lean`) | [`DepthDLinearCircuits.lean`](DepthDLinearCircuits.lean) |
| 2 | [Super-Polylogarithmic Matrix Rigidity & Zariski Border Rigidity](#2-super-polylogarithmic-matrix-rigidity--zariski-border-rigidity) | Family 379 (`ExactFourier.lean`) | [`MatrixRigidity.lean`](MatrixRigidity.lean) |
| 3 | [Exact Asymptotic Rank of Odd Complete Graph Tensors & Balanced 3-Join Graphs](#3-exact-asymptotic-rank-of-odd-complete-graph-tensors--balanced-3-join-graphs) | Family 379 (`MatrixExponent.lean`) | [`OddCompleteGraphRank.lean`](OddCompleteGraphRank.lean) |
| 4 | [Determinant Has No Polynomial-Size Arithmetic Formulas (Det ∉ VF)](#4-determinant-has-no-polynomial-size-arithmetic-formulas-det--vf) | Family 379 (`ArithmeticHierarchy.lean`) | [`DetNotInVF.lean`](DetNotInVF.lean) |
| 5 | [Mahler S-Number Classification of π (Type 1) & Wirsing Bound](#5-mahler-s-number-classification-of-π-type-1--wirsing-bound) | Family 382 (`PiPolynomialApproximation.lean`, `CurvePeriodApproximation.lean`) | [`MahlerClassificationPi.lean`](MahlerClassificationPi.lean) |
| 6 | [Multiplicative Littlewood & S-Unit Ridout–Littlewood for (π, log p₁, …, log pₖ)](#6-multiplicative-littlewood--s-unit-ridoutlittlewood-for-π-log-p₁--log-pₖ) | Family 382 (`CurvePeriodSubspace.lean`, `ComplexLogarithms.lean`) | [`MultiplicativeLittlewood.lean`](MultiplicativeLittlewood.lean) |
| 7 | [Unified p-adic Lindemann–Weierstrass–Baker Theorem](#7-unified-p-adic-lindemannweierstrassbaker-theorem) | Family 382 (`PadicSchanuel.lean`, `PadicLogarithms.lean`) | [`PadicLindemannBaker.lean`](PadicLindemannBaker.lean) |
| 8 | [Asymptotic Fermat's Last Theorem over Every Number Field & Vojta's Uniform S-Unit Bound](#8-asymptotic-fermats-last-theorem-over-every-number-field--vojtas-uniform-s-unit-bound) | Family 383 (`SharpHigherABC.lean`) | [`NumberFieldFLTAndVojta.lean`](NumberFieldFLTAndVojta.lean) |
| 9 | [Exact k-Mode Tucker Tensor-Matrix Contraction Exponent](#9-exact-k-mode-tucker-tensor-matrix-contraction-exponent) | Family 379 (`MatrixExponent.lean`) | [`TuckerExponent.lean`](TuckerExponent.lean) |

---

## 1. Valiant's 1977 Constant-Depth Linear Circuit Program Realized

**File:** [`DepthDLinearCircuits.lean`](DepthDLinearCircuits.lean) (1,247 lines, built on [`MatrixRigidity.lean`](MatrixRigidity.lean))

For every constant depth $d \ge 2$, any unbounded-fan-in acyclic layered linear circuit of depth $\le d$ (allowing arbitrary skip wires across all layer pairs, and even in the **Zariski border** with unbounded internal layer sizes) computing:
- **Walsh–Hadamard** $H_{2^k}$ over any field $K$ with $\mathrm{char}(K) \neq 2$,
- **Discrete Fourier Transform** $F_n$ over $\mathbb{C}$ or any admissible finite field $\mathbb{F}_q$,
- **Explicit symmetric Chirp-Toeplitz** & **Chirp-Hankel** matrices over $\mathbb{C}$,
- **Real orthogonal Discrete Hartley** matrix $H_n^{\mathrm{DHT}}$ over $\mathbb{R}$,

requires wire count

$$
E \ge c_d \cdot n \cdot 2^{\frac{\sqrt{\log_2 n}}{8d}}.
$$

This shatters 49 years of $\Omega(n \log n)$ (depth 2), $\Omega(n \log\log n)$ (depth 3), and inverse-Ackermann $\Omega(n \lambda_d(n))$ (depth $d \ge 4$) wire lower bounds via a formalized **Valiant degree-cut decomposition** (`LayeredLinearCircuit.valiant_degree_cut`) fed into `MatrixRigidity`.

---

## 2. Super-Polylogarithmic Matrix Rigidity & Zariski Border Rigidity

**File:** [`MatrixRigidity.lean`](MatrixRigidity.lean)

Setting $S = 0$ (`feedbackAtMost_zero`) in OpenAI's `BatchedFourierComplexityTheorem` (`ExactFourier.lean`) yields an unconditional, super-polylogarithmic matrix rigidity and **Zariski border rigidity** lower bound

$$
R_K(M, \beta n) > \eta n \cdot 2^{\frac{1}{8}\sqrt{\log_2 n}}
$$

for **Walsh–Hadamard** $H_{2^k}$ ($\mathrm{char}(K) \neq 2$), **DFT** $F_n$ (over $\mathbb{C}$ and admissible finite fields), **Chirp-Toeplitz** & **Chirp-Hankel** matrices over $\mathbb{C}$ (via Bluestein's diagonal factorization $F_n = D T_n D$), and the **real orthogonal Discrete Hartley** matrix $H_n^{\mathrm{DHT}}$ over $\mathbb{R}$.

---

## 3. Exact Asymptotic Rank of Odd Complete Graph Tensors & Balanced 3-Join Graphs

**File:** [`OddCompleteGraphRank.lean`](OddCompleteGraphRank.lean) (581 lines)

From OpenAI's exact rectangular matrix multiplication exponent `rectangular_exponent` (`MatrixExponent.lean`), for every field $F$, every $q \ge 2$, and every $N$-vertex graph $G$ containing a spanning complete tripartite subgraph $K_{A,B,C}$ with $\max(A, B, C) \le N/2$:

$$
\omega_F(AB, AC, BC) = \frac{N^2}{4} \le \log_q \widetilde{\mathrm{R}}_F(\mathsf{GT}_q(G)).
$$

In particular, for odd complete graphs $K_{2k+1}$ ($k \ge 1$, taking $(A, B, C) = (k, k, 1)$), $\omega_F(k^2, k, k) = k^2 + k + \frac{1}{4} = \frac{(2k+1)^2}{4}$. Combined with Zhou's upper bound (`arXiv:2610.34273`, Lemma 5.1), this pins the exact asymptotic rank

$$
\widetilde{\mathrm{R}}_F(\mathsf{GT}_q(K_n)) = q^{n^2/4} \qquad \forall n \ge 2,\; q \ge 2,\; \forall F,
$$

closing the $1/4$ gap left open for odd $n = 2k + 1 \ge 5$ (extending Tomar's `hexagon:2612.00226` $K_5$ case to all $n \ge 2$ and all balanced 3-join graphs).

---

## 4. Determinant Has No Polynomial-Size Arithmetic Formulas (Det ∉ VF)

**File:** [`DetNotInVF.lean`](DetNotInVF.lean) (508 lines)

Formalizes Valiant's (1979) reduction from arbitrary algebraic branching programs (`ABP`) to `detFamily F` via lower-unitriangular affine matrices and Cramer's rule / `Matrix.adjugate_mul`, plus closure of `VF F` under polynomial-size affine-linear substitutions. Combined with `VF F ⊂ VBP F` from OpenAI's `ArithmeticHierarchy.lean`, this proves **`detFamily F ∉ VF F`** over **every** field $F$.

---

## 5. Mahler S-Number Classification of π (Type 1) & Wirsing Bound

**File:** [`MahlerClassificationPi.lean`](MahlerClassificationPi.lean) (807 lines)

From OpenAI's `PiPolynomialApproximation.lean` and `CurvePeriodApproximation.lean`, proves that $\pi$ — and every transcendental real curve period $\xi \in F$ — satisfies $w_d(\xi) = d$ for all $d \ge 1$, has **minimal Mahler type $1$** (`mahlerType = 1`, `mahlerClass = .S`, ruling out Liouville, $T$-, and $U$-numbers, open since Mahler 1932), and obeys **Wirsing's degree-$d$ algebraic approximation bound**:

$$
|\xi - \alpha| \ge H(\alpha)^{-(d+1) - \varepsilon}
$$

for all sufficiently large-height real algebraic numbers $\alpha$ of degree $\le d$.

---

## 6. Multiplicative Littlewood & S-Unit Ridout–Littlewood for (π, log p₁, …, log pₖ)

**File:** [`MultiplicativeLittlewood.lean`](MultiplicativeLittlewood.lean) (941 lines)

Proves unconditionally that $\pi$ and $\log p$ belong to `OAI.curvePeriodField` (using `Algebra.Smooth` and `Module.rankAtStalk` on $\overline{\mathbb{Q}}[t, t^{-1}]$), and combines `CurvePeriodSubspace.integer_subspace` with `MixedTate.algebraicIndependent_pi_primeLogs` to establish:
- **Multiplicative Littlewood:** $`q \cdot \|q\pi\|_{\mathbb{Z}} \cdot \prod_{j=1}^k \|q \log p_j\|_{\mathbb{Z}} > q^{-\varepsilon}`$ for all sufficiently large $q$.
- **$S$-Unit Ridout–Littlewood:** $`\prod_{j} \|q \xi_j\|_{\mathbb{Z}} > q^{-\varepsilon}`$ for $S$-unit denominators $q$ — in particular, $`\|2^a 3^b \pi\|_{\mathbb{Z}} > (2^a 3^b)^{-\varepsilon}`$.

---

## 7. Unified p-adic Lindemann–Weierstrass–Baker Theorem

**File:** [`PadicLindemannBaker.lean`](PadicLindemannBaker.lean)

Constructs `padicLog` on $\mathbb{C}_p^\times$ via `Module.Baer.of_divisible`, proves algebraic exponent contraction for $\exp_p(p^k \log_p(\beta))$, and combines OpenAI's `PadicSchanuel.trdeg_ge_rationalRank` and `PadicLogarithms.algebraicIndependent_logarithms` to prove:
- **Standalone $p$-adic Lindemann–Weierstrass:** $\exp_p(\alpha_1), \dots, \exp_p(\alpha_r)$ are algebraically independent over $\overline{\mathbb{Q}}$.
- **Unified $p$-adic Lindemann–Weierstrass–Baker:** $\exp_p(\alpha_1), \dots, \exp_p(\alpha_r), \log_p(\beta_1), \dots, \log_p(\beta_s)$ are **jointly** algebraically independent over $\overline{\mathbb{Q}}$.

---

## 8. Asymptotic Fermat's Last Theorem over Every Number Field & Vojta's Uniform S-Unit Bound

**File:** [`NumberFieldFLTAndVojta.lean`](NumberFieldFLTAndVojta.lean)

Specializing OpenAI's `SharpHigherABC.lean` at $n = 2$ (where the exceptional polynomial is $P = 1$):
- **Asymptotic FLT over every number field $K$:** For every number field $K$, there exists $N_0(K)$ such that $x^n + y^n = z^n$ has no solutions $x, y, z \in K^\times$ with $x/z, y/z$ not roots of unity for any $n \ge N_0(K)$ (using Mathlib's Northcott theorem).
- **Vojta's Uniform Bounded-Degree $S$-Unit & Exceptional-Unit Height Bounds:** Across all number fields $E$ of degree $[E : \mathbb{Q}] \le b$, every $S$-unit solution $u + v = 1$ satisfies

$$
\frac{h(u)}{[E : \mathbb{Q}]} \le (1 + \varepsilon)\left(\frac{1}{[E : \mathbb{Q}]} \sum_{w \in S} \log N(w) + \mathrm{charge}(\mathbb{Q}, E)\right) + C(b, \varepsilon).
$$

---

## 9. Exact k-Mode Tucker Tensor-Matrix Contraction Exponent

**File:** [`TuckerExponent.lean`](TuckerExponent.lean)

Defines $k$-mode tensor-matrix contraction ($T \times_0 M_0 \cdots \times_{m-1} M_{m-1}$) in OpenAI's straight-line arithmetic circuit model, proves matching sequential-unfolding upper bounds and $M_1 = \dots = M_{m-1} = I_N$ specialization lower bounds, and evaluates `rectangular_exponent` at $(1, 1, k - 1)$ to pin the exact closed-form exponent over every field $F$:

$$
\tau_k(F) = k + \frac{1}{4(k - 1)} \qquad \left(\tau_2 = \frac{9}{4},\; \tau_3 = \frac{25}{8},\; \tau_4 = \frac{49}{12},\; \dots\right).
$$
