# Consequences of Tensor Geometry (`TensorConsequences`)

Zero-`sorry`, warning-free Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`) formalizations of **14 major consequences** of OpenAI's **Euclidean Tensor Geometry** ([Family 379](https://github.com/openai/math/blob/main/lean/docs/379.md), Nov 24, 2026) and **Arithmetic Tensor Geometry** ([Family 382](https://github.com/openai/math/blob/main/lean/docs/382.md), [Family 383](https://github.com/openai/math/blob/main/lean/docs/383.md), Dec 12, 2026), authored and verified using **Gemini Neon**.

Every theorem assumes verbatim interfaces matching [`openai/math`](https://github.com/openai/math) (`main`) and depends strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Valiant's 1977 Constant-Depth Linear Circuit Program Realized

**File:** [`DepthDLinearCircuits.lean`](DepthDLinearCircuits.lean) (1,247 lines, built on [`MatrixRigidity.lean`](MatrixRigidity.lean))  
**References:** [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) · [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean)

For every constant depth $d \ge 2$, any unbounded-fan-in acyclic layered linear circuit of depth $\le d$ (allowing arbitrary skip wires across all layer pairs, and even in the **Zariski border** with unbounded internal layer sizes) computing Walsh–Hadamard $H_{2^k}$ ($\mathrm{char}(K) \neq 2$), DFT $F_n$, explicit symmetric Chirp-Toeplitz / Chirp-Hankel matrices over $\mathbb{C}$, or the real orthogonal Discrete Hartley matrix $H_n^{\mathrm{DHT}}$ over $\mathbb{R}$ requires wire count

$$
E \ge c_d \cdot n \cdot 2^{\frac{\sqrt{\log_2 n}}{8d}}.
$$

This shatters 49 years of $\Omega(n \log n)$ (depth 2), $\Omega(n \log\log n)$ (depth 3), and inverse-Ackermann $\Omega(n \lambda_d(n))$ (depth $d \ge 4$) wire lower bounds via a formalized **Valiant degree-cut decomposition** (`LayeredLinearCircuit.valiant_degree_cut`).

---

## 2. Full 1978 Lang–Waldschmidt Conjecture (Sharp Baker Theorem)

**File:** [`LangWaldschmidt.lean`](LangWaldschmidt.lean) (1,082 lines)  
**References:** [Baker's theorem (Wikipedia)](https://en.wikipedia.org/wiki/Baker%27s_theorem) · [Schanuel's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Schanuel%27s_conjecture) · [`Schanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Schanuel.lean) · [`CurvePeriodSubspace.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodSubspace.lean)

Cross-pollinating OpenAI's `Schanuel` and `CurvePeriodSubspace` via strong dimension-reduction induction over all exceptional subspaces proves the optimal Schmidt-exponent strengthening of Baker's 1970 Fields Medal theorem:
- **Homogeneous Lang–Waldschmidt:** For positive algebraic $\alpha_1, \dots, \alpha_m$ with $\mathbb{Q}$-linearly independent logarithms,

$$
\left|\sum_{j=1}^m b_j \log \alpha_j\right| \ge \|b\|_\infty^{-(m - 1) - \varepsilon}, \qquad \left|\prod_{j=1}^m \alpha_j^{b_j} - 1\right| \ge \|b\|_\infty^{-(m - 1) - \varepsilon}.
$$

- **Inhomogeneous + $\pi$ Lang–Waldschmidt:** When $i\pi, \log \alpha_1, \dots, \log \alpha_m$ are $\mathbb{Q}$-linearly independent,

$$
\left|b_0 + b_1 \pi + \sum_{j=1}^m b_{j+1} \log \alpha_j\right| \ge \|b\|_\infty^{-(m + 1) - \varepsilon}.
$$

---

## 3. Exact Ω(J n √(log n)) Lower Bound for Polynomial Multiplication & Cyclic Convolution

**File:** [`PolyMultLowerBound.lean`](PolyMultLowerBound.lean) (1,341 lines)  
**References:** [Multiplication algorithm (Wikipedia)](https://en.wikipedia.org/wiki/Multiplication_algorithm#Fourier_transform_methods) · [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean) · [`379.md`](https://github.com/openai/math/blob/main/lean/docs/379.md)

Closes the exact theorem explicitly flagged as *unformalized* in OpenAI's `lean/docs/379.md`: via **Bluestein's cyclic chirp factorization** (handling both even and odd $n$), every bilinear arithmetic circuit computing $J \ge 1$ independent polynomial products of degree $< n$ (or $J$ cyclic convolutions of length $n$) requires

$$
\mathrm{size}(C) \ge c \cdot J n \sqrt{\log_2 n}.
$$

Combined with OpenAI's $O_\varepsilon(n(\log n)^{1/2+\varepsilon})$ upper bound, this pins down the exact logarithmic exponent $1/2$ of polynomial multiplication.

---

## 4. Shattering the Systematic Data Structure ω(log² n) Barrier

**File:** [`SystematicDataStructures.lean`](SystematicDataStructures.lean) (29 main theorems)  
**References:** [Cell-probe model (Wikipedia)](https://en.wikipedia.org/wiki/Cell-probe_model) · [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) · [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean)

Unconditionally breaks the 45-year $\omega(\log^2 n)$ barrier (Dvir–Golovnev–Weinstein 2019; Ramamoorthy–Rashtchian 2020) all the way to average query probes

$$
\bar{t} > \eta \cdot 2^{\frac{\sqrt{\log_2 n}}{8}}
$$

for Walsh–Hadamard, DFT, Chirp-Toeplitz/Hankel, and Real Orthogonal Discrete Hartley across **three strictly stronger models**: (1) **Systematic linear** data structures with $r \le \beta n$ redundant cells, (2) **Feedback-augmented & Zariski-border** systematic data structures, and (3) **$C^1$ / Fréchet-differentiable non-linear** systematic data structures over $\mathbb{R}$ and $\mathbb{C}$ (via Mathlib's Chain Rule `HasFDerivAt.comp`).

---

## 5. Super-Polylogarithmic Matrix Rigidity & Zariski Border Rigidity

**File:** [`MatrixRigidity.lean`](MatrixRigidity.lean)  
**References:** [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) · [Walsh–Hadamard transform (Wikipedia)](https://en.wikipedia.org/wiki/Hadamard_transform) · [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean)

Setting $S = 0$ (`feedbackAtMost_zero`) in OpenAI's `BatchedFourierComplexityTheorem` yields an unconditional super-polylogarithmic matrix rigidity and **Zariski border rigidity** lower bound

$$
R_K(M, \beta n) > \eta n \cdot 2^{\frac{1}{8}\sqrt{\log_2 n}}
$$

for **Walsh–Hadamard** $H_{2^k}$ ($\mathrm{char}(K) \neq 2$), **DFT** $F_n$, **Chirp-Toeplitz & Chirp-Hankel** matrices over $\mathbb{C}$ (via Bluestein's factorization $F_n = D T_n D$), and the **real orthogonal Discrete Hartley** matrix $H_n^{\mathrm{DHT}}$ over $\mathbb{R}$.

---

## 6. Effective Szpiro over ℚ & Vojta–Szpiro over Every Number Field

**File:** [`EffectiveSzpiro.lean`](EffectiveSzpiro.lean) (1,183 lines)  
**References:** [Szpiro's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Szpiro%27s_conjecture) · [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean) · [`SharpHigherABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean)

Formalized natively on Mathlib's `WeierstrassCurve` (`WeierstrassCurve.c_relation : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2`):
- **Effective Semistable & Minimal-Conductor Szpiro over $\mathbb{Q}$:** Explicit computable constant $C_{\mathrm{eff}}(\varepsilon)$ from `EffectiveABC.cutoff` bounding $|W.\Delta|$ and $\max(|W.c_4|^3, |W.c_6|^2, 1728|W.\Delta|)$ by $C_{\mathrm{eff}}(\varepsilon) \cdot N_W^{6+\varepsilon}$.
- **Vojta–Szpiro & $j$-Invariant Height Bound over Every Number Field $K$:** From `SharpHigherABC.lean` at $n = 2$.

---

## 7. Exact Asymptotic Rank of Odd Complete Graph Tensors & Balanced 3-Join Graphs

**File:** [`OddCompleteGraphRank.lean`](OddCompleteGraphRank.lean) (581 lines)  
**References:** [Zhou (arXiv:2610.34273)](https://arxiv.org/abs/2610.34273) · [Anand (arXiv:2611.36285)](https://arxiv.org/abs/2611.36285) · [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean)

Evaluates OpenAI's `rectangular_exponent` at $(AB, AC, BC)$ for any $N$-vertex graph $G$ containing a spanning $K_{A,B,C}$ with $\max(A, B, C) \le N/2$ to prove $\frac{N^2}{4} \le \log_q \widetilde{\mathrm{R}}_F(\mathsf{GT}_q(G))$. Combined with Zhou's upper bound (`arXiv:2610.34273`, Lemma 5.1), this pins the exact asymptotic rank

$$
\widetilde{\mathrm{R}}_F(\mathsf{GT}_q(K_n)) = q^{n^2/4} \qquad \forall n \ge 2,\; q \ge 2,\; \forall F,
$$

closing Zhou's $1/4$ gap for all odd $n = 2k + 1 \ge 5$ (and all balanced 3-join graphs).

---

## 8. Waldschmidt's Three & Strong Five Exponentials Conjectures

**File:** [`FiveExponentials.lean`](FiveExponentials.lean) (632 lines)  
**References:** [Four exponentials conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Four_exponentials_conjecture) · [`Schanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Schanuel.lean) · [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean)

Proves **Waldschmidt's Three Exponentials Conjecture** ($\lambda_1 \lambda_2 = \alpha \lambda_3 + \beta \Rightarrow \lambda_1 = 0 \lor \lambda_2 = 0$), **Waldschmidt's Strong Five Exponentials Conjecture** (transcendence among $e^{x_i y_j}$ and $e^{\gamma x_1/x_2}$), transcendence of $\alpha^{\log \beta}$ and $e^{\pi^2}$, and **joint algebraic independence of $\{e, \pi, \log p_1, \dots, \log p_k\}$** over $\overline{\mathbb{Q}}$.

---

## 9. Determinant Has No Polynomial-Size Arithmetic Formulas (Det ∉ VF)

**File:** [`DetNotInVF.lean`](DetNotInVF.lean) (508 lines)  
**References:** [VP (complexity) (Wikipedia)](https://en.wikipedia.org/wiki/VP_(complexity)) · [`ArithmeticHierarchy.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ArithmeticHierarchy.lean)

Formalizes Valiant's (1979) reduction from arbitrary `ABP`s to `detFamily F` via lower-unitriangular affine matrices and Cramer's rule / `Matrix.adjugate_mul`, proving **`detFamily F ∉ VF F`** over **every** field $F$ from `VF F ⊂ VBP F`.

---

## 10. Mahler S-Number Classification of π (Type 1) & Wirsing Bound

**File:** [`MahlerClassificationPi.lean`](MahlerClassificationPi.lean) (807 lines)  
**References:** [Mahler's classification (Wikipedia)](https://en.wikipedia.org/wiki/Transcendental_number#Mahler's_classification) · [`PiPolynomialApproximation.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PiPolynomialApproximation.lean) · [`CurvePeriodApproximation.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodApproximation.lean)

Proves that $\pi$ — and every transcendental real curve period $\xi \in F$ — satisfies $w_d(\xi) = d$ for all $d \ge 1$, has **minimal Mahler type $1$** (`mahlerType = 1`, `mahlerClass = .S`, ruling out Liouville, $T$-, and $U$-numbers, open since Mahler 1932), and obeys **Wirsing's degree-$d$ bound** $|\xi - \alpha| \ge H(\alpha)^{-(d+1) - \varepsilon}$.

---

## 11. Multiplicative Littlewood & S-Unit Ridout–Littlewood for (π, log p₁, …, log pₖ)

**File:** [`MultiplicativeLittlewood.lean`](MultiplicativeLittlewood.lean) (941 lines)  
**References:** [Littlewood conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Littlewood_conjecture) · [`CurvePeriodSubspace.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodSubspace.lean) · [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean)

Proves unconditionally that $\pi, \log p \in \mathrm{curvePeriodField}$ (via `Algebra.Smooth` and `Module.rankAtStalk` on $\overline{\mathbb{Q}}[t, t^{-1}]$), and deduces $`q \cdot \|q\pi\|_{\mathbb{Z}} \cdot \prod_{j=1}^k \|q \log p_j\|_{\mathbb{Z}} > q^{-\varepsilon}`$ and $`\|2^a 3^b \pi\|_{\mathbb{Z}} > (2^a 3^b)^{-\varepsilon}`$.

---

## 12. Unified p-adic Lindemann–Weierstrass–Baker Theorem

**File:** [`PadicLindemannBaker.lean`](PadicLindemannBaker.lean)  
**References:** [Lindemann–Weierstrass theorem (Wikipedia)](https://en.wikipedia.org/wiki/Lindemann%E2%80%93Weierstrass_theorem) · [`PadicSchanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicSchanuel.lean) · [`PadicLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicLogarithms.lean)

Constructs `padicLog` on $\mathbb{C}_p^\times$ via `Module.Baer.of_divisible` and proves both standalone **$p$-adic Lindemann–Weierstrass** and **joint algebraic independence** of $\exp_p(\alpha_1), \dots, \exp_p(\alpha_r), \log_p(\beta_1), \dots, \log_p(\beta_s)$ over $\overline{\mathbb{Q}}$.

---

## 13. Asymptotic Fermat's Last Theorem over Every Number Field & Vojta's Uniform S-Unit Bound

**File:** [`NumberFieldFLTAndVojta.lean`](NumberFieldFLTAndVojta.lean)  
**References:** [Fermat's Last Theorem (Wikipedia)](https://en.wikipedia.org/wiki/Fermat%27s_Last_Theorem) · [Vojta's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vojta%27s_conjecture) · [`SharpHigherABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean)

Specializing `SharpHigherABC.lean` at $n = 2$ ($P = 1$): proves **Asymptotic Fermat's Last Theorem** over every number field $K$ (via Mathlib's Northcott theorem) and **Vojta's Uniform Bounded-Degree $S$-Unit & Exceptional-Unit Height Bounds** across all number fields $E$ of degree $[E : \mathbb{Q}] \le b$.

---

## 14. Exact k-Mode Tucker Tensor-Matrix Contraction Exponent

**File:** [`TuckerExponent.lean`](TuckerExponent.lean)  
**References:** [Matrix multiplication algorithm (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_multiplication_algorithm) · [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean)

Pins down the exact straight-line arithmetic circuit exponent of $k$-mode Tucker tensor-matrix contraction over every field $F$:

$$
\tau_k(F) = k + \frac{1}{4(k - 1)} \qquad \left(\tau_2 = \frac{9}{4},\; \tau_3 = \frac{25}{8},\; \tau_4 = \frac{49}{12},\; \dots\right).
$$
