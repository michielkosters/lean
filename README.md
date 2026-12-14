# lean

Formalized mathematics in Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`), built with **Gemini Neon**.

### ProofAtlas Top 500

| # | Problem | Source | Lean 4 Module | Status |
|---:|---|---|---|---|
| 1 | [Effective Roth Theorem](#effective-roth-theorem-proofatlas-top-500-178) | [ProofAtlas `#178`](https://www.proofatlas.ai/open-problems/?problem=problem.effective-roth-theorem) | [`EffectiveRoth`](EffectiveRoth.lean) | 0 `sorry`s, executable bound |
| 2 | [Rohrlich's Conjecture on Gamma Values](#rohrlichs-conjecture-on-gamma-values-proofatlas-top-500-414) | [ProofAtlas `#414`](https://www.proofatlas.ai/open-problems/?problem=problem.top500-omission-w050054-rohrlich-conjecture-on-multiplicative-relations-among-gamma-values-at-rational-points) | [`Rohrlich`](Rohrlich.lean) | 0 `sorry`s, saturated + $N=12$ counterexample + trdeg |

### Google DeepMind `formal-conjectures`

All 39 open `@[category research open]` theorems below (43 total matching upstream statements, including 4 Chudnovsky $\Gamma$ special cases) match [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`main`), formalized in Lean 4 with 0 `sorry`s, 0 warnings, and standard axioms only, conditional on OpenAI's December 12, 2026 `openai/math` theorems.

| # | Problem / File | Upstream Target | Base (`openai/math`) | Lean 4 Proof |
|---:|---|---|---|---|
| 1 | [Schanuel Transcendence (13 theorems: $\pi^\pi, \pi^e, \pi^{\sqrt{2}}, e^{\pi^2}, \pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}, \log\pi, \log\log 2, \sin e, \dots$)](#schanuel-transcendence--irrationality) | [`Wikipedia/Transcendental.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Transcendental.lean) | `schanuel` | [`Transcendental.lean`](FormalConjecturesProofs/Transcendental.lean) |
| 2 | [Schanuel Irrationality (7 theorems: $e+\pi, e\pi, e^e, \pi^e, \pi^\pi, \ln\pi$)](#schanuel-transcendence--irrationality) | [`Wikipedia/Irrational.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Irrational.lean) | `schanuel` | [`Irrational.lean`](FormalConjecturesProofs/Irrational.lean) |
| 3 | [Transcendence of $\Gamma(1/n)$ for all $n \ge 2$ (and all $\Gamma(a)$, $a \in (0,1)\cap\mathbb{Q}$)](#transcendence-of-gamma1n) | [`Wikipedia/Transcendental.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Transcendental.lean) | `CMTheory` + `GammaLabels` (via `Rohrlich`) | [`GammaTranscendence.lean`](FormalConjecturesProofs/GammaTranscendence.lean) |
| 4 | [Fermat–Catalan Conjecture](#fermatcatalan-pillai-and-weak-hall-conjectures) | [`Wikipedia/FermatCatalanConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean) | `explicit_abc_bound` | [`FermatCatalan.lean`](FormalConjecturesProofs/FermatCatalan.lean) |
| 5 | [Pillai's Conjecture](#fermatcatalan-pillai-and-weak-hall-conjectures) | [`Wikipedia/Catalan.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Catalan.lean) | `explicit_abc_bound` | [`Pillai.lean`](FormalConjecturesProofs/Pillai.lean) |
| 6 | [Weak Hall's Conjecture](#fermatcatalan-pillai-and-weak-hall-conjectures) | [`Wikipedia/Hall.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Hall.lean) | `explicit_abc_bound` | [`WeakHall.lean`](FormalConjecturesProofs/WeakHall.lean) |
| 7 | [Erdős Problem #936 ($2^n \pm 1, n! \pm 1$ eventually not powerful)](#erdős-problems-936-935-977-and-393) | [`ErdosProblems/936.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/936.lean) | `explicit_abc_bound` | [`Erdos936.lean`](FormalConjecturesProofs/Erdos936.lean) |
| 8 | [Erdős Problem #935 Part (iii) (2-full part of consecutive products)](#erdős-problems-936-935-977-and-393) | [`ErdosProblems/935.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/935.lean) | `explicit_abc_bound` | [`Erdos935.lean`](FormalConjecturesProofs/Erdos935.lean) |
| 9 | [Erdős Problem #977 ($P(n! + 1)/n \to \infty$)](#erdős-problems-936-935-977-and-393) | [`ErdosProblems/977.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/977.lean) | `explicit_abc_bound` | [`Erdos977.lean`](FormalConjecturesProofs/Erdos977.lean) |
| 10 | [Erdős Problem #393 (minimal span of factors of $n!$ tends to $\infty$)](#erdős-problems-936-935-977-and-393) | [`ErdosProblems/393.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/393.lean) | `explicit_abc_bound` | [`Erdos393.lean`](FormalConjecturesProofs/Erdos393.lean) |
| 11 | [OEIS A114362 ($\zeta(2n)/\zeta(n)^2$ irrational) & Odd Zeta Values](#odd-zeta-values--alaogluerdős) | [`OEIS/114362.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/114362.lean), [`Wikipedia/RiemannZetaValues.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/RiemannZetaValues.lean) | `algebraicIndependent_pi_oddZeta` | [`OddZetaConsequences.lean`](FormalConjecturesProofs/OddZetaConsequences.lean) |
| 12 | [Alaoglu–Erdős Conjecture & $2^t, 3^t$ Transcendence](#odd-zeta-values--alaogluerdős) | [`Wikipedia/ColossallyAbundantNumber.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean), [`Wikipedia/Exponentials.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Exponentials.lean) | `four_exponentials_conjecture` | [`AlaogluErdos.lean`](FormalConjecturesProofs/AlaogluErdos.lean) |

---

## Included Results

### Effective Roth Theorem (ProofAtlas Top 500 `#178`)

**Path:** `EffectiveRoth.lean`, `EffectiveRoth/`

A **zero-`sorry`**, warning-free Lean 4 formalization proving the **Effective Roth Theorem** directly from OpenAI's December 12, 2026 **Effective `abc` Theorem** over $\mathbb{Q}$ (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, Family 383).

#### Mathematical Statement

> **Theorem (Effective Roth from Effective `abc`).** Assuming OpenAI's explicit `abc` bound over $\mathbb{Q}$, there is an explicit, executable algorithm $Q(f, L, U, \varepsilon) \in \mathbb{Z}_{\ge 1}$ such that for every polynomial $f \in \mathbb{Z}[X]$ of degree $\ge 2$, every real root $\alpha \in [L, U]$ ($L, U \in \mathbb{Q}$), and every rational $\varepsilon > 0$, every reduced fraction $p/q$ ($p \in \mathbb{Z}$, $q \ge 1$, $\gcd(|p|, q) = 1$) satisfying
> $$\left|\alpha - \frac{p}{q}\right| < \frac{1}{q^{2+\varepsilon}}$$
> obeys $q \le Q(f, L, U, \varepsilon)$.

*(In particular, this holds for every real algebraic irrational $\alpha$ given by its integer minimal polynomial $f$ and rational isolating interval $[L, U]$.)*

#### Lean 4 Statement (`EffectiveRoth.Computable.effective_roth_executable`)

```lean
theorem effective_roth_executable
    (hABC : OAI.ExplicitABCBound)
    (f : List ℤ) (hf : 2 ≤ (toPolyZ f).natDegree)
    (α : ℝ) (hα_root : aeval α (toPolyZ f) = 0)
    (L U : ℚ) (hL : (L : ℝ) ≤ α) (hU : α ≤ (U : ℝ))
    (ε : ℚ) (hε : 0 < ε) :
    1 ≤ effectiveRothBoundList f L U ε ∧
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
      |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(2 : ℝ) - (ε : ℝ)) →
      q ≤ effectiveRothBoundList f L U ε
```

#### Concrete `#eval` Examples

Running the executable Belyi & radical pipeline (`EffectiveRoth.Computable`) in Lean 4 on $x^2 - 2$ ($\alpha = \sqrt{2}$) and $x^3 - 2$ ($\alpha = \sqrt[3]{2}$) with isolating interval $[-2, 2]$ gives:

| Target | Input `f : List ℤ` | Belyi polynomial $P(x)$ | $N = \deg P$ | $C_0$ | $\deg R_Q$ | $\deg K_Q$ | $D_K$ | Lipschitz $M_1$ |
|---|---|---|---:|---:|---:|---:|---:|---:|
| $\sqrt{2}$ | `[-2, 0, 1]` | $1 - \frac{1}{2}x^2$ | 2 | 2 | 3 | 2 | 4 | 29 |
| $\sqrt[3]{2}$ | `[-2, 0, 0, 1]` | $1 - \frac{1}{4}x^6$ | 6 | 4 | 7 | 30 | 11,943,936 | 5,107 |

For any rational $\varepsilon > 0$, setting $\varepsilon' = \min(\varepsilon, 2N)$ and $\delta = \varepsilon' / (2N)$, the resulting denominator bound is:
$$Q(f, L, U, \varepsilon) = \max\!\left(|a_N|,\, 1,\, \left\lceil |a_N|^N \cdot \mathrm{cutoff}(\delta) \cdot (C_0 D_K M_1)^2 \right\rceil^{\lceil 2/\varepsilon' \rceil}\right)$$
where $a_N$ is the leading coefficient of the cleared-denominator integer polynomial $A(x) = C_0 P(x)$ ($|a_N| = 1$ in both examples above), and $\mathrm{cutoff}(\delta) = 3^{2^{(2^{(2^{\lceil 64000(1+2\delta)/\delta \rceil})^{50}})^3}}$ is OpenAI's explicit `abc` threshold (which numerically dominates the bound, while all polynomial/Belyi constants above are computed directly by `#eval`).

#### Highlights & Architecture
- **Completely scheme-free & number-field-free:** Uses only $\mathbb{Q}[X]$ polynomial algebra + OpenAI's Effective `abc` over $\mathbb{Q}$ (no `EffectiveVojta` scheme theory or number fields).
- **Executable algorithm (`effectiveRothBoundList`):** Implemented on dense Horner `List ℚ` polynomials (with `lcm` denominator clearing, trailing-zero trimming, Euclidean division/GCD, and memoized multiplication matrix and Laplace determinant `charpoly`), compiling directly to native Lean IR / C.
- **Files:**
  - `EffectiveRoth/ABCInterface.lean` — verbatim interface matching `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` + computable `cutoffQ`.
  - `EffectiveRoth/Belyi.lean` — explicit 2-step Belyi polynomial over $\mathbb{Q}$ (Cayley–Hamilton on $\mathbb{Q}[X]/(P')$, then $\varphi_{m,n}(t) = \frac{(m+n)^{m+n}}{m^m n^n} t^m (1-t)^n$).
  - `EffectiveRoth/RadicalBound.lean` — `lcm` denominator clearing, squarefree radical `sqfreePartQ`, derivative degree bound $\deg R_0 \le N + 1$, and sharp coprime divisibility $P(1-P) \mid R_Q^N$.
  - `EffectiveRoth/Main.lean` — algebraic Lipschitz bound, $p$-adic $\gcd(A(p,q), q^N) \mid |a_N|^N$ bound, signed `abc` wrapper, and exponent cancellation.
  - `EffectiveRoth/Computable.lean` — executable `List ℚ` mirror `effectiveRothBoundList` and exact equality proof `effectiveRothBoundList_eq`.
- **Standard axioms only:** `#print axioms EffectiveRoth.Computable.effective_roth_executable` depends strictly on `[propext, Classical.choice, Quot.sound]`.

#### Context & Credits
- The mathematical implication **$abc \implies \text{Roth}$** via Belyi maps goes back to **Enrico Bombieri (1994)** and **Machiel van Frankenhuysen (1999)**.
- **Levent Alpöge** previously announced a claim for Effective Roth in his December 7, 2026 statements-only release (and a Dec 10 Hexagon preprint also addressed Schmidt/Roth effectivity).
- **OpenAI** released a Lean 4 formalization of Effective `abc` (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`) on December 12, 2026 (`openai/math`, Family 383), which directly discharges `hABC`.
- This formalization was authored and verified using **Gemini Neon**.

---

### Rohrlich's Conjecture on Gamma Values (ProofAtlas Top 500 `#414`)

**Path:** `Rohrlich.lean`, `Rohrlich/`

A **zero-`sorry`**, warning-free Lean 4 formalization of **Rohrlich's Conjecture on Multiplicative Relations among Gamma Values at Rational Points** (plus the full **Rohrlich–Lang transcendence degree formula**) from OpenAI's December 12, 2026 `CMTheory` + `GammaLabels` + `EP.Labels` (`openai/math`, `Proofs/ExponentialIndependence.lean` & `Proofs/ExponentialPi.lean`), **together with** an unconditional disproof of the literal unsaturated $\mathbb{Z}$-exponent wording of `#414` via the classical Koblitz–Ogus $N = 12$ 2-torsion counterexample.

#### Mathematical Statements

> **Theorem 1 (Saturated Rohrlich Theorem, `Rohrlich.rohrlich_saturated_theorem`).** Assuming OpenAI's `CMTheory` + `GammaLabels` interface (`OAIGammaLabels`), for every integer $b$ and finitely supported integers $m_a$ ($0 < a < 1$, $a \in \mathbb{Q}$) such that
> $$\pi^{b/2} \prod_a \Gamma(a)^{m_a} \in \overline{\mathbb{Q}}^\times,$$
> there exists a positive integer $k \ge 1$ such that the $k$-th power of this relation lies in the $\mathbb{Z}$-span of the standard reflection and Gauss multiplication formulas (modulo translation $\Gamma(a+1) = a\,\Gamma(a)$ and $\overline{\mathbb{Q}}^\times$).

> **Theorem 2 (Unconditional Disproof of the Literal Unsaturated Wording, `Rohrlich.rohrlich_unsaturated_false`).** Unconditionally (no `openai/math` assumptions), the Koblitz–Ogus $N = 12$ element
> $$X = \frac{\Gamma(2/3)\,\Gamma(3/4)}{\Gamma(11/12)\,\sqrt{\pi}}$$
> satisfies $3 X^8 + 24 X^4 - 16 = 0$ (hence $X \in \overline{\mathbb{Q}}^\times$), yet its formal exponent vector does **not** lie in the $\mathbb{Z}$-span of all reflection and Gauss multiplication relations (for any $n \ge 2$ and any $a \in (0, 1) \cap \mathbb{Q}$), obstructed by the universal parity invariant $\phi : \Gamma\text{-vectors} \to \mathbb{Z}/2\mathbb{Z}$ sending $\pi^{1/2} \mapsto 1$ and $\Gamma(a) \mapsto \mathbf{1}_{2 \mid \operatorname{den}(a)}$.

> **Theorem 3 (Rohrlich–Lang Transcendence Degree, `Rohrlich.rohrlich_lang_trdeg`).** Assuming OpenAI's `EP.Labels.trdeg_eq` (`OAIGammaLabelsWithTrdeg`), for every integer $N \ge 3$,
> $$\operatorname{trdeg}_{\overline{\mathbb{Q}}}\,\overline{\mathbb{Q}}\!\left(\pi,\, \Gamma\!\left(\frac{1}{N}\right),\, \dots,\, \Gamma\!\left(\frac{N-1}{N}\right)\right) = 1 + \frac{\varphi(N)}{2}.$$

#### Lean 4 Statements (`Rohrlich/Main.lean`)

```lean
theorem rohrlich_saturated_theorem (hOAI : OAIGammaLabels) (v : GammaVec)
    (hmem : evalGammaVec v ∈ qbar) :
    ∃ k : ℕ, 0 < k ∧ k • v ∈ StandardGammaRelations

theorem rohrlich_unsaturated_false :
    ∃ v : GammaVec, evalGammaVec v ∈ qbar ∧ evalGammaVec v ≠ 0 ∧ v ∉ StandardGammaRelations

theorem rohrlich_lang_trdeg (hOAI : OAIGammaLabelsWithTrdeg) (N : ℕ) (hN : 3 ≤ N) :
    let vals : Option {a : ZMod N // a ≠ 0} → ℂ := fun
      | none => (Real.pi : ℂ)
      | some a => Complex.Gamma (((a.1.val : ℚ) / (N : ℚ) : ℚ) : ℂ)
    Algebra.trdeg qbar (IntermediateField.adjoin qbar (Set.range vals)) =
      ((1 + N.totient / 2 : ℕ) : Cardinal)
```

#### Highlights & Architecture
- **Completely scheme-free & self-contained:** Combines finite Fourier analysis on $\mathbb{Z}/N\mathbb{Z}$ (giving the Kubert upper bound $\dim_{\mathbb{C}} \mathrm{OddDist}(N) \le \varphi(N)/2$ via a short strong induction on $\gcd(k, N)$) with Dirichlet character orthogonality + $L(\chi, 1) \neq 0$ (giving the matching Koblitz–Ogus lower bound).
- **Files:**
  - `Rohrlich/Defs.lean` — `RatUnit`, `GammaVec`, `StandardGammaRelations`, and `evalGammaVec`.
  - `Rohrlich/OAIInterface.lean` — pure-Mathlib definitions matching `openai/math` (`qbar`, `GQ`, `logSpace`, `tatePeriod`, `MClass`, `mclass`, `cisQ`, `Cyc`), `OAIGammaLabels`/`OAIGammaLabelsWithTrdeg`, and surjectivity of the cyclotomic character `exists_gal_cisQ`.
  - `Rohrlich/LFunctionNonvanishing.lean` — proves $\sum_{j \in \mathbb{Z}/N\mathbb{Z}} \chi(j)(\frac{1}{2} - \frac{j}{N}) \neq 0$ for primitive odd $\chi$ from `DirichletCharacter.LFunction_apply_one_ne_zero` via summation by parts and dominated convergence, lifted to arbitrary odd $\chi \bmod N$.
  - `Rohrlich/Kubert.lean` — DFT upper bound on `OddDist N`, character-orthogonality lower bound on `range (Phi N)`, and equality `ker (Phi N) ⊓ ZeroAtZero N = DistSpan N`.
  - `Rohrlich/Counterexample.lean` — unconditional Gauss triplication (via Bohr–Mollerup), $3 X^8 + 24 X^4 - 16 = 0$, and the universal parity homomorphism `parityHom : GammaVec →+ ZMod 2`.
  - `Rohrlich/Main.lean` — `rohrlich_saturated_theorem`, `rohrlich_unsaturated_false`, and `rohrlich_lang_trdeg`.
- **Standard axioms only:** `#print axioms` on all three theorems depends strictly on `[propext, Classical.choice, Quot.sound]`.

#### Context & Credits
- The Koblitz–Ogus $N = 12$ 2-torsion obstruction and the period-conjecture $\implies$ Rohrlich implication go back to **Koblitz & Ogus (1979)**, **Kubert (1979)**, and **Deligne (1979)**.
- **OpenAI** released `CMTheory.assembled`, `EP.GammaLabels.assembled`, and `EP.Labels.assembled` on December 12, 2026 (`openai/math`, Family 382).
- **Dave Goel** posted a December 2026 Hexagon preprint (`hexagon:2612.01638v1`) deriving the positive-root-saturated Rohrlich–Lang conjecture (without a Lean 4 formalization).
- This Lean 4 formalization was authored and verified using **Gemini Neon**.

---

## Google DeepMind `formal-conjectures` Suite (`FormalConjecturesProofs`)

**Path:** [`FormalConjecturesProofs.lean`](FormalConjecturesProofs.lean), [`FormalConjecturesProofs/`](FormalConjecturesProofs/)

A **zero-`sorry`**, warning-free Lean 4 suite closing 39 open `@[category research open]` theorems (43 total matching upstream statements) across 12 files of [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`main`), assuming verbatim interfaces to OpenAI's December 12, 2026 `openai/math` theorems. Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: The conditional implications below are classical consequences of Schanuel, `abc`, Four Exponentials, Odd Zeta independence, and Rohrlich; two of the 39 open statements — `algebraicIndependent_e_pi` and `two_pow_three_pow_transcendental` — also appeared directly in `openai/math/lean/ComparatorChallenges/`.)*

### Schanuel Transcendence & Irrationality
- **Upstream:** [`Wikipedia/Transcendental.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Transcendental.lean), [`Wikipedia/Irrational.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Irrational.lean)
- **Files:** [`SchanuelInterface.lean`](FormalConjecturesProofs/SchanuelInterface.lean), [`Transcendental.lean`](FormalConjecturesProofs/Transcendental.lean), [`Irrational.lean`](FormalConjecturesProofs/Irrational.lean)
- **Results (20 theorems):** Transcendence of $e + \pi$, $e\pi$, $e^{\pi^2}$, $e^e$, $\pi^e$, $\pi^{\sqrt{2}}$, $\pi^\pi$, $\pi^{\pi^\pi}$, $\pi^{\pi^{\pi^\pi}}$, $\log\pi$, $\log\log 2$, and $\sin(e)$; non-integrality $\pi^{\pi^{\pi^\pi}} \notin \mathbb{Z}$; algebraic independence of $e$ and $\pi$; and irrationality of $e+\pi$, $e\pi$, $e^e$, $\pi^e$, $\pi^\pi$, and $\ln\pi$.

### Transcendence of $\Gamma(1/n)$
- **Upstream:** [`Wikipedia/Transcendental.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Transcendental.lean) (`transcendental_gamma_one_div` and Chudnovsky special cases `1/2, 1/3, 1/4, 1/6`)
- **File:** [`GammaTranscendence.lean`](FormalConjecturesProofs/GammaTranscendence.lean)
- **Method:** Direct corollary of [`Rohrlich.rohrlich_saturated_theorem`](Rohrlich/Main.lean) via the exponent-weight homomorphism `weightHom : GammaVec →+ ℤ` vanishing on all reflection and Gauss multiplication relations (`-2 + 2 = 0`, `-(n - 1) + (n - 1) = 0`), proving $\Gamma(a)$ is transcendental for every $a \in (0, 1) \cap \mathbb{Q}$.

### Fermat–Catalan, Pillai, and Weak Hall Conjectures
- **Upstream:** [`Wikipedia/FermatCatalanConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean), [`Wikipedia/Catalan.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Catalan.lean), [`Wikipedia/Hall.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Hall.lean)
- **Files:** [`FermatCatalan.lean`](FormalConjecturesProofs/FermatCatalan.lean), [`Pillai.lean`](FormalConjecturesProofs/Pillai.lean), [`WeakHall.lean`](FormalConjecturesProofs/WeakHall.lean)
- **Results:** Finiteness of coprime solutions to $a^m + b^n = c^k$ with $\frac{1}{m}+\frac{1}{n}+\frac{1}{k}<1$ (using $\le \frac{41}{42}$ and `explicit_abc_bound (1/83)`); finiteness of Pillai's equation $a x^n - b y^m = c$ with $(m, n) \neq (2, 2)$ (`1/m + 1/n ≤ 5/6` and `explicit_abc_bound (1/11)`); and Weak Hall's Conjecture $|y^2 - x^3| > C |x|^{1/2 - \varepsilon}$ for every $\varepsilon > 0$.

### Erdős Problems #936, #935, #977, and #393
- **Upstream:** [`ErdosProblems/936.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/936.lean), [`ErdosProblems/935.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/935.lean), [`ErdosProblems/977.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/977.lean), [`ErdosProblems/393.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/393.lean)
- **Files:** [`Erdos936.lean`](FormalConjecturesProofs/Erdos936.lean), [`Erdos935.lean`](FormalConjecturesProofs/Erdos935.lean), [`Erdos977.lean`](FormalConjecturesProofs/Erdos977.lean), [`Erdos393.lean`](FormalConjecturesProofs/Erdos393.lean)
- **Results:**
  - **#936:** $2^n + 1$, $2^n - 1$, $n! + 1$, and $n! - 1$ are all eventually not powerful (using `explicit_abc_bound (1/3)` and Chebyshev's `primorial n ≤ 4^n`).
  - **#935 (iii):** $B_2(\prod_{m=n}^{n+\ell} m) / n^{\ell+1} \to 0$ for every $\ell \ge 2$ (`explicit_abc_bound (1/5)` on $1 + n(n+2) = (n+1)^2$).
  - **#977:** $P(n! + 1) / n \to \infty$ (`explicit_abc_bound 1` + `primorial n ≤ 4^n`).
  - **#393:** Minimal width $f(n)$ of a subset of $[a, a+m]$ multiplying to $n!$ satisfies $f(n) \to \infty$.

### Odd Zeta Values & Alaoglu–Erdős
- **Upstream:** [`OEIS/114362.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/114362.lean), [`Wikipedia/RiemannZetaValues.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/RiemannZetaValues.lean), [`Wikipedia/ColossallyAbundantNumber.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean), [`Wikipedia/Exponentials.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Exponentials.lean)
- **Files:** [`OddZetaConsequences.lean`](FormalConjecturesProofs/OddZetaConsequences.lean), [`AlaogluErdos.lean`](FormalConjecturesProofs/AlaogluErdos.lean)
- **Results:** Irrationality of $\zeta(2n)/\zeta(n)^2$ for all odd $n > 1$ (OEIS A114362), transcendence of $\zeta(3)$ and irrationality of all odd $\zeta(2n+1)$ from `algebraicIndependent_pi_oddZeta`; and the Alaoglu–Erdős prime-powers conjecture ($p^x, q^x \in \mathbb{Q} \Rightarrow x \in \mathbb{Z}$) plus transcendence of $2^t$ or $3^t$ from `four_exponentials_conjecture`.

---

## Building

```bash
lake exe cache get
lake build EffectiveRoth Rohrlich FormalConjecturesProofs
```
