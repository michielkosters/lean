# Rohrlich's Conjecture on Gamma Values (ProofAtlas Top 500 `#414`)

**Path:** [`../Rohrlich.lean`](../Rohrlich.lean), `Rohrlich/`  
**ProofAtlas:** [Top 500 `#414`](https://www.proofatlas.ai/open-problems/?problem=problem.top500-omission-w050054-rohrlich-conjecture-on-multiplicative-relations-among-gamma-values-at-rational-points)

A **zero-`sorry`**, warning-free Lean 4 formalization of **Rohrlich's Conjecture on Multiplicative Relations among Gamma Values at Rational Points** (plus the full **Rohrlich–Lang transcendence degree formula**) from OpenAI's December 12, 2026 `CMTheory` + `GammaLabels` + `EP.Labels` (`openai/math`, Family 382), **together with** an unconditional disproof of the literal unsaturated $\mathbb{Z}$-exponent wording of `#414` via the classical Koblitz–Ogus $N = 12$ 2-torsion counterexample.

## Mathematical Statements

> **Theorem 1 (Saturated Rohrlich Theorem, `Rohrlich.rohrlich_saturated_theorem`).** Assuming OpenAI's `CMTheory` + `GammaLabels` interface (`OAIGammaLabels`), for every integer $b$ and finitely supported integers $m_a$ ($0 < a < 1$, $a \in \mathbb{Q}$) such that
>
> $$
> \pi^{b/2} \prod_a \Gamma(a)^{m_a} \in \overline{\mathbb{Q}}^\times,
> $$
>
> there exists a positive integer $k \ge 1$ such that the $k$-th power of this relation lies in the $\mathbb{Z}$-span of the standard reflection and Gauss multiplication formulas (modulo translation $\Gamma(a+1) = a \Gamma(a)$ and $\overline{\mathbb{Q}}^\times$).

> **Theorem 2 (Unconditional Disproof of the Literal Unsaturated Wording, `Rohrlich.rohrlich_unsaturated_false`).** Unconditionally (no `openai/math` assumptions), the Koblitz–Ogus $N = 12$ element
>
> $$
> X = \frac{\Gamma(2/3) \Gamma(3/4)}{\Gamma(11/12) \sqrt{\pi}}
> $$
>
> satisfies $3 X^8 + 24 X^4 - 16 = 0$ (hence $X \in \overline{\mathbb{Q}}^\times$), yet its formal exponent vector does **not** lie in the $\mathbb{Z}$-span of all reflection and Gauss multiplication relations (for any $n \ge 2$ and any $a \in (0, 1) \cap \mathbb{Q}$), obstructed by the universal parity invariant $`\phi : \Gamma\text{-vectors} \to \mathbb{Z}/2\mathbb{Z}`$ sending $\pi^{1/2} \mapsto 1$ and $`\Gamma(a) \mapsto \mathbf{1}_{2 \mid \mathrm{den}(a)}`$.

> **Theorem 3 (Rohrlich–Lang Transcendence Degree, `Rohrlich.rohrlich_lang_trdeg`).** Assuming OpenAI's `EP.Labels.trdeg_eq` (`OAIGammaLabelsWithTrdeg`), for every integer $N \ge 3$,
>
> $$
> \mathrm{trdeg}_{\overline{\mathbb{Q}}} \overline{\mathbb{Q}}\left(\pi, \Gamma\left(\frac{1}{N}\right), \dots, \Gamma\left(\frac{N-1}{N}\right)\right) = 1 + \frac{\varphi(N)}{2}.
> $$

## Lean 4 Statements (`Rohrlich/Main.lean`)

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

## Highlights & Architecture
- **Completely scheme-free & self-contained:** Combines finite Fourier analysis on $\mathbb{Z}/N\mathbb{Z}$ (giving the Kubert upper bound $\dim_{\mathbb{C}} \mathrm{OddDist}(N) \le \varphi(N)/2$ via strong induction on $\gcd(k, N)$) with Dirichlet character orthogonality + $L(\chi, 1) \neq 0$ (giving the matching Koblitz–Ogus lower bound).
- **Files:**
  - [`Defs.lean`](Defs.lean) — `RatUnit`, `GammaVec`, `StandardGammaRelations`, and `evalGammaVec`.
  - [`OAIInterface.lean`](OAIInterface.lean) — pure-Mathlib definitions matching `openai/math` + surjectivity of the cyclotomic character `exists_gal_cisQ`.
  - [`LFunctionNonvanishing.lean`](LFunctionNonvanishing.lean) — proves $\sum_{j \in \mathbb{Z}/N\mathbb{Z}} \chi(j)(\frac{1}{2} - \frac{j}{N}) \neq 0$ for odd $\chi$ from `DirichletCharacter.LFunction_apply_one_ne_zero`.
  - [`Kubert.lean`](Kubert.lean) — DFT upper bound on `OddDist N`, character-orthogonality lower bound on `range (Phi N)`, and `ker (Phi N) ⊓ ZeroAtZero N = DistSpan N`.
  - [`Counterexample.lean`](Counterexample.lean) — unconditional Gauss triplication (via Bohr–Mollerup), $3 X^8 + 24 X^4 - 16 = 0$, and `parityHom : GammaVec →+ ZMod 2`.
  - [`Main.lean`](Main.lean) — `rohrlich_saturated_theorem`, `rohrlich_unsaturated_false`, and `rohrlich_lang_trdeg`.
- **Standard axioms only:** `#print axioms` on all three theorems = `[propext, Classical.choice, Quot.sound]`.

## Context & Credits
- The Koblitz–Ogus $N = 12$ 2-torsion obstruction and period-conjecture $\implies$ Rohrlich implication go back to **Koblitz & Ogus (1979)**, **Kubert (1979)**, and **Deligne (1979)**.
- **OpenAI** released `CMTheory.assembled`, `EP.GammaLabels.assembled`, and `EP.Labels.assembled` on December 12, 2026 (`openai/math`, Family 382).
- **Dave Goel** posted a December 2026 Hexagon preprint (`hexagon:2612.01638v1`) deriving the positive-root-saturated Rohrlich–Lang conjecture (without a Lean 4 formalization).
- Authored and verified using **Gemini Neon**.
