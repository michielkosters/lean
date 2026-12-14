# lean

Formalized mathematics in Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`), built with **Gemini Neon**.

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

## Building

```bash
lake exe cache get
lake build EffectiveRoth
```
