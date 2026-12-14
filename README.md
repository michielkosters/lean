# lean

Formalized mathematics in Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`), built with **Gemini Neon**.

---

## Included Results

### Effective Roth Theorem (ProofAtlas Top 500 `#178`)

**Path:** `EffectiveRoth.lean`, `EffectiveRoth/`

An unconditional-ready, **zero-`sorry`**, warning-free Lean 4 formalization proving the **Effective Roth Theorem** directly from OpenAI's December 12, 2026 **Effective `abc` Theorem** over $\mathbb{Q}$ (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, Family 383):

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

#### Highlights
- **Completely scheme-free & number-field-free:** Uses only $\mathbb{Q}[X]$ polynomial algebra + OpenAI's Effective `abc` over $\mathbb{Q}$ (no `EffectiveVojta` scheme theory or number fields).
- **Executable algorithm (`effectiveRothBoundList`):** Implemented on dense Horner `List ℚ` polynomials (with `lcm` denominator clearing, trailing-zero trimming, Euclidean division/GCD, and Laplace determinant `charpoly`), compiling directly to native Lean IR / C:
  - `pBelyiPolyQ [-2, 0, 1]` ($x^2 - 2$) evaluates to `[1, 0, -1 / 2]`, i.e. $P(x) = 1 - \frac{1}{2}x^2$.
  - `pBelyiPolyQ [-2, 0, 0, 1]` ($x^3 - 2$) evaluates to `[1, 0, 0, 0, 0, 0, -1 / 4]`, i.e. $P(x) = 1 - \frac{1}{4}x^6$.
- **Clean architecture:**
  - `EffectiveRoth/ABCInterface.lean` — verbatim interface matching `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` + computable `cutoffQ`.
  - `EffectiveRoth/Belyi.lean` — explicit 2-step Belyi polynomial over $\mathbb{Q}$ (Cayley–Hamilton on $\mathbb{Q}[X]/(P')$, then $\varphi_{m,n}(t) = \frac{(m+n)^{m+n}}{m^m n^n} t^m (1-t)^n$).
  - `EffectiveRoth/RadicalBound.lean` — `lcm` denominator clearing, squarefree radical `sqfreePartQ`, derivative degree bound $\deg R_0 \le N + 1$, and homogenized divisibility.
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
