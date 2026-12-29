# Deligne's Period-Ratio & Dirichlet-Twist Algebraicity Conjecture (ProofAtlas #045)

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All motivic and automorphic theorems are explicitly conditional on `constantterm/gln` (`Results.automorphyOfMotives`, `Results.riemann_hypothesis_standard_and_pairs`). The standalone Lean 4 library `DelignePeriodRatios` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/deligne_period_ratios.pdf`](paper/deligne_period_ratios.pdf) ([`.tex`](paper/deligne_period_ratios.tex))
- Lean 4 Library: [`lean/DelignePeriodRatios.lean`](lean/DelignePeriodRatios.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
