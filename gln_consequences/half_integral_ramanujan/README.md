# Full Ramanujan–Petersson for Half-Integral Weight Modular Forms & Optimal $O(n^{1/4+\varepsilon})$ Ternary / Linnik Bounds

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All automorphic theorems are explicitly conditional on `constantterm/gln` (`Results.riemann_hypothesis_standard_and_pairs`) and its Uniform GLH deduction in Sub-paper 1. The standalone Lean 4 library `HalfIntegralRamanujan` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/half_integral_ramanujan.pdf`](paper/half_integral_ramanujan.pdf) ([`.tex`](paper/half_integral_ramanujan.tex))
- Lean 4 Library: [`lean/HalfIntegralRamanujan.lean`](lean/HalfIntegralRamanujan.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
