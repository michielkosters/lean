# Morton–Silverman Uniform Boundedness for All Unicritical Polynomials $z^d + c$ ($d \ge 2$)

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All arithmetic-dynamical theorems are explicitly conditional on `constantterm/gln` (`AbcNumberFields.uniform`, `NTermAbcInequality`, `VojtaSharp`). The standalone Lean 4 library `MortonSilverman` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/morton_silverman_unicritical.pdf`](paper/morton_silverman_unicritical.pdf) ([`.tex`](paper/morton_silverman_unicritical.tex))
- Lean 4 Library: [`lean/MortonSilverman.lean`](lean/MortonSilverman.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
