# Complete Quantitative AQUE (ProofAtlas #096) for Hyperbolic 2- & 3-Manifolds and Quaternion Algebras

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All automorphic theorems are explicitly conditional on `constantterm/gln` (`Results.functoriality_all_representations`, `Results.riemann_hypothesis_standard_and_pairs`, `Results.ramanujan_selberg`). The standalone Lean 4 library `QuantitativeAQUE3D` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/quantitative_aque_3manifolds.pdf`](paper/quantitative_aque_3manifolds.pdf) ([`.tex`](paper/quantitative_aque_3manifolds.tex))
- Lean 4 Library: [`lean/QuantitativeAQUE3D.lean`](lean/QuantitativeAQUE3D.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
