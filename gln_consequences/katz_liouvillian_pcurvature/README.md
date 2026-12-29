# Katz's Liouvillian-Solvability, Abelian, Unipotent, and Algebraic-Wronskian $p$-Curvature Theorems

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All differential-Galois theorems are explicitly conditional on `constantterm/gln` (`Results.p_curvature_theorem` / `GrothendieckKatz.KatzConjecture`). The standalone Lean 4 library `KatzLiouvillian` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/katz_liouvillian_pcurvature.pdf`](paper/katz_liouvillian_pcurvature.pdf) ([`.tex`](paper/katz_liouvillian_pcurvature.tex))
- Lean 4 Library: [`lean/KatzLiouvillian.lean`](lean/KatzLiouvillian.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
