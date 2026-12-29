# Universal Mestre–Brumer Analytic Rank Bounds for All Elliptic Curves & Higher-Genus Jacobians

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All arithmetic-geometric theorems are explicitly conditional on `constantterm/gln` (`Results.hasse_weil_smooth_proper`, `Results.galois_to_automorphic`, `Results.riemann_hypothesis_automorphic_and_sato_tate`). The standalone Lean 4 library `MestreBrumerRank` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/mestre_brumer_rank_bounds.pdf`](paper/mestre_brumer_rank_bounds.pdf) ([`.tex`](paper/mestre_brumer_rank_bounds.tex))
- Lean 4 Library: [`lean/MestreBrumerRank.lean`](lean/MestreBrumerRank.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
