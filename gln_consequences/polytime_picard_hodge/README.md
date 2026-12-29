# Deterministic Polynomial-Time Picard Number & All-Codimension Hodge-Cycle Rank (`gln` × `openai/math`)

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All arithmetic-geometric theorems are explicitly conditional on `constantterm/gln` (`Results.automorphyOfMotives`, `Results.riemann_hypothesis_standard_and_pairs`) and `openai/math` (`PeriodComparison.lean`). The standalone Lean 4 library `PolytimePicardHodge` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/polytime_picard_hodge.pdf`](paper/polytime_picard_hodge.pdf) ([`.tex`](paper/polytime_picard_hodge.tex))
- Lean 4 Library: [`lean/PolytimePicardHodge.lean`](lean/PolytimePicardHodge.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
