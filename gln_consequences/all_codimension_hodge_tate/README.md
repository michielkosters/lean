# All-Codimension Hodge = Tate = Analytic Pole-Order Theorem (`gln` × `openai/math`)

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All arithmetic-geometric theorems are explicitly conditional on `constantterm/gln` (`Results.hasse_weil_smooth_proper`, `Results.automorphyOfMotives`) and `openai/math` (`PeriodComparison.lean`). The standalone Lean 4 library `AllCodimHodgeTate` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/all_codimension_hodge_tate.pdf`](paper/all_codimension_hodge_tate.pdf) ([`.tex`](paper/all_codimension_hodge_tate.tex))
- Lean 4 Library: [`lean/AllCodimHodgeTate.lean`](lean/AllCodimHodgeTate.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
