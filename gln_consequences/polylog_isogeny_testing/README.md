# Deterministic $O((\log N)^2)$ Isogeny Testing & $\dim \mathrm{End}_K^0(A)$ for Arbitrary-Dimension Abelian Varieties

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All arithmetic-geometric theorems are explicitly conditional on `constantterm/gln` (`Results.automorphyOfMotives`, `Results.riemann_hypothesis_standard_and_pairs`). The standalone Lean 4 library `PolylogIsogeny` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/polylog_isogeny_testing.pdf`](paper/polylog_isogeny_testing.pdf) ([`.tex`](paper/polylog_isogeny_testing.tex))
- Lean 4 Library: [`lean/PolylogIsogeny.lean`](lean/PolylogIsogeny.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
