# Resolution of the Erdős–Ulam Problem (1945) & Uniform Rational-Distance Classification

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All Diophantine-geometric theorems are explicitly conditional on `constantterm/gln` (`AbcConjecture/NumberFields/Vojta/Statement.lean`: `LangVojta`, and `UniformBoundedness`). The standalone Lean 4 library `ErdosUlam` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/erdos_ulam_rational_distance.pdf`](paper/erdos_ulam_rational_distance.pdf) ([`.tex`](paper/erdos_ulam_rational_distance.tex))
- Lean 4 Library: [`lean/ErdosUlam.lean`](lean/ErdosUlam.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
