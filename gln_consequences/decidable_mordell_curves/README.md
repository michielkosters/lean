# Algorithmic Decidability of $C(K) = \emptyset$ & Effective Mordell for Hyperbolic Curves ($g \ge 2$)

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All arithmetic-geometric theorems are explicitly conditional on `constantterm/gln` (`Results.section_conjecture_theorem`, and `AbcConjecture/NumberFields/Effective`). The standalone Lean 4 library `DecidableMordell` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/decidable_mordell_curves.pdf`](paper/decidable_mordell_curves.pdf) ([`.tex`](paper/decidable_mordell_curves.tex))
- Lean 4 Library: [`lean/DecidableMordell.lean`](lean/DecidableMordell.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
