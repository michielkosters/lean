# Complete Structure of Drinfeld's $\widehat{\mathrm{GT}}$: Lochak–Schneps Torsion, $Z(\widehat{\mathrm{GT}}) = \{1\}$, and $\mathrm{Out}_{\mathrm{cont}}(\widehat{\mathrm{GT}}) = \{1\}$

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All anabelian theorems are explicitly conditional on `constantterm/gln` (`AnabelianGeometry/GrothendieckTeichmuller/Assembly/GrothendieckTeichmuller/Main.lean`). The standalone Lean 4 library `GTStructure` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/gt_group_structure.pdf`](paper/gt_group_structure.pdf) ([`.tex`](paper/gt_group_structure.tex))
- Lean 4 Library: [`lean/GTStructure.lean`](lean/GTStructure.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
