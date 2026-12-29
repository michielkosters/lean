# Uniform Subconvexity, Generalized Lindelöf, and Littlewood Bounds for $\mathrm{GL}_n$ Automorphic $L$-Functions (ProofAtlas Top 500 #98)

Conditional on the December 25, 2026 Lean 4 formalization [`constantterm/gln`](https://github.com/constantterm/gln) (`Results.riemann_hypothesis_standard_and_pairs` + `Results.words`), this standalone package establishes and machine-checks:

1. **Uniform Critical-Line Sub-Lindelöf Bound (`critical_line_sublindelof`):**
   $$|L(\tfrac{1}{2}+it, \pi)| \le \exp\!\left(C_{\mathrm{sub}}(n, F)\,\frac{\log \mathfrak{q}(\pi, t)\,\log\log\log \mathfrak{q}(\pi, t)}{\log\log \mathfrak{q}(\pi, t)}\right)$$
   uniformly across all arithmetic conductors, archimedean spectral parameters, and heights $t \in \mathbb{R}$.
2. **ProofAtlas Top 500 #98 — Uniform Subconvexity & Uniform GLH for $\mathrm{GL}_n$ (`uniform_subconvexity_proofatlas_98`, `uniform_glh_all_conductors`):**
   For every $n \ge 1$, every number field $F$, every $\varepsilon > 0$ (and every subconvexity saving $\delta_{\mathrm{sub}} \in (0, 1/4)$), an explicit uniform constant $A(n, F, \varepsilon) > 0$ such that $|L(\tfrac{1}{2}+it, \pi)| \le A(n, F, \varepsilon)\,\mathfrak{q}(\pi, t)^\varepsilon$ for all unitary cuspidal $\pi$ on $\mathrm{GL}_n(\mathbb{A}_F)$ and all Rankin–Selberg pairs $L(s, \pi \times \pi')$.
3. **Uniform Littlewood $1$-Line Bounds & Universal No-Siegel-Zero Theorem (`littlewood_one_line_three_circles`, `norm_L_two_sided_of_log_bound`):**
   $(\log\log \mathfrak{q})^{-C_1} \ll_{n,F} |L(1+it, \pi)| \ll_{n,F} (\log\log \mathfrak{q})^{C_1}$.
4. **Quantitative $O(\lambda^{-1/4+\varepsilon})$ AQUE Reduction for $\mathrm{GL}_2/F$ & Bianchi $3$-Manifolds (`quantitative_aque_gl2_reduction`, partial ProofAtlas #96).**

## Build & Verification

- **Lean 4 (`v4.36.0` / Mathlib `v4.36.0`, 0 errors, 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only):**
  ```bash
  cd lean && lake exe cache get && lake build
  ```
- **Numerical verification:**
  ```bash
  python3 scripts/verify_subconvexity.py
  ```
- **Paper (Hexagon-compliant `pdfLaTeX`):** [`paper/gln_uniform_subconvexity.pdf`](paper/gln_uniform_subconvexity.pdf) ([`gln_uniform_subconvexity.tex`](paper/gln_uniform_subconvexity.tex))
