# Analytic–Algebraic BSD Parity & $p$-Parity over All Number Fields (from `constantterm/gln` Alone)

Conditional *only* on [`constantterm/gln`](https://github.com/constantterm/gln) (`Results.hasse_weil_smooth_proper` + `LocalConstantsAreDeligne`, zero reliance on `openai/math`), proves $(-1)^{\operatorname{ord}_{s=1} L(A/K, s)} = w(A/K) = (-1)^{g(r_1+r_2)} \prod_{v \nmid \infty} w_v(A/K)$ for all abelian varieties over all number fields, yielding analytic–algebraic $p$-parity via Nekovář / Česnavičius / Dokchitser–Dokchitser and forced odd analytic rank $\ge 1$ for everywhere-good-reduction odd-dimensional abelian varieties over totally imaginary fields with $r_2$ odd.

- **Lean 4 (`BsdParity`, `v4.36.0` / Mathlib `v4.36.0`, 0 errors, 0 `sorry`, standard axioms only):** `cd lean && lake exe cache get && lake build`
- **Paper (Hexagon `pdfLaTeX`, with AI & conditional disclosure):** [`paper/bsd_parity_number_fields.pdf`](paper/bsd_parity_number_fields.pdf)
