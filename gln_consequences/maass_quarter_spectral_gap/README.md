# Strict Spectral Gap $\lambda_1^{\mathrm{cusp}}(\Gamma_0(N), \chi=1) > 1/4$ for All Squarefree Levels & Prime-Level Obstructions for $\lambda = 1/4$ Maass Newforms

Conditional on [`constantterm/gln`](https://github.com/constantterm/gln) (`Results.ramanujan_selberg` + `Results.eigenvalue_one_quarter_implies_artin`), proves that **no** nonzero $\lambda = 1/4$ Maass cusp form on $\Gamma_0(N)$ with trivial nebentypus exists for any squarefree level $N \ge 1$ — upgrading Selberg's $\lambda_1 \ge 1/4$ to the **strict spectral gap $\lambda_1^{\mathrm{cusp}}(\Gamma_0(N), \chi = 1) > 1/4$** — together with prime-level $A_4, S_4$ obstructions.

- **Lean 4 (`MaassSpectralGap`, `v4.36.0` / Mathlib `v4.36.0`, 0 errors, 0 `sorry`, standard axioms only):** `cd lean && lake exe cache get && lake build`
- **Paper (Hexagon `pdfLaTeX`, with AI & conditional disclosure):** [`paper/maass_quarter_spectral_gap.pdf`](paper/maass_quarter_spectral_gap.pdf)
