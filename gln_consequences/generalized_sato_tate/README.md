# The Generalized Sato–Tate Conjecture for Higher-Dimensional Abelian Varieties (ProofAtlas Top 500 #91)

Cross-pollinating [`constantterm/gln`](https://github.com/constantterm/gln) (`Results.riemann_hypothesis_automorphic_and_sato_tate`) with [`openai/math`](https://github.com/openai/math) (`PeriodComparison.lean`, Mumford–Tate Conjecture), this standalone package establishes **ProofAtlas Top 500 #91**: normalized Frobenius conjugacy classes of any $g$-dimensional abelian variety $A/K$ over any number field $K$ are equidistributed in the **Hodge-theoretic Sato–Tate group** $\mathrm{ST}(A) \subset \mathrm{USp}(2g)$.

- **Lean 4 (`GeneralizedSatoTate`, `v4.36.0` / Mathlib `v4.36.0`, 0 errors, 0 `sorry`, standard axioms only):** `cd lean && lake exe cache get && lake build`
- **Paper (Hexagon `pdfLaTeX`, with AI & conditional disclosure):** [`paper/generalized_sato_tate.pdf`](paper/generalized_sato_tate.pdf)
