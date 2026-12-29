# Arthur–Ramanujan Quantized Spectral Gaps ($A_n \dots G_2$) & Finite-Place Generic Ramanujan for $\mathrm{Sp}_{2g}$

Conditional on [`constantterm/gln`](https://github.com/constantterm/gln) (`Results.arthurForm` & `Results.genericTempered`), proves half-integral Satake quantization $\|g_i\| = q^{d_i/2}$, the uniform $q^{-1}$ non-principal-vs-principal spectral gap across all nine simple Cartan types ($A_n, B_n, C_n, D_n, E_6, E_7, E_8, F_4, G_2$), and finite-place generic Ramanujan for $\mathrm{Sp}_{2g}$ via a verified type-$C_g$ Cartan matrix (Kac/Humphreys convention).

- **Lean 4 (`ArthurSpectralGaps`, `v4.36.0` / Mathlib `v4.36.0`, 0 errors, 0 `sorry`, standard axioms only):** `cd lean && lake exe cache get && lake build`
- **Paper (Hexagon `pdfLaTeX`, with AI & conditional disclosure):** [`paper/arthur_spectral_gaps.pdf`](paper/arthur_spectral_gaps.pdf)
