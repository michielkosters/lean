# Uniform Polynomial-in-Degree Frey–Mazur and Mod-$p$ Irreducibility for Abelian Varieties

Deduced from the hidden internal uniform-bounds library `AbelianVarieties/UniformBounds/Main.lean` (`AbelianUniformBounds.galois`) inside [`constantterm/gln`](https://github.com/constantterm/gln):

1. **Uniform Polynomial-in-Degree Frey–Mazur Conjecture in All Dimensions (`uniform_frey_mazur_all_dims`):** For all $g, d \ge 1$, any two $g$-dimensional abelian varieties $A, B/K$ ($[K:\mathbb{Q}] \le d$) with $A[p] \cong_{G_K} B[p]$ for a single prime $p > B(g, d) = (\operatorname{ack}(6, g+9) \cdot d)^{\operatorname{ack}(6, g+9)}$ are $K$-isogenous via a minimal $K$-isogeny of degree $\le B(g, d)$. *(Scope note: proves the uniform/asymptotic conjecture for all $(g,d)$; does not close the sharp $p > 17$ threshold over $\mathbb{Q}$ in ProofAtlas #191.)*
2. **Uniform Mod-$p$ Irreducibility for $\mathrm{End}_K(A) = \mathbb{Z}$ (`uniform_mod_p_irreducibility_end_Z`):** Every $g$-dimensional abelian variety $A/K$ ($[K:\mathbb{Q}] \le d$) with $\mathrm{End}_K(A) = \mathbb{Z}$ has irreducible mod-$p$ Galois representation $A[p]$ for every prime $p > B(g, d)$.

- **Lean 4 (`UniformFreyMazur`, `v4.36.0` / Mathlib `v4.36.0`, 0 errors, 0 `sorry`, standard axioms only):** `cd lean && lake exe cache get && lake build`
- **Paper (Hexagon `pdfLaTeX`, with AI & conditional disclosure):** [`paper/uniform_frey_mazur.pdf`](paper/uniform_frey_mazur.pdf)
