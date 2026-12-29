# Effective Non-Abelian Chebotarev Density (Murty–Murty–Saradha) & Optimal Lang–Trotter Bounds (ProofAtlas #355)

Conditional on [`constantterm/gln`](https://github.com/constantterm/gln) (`StrongArtin` + `GrandRiemann`), proves the exact Murty–Murty–Saradha (1988) $O(|C|^{1/2} x^{1/2} n_K \log(M(L/K)x))$ error term, sharpest least prime in a conjugacy class $p_C \ll \frac{|G|^2}{|C|} n_K^2 (\log M)^2$, $O(x^{4/5}/(\log x)^{1/5})$ for $a \neq 0$, and $O(x^{3/4})$ for supersingular primes (ProofAtlas #355).

- **Lean 4 (`EffectiveChebotarev`, `v4.36.0` / Mathlib `v4.36.0`, 0 errors, 0 `sorry`, standard axioms only):** `cd lean && lake exe cache get && lake build`
- **Paper (Hexagon `pdfLaTeX`, with AI & conditional disclosure):** [`paper/effective_chebotarev_mms.pdf`](paper/effective_chebotarev_mms.pdf)
