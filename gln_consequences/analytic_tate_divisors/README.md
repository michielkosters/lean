# The Full Analytic Tate Conjecture for Divisors and All Varieties of Dimension $\le 3$

Cross-pollinating [`constantterm/gln`](https://github.com/constantterm/gln) (`Results.hasse_weil_smooth_proper` → `IsAnalytic` + `IsTateMultiplicity` / `Occurs`) with [`openai/math`](https://github.com/openai/math) (`PeriodComparison.lean`, via [`char0_tate_brauer`](../../char0_tate_brauer/README.md) Theorem A), this standalone package establishes and machine-checks:

1. **Full Analytic Tate Conjecture for Divisors (`analytic_tate_divisors`):**
   $$-\operatorname{ord}_{s=2} L(H^2(X), s) = \operatorname{rk}\mathrm{NS}(X)$$
   for every smooth projective variety $X$ over every number field $F$.
2. **Verbatim Semisimplicity Bridge & Sharpness Counterexample (`occurs_eq_finrank_eigenspace_of_semisimple`, `unipotent_occurs_two`, `unipotent_eigenspace_finrank_eq_one`, `unipotent_not_semisimple`):**
   Proves directly on `constantterm/gln`'s verbatim `Occurs` predicate (`Challenge.lean`, line 21822) that Jordan–Hölder multiplicity equals eigenspace dimension for semisimple representations, and constructs an explicit 2D unipotent counterexample over $\mathbb{Q}$ (`2 > 1`) proving `constantterm/gln` alone cannot equate `m` to $\dim H^2(X, \mathbb{Q}_\ell(1))^{G_F}$ without Mumford–Tate reductivity.
3. **Hard Lefschetz & Complete Analytic Tate in All Degrees for $\dim X \le 3$ (`analytic_tate_one_cycles_hard_lefschetz`, `analytic_tate_all_degrees_dim_le_three`):**
   Proves $-\operatorname{ord}_{s=j+1} L(H^{2j}(X), s) = \operatorname{rk}\mathrm{Num}^j(X)$ for every $0 \le j \le d$ and every smooth projective variety of dimension $d \le 3$ over every number field.

## Build & Verification

- **Lean 4 (`v4.36.0` / Mathlib `v4.36.0`, 0 errors, 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only):**
  ```bash
  cd lean && lake exe cache get && lake build
  ```
- **Verification script:**
  ```bash
  python3 scripts/verify_analytic_tate.py
  ```
- **Paper (Hexagon-compliant `pdfLaTeX`, with explicit AI & conditional reliance disclosure):** [`paper/analytic_tate_divisors.pdf`](paper/analytic_tate_divisors.pdf) ([`analytic_tate_divisors.tex`](paper/analytic_tate_divisors.tex))
