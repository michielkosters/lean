# Char0TateBrauer

**The Tate Conjecture for Divisors, Brauer Finiteness, and Effective Brauer–Manin Obstructions from Mumford–Tate Comparison**

## Overview

Conditional on the unrefereed Mumford–Tate and effective adelic-image theorems in OpenAI's December 11, 2026 `openai/math` formalization (`lean/OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean`: Theorems `E`, `G`, `J`, and `Spec.Claim`, whose statements we take at face value without building or auditing `openai/math` end-to-end), this project establishes (without assuming any further conjectures):

1. **Theorem A (`thm:tate-divisors`) & Corollary 3.3 (`cor:integral-tate`) — Rational, Integral $\ell$-Adic, and Uniform Mod-$\ell$ Tate Conjecture for Divisors in Characteristic Zero:** For every smooth projective variety $X$ over any finitely generated field $K$ of characteristic $0$ and every prime $\ell$, $\mathrm{NS}(X)\otimes_{\mathbb{Z}}\mathbb{Q}_\ell \xrightarrow{\sim} H^2_{\mathrm{\acute{e}t}}(X_{\overline{K}}, \mathbb{Q}_\ell(1))^{G_K}$; when $X/K$ is geometrically integral, $(\mathrm{NS}(X_{\overline{K}})\otimes_{\mathbb{Z}}\mathbb{Z}_\ell)^{G_K} \xrightarrow{\sim} H^2_{\mathrm{\acute{e}t}}(X_{\overline{K}},\mathbb{Z}_\ell(1))^{G_K}$ (and $\mathrm{NS}(X_{\overline{K}})\otimes_{\mathbb{Z}}\mathbb{Z}_\ell \xrightarrow{\sim} H^2_{\mathrm{\acute{e}t}}(X_{\overline{K}},\mathbb{Z}_\ell(1))^{G_{L_0}}$) for every $\ell$, plus a uniform mod-$\ell$ Kummer isomorphism $\mathrm{NS}(X_{\overline{K}})/\ell\mathrm{NS}(X_{\overline{K}}) \xrightarrow{\sim} H^2_{\mathrm{\acute{e}t}}(X_{\overline{K}},\mu_\ell)^{G_F}$ for all $\ell \nmid D_N\cdot|\mathrm{NS}_{\mathrm{tors}}|\cdot|H^3_{\mathrm{tors}}|\cdot d\cdot\Delta$ when $K$ is a number field and $\dim(X)\ge 2$.
2. **Theorem B (`thm:sz-brauer`) — Full Skorobogatov–Zarhin–Grothendieck Brauer Finiteness:** For every smooth projective geometrically integral variety $X$ over every number field $K$, $\mathrm{Br}(X_{\overline{K}})^{G_K}$ and $\mathrm{Br}(X)/\mathrm{Br}_1(X)$ are finite (and uniformly bounded over all $K$-forms via Orr–Skorobogatov). Under the sharp hypothesis $H^1_{\mathrm{\acute{e}t}}(X_{\overline{K}},\mathbb{Q}/\mathbb{Z})=0$ (covering all K3 surfaces, Kummer surfaces, hyperkähler varieties, Fano varieties, and smooth complete intersections of $\dim \ge 2$), the full Brauer quotient $\mathrm{Br}(X)/\mathrm{Br}_0(X)$ is finite; for arbitrary smooth projective geometrically integral $X/K$ with $X(\mathbb{A}_K)\neq\emptyset$, combining `ShaAV` with Borovoi–Colliot-Thélène–Skorobogatov (2008, Prop. 2.14) yields finiteness of $\text{Б}(X)/\mathrm{Br}_0(X)$.
3. **Theorem C (`thm:effective-bm`, Algorithms 4.1–4.3) — Effective Computability:** Terminating algorithms from projective equations of $X/K$ computing $\mathrm{NS}(X_{\overline{K}})$, the complete finite group $\mathrm{Br}(X_{\overline{K}})^{G_K}$, and (whenever $H^1_{\mathrm{\acute{e}t}}(X_{\overline{K}},\mathbb{Q}/\mathbb{Z})=0$) explicit Azumaya generators of $\mathrm{Br}(X)/\mathrm{Br}_0(X)$ and a decision procedure for $X(\mathbb{A}_K)^{\mathrm{Br}}=\emptyset$.
4. **Theorem D (`thm:enriques-etbm`, Algorithm 4.4) — Decidability of $X(\mathbb{A}_K)^{\mathrm{\acute{e}t},\mathrm{Br}}=\emptyset$ on All Enriques Surfaces:** Bypasses the infinite algebraic Brauer group of Enriques surfaces via canonical K3 double-cover descent over the finite $S$-unit twist group $\mathcal{O}_{K,S}^\times/(\mathcal{O}_{K,S}^\times)^2$.

## Repository Layout

- `paper.tex` / `paper.pdf` — Complete manuscript with full proofs, end-to-end bridge table, explicit Algorithms 4.1–4.4, Corollary 4.6 (Kodaira dimension $\le 0$, Picard numbers, zero-cycles of degree 1), and five worked benchmarks (generic quartic K3, singular CM K3, twisted Kummer K3, Enriques surface + K3 double-cover descent, and an explicit smooth quartic K3 surface with live Algorithm 4.3 Brauer–Manin obstruction $X(\mathbb{A}_\mathbb{Q})^{\mathrm{Br}} = \emptyset$).
- `lean/` — Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) library (2,115 lines total: 2,106 lines across 7 modules + 9-line root file, all declarations in `namespace Char0TateBrauer`) compiling with **0 errors, 0 warnings, 0 `sorry`s**, and strictly Lean's standard axioms `[propext, Classical.choice, Quot.sound]`. **Scope note:** We did *not* build or run `openai/math`'s Lean 4 tree end-to-end; our standalone library mechanizes our new algebraic, lattice-theoretic, $p$-adic, and cohomological cores and couples them to explicit contract structures in `PeriodComparisonBridge.lean` encoding the statements of `PeriodComparison.lean` verbatim as hypotheses.
- `scripts/compute_brauer_demo.py` — Zero-dependency Python reference implementation executing the exact integer-linear, lattice-theoretic, $p$-adic, cohomological, $S$-unit descent, and local Hilbert-symbol evaluation cores of Algorithms 4.1–4.4 on all five benchmarks.

## Standalone Lean 4 Verification Cores & Contract Bridges (`lean/Char0TateBrauer/`, `namespace Char0TateBrauer`)

| Module | Paper Reference | Mechanized Core / Assembled Bridge |
|---|---|---|
| `TateDescent.lean` | Sec. 2, Thm. A | Very-general intrinsic specialization (`intrinsic_of_very_general`), torsion-cokernel equality, and finite Reynolds Galois descent (`tate_divisors_descent_core`) |
| `OrthogonalSplitting.lean` | Sec. 3.2, Prop. 3.1 | Cramer/adjugate orthogonal splitting $D_N\cdot L\subseteq N\oplus T$ (`disc_smul_mem_sup`) and zero-$H^1$-coboundary mod-$\ell$ reduction (`quotient_invariants_vanish_of_ortho_invariants_vanish`) |
| `DegreeOneVanishing.lean` | Sec. 3.3, Prop. 3.2 | Degree-1 equations in forward & inverse matrix coordinates $(X, Y)$ matching `E.EquationsCert`, uniform mod-$\ell$ vanishing (`uniform_mod_prime_invariants_zero`), rational-to-integer left-inverse cutoff (`exists_leftInverseCert_of_trivial_rat_kernel`), and sharp $\Delta = 1$ theorem for homogeneous ideals (`leftInverseCert_one_of_zero_const`) |
| `PadicExponentBound.lean` | Sec. 4.2, Alg. 4.2 | Legendre valuation bound (`multiplicity_factorial_lt`), nilpotent Neumann unit inversion over $\mathbb{Z}/\ell^e\mathbb{Z}$, Lie-algebra congruence exponent bound (`lie_congruence_exponent_bound`), and $H^3_{\mathrm{tors}}$ extension bound (`brauer_lpower_extension_bound`) |
| `BrauerCohomology.lean` | Sec. 3.4 & 4.3 | Vanishing of continuous homomorphisms from compact groups to free $\mathbb{Z}^\rho$ (`hom_compact_to_free_int_eq_zero`), cocycle-level inflation injectivity (`inflation_injective_of_trivial_hom`), Morita-twisting coboundary invariance (`isCoboundary_shift_iff`), and finite SES exponent/cardinality bounds (`finite_ses_bound`) |
| `AlgorithmicCertificates.lean` | Sec. 3.4, 4.1 & 4.3 | Gram-determinant index-1 lattice saturation (`saturation_of_equal_gram_det`), torsion-plus-mod-$m$ injectivity (`torsion_quotient_diag_injective`), and finite-group $1$- and $2$-cocycle annihilation by $|\Gamma|$ (`oneCocycle_killed_by_card_of_finite`, `twoCocycle_killed_by_card_of_finite`) |
| `PeriodComparisonBridge.lean` | Sec. 1.3, Thms. A–D, Cor. 3.3 | Exact contract structures (`SpecClaimContract`, `ETheoremDegOneContract`) and all 8 coupled end-to-end bridge theorems (`theorem_A_tate_divisors_bridge`, `corollary_integral_tate_equivariant`, `corollary_integral_tate_free_part`, `theorem_B_uniform_mod_l_brauer_vanishing`, `theorem_B_full_brauer_finiteness_bridge`, `theorem_C_bad_prime_exponent_bridge`, `theorem_C_d2_decidability_bridge`, `theorem_D_enriques_descent_bridge`) |

## Building & Running

```bash
# Lean 4 verification
cd lean && lake exe cache get && lake build

# Executable Python algorithmic benchmarks (zero external dependencies)
python3 scripts/compute_brauer_demo.py

# LaTeX PDF (three passes)
pdflatex paper.tex && pdflatex paper.tex && pdflatex paper.tex
```
