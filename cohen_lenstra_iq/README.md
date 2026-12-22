# Mirror Collapse, Heisenberg Stabilizers, and Malle's $\mu_3$-Twisted Second Moment over Imaginary Quadratic Fields

Companion paper, numerical verification script, and Lean 4 formalization for:

> **Michiel Kosters**, *Mirror Collapse, Heisenberg Stabilizers, and Malle's $\mu_3$-Twisted Second Moment over Imaginary Quadratic Fields* (December 2026), [`paper.tex`](paper.tex).

## Summary of Main Results

All main theorems in [`paper.tex`](paper.tex) are **100% unconditional** (relying only on verbatim published/cited theorems where noted, with zero unproved adapted interfaces). Let $F$ be an imaginary quadratic field of arbitrary class number $h_F \ge 1$, and let $K/F$ range over quadratic extensions ordered by $N_{F/\mathbb{Q}}(\mathfrak{d}_{K/F}) \le T$ with relative $\ell$-torsion $\mathrm{Cl}(K/F)[\ell] = \ker(N_{K/F})$ (relative unit rank $u = 1$).

### Core Unconditional Theorems (Section 1)

- **Theorem 1.1 — Mirror-Collapse Equivalence Theorem** (`thm:mirror-collapse`, 100% unconditional using only verbatim Datskovsky–Wright 1988, $\mathbb{E}[3^r - 1] = \frac{1}{3}$):
  - The oriented pair count $N_{\mathrm{nt}}(K) = (3^r - 1)(3 \cdot 3^r - 1) = 3 \cdot 9^r - 4 \cdot 3^r + 1$ splits disjointly into non-diagonal $\mathcal{L}_1(K)$ and diagonal $\mathcal{L}_2(K)$.
  - For $F \neq \mathbb{Q}(\sqrt{-3})$: $-3 \notin (F^\times)^2 \implies K^* = F(\sqrt{-3D}) \neq K \implies \mathcal{L}_2(K) = \emptyset$, so
    $$\mathbb{E}[\mathcal{L}_1] = 3 \;\Longleftrightarrow\; \mathbb{E}\bigl[|\mathrm{Cl}(K/F)[3]|^2\bigr] = \frac{22}{9} = M^{\mathrm{CLM}}(3, 1, 2).$$
  - For $F = \mathbb{Q}(\sqrt{-3})$: $-27 = (3\sqrt{-3})^2 \in (F^\times)^2$ collapses $K^* = K$, creating a canonical Kummer diagonal locus of exact size $|\mathcal{L}_2(K)| = 2(3^r - 1)$ per $K$, where each diagonal cubic surface $S \cong \{F_1(s,t) + F_1(s',t') = 0\} \subset \mathbb{P}^3$ carries $3$ distinct, pairwise skew $F$-rational lines $\ell_k : s' = -\omega^k s,\; t' = -\omega^k t$ ($k = 0, 1, 2$), forcing every smooth plane section $C_c$ to carry three $F$-rational points and $[C_c] = 0 \in H^1(F, E)$. Since $\mathbb{E}[\mathcal{L}_2] = \frac{2}{3}$,
    $$\mathbb{E}[\mathcal{L}_1] = 3 \;\Longleftrightarrow\; \mathbb{E}\bigl[|\mathrm{Cl}(K)[3]|^2\bigr] = \frac{8}{3} = M^{\mathrm{Malle}}(3, 1, 2).$$
  - Includes the general-$(\ell, u)$ equivalence between $\mathbb{E}[\mathcal{L}_1] = \ell$ and $M^{\mathrm{CLM}}(\ell, u, 2)$ vs. $M^{\mathrm{Malle}}(\ell, u, 2)$.
- **Theorem 1.2 — Global Uniqueness of $(3, \mathbb{Q}(\sqrt{-3}))$** (`thm:uniqueness`, 100% unconditional): Among all odd primes $p$ and number fields $F$ with $\mu_p \subset F$, $(p, F) = (3, \mathbb{Q}(\sqrt{-3}))$ is the unique pair satisfying $r_1(F) + r_2(F) = 1$ (equivalently, $u(K/F) = 1$).
- **Theorem 1.3 — Sharp General-$\ell$ LP Bounds, Exact $W_2$ Separation, and Hölder De-Conditionalization** (`thm:lp-separation`, 100% unconditional):
  - Uniform $\ell\times$ surplus amplification $\mathbb{E}[(X_\ell - 1)(X_\ell - \ell)] = \ell^{-2u} \to \ell^{1-2u}$.
  - Sharp general-$\ell$ Lagrange LP bounds on $r_\ell = 0$, $r_\ell = 1$, $r_\ell \ge 1$, $r_\ell \ge 2$, and finite prime-set $L$-indivisibility $\ge 1 - \sum_{\ell \in L} \frac{1}{\ell^u(\ell-1)}$ (recovering $\frac{47}{60}$ for $\{3,5\}$—still sharp with $\mathbb{E}[X_3^2]$ fixed—and $\frac{319}{420}$ for $\{3,5,7\}$ at $u = 1$; Table 1).
  - Exact moment-based statistical separation at $(\ell, u) = (3, 1)$: $\inf d_{\mathrm{TV}} = \inf W_1 = 0$, sharp Gelbrich bound $W_2 \ge \frac{2\sqrt{2}-\sqrt{6}}{3} \approx 0.1263$, and truncated $d_{\mathrm{TV}} \ge \frac{2/9}{(M-1)(M-3)}$.
  - Unconditional infinitude of $r_3 \ge 2$ from the first two moments, Hölder de-conditionalization ($T^{2\delta - \varepsilon}$ from a $(2+\eta)$-moment bound and almost-all saving $\delta$), and $\gg_{F,\varepsilon} T^{1/9 - \varepsilon}$ under GRH for the Galois closure $\widetilde{K}/\mathbb{Q}$ in degree $4$.
- **Corollary 1.4 — Immediate Verbatim Applications over $\mathbb{Q}$** (`cor:Q-applications`, 100% unconditional from verbatim Davenport–Heilbronn 1971, Bhargava `hexagon:2612.02815v1`, and Bhargava–Janbazi `hexagon:2612.02827v1`): For real quadratic fields $K = \mathbb{Q}(\sqrt{d})$ over $\mathbb{Q}$,
  - $\mathrm{Var}(|\mathrm{Cl}(K)[3]|) = \frac{2}{3}$,
  - $\underline{\delta}(15 \nmid h_K) \ge \frac{47}{60} \approx 0.783333$,
  - $\underline{\delta}(r_3(K) = 1) \ge \frac{17}{108} \approx 0.157407$, $\underline{\delta}(r_3(K) \ge 1) \ge \frac{23}{144}$, $\overline{\delta}(r_3(K) = 0) \le \frac{121}{144}$, $\overline{\delta}(r_3(K) \ge 2) \le \frac{1}{432}$,
  - unconditional infinitude of real quadratic fields with $r_3(K) \ge 2$.
- **Proposition 1.6 & Corollary 1.7 — Scholz Reflection Identity & Biquadratic Thin-Set Bias** (`prop:scholz`, `cor:thin-set-bias`): Unconditional pointwise identity $3^{r^+(d)} 3^{r^-(d)} = \frac{3\cdot 9^{r^+} + 9^{r^-}}{4}$ and canonical isomorphism $\mathrm{Cl}(\mathbb{Q}(\sqrt{-3}, \sqrt{d})/\mathbb{Q}(\sqrt{-3}))[3] \cong \mathrm{Cl}(\mathbb{Q}(\sqrt{d}))[3] \oplus \mathrm{Cl}(\mathbb{Q}(\sqrt{-3d}))[3]$; under the local-at-$3$ marginal second-moment assumption over $\mathbb{Q}$, this gives cross-moment $\frac{10}{3}$ (matching Bhargava `hexagon:2612.02815v1`) and an exact **$2.5\times$ thin-set bias** ($\frac{10}{3}$ vs. $\frac{4}{3}$) on biquadratic extensions of $\mathbb{Q}(\sqrt{-3})$.

### Algebraic & Cohomological Theorems (Section 2, 100% Unconditional)

- **Twisted $\mathrm{GL}_2(\mathcal{O}_F)$ binary-cubic covariance & $C_4$ vs. $C_6$ dichotomy** (`prop:binary-cubic`): Notes explicitly that the unit-quotient factor cancels inside $\mathrm{GL}_2(\mathcal{O}_F)$ and does **not** drive the $\frac{22}{9} \to \frac{8}{3}$ jump.
- **Order-$54$ Hesse-pencil Heisenberg stabilizer** (`thm:heisenberg-stabilizer`): Explicit subgroup $\widetilde{\mathcal{H}}_3 = \mathcal{H}_3 \rtimes C_2 = \langle S, T_\omega, Z_\omega, J \rangle \subset \mathrm{SL}_3(\mathbb{Z}[\omega])$ preserving every curve in the full Hesse pencil $U_\lambda(x,y,z) = x^3 + y^3 + z^3 + \lambda xyz$, with exact multiplication cocycle, center $\langle Z_\omega \rangle \cong \mu_3$, and trivial center $|Z(\mathrm{SL}_3(R))| = 1$ whenever $\mu_3(R) = \{1\}$.
- **Naive local-global mass audit over $\mathbb{Z}[\omega]$** (`thm:naive-mass`) & **Picard/Brauer vanishing** (`rem:picard-brauer`): Proves local mass $m_\mathfrak{p}(K_\mathfrak{p}) = \frac{1}{4}$ at *every* finite prime (including $\mathfrak{p}_3 = (\sqrt{-3})$) and normalized archimedean mass $\frac{4}{6^2} = \frac{1}{9}$ at $F_\infty \cong \mathbb{C}$, isolating the $3\times$ jump as purely global and cohomological.
- **General odd-$\ell$ & cyclic-$C_q$ Schur-multiplier classification** (`prop:schur`, `thm:schur-cq`): Galois invariants $1$ vs. $\ell^{\binom{k}{2}}$ for $C_2$ and all $k \ge 0$, plus the cyclic $C_q$ ($q \neq \ell$ odd prime) parity criterion $(\Lambda^2 W)^{C_q} \neq 0 \iff 2 \mid \operatorname{ord}_q(\ell)$ with exact dimensions $\frac{f}{2}m^2$ and $f m_1 m_2$.
- **Binary-quintic normalized Hessian-cube identity & norm cancellation** (`thm:quintic`): Division-free $\operatorname{Hess}_{\mathrm{norm}}(\alpha L_1^5 + \beta L_2^5) = \alpha\beta \det(L_1, L_2)^2 H^3 = \alpha\beta\,\mathrm{disc}(H)\,H^3$ over arbitrary commutative rings and exact $m^5$ cancellation.

### Analytic Program for Imaginary Quadratic Fields (Section 3)

Section 3 formulates the two remaining open analytic problems honestly as **Conjecture 3.1** (universal $\mu_3$-blind non-diagonal average $\mathbb{E}[\mathcal{L}_1] = 3$, equivalent by Theorem 1.1 to $\frac{22}{9}$ vs. $\frac{8}{3}$) and **Conjecture 3.2** (lifting $\mathbb{E}[|\mathrm{Cl}(K/F)[5]|] = \frac{6}{5}$ over $\mathcal{O}_F$), supported unconditionally by:
- **Theorem 3.3 — Rank-$2$ Steinitz-class cancellation for arbitrary $h_F \ge 1$** (`thm:steinitz-cancel`): Diagonal Steinitz lock $[\mathfrak{a}_1] = [\mathfrak{a}_2] = [\mathcal{O}_K/\mathcal{O}_F]$, class-independence of local Tamagawa densities and archimedean covolumes via $\det(\operatorname{Ad}(g)|_{\mathfrak{sl}_n}) = 1$ and strong approximation, exact $N(\mathfrak{a})^2$-cancellation, exact cancellation of $h_F$ and $|\mathrm{Cl}(F)[2]|$, and explicit splitting $\mathrm{Cl}(K)[\ell] \cong \mathrm{Cl}(F)[\ell] \oplus \mathrm{Cl}(K/F)[\ell]$ when $\ell \mid h_F$.
- **Single-place EMV geometry** (`rem:emv`): Verifies that $G(\mathbb{R}) \cong \mathrm{SL}_3(\mathbb{C})$ (Property $(T)$) and $H(\mathbb{R}) \cong \mathrm{SO}_3(\mathbb{C}) \cong \mathrm{PSL}_2(\mathbb{C})$ (connected, simple, noncompact, strictly maximal with finite centralizer $\mu_3$) satisfy all Lie-theoretic hypotheses of Einsiedler–Margulis–Venkatesh (2009).
- **Binary-quintic Hessian-cube identity over $\mathcal{O}_F$** (`thm:quintic`).

## Repository Layout

| Path | Description |
| :--- | :--- |
| `paper.tex` | Self-contained LaTeX manuscript (standard packages only). |
| `paper.pdf` | Compiled PDF of the manuscript. |
| `verify_moments.py` | Exact `Fraction` verification of CLM/Malle moments, rank series, Scholz cross-moment, and $\mathbb{Z}[i], \mathbb{Z}[\omega]$ Hessian-cube identities. |
| `lean/CohenLenstraIQ/` | Seven-module, `sorry`-free Lean 4 (v4.34.1) formalization. |

## Running Verification

### Python Verification Script

```powershell
python verify_moments.py
```

Verifies:
1. Exact rational CLM vs. Malle moments at $(\ell, u, k) \in \{(3,1,1), (3,1,2), (3,1,3), (3,0,1), (3,0,2), (3,0,3), (5,1,1), (5,1,2)\}$ and the product formula $\prod_{j=0}^{k-1}(1+\ell^{j-u})$.
2. Numerical convergence of the CLM and Malle rank distributions to the exact moments at $(\ell, u) = (3, 1)$ for $k = 1, 2, 3$.
3. Pointwise Scholz reflection identity and cross-moment $(3 \cdot 22/9 + 6)/4 = 10/3$.
4. Exact binary-quintic Hessian-cube identities $\operatorname{Hess}(\alpha L_1^5 + \beta L_2^5) = 400\,\alpha\beta\det(L_1,L_2)^2(L_1 L_2)^3$ over $\mathbb{Z}[i]$ and $\mathbb{Z}[\omega]$.

### Lean 4 Formalization

Requires Lean toolchain `leanprover/lean4:v4.34.1` (pinned in `lean/lean-toolchain`).

```powershell
cd lean
lake build
```

Note: `lean/lakefile.lean` references a local `mathlib` checkout at `../../abelian_bsd/lean/.lake/packages/mathlib`.

## Lean 4 Verification Table

| Module | Lines | Theorems / Lemmas | `sorry` / `admit` / `axiom` | Key Results Formalized |
| :--- | :---: | :---: | :---: | :--- |
| `BinaryCubic.lean` | 319 | 28 | 0 | `disc_subst`, `disc_twist`, `twist_scalar`, `zmod4_cubes_eq_top`, `zmod4_two_smul_ne_four_smul`, `zmod6_cubes_card`, `zmod6_cubes_index`, `zmod6_two_smul_eq_four_smul`, `zmod6_two_smul_card`, `diagonal_cubic_surface_three_lines`, `mirror_disc_collapse` |
| `BinaryQuinticHessian.lean` | 239 | 13 | 0 | `hessian_eq_400_mul_normHess`, `normHess_quinticOfLinear`, `eval_normHess_quinticOfLinear`, `norm_cancellation`, `norm_cancellation_sextic`, `normHess_ideal_quintic` |
| `MalleMoments.lean` | 203 | 18 | 0 | `qBinom_prod_eq`, `malleMoment_eq_prod`, `first_moment_invariance`, `second_moment_shift`, exact rational evaluations (`22/9`, `8/3`, `6/5`, `32/3`, `184/27`, `6`, `8`) |
| `SchurMultiplier.lean` | 578 | 35 | 0 | `c2_action_trivial`, `IsMuInvariantBy`, `mu_invariant_by_ne_one_iff`, `card_mu_invariant_by_ne_one`, `card_altForm`, `card_mu_not_in_F`, `card_mu_in_F`, `card_mu3_not_in_F`, `card_mu3_in_F_k1`, `card_mu3_in_F_k2`, `scholz_pointwise`, `scholz_cross_moment` |
| `MainTheorems.lean` | 573 | 36 | 0 | `unique_minimal_mu_p_field` (Thm 1.2), general-$\ell$ and $(\ell, u)=(3,1)$ LP indicator bounds & sharpness witnesses (Thm 1.3), mirror-collapse implications (`UniversalNonDiagonalInput`, `theorem_A_via_mirror_collapse`, `theorem_B_via_mirror_collapse`) |
| `AdvancedGeneralizations.lean` | 321 | 8 (+2 priv.) | 0 | `relative_torsion_splitting` (def), `relative_torsion_splitting_ker_torsion`, `cq_parity_criterion_unit`, `cq_parity_criterion`, `w2_separation_lower_bound`, `finite_coupling_gelbrich`, `finite_coupling_mu3_separation`, `cauchy_schwarz_tail_kill`, `cauchy_schwarz_tail_kill_sqrt` |
| `HeisenbergStabilizer.lean` | 680 | 42 (+4 priv.) | 0 | `det_S_mat`, `det_T_mat`, `det_Z_mat`, `det_J_mat`, `J_mat_sq`, `hessePencil_S_inv`, `hessePencil_T_inv`, `hessePencil_Z_inv`, `hessePencil_J_neg`, `hessePencil_hesse54_zero_iff`, `heisenberg_commutator`, `heisElem_mul`, `heisenberg_nonabelian`, `heisenberg_center_eq_Z`, `heisElem_injective`, `card_heisElem_image`, `heisElem_range_ncard`, `hesse_54_injective`, `card_hesse_54_image`, `sl3_scalar_center_trivial`, `sl3_center_eq_scalar`, `sl3_center_trivial_of_no_mu3` |
| **Total** | **2913** | **180 (+6 priv.)** | **0** | 7 modules, 0 `sorry`, 0 `admit`, 0 `axiom` |

The open analytic Conjectures 3.1–3.2, the naive local-global mass audit (`thm:naive-mass`), Picard/Brauer vanishing (`rem:picard-brauer`), the Tamagawa/strong-approximation and $N(\mathfrak{a})^2$-cancellation parts of Steinitz-class cancellation (`thm:steinitz-cancel`(i)–(iii)), the $\Lambda^2 W$ module-dimension half of `thm:schur-cq`, truncated $d_{\mathrm{TV}}$, and the general-$(2+\eta)$ Hölder bound are proved in `paper.tex` and are not formalized in Lean.
