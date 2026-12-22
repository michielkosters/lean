# The Second Moment of 3-Torsion in Class Groups over Imaginary Quadratic Fields

**Author:** Michiel Kosters  
**Preprint:** [`paper.tex`](paper.tex) | [`paper.pdf`](paper.pdf) (40 pages, self-contained `amsart`, pure 7-bit ASCII)  
**Lean 4 Library:** `lean/CohenLenstraIQ/` (9 modules, 4,865 lines, 353 public + 31 private theorems, 0 `sorry`, 0 `axiom`, 0 `admit`, 0 warnings)

## Main Results

Taking Bhargava's December 2026 $\mathfrak{sl}_3/\mathrm{Spin}_8$ second-moment framework (`hexagon:2612.02815v1`), Einsiedler--Margulis--Venkatesh (2009), and Datskovsky--Wright (1988) as cited external inputs, we establish unconditionally:

1. **Theorem 1.1(i) ($F \neq \mathbb{Q}(\sqrt{-3})$):** For every imaginary quadratic field $F \neq \mathbb{Q}(\sqrt{-3})$, when quadratic extensions $K/F$ are ordered by $\mathrm{Nm}(\mathfrak{d}_{K/F}) \le X$,
   $$\mathbb{E}_{K/F}\bigl[|\mathrm{Cl}(K/F)[3]|^2\bigr] = \frac{22}{9}.$$
2. **Theorem 1.1(ii) ($F = \mathbb{Q}(\sqrt{-3})$, Malle's $\mu_3$-twisted conjecture):** For $F = \mathbb{Q}(\sqrt{-3})$,
   $$\mathbb{E}_{K/\mathbb{Q}(\sqrt{-3})}\bigl[|\mathrm{Cl}(K)[3]|^2\bigr] = \frac{8}{3}.$$
   The jump from $\frac{22}{9}$ to $\frac{8}{3}$ arises geometrically because $-3 \in (F^\times)^2$ splits $\mathrm{Spin}_8$ (Witt index jumps from $3$ to $4$), making $\mathrm{Spin}_8$-triality $F$-rational and attaching two Okubo-kernel spinor cubics $(F_+, F_-)$ whose reducibility locus is precisely the diagonal $+2/3$ stratum $\mathcal{L}_2(K)$, which is pushed into the $k=4$ cusp while the EMV main term remains identically $3$.
3. **Theorem 1.2 & Corollary 1.3:** Mirror-Collapse decomposition ($\mathcal{L}_1 + \mathcal{L}_2$), global uniqueness of $(3, \mathbb{Q}(\sqrt{-3}))$ among all $(p, F)$ with $\mu_p \subset F$ and $u(K/F) = 1$, exact variances ($2/3$ vs. $8/9$), sharp LP lower bounds on $r_3 = 0, 1$, unconditional infinitude of $r_3 \ge 2$, and sharp Gelbrich $W_2 \ge \frac{2\sqrt{2}-\sqrt{6}}{3}$ statistical separation.

## Lean 4 Verification (`lean/`)

Pinned to `leanprover/lean4:v4.34.1` and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. Build with:
```bash
cd lean && lake build
```

**Six core modules directly verifying results in this paper:**
- `CohenLenstraIQ/Sl3KillingForm.lean` (700 lines, 74 theorems): $\mathfrak{sl}_3(R)$ Killing form, $\mathrm{GL}_3(R)$-invariance, determinantal ternary-cubic orthogonality $\det(sX+tY+uI_3) = \det(sX+tY) + u^3$, explicit 4D totally isotropic subspace over $\mathbb{Z}[\omega]$, and Cartan Gram-determinant $-3$ Witt-index jump criterion.
- `CohenLenstraIQ/TrialityOrbits.lean` (1,252 lines, 99 public + 25 private theorems): Okubo multiplication & $\mathrm{GL}_3(R)$-equivariance, Theorem 3.2 Okubo-kernel and spinor-cubic determinant identities, all five nilpotent $2$-plane orbits & spinor planes $P_2^\pm$ of Proposition 3.4, and the admissible $4$-space determinant $\det|_{U_4^+(D_{\omega^2})} = abc + x^3$ of Proposition 6.2(iii).
- `CohenLenstraIQ/BinaryCubic.lean` (319 lines, 28 theorems): twisted $\mathrm{GL}_2(R)$ binary-cubic covariance and mirror-collapse cubic-surface geometry (3 skew $F$-rational lines).
- `CohenLenstraIQ/MalleMoments.lean` (203 lines, 18 theorems): Gaussian $q$-binomials and exact Malle vs. CLM moments ($4/3$, $22/9$, $8/3$).
- `CohenLenstraIQ/AdvancedGeneralizations.lean` (321 lines, 8 public + 2 private theorems): odd-$\ell$ relative torsion splitting, Gelbrich $W_2$ lower bound, and Cauchy--Schwarz tail bounds.
- `CohenLenstraIQ/MainTheorems.lean` (573 lines, 36 theorems): global uniqueness of $(3, \mathbb{Q}(\sqrt{-3}))$, general-$\ell$ LP bounds & sharpness witnesses, and mirror-collapse implications to $22/9$ and $8/3$.

**Three companion algebraic modules** (`HeisenbergStabilizer.lean`, `SchurMultiplier.lean`, `BinaryQuinticHessian.lean`) formalize related algebraic invariants in the same repository.

> **Scope note:** The Lean 4 library mechanizes the standalone algebraic, Lie-theoretic, combinatorial, and statistical cores above; Theorem 1.1 is **not** formalized end-to-end in Lean 4, and none of Bhargava (`hexagon:2612.02815v1`), Einsiedler--Margulis--Venkatesh (2009), or Datskovsky--Wright (1988) is formalized in Lean 4.

## Python Numerical Verification
```bash
python verify_moments.py
```
Verifies all rational moments, rank probability distributions (to 10+ digits), Scholz cross-moments, and Hessian-cube identities.
