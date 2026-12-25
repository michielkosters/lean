# Barreto--Naehrig Uniqueness & Integral Rigidity (`BarretoNaehrigUniqueness`)

Standalone Lean 4 formalization, exact Python verification suite, and research paper for:

> **Global Uniqueness and Integral Rigidity of the Barreto--Naehrig Pairing-Friendly Family in Degree $\le 4$**
> Michiel Kosters (December 25, 2026)

## Overview

An **ideal ($\rho = 1$) complete pairing-friendly family** over $\mathbb{Q}[x]$ with embedding degree $k \ge 1$ and CM discriminant parameter $D > 0$ is a quadruple $(t, y, r, q) \in \mathbb{Q}[x]^4$ satisfying:
1. $4q = t^2 + D y^2$,
2. $r$ is irreducible in $\mathbb{Q}[x]$ with $\deg r > 0$,
3. $r \mid (q + 1 - t)$,
4. $r \mid \Phi_k(t - 1)$,
5. $\deg r = \deg q$ ($\rho = 1$),
6. $q \neq c \cdot g^2$ for all $c \in \mathbb{Q}$ and $g \in \mathbb{Q}[x]$.

This repository contains the complete, machine-checked Lean 4 proofs of three main theorems:
- **Theorem A (`theorem_A1`, `theorem_A2`):** Purely over $\mathbb{Q}[x]$ (with zero integrality hypothesis) and in *every* degree $\deg r = 2d \ge 2$, no ideal family exists for $k \in \{1, 2\}$ or for $(k, D_0) \in \{(3, 3), (4, 1), (6, 3)\}$ (where $D = D_0 m^2$ with $D_0$ squarefree).
- **Theorem B (`theorem_B1`, `theorem_B2`, `theorem_B3`):**
  1. Complete explicit $\mathrm{Aff}_1(\mathbb{Q})$-classification of *all* degree-$\le 4$ ideal families over $\mathbb{Q}[x]$ across all $k \ge 1, D > 0$ (including non-cyclotomic $r$), eliminating $\deg r = 2$ and $k \in \{5, 8, 10\}$ (with $k = 8$ ruled out by $\Phi_8(1) = 2 \notin (\mathbb{Q}^\times)^2$).
  2. **Global Uniqueness of Barreto--Naehrig:** Under the minimal pointwise condition $\exists x_0 \in \mathbb{Q},\ q(x_0) \in \mathbb{Z}$, exact $2$-adic and $3$-adic local obstructions eliminate every non-BN branch, forcing $k = 12$, $D = 3m^2$, $\deg r = 4$, and $\mathrm{Aff}_1(\mathbb{Q})$-equivalence to $(q_{\mathrm{BN}}, t_{\mathrm{BN}}, r_{\mathrm{BN}})$.
  3. **Sharpness (`witnessFamily_k4_D3`):** The explicit $(k, D) = (4, 3)$ family $(t = 6x^2 + 1, y = 2x, q = 9x^4 + 6x^2 + 1/4, r = 36x^4 + 1)$ proves that the integrality hypothesis cannot be dropped.
- **Theorem C (`theorem_C1`, `theorem_C2`, `theorem_C2_complex`, `theorem_C2_rat`, `theorem_C3`, `theorem_C3_full`):**
  1. **Rational Integrality Rigidity:** $q_{\mathrm{BN}}(u) \in \mathbb{Z} \iff u \in \mathbb{Z}$ for all $u \in \mathbb{Q}$.
  2. **Trivial Affine Automorphism Group:** $\mathrm{Aut}_{\mathrm{Aff}_1(K)}(q_{\mathrm{BN}}) = \{\mathrm{id}\}$ over every characteristic-$0$ field $K$ (including $\mathbb{C}$).
  3. **Unique Integral Parameterization:** Any degree-$\le 4$ ideal family with $q(0), q(1) \in \mathbb{Z}$ has a *unique* pair $(c, d) \in (\mathbb{Z} \setminus \{0\}) \times \mathbb{Z}$ such that $q(x) = q_{\mathrm{BN}}(cx + d)$ (and matching $t, r$).

## Repository Structure

```
barreto_naehrig_uniqueness/
├── paper.tex                                       # Complete amsart research paper
├── README.md                                       # This file (with full axiom audit)
├── scripts/
│   └── verify_bn_uniqueness.py                     # Zero-dependency exact Python verifier (155,466 assertions)
└── lean/
    ├── lakefile.toml                               # Lean 4 / Mathlib v4.36.0 project manifest
    ├── lean-toolchain                              # leanprover/lean4:v4.36.0
    ├── BarretoNaehrigUniqueness.lean               # Root library aggregator (6 lines)
    └── BarretoNaehrigUniqueness/
        ├── Basic.lean                              # Core structure, degree bounds, bnFamily (759 lines)
        ├── PartI_AllDegrees.lean                   # QuadField, universal splitting, Theorem A (1,146 lines)
        ├── PartII_Classification.lean              # Master parameterization, disjointness, obstructions, Theorem B (2,502 lines)
        └── PartIII_IntegralRigidity.lean           # Rigidity, trivial Aut, unique parameterization, Theorem C (314 lines)
```

Total Lean 4 code: **4,727 lines** across 5 files (**6,380 Lake jobs**, 0 errors, 0 warnings, 0 `sorry`s).

## Building and Verifying

### Lean 4 Formalization

```bash
cd lean
lake build
```

Expected result: `Build completed successfully (6380 jobs).` with zero errors and zero warnings.

### Python Verification & Benchmark Script

```bash
python3 scripts/verify_bn_uniqueness.py
```

Expected result: `155,466` exact assertions passed, `0` failures, in ~`0.44 s`.

### LaTeX Paper

```bash
pdflatex -no-shell-escape -interaction=nonstopmode paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode paper.tex
```

## Complete `#print axioms` Audit (All 48 Public Theorems)

Every public `theorem` declaration across all four submodules of `BarretoNaehrigUniqueness` has been audited via `#print axioms` under Lean `v4.36.0` (Mathlib `v4.36.0`). All **48/48** theorems depend strictly on the standard Lean foundational axioms `[propext, Classical.choice, Quot.sound]`, with zero custom axioms and zero `sorryAx`:

```text
'BarretoNaehrigUniqueness.not_sq_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.exists_squarefree_mul_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.squarefree_eq_of_mul_rat_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.not_linear_dep_t_y' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.t_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.y_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.q_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.r_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.q_natDegree_eq_two_mul_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.even_q_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.even_r_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.two_le_r_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.two_le_q_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.two_mul_t_natDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.two_mul_y_natDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.t_natDegree_lt_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.y_natDegree_lt_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.four_mul_order_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.IdealPairingFamily.order_eq_C_mul_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.irreducible_rBN' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.QuadField.factor_real_irred' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.QuadField.family_r_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_A1_k_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_A1_k_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_A1' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_A2_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_A2_k4' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_A2_k6' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_A2' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.no_family_with_cyclotomic_root_in_QuadField' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.no_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.natDegree_eq_four_of_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.degree_four_master_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_B1' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.branches_k12_D1_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.branches_k12_D3_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.qLow_not_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.q12_1a_not_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.q12_1b_not_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.q12_3a_not_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_B2' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_B3' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_C2_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_C2_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarretoNaehrigUniqueness.theorem_C3_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```
