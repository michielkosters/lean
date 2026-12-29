# Subexponential Deterministic Generation of Picard Groups via Weil Restriction

Paper, Lean 4 formalization, and reproducible numerical verification for:

> **Subexponential Deterministic Generation of Picard Groups of Curves over Extension Fields**
> ([paper/picard_weil_restriction.pdf](paper/picard_weil_restriction.pdf))

## Overview

Given a smooth projective geometrically integral curve $C$ of genus $g$ over an extension field $K = \mathbb{F}_{q_0^n}$ ($q = q_0^n$) with a separable degree-$d$ morphism $x : C \to \mathbb{P}^1_K$ ($d \ge 2$, arbitrary characteristic $p$), we combine Weil restriction along $K/\mathbb{F}_{q_0}$ with the Fourier-analytic shape-parameter method:

- **Universal Generating-Set Theorem (Theorem 1.1):** Deterministically finds a shift $\alpha \in K$ with pairwise disjoint conjugate branch loci, producing a smooth geometrically integral curve $C_\alpha / \mathbb{F}_{q_0}$ of genus $d^{n-1}(n(g+d-1)-d)+1$ whose Jacobian surjects onto $\mathrm{Pic}^0_K(C)$ on $\mathbb{F}_{q_0}$-points in every characteristic. Whenever $q_0 > 64 D_L^2$ with $D_L = n(2g+2d-2)d^{n-1}$, points with shifted coordinate in an additive box $U \subset \mathbb{F}_{q_0}^+$ of size $|U| \le 16 D_L \sqrt{q_0}$ generate $\mathrm{Pic}^0_K(C)$.
- **Deterministic Algorithms & Specializations (Theorem 1.2):** Runs unconditionally in deterministic time $\tilde{O}(n(g+d)d^n q^{1/(2n)} + n^2(g+d)^3)$ for elliptic, hyperelliptic (all characteristics including $p = 2$), superelliptic ($y^d = f(x)$, including Picard curves), trigonal, tetragonal, and small-characteristic curves (using Katz's character-sum bound to find $r$-th power non-residues deterministically), and for all curves under GRH. Over square fields $\mathbb{F}_{p^{2m}}$, hyperelliptic curves take time $O(g^{1+\varepsilon} q^{1/4+\varepsilon} + g^{3+\varepsilon})$.
- **Subexponential Regime (Theorem 1.3):** Over smooth-degree extensions $\mathbb{F}_{p^N}$ ($g \ge 1$), balancing $n \mid N$ yields deterministic generating sets of size $O(g \exp((\sqrt{2\ln d} + o(1))\sqrt{\ln q}))$ (and factor $\le \frac{5}{4}$ for $N = 2^k$), strictly beating $L_q[1/2, c]$.

## Repository Structure

```
picard_weil_restriction/
├── paper/
│   ├── picard_weil_restriction.tex    # LaTeX manuscript
│   └── picard_weil_restriction.pdf    # Compiled paper
├── lean/                              # Standalone Lean 4 formalization (938 lines)
│   ├── lean-toolchain                 # leanprover/lean4:v4.36.0
│   ├── PicardWeil.lean                # Root module & #print axioms audit (28 lines)
│   └── PicardWeil/
│       ├── ShapeParameter.lean        # Shape-parameter calculus & box bound (570 lines)
│       ├── FourierGeneration.lean     # Abstract Fourier-inversion generation (223 lines)
│       └── GenusAndOptimization.lean  # Genus-conductor identity, shifts, subexp (117 lines)
└── scripts/
    └── verify_picard_weil.py          # Exact numerical verification suite
```

## Running the Verifications

### 1. Lean 4 Formalization

Requires Lean `v4.36.0` (managed automatically via `elan`):

```bash
cd lean
lake build PicardWeil
```

All 15 main theorems compile with zero `sorry`s, zero `native_decide`, and only standard axioms (`[propext, Classical.choice, Quot.sound]`).

### 2. Numerical Verification Suite

Requires Python 3 (standard library only; runs in ~0.25 s):

```bash
python3 scripts/verify_picard_weil.py
```

Tests exact surjectivity onto $\mathrm{Pic}^0_K(C)$ (via exact elliptic-curve arithmetic, Mumford–Cantor genus-2 arithmetic, and Sylow-subgroup closure) for odd-characteristic hyperelliptic ($g = 1, 2$), characteristic-$2$ ordinary elliptic over $\mathbb{F}_{16^2}$, and superelliptic ($d = 3$) curves.

### 3. Building the Paper

```bash
cd paper
pdflatex picard_weil_restriction.tex
pdflatex picard_weil_restriction.tex
```
