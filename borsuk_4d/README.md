# Borsuk's Conjecture in Dimension 4 — Partial Formalization & Certificate Machinery (Lean 4)

A self-contained **Lean 4** (`v4.36.0`) library (~12,850 lines across 15 modules, **zero `sorry`**, **zero `native_decide`**, standard axioms `[propext, Classical.choice, Quot.sound]` only) formalizing reductions, regime theorems, and reusable certificate checkers for **Borsuk's conjecture in $\mathbb{R}^4$**: whether every bounded set $K \subseteq \mathbb{R}^4$ of diameter $1$ can be partitioned into $5$ subsets of strictly smaller diameter.

> **Status:** This is a partial formalization and toolbox (not a complete resolution of 4D Borsuk). It is published as a Lean 4 resource so others working on 4D Borsuk can reuse the verified reductions, polar-frame bounds, and kernel-checked certificate verifiers.

## Headline Verified Theorems

- **Unconditional Four-Anchors Threshold $S \ge 0.3641$** (`Borsuk4D.PolarFrame.borsuk4_four_anchors_3641`):
  Every diameter-$1$ set $K \subseteq \mathbb{R}^4$ admitting $4$ contact/anchor points of circumradius squared $S \ge 3641/10000 = 0.3641$ (strictly improving the $0.36635$ threshold of `hexagon:2612.02070v1`) admits a $5$-piece Borsuk cover (`HasBorsuk5Cover K`). Proved via an explicit 4D polar-frame linear isometry, convergent matrix power series $A = (I + M)^{1/2}$ and $A^{-1}$ with degree-$6$ tail bounds, sampling-without-replacement trie certificates (`decide`), and an integer-homogeneous polytope vertex certificate (`FourAnchorsCert`).
- **Jung / MEB Reduction** (`Borsuk4D.JungReduction`):
  Full formalization of minimum enclosing ball existence/uniqueness, Hahn–Banach separation, Carathéodory contact points, exact Jung bound $r \le \frac{m-1}{2m}$, and `borsuk4_from_contacts`.
- **Constant-Width Completion** (`Borsuk4D.ConstantWidth`):
  Zorn completion to constant width $1$, existence of unit chords in every direction (`complete_exists_unit_chord`), and minimum enclosing disk / vertical chord bounds for $m = 3, 4$.
- **Small & Large Radius Regimes:**
  - `SmallRadius.lean`: $r < 3/10$.
  - `LargeRadius.lean`: $r \in [393/1000, 2/5]$.
  - `LargeRadiusBalls.lean` & `AllRadiusBalls.lean`: explicit 5-ball covers on $r \in [1/3, 2/5]$ under minimum-eigenvalue margin conditions on the contact Gram matrix.
  - `MiddleM4.lean`: pure analytic zero-grid proofs for $m = 4$ extremal ($r = 3/8$) and all $m = 4$ tetrahedra on $r \in [1863/5000, 3/8] = [0.3726, 0.375]$.
  - `MiddleM3.lean`: Pythagorean MED lemmas, 2D second-moment bounds, and extremal small-disk 3-partition.
- **Reusable Kernel-Checked Certificate Checkers (`decide`-only):**
  - `PutinarCert.lean`: 4-variable $15 \times 15$ Putinar enclosing-ball SOS verifier + box perturbation.
  - `Lifted11Cert.lean`: $11 \times 11$ lifted direct-diameter refutation SDP verifier + $\ell_1$ box perturbation.
  - `IntervalCert.lean`: scaled-integer 4D box-pair branch-and-bound verifier (`checkTree_sound`).
  - `PolytopeCert.lean`: tangent-halfspace ball outer-approximation + vertex-list completeness via Hahn–Banach and simplex edge walk.

## Module Overview

| Module | Lines | Description |
|---|---:|---|
| `Borsuk4D/JungReduction.lean` | 1,033 | MEB, Hahn–Banach, Carathéodory, exact Jung bound, contact reduction |
| `Borsuk4D/ConstantWidth.lean` | 311 | Zorn constant-width completion, unit chords in every direction |
| `Borsuk4D/SmallRadius.lean` | 135 | Small-radius 5-cover ($r < 0.3$) |
| `Borsuk4D/LargeRadius.lean` | 785 | Large-radius 5-cover ($r \in [0.393, 0.4]$) |
| `Borsuk4D/LargeRadiusBalls.lean` | 120 | 5-ball cover for $r \in [3/8, 2/5]$ |
| `Borsuk4D/AllRadiusBalls.lean` | 234 | 5-ball cover across $r \in [1/3, 2/5]$ with Gram margin |
| `Borsuk4D/MiddleM4.lean` | 1,678 | Analytic $m = 4$ covers on $r \in [0.3726, 0.375]$ |
| `Borsuk4D/MiddleM3.lean` | 726 | $m = 3$ MED and 2D second-moment lemmas |
| `Borsuk4D/PutinarCert.lean` | 457 | $15 \times 15$ Putinar SOS certificate checker |
| `Borsuk4D/Lifted11Cert.lean` | 469 | $11 \times 11$ lifted SDP certificate checker |
| `Borsuk4D/IntervalCert.lean` | 612 | Scaled-integer 4D interval B&B checker |
| `Borsuk4D/PolytopeCert.lean` | 460 | Tangent-halfspace polytope outer-approximation + vertex completeness |
| `Borsuk4D/FourAnchors.lean` | 1,077 | Ordered-gap rearrangement, deficit bounds, master four-anchors wiring |
| `Borsuk4D/FourAnchorsCert.lean` | 1,421 | Concrete integer-homogeneous vertex certificate at $S = 0.3641$ |
| `Borsuk4D/PolarFrame.lean` | 3,315 | Matrix power series, polar-frame isometry, sampling tries, `borsuk4_four_anchors_3641` |

## Build & Verify

```bash
cd lean
lake build Borsuk4D
```

All theorems verify with zero `sorry`, zero `native_decide`, and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
