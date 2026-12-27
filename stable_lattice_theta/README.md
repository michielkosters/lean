# On the Stable-Lattice Theta Conjecture Through Dimension 24

A self-contained **Lean 4** (`v4.36.0`) formalization (~12,550 lines across 7 modules, **zero `sorry`**, **zero `native_decide`**, standard axioms `[propext, Classical.choice, Quot.sound]` only) and accompanying manuscript (`paper/stable_lattice_theta.pdf`) advancing the **Exact Regev–Stephens-Davidowitz Stable-Lattice Theta Conjecture**.

## Main Verified Theorems (`StableTheta.Main`)

- **Theorem 1 (`StableTheta.stable_theta_le_all_t`, $1 \le n \le 7$, all $t > 0$):**
  For every $1 \le n \le 7$, every unit-covolume stable lattice $\mathcal{L} \in \mathcal{S}_n$, and every $t > 0$,
  $$\Theta_{\mathcal{L}}(t) \le \Theta_{\mathbb{Z}^n}(t) = \theta_3(it)^n,$$
  with equality if and only if $\mathcal{L}$ is orthogonally equivalent to $\mathbb{Z}^n$.
- **Theorem 2 (`StableTheta.stable_theta_le_t1_le_24`, $1 \le n \le 24$, $t = 1$):**
  For every $1 \le n \le 24$ and every unit-covolume stable lattice $\mathcal{L} \in \mathcal{S}_n$,
  $$\Theta_{\mathcal{L}}(1) \le \theta_3(i)^n,$$
  with equality if and only if $\mathcal{L}$ is orthogonally equivalent to $\mathbb{Z}^n$.
  Proved via an elementary 3-line $M_2$-Poisson cutoff $L_1(n)$ and 75 kernel-verified exact rational 1D certificates (`decide`) for the six-term $(2,1)$ axisymmetric Poisson–Hermite–Laguerre identity.
- **Theorem 3(a) (`StableTheta.universal_dual_shortest_vector_of_strictlyStable_max`, all $n \ge 2$, $t > 0$):**
  Every strictly stable maximizer $\mathcal{L}_0 \in \mathrm{int}(\mathcal{S}_n)$ satisfies
  $$\lambda_1(\mathcal{L}_0^*)^2 \ge \frac{\pi t}{\left(\sqrt{\frac{n-1}{n}} + \sqrt{\frac{n+2}{2n}}\right)^2} \ge \frac{\pi}{3} t.$$
- **Theorem 3(b) (`StableTheta.extremal_32_strict_local_max_hessian`, $n = 32$):**
  Rigorous verification of the exact $q$-series inequality $\frac{2}{34}\sum (2\pi m)^2 a_m e^{-2\pi m} < \sum (2\pi m) a_m e^{-2\pi m}$ for $E_4(q)^4 - 960 E_4(q)\Delta(q)$, showing that every extremal $32$-dimensional even unimodular lattice is a strict interior local maximizer of $\Theta_{\mathcal{L}}(1)$ on $\mathrm{int}(\mathcal{S}_{32})$.

## Repository Layout

- `paper/stable_lattice_theta.tex` & `paper/stable_lattice_theta.pdf` — 14-page manuscript.
- `lean/StableTheta/LatticeDefs.lean` (777 lines) — lattice definitions, stability, dual stability via PID splitting.
- `lean/StableTheta/Poisson.lean` (938 lines) — $n$-D shifted Gaussian Poisson summation, `theta_poisson`, `M2_poisson`.
- `lean/StableTheta/Variational.lean` (3,884 lines) — Minkowski compactness, boundary splitting & equality rigidity, openness along 1D $\mathrm{SL}_n(\mathbb{R})$ curves, 1D first- and second-derivative tests.
- `lean/StableTheta/ElementaryProof.lean` (1,498 lines) — Cauchy–Schwarz $M_2$ lower bound and contradictions for $n = 5, 6, 7$ (all $t > 0$) and $n = 8$ ($t = 1$).
- `lean/StableTheta/CylindricalCert.lean` (2,011 lines) — elementary $L_1(n)$ cutoff and kernel-checked `decide` verifier for all 75 exact rational $(2,1)$ certificates covering $8 \le n \le 24$.
- `lean/StableTheta/Barrier32.lean` (1,173 lines) — universal all-$n$ dual packing bound and $n = 32$ modular $q$-series Hessian negativity.
- `lean/StableTheta/Main.lean` (2,262 lines) — 6-term $(2,1)$ cylindrical Poisson identity (`cylindrical_poisson_21`), dual quantization, and end-to-end top-level theorems.

## Build & Verify

```bash
cd lean
lake build StableTheta
```
