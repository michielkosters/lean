# On the Stable-Lattice Theta Conjecture Through Dimension 26

A self-contained **Lean 4** (`v4.36.0`) formalization (**17,598 lines** across **9 modules + root**, `lake build StableTheta` passing `18,270` jobs, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, standard axioms `[propext, Classical.choice, Quot.sound]` only) and accompanying manuscript (`paper/stable_lattice_theta.pdf`) advancing the **Exact Regev–Stephens-Davidowitz Stable-Lattice Theta Conjecture** over the full continuous space $\mathcal{S}_n$ of all unit-covolume stable lattices.

## Main Verified Theorems (`StableTheta.Main`)

- **Theorem 1.1 (`StableTheta.stable_theta_le_all_t_le_10`, $1 \le n \le 10$, all $t > 0$):**
  For every $1 \le n \le 10$, every unit-covolume stable lattice $\mathcal{L} \in \mathcal{S}_n$, and every $t > 0$,
  $$\Theta_{\mathcal{L}}(t) \le \Theta_{\mathbb{Z}^n}(t) = \theta_3(it)^n,$$
  with equality if and only if $\mathcal{L}$ is orthogonally equivalent to $\mathbb{Z}^n$.
  Proved via an elementary Cauchy–Schwarz $M_2$ proof for $n = 5, 6$, a 78-leaf finite box check for $n = 7$ (`ElementaryProof.lean`), and 11 kernel-verified exact rational $t$-rescaled $(2,1)$ axisymmetric cylindrical Poisson certificates (`1` for $n = 8$, `2` for $n = 9$, `8` for $n = 10$) combined with the $t$-independent universal dual packing bound (`AllTCert.lean`).
- **Theorem 1.2 (`StableTheta.stable_theta_le_t1_le_26`, $1 \le n \le 26$, $t = 1$):**
  For every $1 \le n \le 26$ and every unit-covolume stable lattice $\mathcal{L} \in \mathcal{S}_n$,
  $$\Theta_{\mathcal{L}}(1) \le \theta_3(i)^n,$$
  with equality if and only if $\mathcal{L}$ is orthogonally equivalent to $\mathbb{Z}^n$.
  Proved via an elementary 3-line $M_2$-Poisson cutoff $L_1(n)$, 75 kernel-verified exact rational 1D $(2,1)$ certificates for $8 \le n \le 24$ (`CylindricalCert.lean`), and 37 kernel-verified exact rational 1D-reducible 12-term $(3,2)$ certificates (`8` for $n = 25$, `29` for $n = 26$, `HigherCert25_26.lean`).
- **Theorem 1.3(a) (`StableTheta.universal_dual_shortest_vector_of_strictlyStable_max`, all $n \ge 2$, $t > 0$):**
  Every strictly stable maximizer $\mathcal{L}_0 \in \mathrm{int}(\mathcal{S}_n)$ satisfies
  $$\lambda_1(\mathcal{L}_0^*)^2 \ge \frac{\pi t}{\left(\sqrt{\frac{n-1}{n}} + \sqrt{\frac{n+2}{2n}}\right)^2} \ge \frac{\pi}{3} t.$$
- **Theorem 1.3(b) (`StableTheta.extremal_32_strict_local_max_hessian`, $n = 32$):**
  Rigorous verification of the exact $q$-series inequality $\frac{2}{34}\sum (2\pi m)^2 a_m e^{-2\pi m} < \sum (2\pi m) a_m e^{-2\pi m}$ for $E_4(q)^4 - 960 E_4(q)\Delta(q)$ (with explicit tail error budget), showing via Venkov's spherical $7$-design theorem and Blichfeldt's bound that every extremal $32$-dimensional even unimodular lattice is a strict interior local maximizer of $\Theta_{\mathcal{L}}(1)$ on $\mathrm{int}(\mathcal{S}_{32})$.

## Repository Layout

- `paper/stable_lattice_theta.tex` & `paper/stable_lattice_theta.pdf` — 17-page manuscript (v2).
- `lean/StableTheta.lean` (11 lines) — root module re-exporting all submodules.
- `lean/StableTheta/LatticeDefs.lean` (777 lines) — lattice definitions, stability, dual stability via PID splitting.
- `lean/StableTheta/Poisson.lean` (938 lines) — $n$-D shifted Gaussian Poisson summation, `theta_poisson`, `M2_poisson`.
- `lean/StableTheta/Variational.lean` (3,884 lines) — Minkowski compactness, boundary splitting & equality rigidity, openness along 1D $\mathrm{SL}_n(\mathbb{R})$ curves, 1D first- and second-derivative tests.
- `lean/StableTheta/ElementaryProof.lean` (1,498 lines) — Cauchy–Schwarz $M_2$ lower bound and contradictions for $n = 5, 6, 7$ (all $t > 0$) and $n = 8$ ($t = 1$).
- `lean/StableTheta/CylindricalCert.lean` (2,011 lines) — elementary $L_1(n)$ cutoff and kernel-checked `decide` verifier for all 75 exact rational $(2,1)$ certificates covering $8 \le n \le 24$.
- `lean/StableTheta/AllTCert.lean` (1,048 lines) — interval $\sqrt{\cdot}$ and $t^{n/2}$, `cert21_all_t_sound`, and all 11 kernel-checked `decide` all-$t$ $(2,1)$ certificates covering $8 \le n \le 10$ for all $t \ge 1$.
- `lean/StableTheta/HigherCert25_26.lean` (2,078 lines) — generic interval polynomials, quadratic-in-$u, u^*$ 1D reduction (`quad_nonneg_of_ge`), `cert32_sound`, and all 37 kernel-checked `decide` $(3,2)$ certificates covering $n = 25, 26$ at $t = 1$.
- `lean/StableTheta/Barrier32.lean` (1,173 lines) — universal all-$n$ dual packing bound and $n = 32$ modular $q$-series Hessian negativity.
- `lean/StableTheta/Main.lean` (4,180 lines) — $(2,1)$, $t$-rescaled $(2,1)$, and $(3,2)$ cylindrical Poisson identities (`cylindrical_poisson_21`, `cylindrical_poisson_21_all_t`, `axial_laguerre_poisson_3`, `cylindrical_poisson_32`), dual quantization, and end-to-end top-level theorems (`stable_theta_le_all_t_le_10`, `stable_theta_le_t1_le_26`, `universal_dual_shortest_vector_of_strictlyStable_max`, `extremal_32_strict_local_max_hessian`).

## Build & Verify

```bash
cd lean
lake build StableTheta
```
