# AbelianBSD — Lean 4 Verification of New Cores (Full $\mathbb{Q}^{\mathrm{ab}}$)

Accompanying Lean 4 library for *"The Riemann Hypothesis for Dirichlet-Twisted Symmetric Powers and the Birch--Swinnerton-Dyer Rank Conjecture over All Abelian Extensions of $\mathbb{Q}$"* (`../paper.tex`).

## Toolchain & Compatibility
- **Lean:** `leanprover/lean4:v4.34.1` (exact match to `openai/math`)
- **Mathlib:** `d13f23b723b8a846827a245b89c10fc7d3f11612` (exact match to `openai/math`)
- **Axioms:** Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); **0 `sorry`s, 0 custom `axiom`s, 0 warnings**.

## Build
```sh
lake exe cache get
lake build
```

## Verified Modules
| Module | Paper Reference | What Is Formalized |
| :--- | :--- | :--- |
| `AbelianBSD/Reduction.lean` | Prop. 2.1 | Möbius inversion over divisor lattices (`sum_divisors_moebius_transform`), unrestricted isotypic & total rank reduction to cyclic extensions |
| `AbelianBSD/TwistedPhase.lean` | Sec. 3, Thm. 3.2, Prop. 5.2(4) | Reversal involution, index-2 CM subgroup $G_\chi$, $\mu_d$-projection surjectivity, Hilbert collapse, conjugated Hermitian Lagrange identity |
| `AbelianBSD/HaarMoment.lean` | Thm. 3.2 | Marginal-difference reduction & discrete Haar tensor-moment theorem (`subgroupAvg_eq_groupAvg_of_marginal_eq`) |
| `AbelianBSD/SingleColor.lean` | Prop. 4.1 | Single-color ($\kappa_L=1$) and CM two-color $\mathrm{Pin}(2)$ ($\kappa_L=1/2$) wave weights, reversal/translation validity, quaternion cross-color cancellation, prime-power selection |
| `AbelianBSD/GaloisPairing.lean` | Prop. 5.1 | Galois-shifted supersingular pairing $\sigma \mapsto \tau_P^{-2}\sigma$, joint $(b_0,\sigma_0)$ randomization equivariance, $\|1 + P^{-1}z\|^2$ character identity, Prop. 7.51 exact $\xi=0$ rescaling invariants |
| `AbelianBSD/EulerFactor.lean` | Prop. 4.1, 5.1 | Galois prime-power log-weight identity $d\log p = g_p\log(p^{f_p})$ and supersingular trace identities |
| `AbelianBSD/Rationality.lean` | Lem. 5.3 | Burnside's lemma on transitive cosets & $G$-conjugacy-class averaging forcing $d' = [F:L] = 1$ |
| `AbelianBSD/Assembly.lean` | Thm. 1.2 | Unrestricted modular end-to-end assembly (`abelian_bsd_rank_assembly`) for **every** finite abelian group $\Gamma$ |
| `AbelianBSD/OAIInterface.lean` | Sec. 6 | Exact type-compatible definitions (`HasMeromorphicContinuation`, `WeakBSD`) matching `openai/math/.../WeakBSD.lean` |

## Scope Note
This repository verifies the **new algebraic, group-theoretic, and combinatorial cores** introduced by our extension, together with the unrestricted top-level assembly and exact `WeakBSD` compatibility interface. The upstream synthetic intersection machinery of OpenAI's Family 386 (`openai/math`, 14,571 `.lean` files), Newton–Thorne II (2021), and Chebotarev's density theorem are treated as paper-level inputs rather than re-imported here.
