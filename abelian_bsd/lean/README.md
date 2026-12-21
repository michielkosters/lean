# AbelianBSD — Lean 4 Verification Cores

Standalone Lean 4 (`v4.34.1`) library accompanying `../paper.tex` (*The Riemann Hypothesis for Dirichlet-Twisted Symmetric Powers and Abelian Birch--Swinnerton-Dyer Rank Lower Bounds*), pinned to the exact Lean toolchain and Mathlib commit (`d13f23b723b8a846827a245b89c10fc7d3f11612`) used by [`openai/math`](https://github.com/openai/math).

All **5 modules** compile with **0 errors, 0 warnings, 0 `sorry`s**, and depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

## Modules

| Module | Paper Reference | What is Mechanized |
|---|---|---|
| `AbelianBSD/TwistedPhase.lean` | Sec. 2, Thm. 1.1, Thm. 1.3(6), Thm. 2.2 | Reversal involution, index-2 CM subgroup $G_K$, $\Gamma$-projection surjectivity, Hilbert-space collapse (`eq_of_hermitian_moment_collapse`), CM invariance criterion (`cm_invariance_forces_d_eq_two`, `cm_weight_zero_sign_iff`), CM anti-involution rank doubling (`cm_involution_rank_doubling`) |
| `AbelianBSD/HaarMoment.lean` | Thm. 2.2 | Marginal-difference reduction and complete finite-group Haar tensor-moment theorem (`subgroupAvg_eq_groupAvg_of_marginal_eq`) |
| `AbelianBSD/SingleColor.lean` | Prop. 3.1 | Scalar-flattened single-color wave $P_{\mathrm{flat}}$ normalization, global $[1/4, 9/4]$ squared positivity bound (`flatWave_sq_bounds`), reversal invariance, prime-power selection identity |
| `AbelianBSD/EulerFactor.lean` | Prop. 3.1 | Galois prime-power log-weight identity $d\log p = g_p \log(p^{f_p})$ and supersingular trace identities |
| `AbelianBSD/Rationality.lean` | Lemma 4.1 | Burnside's lemma on transitive cosets and $G$-conjugacy-class averaging forcing $d' = [L_*:L] = 1$ |

## Scope Note

This library mechanizes the **new algebraic, group-theoretic, and combinatorial cores** introduced in `paper.tex`. The upstream synthetic arithmetic intersection machinery of OpenAI's Family 386 preprints (`[OAI-RH]`, `[OAI-BSD]`), Newton--Thorne II, and Chebotarev's density theorem are treated as paper-level inputs rather than re-imported from `openai/math`'s 14,571-file monorepo.

## Building

```bash
lake exe cache get
lake build
```
