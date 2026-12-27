# JointLIndependence

Lean 4 formalization and accompanying paper for **Joint Algebraic Independence of Critical Abelian-Variety $L$-Leading Terms and Higher Elliptic $L$-Values**.

## Overview

OpenAI Family 387 (`openai/math`, commit `0364b3e06d1c`) established two period-theoretic transcendence theorems in `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec`:

1. **`Concord.Theorem`**: Algebraic independence over the pure period field $\mathcal{P}_{\mathrm{pure}} = \texttt{Periods.pureField}$ of critical $L$-leading terms $\{L^*(B_j, 1)\}$ for pairwise non-isogenous positive-rank simple abelian varieties over $\mathbb{Q}$, and an exact transcendence degree formula $\operatorname{rk}_{\mathbb{Q}}(M_{\mathrm{rk}>0})$ for finite families $A_1/K_1, \dots, A_N/K_N$ over varying number fields.
2. **`Higher.Theorem`** (at $b = 2$): Algebraic independence over the degree-$\le 2$ period field $\mathcal{P}_2 = \texttt{Periods.field 2}$ of higher elliptic $L$-values $\{L(E_i, m_i)\}_{m_i \ge 2}$ (pairwise non-isogenous at equal $m_i$).

This project bridges the two results across the period tower $\mathcal{P}_{\mathrm{pure}} \subseteq \mathcal{P}_2 \subset \mathbb{C}$:

- **Periods bridge (`PeriodsBridge.lean`)**: Every Néron–Tate height pairing $\langle P, Q \rangle_B$, Mordell–Weil regulator $R(B)$, and Strong BSD leading term $L^*(B, 1)$ of an abelian variety $B/K$ of arbitrary dimension and rank lies in $\mathcal{P}_2$ (via Lefschetz curve quotient $J(C) \twoheadrightarrow B_{\bar{\mathbb{Q}}}$, finite-place $\mathbb{Q}\log p_v$ periods in $H^1(\mathbb{G}_m, \{1, p_v\})$, and archimedean normalized third-kind differentials solved by a $2g \times 2g$ Cramer system over $\mathcal{P}_2$).
- **Joint algebraic independence (`joint_algebraic_independence_over_pureField`)**: The disjoint union $\{L^*(B_j, 1)\}_{\mathrm{rk}>0} \sqcup \{L(E_i, m_i)\}_{m_i \ge 2}$ is jointly algebraically independent over $\mathcal{P}_{\mathrm{pure}}$.
- **Exact joint transcendence degree (`joint_trdeg_over_pureField`)**: For any finite family $A_1/K_1, \dots, A_N/K_N$ over varying number fields and $M$ higher elliptic $L$-values, the transcendence degree over $\mathcal{P}_{\mathrm{pure}}$ is exactly $\operatorname{rk}_{\mathbb{Q}}(M_{\mathrm{rk}>0}) + M$.
- **Two-step infinite transcendence degree (`tower_infinite_trdeg_both_steps`)**: Both steps of $\mathcal{P}_{\mathrm{pure}} \subset \mathcal{P}_2 \subset \mathbb{C}$ have infinite transcendence degree ($\aleph_0 \le \operatorname{trdeg}_{\mathcal{P}_{\mathrm{pure}}}(\mathcal{P}_2)$ and $\aleph_0 \le \operatorname{trdeg}_{\mathcal{P}_2}(\mathbb{C})$).

## Lean 4 Verification Summary

- **Toolchain**: Lean 4 `v4.36.0` (`leanprover/lean4:v4.36.0`), Mathlib `v4.36.0`
- **Total size**: `720` lines across `3` modules + root file
- **Cleanliness**: `0 sorry`, `0 admit`, `0 native_decide`
- **Axioms**: Standard Lean axioms `[propext, Classical.choice, Quot.sound]` only

| File | Lines | Key formalized definitions & theorems |
| :--- | ---: | :--- |
| `lean/JointLIndependence/TowerTranscendence.lean` | 237 | `algebraOfLe`, `isScalarTower_of_le`, `algebraicIndependent_sum_of_tower`, `algebraicIndependent_sum_of_tower_subfield`, `trdeg_adjoin_of_algebraicIndependent`, `trdeg_adjoin_union_eq_add_cardinal`, `trdeg_adjoin_union_eq_add`, `infinite_trdeg_both_steps` |
| `lean/JointLIndependence/PeriodsBridge.lean` | 271 | `ConjClosed`, `isAlgebraic_I`, `re_mem_of_conj_closed`, `im_mem_of_conj_closed`, `det_mem_subfield`, `adjugate_mem_subfield`, `linear_solve_mem_of_det_ne_zero`, `ArchimedeanHeightData`, `archimedean_height_mem_P2`, `NeronTateHeightData`, `neron_tate_height_mem_P2`, `StrongBSDData`, `regulator_and_leading_term_mem_P2` |
| `lean/JointLIndependence/Main.lean` | 205 | `PeriodTowerSpec`, `ConcordSpec`, `HigherSpec`, `joint_algebraic_independence_over_pureField`, `joint_trdeg_over_pureField`, `tower_infinite_trdeg_both_steps` |
| `lean/JointLIndependence.lean` | 7 | Root module re-exporting all three submodules |
| **Total** | **720** | |

## Mapping to `openai/math` (commit `0364b3e06d1c`)

| Upstream `openai/math` (`0364b3e06d1c`) | `JointLIndependence` interface / module |
| :--- | :--- |
| `BSDSpec/Periods` (`Periods.pureField`, `Periods.field 2`) | `Main.PeriodTowerSpec` (`pureField`, `periodsField2`, `pure_le_periods2`, `conj_closed`, `I_mem`) |
| `BSDSpec/Concord/Concord.lean` (`Concord.Theorem`, `independent`, `trdeg`, `positive`, `Distinct`, `Presents`, `Leading`) | `Main.ConcordSpec` (`PointsQ`, `rank`, `LeadingQ`, `Distinct`, `Entry`, `LeadingEntry`, `Presents`, `independent`, `trdeg`, `positive`) |
| `BSDSpec/Higher/Higher.lean` (`Higher.Theorem` at $b = 2$, `WeierstrassCurve.IsElliptic`, `Elliptic.NoQMap`, `WeierstrassCurve.LSeries`) | `Main.HigherSpec` (`CurveQ`, `IsElliptic`, `NoQMap`, `LSeries`, `higher`) |
| `BSD/P6/Higher/PeriodField.lean` (`plateField 2`, cohomological degree bound $n \le 2$) | `PeriodsBridge` (conjugation closure, $2g \times 2g$ Cramer solve, local/global height & BSD regulator membership in $\mathcal{P}_2$) |

## Build Instructions

```bash
cd lean
lake build JointLIndependence
```

## Paper

The accompanying `amsart` manuscript and compiled PDF are located in:

- `paper/joint_l_independence.tex`
- `paper/joint_l_independence.pdf`
