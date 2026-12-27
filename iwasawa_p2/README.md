# Algebraic and Cohomological Resolution of $p = 2$ Exclusions in Elliptic-Curve Iwasawa Theory

A self-contained **Lean 4** (`v4.36.0`, Mathlib `v4.36.0`) formalization (**2,120 lines** across 4 modules plus the root file, **zero `sorry`**, **zero `native_decide`**, standard axioms `[propext, Classical.choice, Quot.sound]` only), numerical verification script ([`scripts/verify_sprung_p2.py`](scripts/verify_sprung_p2.py)), and accompanying manuscript ([`paper/iwasawa_p2.pdf`](paper/iwasawa_p2.pdf)) resolving the algebraic and cohomological $p = 2$ exclusions in cyclotomic elliptic-curve Iwasawa theory over $\Lambda_2 = \mathbb{Z}_2\llbracket T \rrbracket$.

## Main Verified Theorems (`IwasawaP2`)

- **Theorem 1.1 — Exact $v = (2)$ Kato Branch-Length and $\mu$-Invariant Equality (`IwasawaP2.kato_mu_equality_at_two`, `IwasawaP2.kato_mu_invariant_eq_at_two`, `IwasawaP2.kato_mu_invariant_eq_one_add_of_isUnit`):**
  Over any discrete valuation ring $R$ with uniformizer $2$ (in particular $R = (\Lambda_2)_{(2)}$), the real-place $G_{\mathbb{R}}$-cohomology of $T_2 E \otimes_{\mathbb{Z}_2} R$ satisfies exact finite-length cancellation (`real_cohom_length_cancel`):
  $$\operatorname{length}_R H^1(G_{\mathbb{R}}, M) = \operatorname{length}_R H^2(G_{\mathbb{R}}, M) = \begin{cases} 1 & (\Delta > 0,\ \text{\texttt{twoComponents}}), \\ 0 & (\Delta < 0,\ \text{\texttt{oneComponent}}). \end{cases}$$
  Combined with the DVR block-determinant theorem (`length_ker_mod_span_eq_val_det_add_coker`) and the $6$-term archimedean restriction fiber sequence (`FiberExactSeq`), this yields unconditionally
  $$\operatorname{length}_R\!\big(H^1(G_S, M)/R\cdot [Z]\big) = v_2(2 \cdot Z.b) + \operatorname{length}_R H^2(G_S, M) = 1 + v_2(Z.b) + \mu\big(H^2(G_S, M)\big),$$
  removing the $2 \notin v$ exclusion at $v = (2)$.

- **Theorem 1.2 — $p = 2$ Good Supersingular Signed Coleman & Sprung-Matrix Infrastructure (`IwasawaP2.SignedColeman2`):**
  Covers all three Hasse-allowed good supersingular traces $a_2 \in \{0, +2, -2\}$ (`good_ss_a2_values`):
  1. **Cyclotomic generator $\gamma = 5$** (`orderOf_five_mod_two_pow`, `generator2_five`): $\operatorname{ord}(5 \bmod 2^{n+2}) = 2^n$ for all $n \ge 0$, replacing the failing `Mazur.Generator` (`no_mazur_generator_at_two`).
  2. **Zero-pole & corrected $2 \mid k$ image test** (`three_sub_a2_isUnit_padicInt`, `imageTest2_coeff_isUnit_padicInt`, `imageTest2_even_branch_unique`): $3 - a_2 \in \{1, 3, 5\} \subset \mathbb{Z}_2^\times$ and $(a_2 - 2)a_2 - 1 \in \{-1, 7\} \subset \mathbb{Z}_2^\times$, uniquely determining $u_1(0)$ from $u_0(0)$ on the $2 \mid k$ branch.
  3. **Pro-$2$ torsion-freeness** (`three_dvd_ramification_disjoint_pro2`, `no_algHom_three_dvd_finrank_to_two_pow`, `two_power_torsion_free_of_two_torsion_free`): the formal-group Newton polygon slope $-1/3$ forces $3 \mid e_{\mathrm{tor}}$, disjoint from every $2$-power extension.
  4. **Explicit integral $2$-adic Sprung matrices** (`H2`, `H2Prod`, `MazurH2`, `det_H2`, `H2_prod_det_mul`, `det_MazurH2_mul`, `H2_iwasawa_good_ss_integral`): exact cyclotomic telescoping determinant identities and non-vanishing over $\Lambda_2 = \mathbb{Z}_2\llbracket T \rrbracket$.

- **Theorem 1.3 & Corollary 4.3 — Conditional Poitou–Tate Length Bridge at $p = 2$ (`IwasawaP2.poitou_tate_length_eq_of_kato_offset_left`, `IwasawaP2.supersingular_signed_imc_p2_from_kato_at_two`, `IwasawaP2.supersingular_signed_imc_p2_mu_exact_of_normalized`, `IwasawaP2.supersingular_signed_imc_p2`, `IwasawaP2.supersingular_signed_imc_p2_exact`):**
  Conditionally on the localized $4$-term Poitou–Tate exact sequence (`PoitouTateExact4`), the localized signed Coleman isomorphism, and Kato's length relation (with unified $v = (2)$ offset convention $\operatorname{length}_v(H^1/\Lambda_2 z_{\mathrm{Kato}}) = e_2 + \operatorname{length}_v(H^2)$, into which Theorem 1.1 plugs directly with $e_2 = 1 + v_2(Z.b)$ to give $\operatorname{length}_v(X^{\sharp/\flat}(E/\mathbb{Q}_\infty)^\vee) + e_2 = \operatorname{length}_v(\Lambda_2/(L_2^{\sharp/\flat}))$), establishes the localized length identity at **every** height-$1$ prime $v$ of $\Lambda_2 = \mathbb{Z}_2\llbracket T \rrbracket$, including $v = (2)$ (together with the dual offset convention `Correct2` and exact $e_2 = 0$ specialization `Correct2Exact`).

## Module & Line-Count Summary

| File | Lines | Principal Formalized Results |
| :--- | ---: | :--- |
| `lean/IwasawaP2.lean` | 4 | Root import file |
| `lean/IwasawaP2/DVRBlockLength.lean` | 502 | `length_alt_sum_six_term`, `length_quotient_span_singleton`, `length_cokernel_eq_val_det`, `length_ker_mod_span_eq_val_det_add_coker` |
| `lean/IwasawaP2/KatoMuEquality.lean` | 551 | `real_cohom_length_cancel`, `PlusCycle`, `Generates`, `FiberExactSeq`, `kato_mu_equality_at_two`, `kato_mu_invariant_eq_at_two`, `kato_H2_length_ne_top`, `kato_H1_length_ne_top` |
| `lean/IwasawaP2/SignedColeman2.lean` | 545 | `orderOf_five_mod_two_pow`, `generator2_five`, `no_mazur_generator_at_two`, `good_ss_a2_values`, `imageTest2_even_branch_unique`, `three_dvd_ramification_disjoint_pro2`, `H2`, `H2_prod_det_mul`, `MazurH2`, `H2_iwasawa_good_ss_integral` |
| `lean/IwasawaP2/SupersingularIMC2.lean` | 518 | `PoitouTateExact4`, `poitou_tate_length_identity`, `length_quotient_span_unit_mul_pow_irreducible`, `Correct2`, `Correct2Exact`, `supersingular_signed_imc_p2`, `supersingular_signed_imc_p2_from_kato_at_two`, `supersingular_signed_imc_p2_mu_exact_of_normalized` |
| **Total** | **2,120** | **Lean 4 `v4.36.0` / Mathlib `v4.36.0`, `0 sorry`, `0 native_decide`, standard axioms only** |

## Mapping to `openai/math` (Commit `0364b3e06d1c`)

| Upstream OpenAI Family 387 Specification | `IwasawaP2` Strengthening / Replacement |
| :--- | :--- |
| `BSDSpec/Kato/Cohom.lean` (`PlusCycle`, `Generates`, `2 ∉ v` exclusion) | `DVRBlockLength.lean` + `KatoMuEquality.lean` (`real_cohom_length_cancel`, `kato_mu_equality_at_two`, removing $2 \notin v$) |
| `BSDSpec/Kato/Theorem.lean`, `Frame.lean` (`System.Branches`, `Determinant`, `Z.b`) | `KatoMuEquality.lean` (`Generates R (2 * Z.b)`, `kato_mu_invariant_eq_at_two`, `kato_mu_invariant_eq_one_add_of_isUnit`) |
| `BSDSpec/Mazur/Mazur.lean` (`Generator`, `ImageTest`, `factor`, `H`, `rawPair`, `2 ∣ a₂` exclusion) | `SignedColeman2.lean` (`Generator2`, `generator2_five`, `ImageTest2`, `factor2`, `H2`, `MazurH2`, `three_sub_a2_isUnit_padicInt`) |
| `BSDSpec/Mazur/Mazur.lean` (`Correct`, `locLength`, away from $v = (2)$) | `SupersingularIMC2.lean` (`Correct2`, `Correct2Exact`, `supersingular_signed_imc_p2`, covering all height-$1$ primes including $v = (2)$) |

## Repository Layout

- `paper/iwasawa_p2.tex` & `paper/iwasawa_p2.pdf` — Accompanying `amsart` manuscript.
- `scripts/verify_sprung_p2.py` — Deterministic Python script verifying $2$-adic Sprung matrix convergence, valuation records, disk sup-norms, and $\det(M_{14}(T)) \approx \log_2(1+T)/T$ modulo $(2^{40}, T^{86})$ for $a_2 \in \{0, +2, -2\}$.
- `lean/IwasawaP2.lean` & `lean/IwasawaP2/*.lean` — Standalone Lean 4 formalization (`2,120` lines).
- `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` — Reproducible Lake build configuration (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`).

## Build & Verify

```bash
cd lean
lake build IwasawaP2

# Numerical 2-adic Sprung matrix verification (Remark 3.4 / Table 2)
python3 ../scripts/verify_sprung_p2.py
```
