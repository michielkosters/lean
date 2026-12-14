# Google DeepMind `formal-conjectures` Suite (`FormalConjecturesProofs`)

**Path:** [`../FormalConjecturesProofs.lean`](../FormalConjecturesProofs.lean), `FormalConjecturesProofs/`

A **zero-`sorry`**, warning-free Lean 4 suite closing **39 open** `@[category research open]` theorems (**43 total** matching upstream statements, including 4 Chudnovsky $\Gamma$ special cases) across 12 files of [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`main`), assuming verbatim interfaces to OpenAI's December 12, 2026 `openai/math` theorems. Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: These are classical conditional consequences of Schanuel, `abc`, Four Exponentials, Odd Zeta independence, and Rohrlich; two of the 39 open statements — `algebraicIndependent_e_pi` and `two_pow_three_pow_transcendental` — also appeared directly in `openai/math/lean/ComparatorChallenges/`.)*

| # | Problem / File | Upstream Target | Base (`openai/math`) | Lean 4 Proof |
|---:|---|---|---|---|
| 1 | Schanuel Transcendence (13 theorems: π^π, π^e, π^√2, e^(π²), π^(π^(π^π)) ∉ ℤ, log π, log log 2, sin e, …) | [`Wikipedia/Transcendental.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Transcendental.lean) | `schanuel` | [`Transcendental.lean`](Transcendental.lean) |
| 2 | Schanuel Irrationality (7 theorems: e+π, eπ, e^e, π^e, π^π, ln π) | [`Wikipedia/Irrational.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Irrational.lean) | `schanuel` | [`Irrational.lean`](Irrational.lean) |
| 3 | Transcendence of Γ(1/n) for all n ≥ 2 (and all Γ(a), a ∈ (0,1) ∩ ℚ) | [`Wikipedia/Transcendental.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Transcendental.lean) | `CMTheory` + `GammaLabels` (via `Rohrlich`) | [`GammaTranscendence.lean`](GammaTranscendence.lean) |
| 4 | Fermat–Catalan Conjecture | [`Wikipedia/FermatCatalanConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean) | `explicit_abc_bound` | [`FermatCatalan.lean`](FermatCatalan.lean) |
| 5 | Pillai's Conjecture | [`Wikipedia/Catalan.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Catalan.lean) | `explicit_abc_bound` | [`Pillai.lean`](Pillai.lean) |
| 6 | Weak Hall's Conjecture | [`Wikipedia/Hall.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Hall.lean) | `explicit_abc_bound` | [`WeakHall.lean`](WeakHall.lean) |
| 7 | Erdős Problem #936 (2^n ± 1, n! ± 1 eventually not powerful) | [`ErdosProblems/936.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/936.lean) | `explicit_abc_bound` | [`Erdos936.lean`](Erdos936.lean) |
| 8 | Erdős Problem #935 Part (iii) (2-full part of consecutive products) | [`ErdosProblems/935.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/935.lean) | `explicit_abc_bound` | [`Erdos935.lean`](Erdos935.lean) |
| 9 | Erdős Problem #977 (P(n! + 1)/n → ∞) | [`ErdosProblems/977.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/977.lean) | `explicit_abc_bound` | [`Erdos977.lean`](Erdos977.lean) |
| 10 | Erdős Problem #393 (minimal span of factors of n! tends to ∞) | [`ErdosProblems/393.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/393.lean) | `explicit_abc_bound` | [`Erdos393.lean`](Erdos393.lean) |
| 11 | OEIS A114362 (ζ(2n)/ζ(n)² irrational) & Odd Zeta Values | [`OEIS/114362.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/114362.lean), [`Wikipedia/RiemannZetaValues.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/RiemannZetaValues.lean) | `algebraicIndependent_pi_oddZeta` | [`OddZetaConsequences.lean`](OddZetaConsequences.lean) |
| 12 | Alaoglu–Erdős Conjecture & 2^t, 3^t Transcendence | [`Wikipedia/ColossallyAbundantNumber.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean), [`Wikipedia/Exponentials.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Exponentials.lean) | `four_exponentials_conjecture` | [`AlaogluErdos.lean`](AlaogluErdos.lean) |

Authored and verified using **Gemini Neon**.
