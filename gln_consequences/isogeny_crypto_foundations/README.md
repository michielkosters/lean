# Post-Quantum Isogeny Cryptography Foundations (SQISign, CSIDH, OSIDH) from `constantterm/gln`

> **AI Disclosure & Conditional Reliance:** Produced with **Gemini Neon** (AI); the human author has not manually read or line-by-line verified the prose. All arithmetic and automorphic theorems are explicitly conditional on `constantterm/gln` (`Results.riemann_hypothesis_standard_and_pairs`). The standalone Lean 4 library `IsogenyCryptoFoundations` (`v4.36.0` / Mathlib `v4.36.0`) builds with **0 errors, 0 `sorry`, 0 `native_decide`**, and strictly `[propext, Classical.choice, Quot.sound]`.

## Contents
- Paper: [`paper/isogeny_crypto_foundations.pdf`](paper/isogeny_crypto_foundations.pdf) ([`.tex`](paper/isogeny_crypto_foundations.tex))
- Lean 4 Library: [`lean/IsogenyCryptoFoundations.lean`](lean/IsogenyCryptoFoundations.lean)

## Build
```bash
cd lean && lake exe cache get && lake build
```
