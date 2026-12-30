# When Is an Activation Function Universal?

**Sharp Characterizations Across Depth, Width, Residual Connections, Vector Activations, and Banach Spaces**

- **Paper (PDF):** [`paper/universal_activation_characterizations.pdf`](paper/universal_activation_characterizations.pdf)
- **LaTeX Source:** [`paper/universal_activation_characterizations.tex`](paper/universal_activation_characterizations.tex)

## Summary

A concise 7-page note assembling the sharpest necessary-and-sufficient characterizations of universal activation functions in a **10-row Master Characterization Table** (Theorem 2.1), together with three self-contained extensions, a quantitative degree–depth–size table, and five impossibility boundaries:

1. **Differentiability-Free & Singular Narrow Residual Universality (Theorem 2):** Rank-1 (single-neuron) residual networks of fixed width $n+m+2$ (or $n+m$ for non-polynomials) are dense in $C^k(K;\mathbb{R}^m)$ ($k \ge 0$) iff $f \in C^k(\mathbb{R})$ is not affine, and dense in $L^p(K;\mathbb{R}^m)$ iff $f \in L^p_{\mathrm{loc}}(\mathbb{R})$ is not affine a.e.—removing the local $C^1$-with-$f'(x_0) \ne 0$ hypothesis of Kidger & Lyons (2020) and covering nowhere-differentiable (Weierstrass) and unbounded singular ($\log|x|$) activations.
2. **Vector-Valued Activation Universality (Theorem 3):** Via a 3-line Line-Restriction Lemma, any continuous (or $C^k$) vector map $F : \mathbb{R}^r \to \mathbb{R}^s$—including $\operatorname{softmax}$, $\operatorname{SwiGLU}$, $\operatorname{LayerNorm}$, $\operatorname{MaxPool}$, and bilinear attention—is universal at arbitrary depth and at fixed width $n+m+2$ iff $F$ is not affine.
3. **Banach-Space Neural Operator Universality (Theorem 4):** Finite-rank neural operators between real Banach spaces with the approximation property are dense in $C(K;Y)$ for every compact $K \subset X$ iff $f \in C(\mathbb{R})$ is not affine.
4. **Quantitative Degree–Depth–Size Tradeoffs (Proposition 5.1 / Table 2):** Exact and $\varepsilon$-uniform bounds relating polynomial degree $D$ (with $M$ monomials) to depth $L$ and neuron count across degree-$d$ polynomials ($\lceil \log_2 D \rceil$ depth, matching $\lceil \log_d D \rceil$ LB), rank-1 ResNets, smooth $C^2$ activations (depth $\lceil \log_2 D \rceil$ and $O(MD)$ neurons independent of $\varepsilon$), and deep vs. shallow ReLU (Yarotsky 2017).
5. **Five Hard Impossibility Boundaries (Section 6):** Exact counterexamples showing why fixed depth, width $< \max(n,m)$, width $= \max(n,m)$ for general monotone $f$, non-compact $L^p(\mathbb{R}^n)$ for polynomials, and dropping a.e./measurability all fail.

## Building the PDF

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape universal_activation_characterizations.tex
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape universal_activation_characterizations.tex
```
