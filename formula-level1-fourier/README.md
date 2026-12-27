# Sub-Square-Root Level-1 Fourier $L_1$ Bounds for De Morgan Formulas and Superlinear Average-Case Threshold Lower Bounds

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) establishing sub-square-root bounds on the level-1 Fourier $\ell_1$-norm $L_{1,1}(f) = \sum_{i=1}^n |\hat{f}(i)|$ of De Morgan formulas and superlinear uniform-input average-case lower bounds for majority, symmetric thresholds, and weighted halfspaces.

### Main Results

1. **Theorem 1 (Read-$r$ De Morgan Formula Total Influence):** For every integer $r \ge 1$ and every read-$r$ De Morgan formula $g$ of leaf-size $M \ge 1$,
   $$L_{1,1}(g) \;\le\; I(g) \;\le\; O\!\left(r \cdot M^{\frac{1}{2} - \frac{1}{2(4^r - 1)}}\right),$$
   proved via a variance-weighted Tal/Reichardt influence bound (Lemma 2.1), a placeholder-block Hölder $(3, 3/2)$ induction (Lemma 2.2), and a nested multi-scale LCA tree decomposition (Lemma 3.1).
2. **Theorem 2 (Sub-Square-Root Level-1 Fourier $L_1$ Bound for All De Morgan Formulas):** Splitting variables into heavy ($> r$ occurrences) and light ($\le r$ occurrences) sets with $r = \Theta(\log\log M)$ yields
   $$L_{1,1}(f) \;\le\; O\!\left(\sqrt{\frac{M}{\log\log(M + 16)}}\right) \;=\; o(\sqrt{M})$$
   for every $M$-leaf De Morgan formula $f$.
3. **Theorem 3 (Martingale-Covariance Bound for Unate Dominance-Ordered Functions):** Combining Theorem 2 with a random-order martingale-difference decomposition yields
   $$|\mathrm{Cov}(f, T)| \;\le\; O\!\left(\sqrt{\frac{M}{\log\log(M + 16)}} \cdot \max_{i \in [n]} |\hat{T}(i)|\right)$$
   for every unate Boolean function $T$ admitting a consistent variable dominance order—in particular every weighted linear threshold function (halfspace) and every symmetric threshold function.
4. **Corollary 3.1 (Symmetric Thresholds and Arbitrary Vanishing Advantage for $\mathrm{MAJ}_n$):** For every symmetric threshold function $T$, $|\mathrm{Cov}(f, T)| \le O(\sqrt{M / (n \log\log(M + 16))})$. Any De Morgan formula achieving uniform-input agreement $\frac{1}{2} + \gamma$ with $\mathrm{MAJ}_n$ (for any $\gamma \in (0, 1/2]$ when $n$ is odd, or $\gamma \ge \binom{n}{n/2} 2^{-n}$ when $n$ is even) requires leaf-size
   $$L_{\mathrm{DM}}(f) \;=\; \Omega\!\left(\gamma^2 n \log\log(\gamma^2 n + 16)\right).$$
5. **Corollary 3.2 (Normalized Level-$j$ Symmetric Walsh Bound):** For every $j \in \{1, \dots, n\}$,
   $$\frac{1}{\sqrt{\binom{n}{j}}} \left|\sum_{|S| = j} \hat{f}(S)\right| \;\le\; O\!\left(\sqrt{\frac{j M}{n \log\log(M + 16)}}\right).$$

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
