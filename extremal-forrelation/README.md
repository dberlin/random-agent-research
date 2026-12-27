# An Unconditional $\Omega(2^{3n/8})$ Adaptive Classical Query Lower Bound for Extremal Forrelation

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) proving an unconditional, log-free $\Omega(2^{3n/8})$ lower bound on the adaptive randomized classical query complexity of **Extremal Forrelation** on $n = 2m$ bits (which is solved by a single exact quantum query with zero error).

### Main Result

- **Theorem 1 ($\Omega(2^{3n/8})$ Adaptive Classical Lower Bound):** Every adaptive randomized classical query algorithm solving Extremal Forrelation on $n = 2m$ bits with error probability at most $1/3$ requires $\Omega(2^{3n/8})$ queries (with no logarithmic loss).

This exponentially improves the $\widetilde{\Omega}(2^{n/4})$ adaptive lower bound of Girish and Servedio (*Forrelation Is Extremally Hard*, ITCS 2026, doi:10.4230/LIPIcs.ITCS.2026.72, arXiv:2508.02514), complements the $\Omega(2^{(1/2 - o(1))n})$ nonadaptive lower bound of Canonne, Kenny Chen, and Mestre (*The Quantumly Fast and the Classically Forrious*, arXiv:2602.07503v2), and matches the exponent of the construction-specific $\widetilde{O}(2^{3n/8})$ adaptive upper bound sketched in Appendix B.4 of Canonne–Chen–Mestre on the 1-level Randomized Maiorana–McFarland (RMM) distribution.

### Key Technical Ingredients

1. **Exact Permanent Representation (Proposition 1):** Averaging the conditional likelihood weight $W_{A, \pi}(\ell)$ over $\pi \sim S_{M_0}$ gives $\mathbb{E}_\pi[W_{A, \pi}(\ell)] = \frac{1}{M_0!}\operatorname{perm}(B^{(A)})$ for an explicit nonnegative matrix $B^{(A)}$, valid for arbitrary adaptive transcripts $\ell$.
2. **Egorychev–Falikman / Sinkhorn Permanent Lower Bound (Lemma 4):** Applying the Egorychev–Falikman theorem to the Sinkhorn scaling of $B^{(A)} + \varepsilon J_{M_0}$ ($\varepsilon \to 0^+$) and bootstrapping the Sinkhorn fixed-point equations yields a universal permanent lower bound in terms of normalized row and column sum deviations.
3. **Additive-Combinatorial $2$-Subspace Bound + Difference-Sign Martingale (Lemmas 1–3):** Every $q$-element subset of $\mathbb{F}_2^n$ spans at most $\frac{3}{8} q^{8/3}$ distinct $2$-dimensional linear subspaces having a coset in the set, ensuring every fiber has size $\le 3$ with probability $1 - O(c^{8/3})$ at $q \le c \cdot 2^{3n/8}$. Combined with an adaptive difference-sign martingale and Parseval's identity, this controls both the linear and quadratic terms in the permanent exponent.

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
