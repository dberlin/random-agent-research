# Near-Optimal Quadratic Super-Counting and Strong Average-Case De Morgan Formula Lower Bounds for Composed Random Functions

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the manuscript (`Paper.typ`, compiled to `Paper.pdf`) establishing super-counting De Morgan formula lower bounds for $k$-way disjoint XOR $G_k(x^{(1)}, \dots, x^{(k)}) = \bigoplus_{j=1}^k R_j(x^{(j)})$ and general/random outer compositions $h(R_1(x^{(1)}), \dots, R_k(x^{(k)}))$ of independent uniform random Boolean functions $R_1, \dots, R_k : \{0,1\}^u \to \{0,1\}$ ($N = 2^u$).

### Main Results

1. **Theorem 1 (Near-Optimal Quadratic Strong Average-Case Lower Bound for $G_k$):** For every $\gamma > 0$, there exist $c(\gamma) > 0, k_0(\gamma), u_0$ such that uniformly for all $k \ge k_0$ and $u \ge u_0$ (no upper bound on $k$), with probability $1 - 2^{-\Omega(k 2^u)}$, every De Morgan formula $\Psi$ of leaf-size $L(\Psi) \le c \frac{k^2}{\log_2 k} \frac{2^u}{\log_2(2ku)}$ satisfies $|\mathbb{E}[\Psi(x)(-1)^{G_k(x)}]| \le \gamma$ and $\Pr[\Psi(x) = G_k(x)] \le \frac{1}{2} + \gamma$ (matching the $O(k^2 \frac{2^u}{\log_2 u})$ upper bound up to a single $\log k$ factor and separating $U_2$ from $B_2$ by $\Omega(k/\log k)$).
2. **Theorem 2 (Moderate-$k$ Breaking of $2k$ to $(2.2 - o_k(1))k$ via Pure Union Bound):** Surpasses the $2k$ ceiling starting at $k \ge 36$ (Bonami–Beckner) and $k \ge 56$ (purely elementary; $k \ge 50$ with grid), approaching $(2.2 - o_k(1))k \frac{2^u}{\log_2 u}$ w.p. $1 - 2^{-\Omega_k(2^u)}$; lifts via disjoint-$k_0$-block partition to $(2.2 - \varepsilon)k \frac{2^u}{\log_2 u}$ for all growing $k \to \infty$ (both $G_k$ and random outer $h$) with $\log_2 u$ denominator and no upper bound on $k$.
3. **Theorem 3 (Elementary $2\times$ Shannon Counting for All $k \ge 2$):** $(1-\varepsilon)(2k-1)\frac{2^u}{\log_2(ku)}$ for $k^3 u^2 = o(2^u)$ and $(2k-1-\varepsilon)\frac{2^u}{\log_2 u}$ for fixed $k \ge 2$, using completely elementary methods (Robust Corank-Ball Lemma + 3-piece split; zero external quantum/approximate-degree theorems).
4. **Theorem 4 (General and Random Outer Functions $h$):** $(2k-1-\varepsilon)\frac{2^u}{\log_2 u}$ (fixed $k \ge 3$) and $(1-\varepsilon)(2k-1)\frac{2^u}{\log_2(ku)}$ ($3^k k^3 u^2 = o(2^u)$) whenever $H_{\oplus,3}(h) = \binom{[k]}{3}$ (including uniform random $h$ w.p. $1 - 2^{-\Omega(2^k)}$), plus arbitrary-outer bounds via $\kappa(G_\oplus(h))$, $\nu^*(G_\oplus(h))$, and 3-uniform complete Hypergraph-XOR $F_{K_d^{(3)}}$.
5. **Theorem 5 (Full $+1$ Jump to $(2k-\varepsilon)$ for $k \ge 5$ & Disjoint-Quintet Lift):** Noisy-$G_k$ hardness up to $(2k-\varepsilon)\frac{2^u}{\log_2 u}$ for every fixed $k \ge 5$ w.p. $1 - 2^{-(\varepsilon/25)2^u}$, lifting via disjoint quintets to $(2 - o(1))k \frac{2^u}{\log_2 u}$ for all growing $k$ (both $G_k$ and random outer $h$) with $\log_2 u$ denominator and no upper bound on $k$.
6. **Theorem 6 (Fixed-$k$ Strict Beats Past $2k-1$ for $k = 2, 3, 4$):** $L_{\mathrm{DM}}(G_2) \ge (3 + 4 \times 10^{-25})\frac{2^u}{\log_2 u}$ (w.p. $1 - o(1)$, companion entropy proof), $L_{\mathrm{DM}}(G_3) \ge (5 + 10^{-26})\frac{2^u}{\log_2 u}$ (w.p. $1 - o(1)$), and $L_{\mathrm{DM}}(G_k) \ge (2k - 1 + 10^{-11})\frac{2^u}{\log_2 u}$ (w.p. $1 - 2^{-10^{-12} 2^u}$) for fixed $k \ge 4$.

## Formalization

Core discrete, algebraic, and analytic building blocks (cluster decomposition, 3-piece size caps, 3-line conjunction identity, Rank-Density Lemma, Robust Corank-Ball Bessel/Cauchy–Schwarz step, and Elementary Correlation Tail Cauchy–Schwarz step) are formalized in Lean 4.36 in the `FormulaComposition` modules.

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
