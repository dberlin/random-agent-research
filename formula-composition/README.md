# Exact Quadratic Super-Counting and Strong Average-Case De Morgan Formula Lower Bounds for Composed Random Functions

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the manuscript (`Paper.typ`, compiled to `Paper.pdf`) establishing exact log-free quadratic and elementary super-counting De Morgan formula lower bounds for $k$-way disjoint XOR $G_k(x^{(1)}, \dots, x^{(k)}) = \bigoplus_{j=1}^k R_j(x^{(j)})$ and general/random outer compositions $h(R_1(x^{(1)}), \dots, R_k(x^{(k)}))$ of independent uniform random Boolean functions $R_1, \dots, R_k : \{0,1\}^u \to \{0,1\}$ ($N = 2^u$).

### Main Results

1. **Theorem 1 (Exact Quadratic Strong Uniform-$x$ Average-Case Lower Bound for $G_k$):** Using read-once cluster decomposition together with Yichuan Wang's simultaneous degree-and-Fourier-$\ell_1$ approximant (`ECCC TR26-127`, 2026) and an elementary correlation-tail lemma, uniformly for all $k \ge k_0(\gamma)$ and $u \ge u_0$ (no upper bound on $k$), w.p. $1 - 2^{-\Omega(k 2^u)}$ over unrestricted i.i.d. uniform $R$, every De Morgan formula $\Psi$ of leaf-size $L(\Psi) \le c(\gamma) k^2 \max\{1, \frac{2^u}{\log_2(2ku)}\}$ satisfies $\Pr_{x \sim \mathrm{Unif}([N]^k)}[\Psi(x) = G_k(x)] \le \frac{1}{2} + \gamma$ (matching the $O(k^2 \frac{2^u}{\log_2 u})$ upper bound up to a constant factor for $k = u^{O(1)}$ and separating $U_2$ from $B_2$ by $\Omega(k)$).
2. **Theorem 2 (Composite $\mathrm{MOD}_m$ and Periodic Predicates — Uniform-$x$ Average-Case):** Strong uniform-$x$ average-case hardness on unrestricted uniform $R$ at leaf-size $\Omega_\gamma(\max\{\kappa_m^2 k^2, \kappa_m k^2 \frac{2^u}{\log_2(2ku)}\})$ (for fixed $m \ge 2$, $\Omega_{\gamma, m}(k^2 \max\{1, \frac{2^u}{\log_2(2ku)}\})$) whenever $\kappa_m k \ge K_0(\gamma)$ for $\mathrm{MOD}_m$ (or $K_0(\gamma)\log_2(2m)$ for general periodic $\phi$), via a 6-line Root-of-Unity Correlation Tail Lemma.
3. **Theorem 3 (Universal Smooth Dual-Polynomial Composition Theorem) & Corollaries:** For any outer $h$ admitting a pure-degree-$\ge D$ dual polynomial $\psi$ with $\|\psi\|_2 \le 2^{CD}$, $L_{\mathrm{DM}}(h(R)) = \Omega_{C, \gamma_0}(D^2 \max\{1, \frac{2^u}{\log_2(2ku)}\})$ under the smooth-dual distribution $\nu_R$ on balanced $R \in \mathcal{B}_N^k$ (and under $\nu_R^{(p)}$ on unrestricted uniform $R$ when $D \ge \delta k$, via an exact hypergeometric entropy inequality).
   - **Corollary 3.1 (Monotone $\mathrm{MAJ}_k$, $\mathrm{THR}_t$, $\mathrm{EXACT}_t$):** Exact $\Omega_{\alpha, \gamma}(k^2 \max\{1, \frac{2^u}{\log_2(2ku)}\})$ worst-case and smooth-dual ($\nu_R / \nu_R^{(p)}$) average-case hardness (explicitly distinguished from uniform-$x$ average-case).
   - **Corollary 3.2 (Uniform Random Outer $h$):** Exact $\Omega_\gamma(k^2 \max\{1, \frac{2^u}{\log_2(2ku)}\})$ with strong **uniform-$x$** average-case hardness $\Pr_{x \sim \mathrm{Unif}([N]^k)}[\Psi(x) = h(R(x))] \le \frac{1}{2} + \gamma$ on both balanced and unrestricted uniform $R$ (via direct $p$-biased projection + Hanson–Wright).
   - **Smoothness Barrier ($\mathrm{OR}_k / \mathrm{AND}_k$):** Sharp diagnosis showing $\|\psi\|_2^2 = \Omega(2^k) \gg 2^{O(\sqrt{k})}$, separating linear $\mathrm{OR}_k / \mathrm{AND}_k$ from quadratic $\mathrm{XOR}_k / \mathrm{MOD}_m / \mathrm{MAJ}_k$.
4. **Theorem 4 (Moderate-$k$ Breaking of $2k$ to $(2.2 - o_k(1))k$ via Pure Union Bound):** Surpasses $2k$ starting at $k \ge 36$ (Bonami–Beckner) and $k \ge 56$ (purely elementary; $k \ge 50$ grid), lifting via disjoint blocks to $(2.2 - \varepsilon)k \frac{2^u}{\log_2 u}$ for all growing $k$ (both $G_k$ and random outer $h$).
5. **Theorems 5 & 6 (Completely Elementary $2\times$ Shannon Counting for All $k \ge 2$ and General/Random Outer $h$):** $(2k - 1 - \varepsilon)\frac{2^u}{\log_2 u}$ (fixed $k$) and $(1 - \varepsilon)(2k - 1)\frac{2^u}{\log_2(ku)}$ (growing $k$) for $G_k$ and every outer $h$ with $H_{\oplus, 3}(h) = \binom{[k]}{3}$ (including random $h$ w.p. $1 - 2^{-\Omega(2^k)}$), plus arbitrary-outer bounds via $\kappa(G_\oplus(h))$, $\nu^*(G_\oplus(h))$, and 3-uniform Hypergraph-XOR $F_{K_d^{(3)}}$.
6. **Theorem 7 (Full $+1$ Jump to $(2k - \varepsilon)$ for $k \ge 5$ & Disjoint-Quintet Lift):** Noisy-$G_k$ hardness up to $(2k - \varepsilon)\frac{2^u}{\log_2 u}$ for every fixed $k \ge 5$ w.p. $1 - 2^{-(\varepsilon/25)2^u}$, lifting via disjoint quintets to $(2 - o(1))k \frac{2^u}{\log_2 u}$ for all growing $k$ (both $G_k$ and random outer $h$).
7. **Theorem 8 (Fixed-$k$ Strict Beats Past $2k - 1$ for $k = 2, 3, 4$):** $L_{\mathrm{DM}}(G_2) \ge (3 + 4 \times 10^{-25})\frac{2^u}{\log_2 u}$ (w.p. $1 - o(1)$, companion entropy proof), $L_{\mathrm{DM}}(G_3) \ge (5 + 10^{-26})\frac{2^u}{\log_2 u}$ (w.p. $1 - o(1)$), and $L_{\mathrm{DM}}(G_k) \ge (2k - 1 + 10^{-11})\frac{2^u}{\log_2 u}$ (w.p. $1 - 2^{-10^{-12} 2^u}$) for fixed $k \ge 4$.

## Formalization

Core discrete, algebraic, and analytic building blocks (cluster decomposition, 3-piece size caps, 3-line conjunction identity, Rank-Density Lemma, Robust Corank-Ball Bessel/Cauchy–Schwarz step, and Elementary Correlation Tail Cauchy–Schwarz step) are formalized in Lean 4.36 in the `FormulaComposition` modules.

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
