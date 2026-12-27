# Spectral-Cutting and Min-Norm Sample-Compression Lower Bounds for $\epsilon$-Approximate Sign-Rank

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) establishing two completely self-contained lower-bound frameworks for $\epsilon$-approximate sign-rank $\operatorname{signrk}_\epsilon(A)$ (with advantage $\gamma := 1 - 2\epsilon$), requiring no external geometric packing, $\epsilon$-net, or restricted-invertibility theorems.

### Main Results

1. **Theorem 1 (General Non-Product Spectral-Cutting Bound):** For any sign matrix $A \in \{\pm 1\}^{m \times n}$ and any (possibly non-product) probability distribution $\mu$ on $[m] \times [n]$, every rank-$\le 1$ matrix satisfies $2\Pr_\mu[\operatorname{sgn}(B_{i,j}) = A_{i,j}] - 1 \le \lambda_\mu(A)$, and every rank-$\le d$ matrix ($d \ge 2$) and real $r \ge 1$ satisfy
   $$2\Pr_{(i,j)\sim\mu}[\operatorname{sgn}(B_{i,j}) = A_{i,j}] - 1 \;\le\; \frac{1}{r} + \left(\frac{\lambda_\mu(A)}{\sqrt{2}} + \frac{\eta_\mu}{\sqrt{2r}}\right)(2d\sqrt{r})^{d-1},$$
   proved via projective reduction, bottom-vertex triangulation of general bounded polytopes, Seidel-style backwards analysis, and weighted spectral discrepancy.
2. **Corollary 1 (VC-Dimension-2 Point-Line Incidences over $\mathbb{F}_p$):** For the $N \times N$ ($N = p^2$) non-vertical affine point-line incidence matrix $A_{\mathbb{F}_p}$, we prove $\operatorname{VC}(A_{\mathbb{F}_p}) = \operatorname{VC}^*(A_{\mathbb{F}_p}) = 2$, compute exact $\lambda_\mu(A_{\mathbb{F}_p}) = \frac{1}{2(1-1/p)\sqrt{p}} \le N^{-1/4}$ and $\eta_\mu = (1 - 2/p)\lambda_\mu(A_{\mathbb{F}_p})$ under the balanced non-product distribution $\mu$, and obtain
   $$\operatorname{signrk}_\epsilon(A_{\mathbb{F}_p}) \;=\; \Omega\!\left(\frac{\log N}{\log\log N + \log(1/\gamma)}\right),$$
   quadratically improving the $\Omega(\sqrt{\log N / \log\log N})$ bound of Bindua–Hatami–Karimi–Robere (May 2026, `arXiv:2605.01038`).
3. **Theorem 2 (Product-Distribution Min-Norm Sample-Compression Bound):** For any product distribution $\mu = \mu_X \times \mu_Y$, a six-line minimum-norm sample-compression proof via KKT optimality, conic Carathéodory, and exchangeability yields
   $$2\Pr_\mu[\operatorname{sgn}(B_{i,j}) = A_{i,j}] - 1 \;\le\; \frac{2d}{s+1} + \lambda_\mu(A)\left(\frac{2es}{d}\right)^{d/2} \quad\Longrightarrow\quad \frac{\gamma}{2} \;\le\; \lambda_\mu(A)\left(\frac{10e}{\gamma}\right)^{d/2}.$$
4. **Corollary 2 (Arbitrary Hadamard Matrices):** For **every** $2^m \times 2^m$ Hadamard matrix $H$ (not just Sylvester) and even **average-case** approximation on $\mathrm{Unif}([2^m] \times [2^m])$,
   $$d \;\ge\; \frac{m - 2\log_2(2/\gamma)}{\log_2(10e/\gamma)} \;=\; \Omega\!\left(\frac{m}{1 + \log(1/\gamma)}\right),$$
   giving linear $\Omega(m)$ at constant $\gamma = \Theta(1)$ (with no $\log m$ loss), $\Omega(m/\log m)$ down to $\gamma = 1/\mathrm{poly}(m)$, $\Omega((1-2\delta)/\delta)$ at $\gamma = 2^{-\delta m}$ ($\delta \in (0, 1/2)$), and remaining non-vacuous ($d \ge 2$) down to $\gamma = \Theta(2^{-m/2})$.

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
