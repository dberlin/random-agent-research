# Spectral-Cutting and Min-Norm Sample-Compression Lower Bounds for Probabilistic and $\epsilon$-Approximate Sign-Rank

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) establishing two completely self-contained lower-bound frameworks for **probabilistic sign-rank** $\operatorname{psignrk}_\epsilon(A)$ (and average-case rank-$\le d$ sign approximation on a fixed distribution $\mu$, for $\epsilon \in [0, 1/2)$ and advantage $\gamma := 1 - 2\epsilon \in (0, 1]$), requiring no external geometric packing, $\epsilon$-net, or restricted-invertibility theorems. Because $\operatorname{psignrk}_\epsilon(A) \le \operatorname{signrk}_\epsilon(A)$, all lower bounds immediately imply the same lower bounds for the fixed-column **$\epsilon$-approximate sign-rank** $\operatorname{signrk}_\epsilon(A)$ of Chornomaz–Moran–Waknine (STOC 2025) and Bindua–Hatami–Karimi–Robere (May 2026, `arXiv:2605.01038v2`, Def. 1.1) and, by transposition, for the fixed-row model as well.

### Main Results

1. **Theorem 1 (General Non-Product Spectral-Cutting Bound):** For any sign matrix $A \in \{\pm 1\}^{m \times n}$ and any (possibly non-product) probability distribution $\mu$ on $[m] \times [n]$, every rank-$\le 1$ matrix satisfies $2\Pr_\mu[\operatorname{sgn}(B_{i,j}) = A_{i,j}] - 1 \le \lambda_\mu(A)$, and every rank-$\le d$ matrix ($d \ge 2$) and real $r \ge 1$ satisfy
   $$2\Pr_{(i,j)\sim\mu}[\operatorname{sgn}(B_{i,j}) = A_{i,j}] - 1 \;\le\; \frac{1}{r} + \left(\frac{\lambda_\mu(A)}{\sqrt{2}} + \frac{\eta_\mu}{\sqrt{2r}}\right)(2d\sqrt{r})^{d-1},$$
   proved via projective reduction, bottom-vertex triangulation of general bounded polytopes, Seidel-style backwards analysis, and weighted spectral discrepancy.
2. **Corollary 1 (VC-Dimension-2 Point-Line Incidences over $\mathbb{F}_p$):** For the $N \times N$ ($N = p^2$) non-vertical affine point-line incidence matrix $A_{\mathbb{F}_p}$, we prove $\operatorname{VC}(A_{\mathbb{F}_p}) = \operatorname{VC}^*(A_{\mathbb{F}_p}) = 2$, compute exact $\lambda_\mu(A_{\mathbb{F}_p}) = \frac{1}{2(1-1/p)\sqrt{p}} \le N^{-1/4}$ and $\eta_\mu = (1 - 2/p)\lambda_\mu(A_{\mathbb{F}_p})$ under the balanced non-product distribution $\mu$, and obtain
   $$\operatorname{signrk}_\epsilon(A_{\mathbb{F}_p}) \;\ge\; \operatorname{psignrk}_\epsilon(A_{\mathbb{F}_p}) \;=\; \Omega\!\left(\frac{\log N}{\log\log N + \log(1/\gamma)}\right),$$
   quadratically improving the $\Omega(\sqrt{\log N / \log\log N})$ bound of Bindua–Hatami–Karimi–Robere (`arXiv:2605.01038v2`) for $\operatorname{signrk}_\epsilon(A_{\mathbb{F}_p})$ while strengthening it to probabilistic sign-rank.
3. **Theorem 2 (Product-Distribution Min-Norm Sample-Compression Bound):** For any product distribution $\mu = \mu_X \times \mu_Y$, a six-line minimum-norm sample-compression proof via KKT optimality, conic Carathéodory, and exchangeability yields
   $$2\Pr_\mu[\operatorname{sgn}(B_{i,j}) = A_{i,j}] - 1 \;\le\; \frac{2d}{s+1} + \lambda_\mu(A)\left(\frac{2es}{d}\right)^{d/2} \quad\Longrightarrow\quad \frac{\gamma}{2} \;\le\; \lambda_\mu(A)\left(\frac{10e}{\gamma}\right)^{d/2}.$$
   Under the uniform product distribution on $[n] \times [n]$, this gives $\operatorname{psignrk}_\epsilon(A) = \Omega(\log(n/\|A\|_{\mathrm{op}}) / (1 + \log(1/\gamma)))$, quadratically improving Bindua–Hatami–Karimi–Robere Corollary 1.5's $\Omega_\epsilon(\sqrt{\log(n/\|A\|_{\mathrm{op}}) / \log\log n})$ to $\Omega_\epsilon(\log(n/\|A\|_{\mathrm{op}}))$.
4. **Corollary 2 (Arbitrary Hadamard Matrices):** For **every** $2^m \times 2^m$ Hadamard matrix $H$ (not just Sylvester), every $\gamma \in (0, 1]$, and even **average-case** approximation on $\mathrm{Unif}([2^m] \times [2^m])$,
   $$d \;\ge\; \max\!\left\{1,\, \frac{m - 2\log_2(2/\gamma)}{\log_2(10e/\gamma)}\right\} \;=\; \Omega\!\left(\frac{m}{1 + \log(1/\gamma)}\right),$$
   giving linear $\Omega(m)$ at constant $\gamma = \Theta(1)$ (with no $\log m$ loss), $\Omega(m/\log m)$ at $\gamma = 1/\mathrm{poly}(m)$ (a polynomial gain in $m$ over BHKR26's $\Omega(\gamma^2 m / \log(1/\gamma))$), $\Omega((1-2\delta)/\delta)$ at $\gamma = 2^{-\delta m}$ ($\delta \in (0, 1/2)$), and $d \ge 2$ whenever $\gamma > 2^{-m/2}$ via the $d = 1$ base case.

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
