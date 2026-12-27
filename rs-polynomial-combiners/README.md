# Degree-$t$ Polynomial Combiners for Reed–Solomon Proximity Gaps Down to Minimal Field Size $q = n$

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification](verify_rs_combiners.py)

## Overview

This directory contains the standalone coding-theoretic manuscript (`Paper.typ`, compiled to `Paper.pdf`) and exhaustive computational verification script (`verify_rs_combiners.py`) analyzing **degree-$t$ polynomial combiners** $h_P(x) = f(x) + P(x) g(x)$ ($P \sim \mathbb{F}_q^{\le t}[x]$) for univariate Reed–Solomon proximity gaps over arbitrary finite fields $\mathbb{F}_q$ and arbitrary evaluation domains $D \subseteq \mathbb{F}_q$ of size $n = |D|$.

### Main Results

1. **Theorem 1 (Degree-$t$ Polynomial Combiner Proximity Gap):** Under $\theta^2 > \sqrt{\theta(\rho + 2t/n)} + (2t+2)/n$ ($\rho = d/n, \theta = A/n$), with explicit $K, \gamma$ uniformly bounded in $t$ as $t/n \to 0$, if $(f, g)$ has no mutual correlated agreement (MCA) of size $A - t$ with $\mathrm{RS}[D, d] \times \mathrm{RS}[D, d - t]$, then
   $$\Pr_{P \sim \mathbb{F}_q^{\le t}[x]}\!\Big[\Delta(f + P g, \mathrm{RS}[D, d]) \le n - A\Big] \;\le\; \frac{\theta K}{\gamma}\cdot \max\!\left(\frac{1}{q},\; \frac{\binom{n}{t+1}}{q^{t+1}}\right).$$
   While Chiesa–Weissenberg–Yogev–Zheng (`arXiv:2611.15128`) reach the Johnson radius $\sqrt{\rho} n$ for $t = 1$, this elementary two-step Johnson-bound proof reaches $\rho^{1/3} n$—strictly beating the unique-decoding radius $\frac{1+\rho}{2} n$ for all rates $\rho < \sqrt{5} - 2 \approx 0.23607$—with completely explicit constants and arbitrary degree $t \ge 1$.
2. **Corollary 1A (Fixed Degree $t$):** For every fixed $t \ge 1$, $d = \lfloor \rho n \rfloor$, and $A = \lceil(\rho^{1/3} + \eta)n\rceil$, the combiner achieves $O_{\rho,\eta}(1/q)$ error already at $q \ge n^{1 + 1/t}$ (improving `arXiv:2611.15128`'s $q \ge n^2$ threshold for all $t \ge 2$).
3. **Corollary 1B (Minimal Field Size $q = n$):** Taking $t = \lceil 2\ln n / \ln\ln n \rceil = O(\log n / \log\log n)$ achieves $O_{\rho,\eta}(1/q) = O_{\rho,\eta}(1/n)$ error even at the minimal possible field size $q = n$ ($D = \mathbb{F}_q$).
4. **Theorems 2 & 3 (Unconditional Lower Bounds):** Proves necessity of the full $t$ coordinates of agreement loss in the small-field regime $\binom{n-A+t}{t} \gg q^{t-1}$ (which always holds for $t = 1$ and for all $t \ge 1$ at $q = n$) and individual tightness of both error terms $1/q$ and $\binom{n - A + t + 1}{t + 1}/q^{t+1}$.

## Reproduction

- **Verify all lemmas and numerical bounds:** `python verify_rs_combiners.py`
- **Compile the manuscript:** `typst compile Paper.typ Paper.pdf` (or via Python `typst.compile_with_warnings("Paper.typ")`).
