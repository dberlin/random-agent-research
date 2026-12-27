# Adaptive and Quadratic-Exponent Soundness Thresholds for RLDC-to-LDC and RLCC-to-LCC Collapses

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_rldc_collapse.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and exact-rational + finite-instance verification suite (`verify_rldc_collapse.py`) establishing three unconditional soundness-collapse theorems for relaxed locally decodable codes (RLDCs) and relaxed locally correctable codes (RLCCs).

### Main Results

1. **Theorem 1 (Adaptive Nonlinear RLDCs & RLCCs with Arbitrary Completeness):** Removes both nonadaptivity and perfect completeness ($c = 1$) from Cheng–Li–Mao (`arXiv:2603.03717v3`, resolving Remark 3.3) for arbitrary (possibly nonlinear) codes over an alphabet $\Sigma$ of size $\sigma = |\Sigma| \ge 2$, yielding an adaptive $q$-query LDC or LCC with:
   - **Strict plurality** whenever $s < \frac{c\sigma}{\sigma^q + \sigma - 1}$ (margin $\gamma_0 > 0$, accounting for the factor-of-$2$ TV coupling loss $2\rho = \frac{2M\delta'}{\delta}$), and
   - **Baseline ($1/\sigma$) distinguishing advantage** whenever $s < \frac{c\sigma(\sigma-1)}{\sigma^q + (\sigma-1)^2}$ (margin $\eta_0 > 0$, coupling loss $\rho = \frac{M\delta'}{\delta}$),
   covering RLCCs (including constant coordinates), empty-path trees $P_r(c^*) = \emptyset$, and the $\delta n < 1$ edge case.
2. **Theorem 2 & Corollary 1 (Quadratic-Exponent Collapse for Nonlinear Binary Nonadaptive RLDCs):** For any (possibly *nonlinear*) binary nonadaptive $(q, \delta, c, s)$-RLDC ($q \ge 2$, $c \in (0, 1]$), yields a **smooth average-case** nonadaptive binary $q$-LDC whenever
   $$s \;<\; \max\!\left(c^{3/2} 2^{-q/2},\; c^2 s_{\mathrm{lin}}(q, 2)\right), \qquad s_{\mathrm{lin}}(2m, 2) = 2^{-m},\;\; s_{\mathrm{lin}}(2m+1, 2) = 3 \cdot 2^{-(m+2)}.$$
   Combining this with an explicit Katz–Trevisan greedy matching extraction and Fourier expansion to a Normal $q$-LDC (Proposition 1, verifying every hypothesis of AGKM STOC 2023 `arXiv:2308.15403` Definition 2.3 / Fact 2.4) implies **$n = \tilde{\Omega}(k^3)$** for every binary nonadaptive $3$-RLDC with $c = 1$ and $s < 3/8$ (covering $s = 1/3$), contrasting sharply with the large-alphabet $n = \tilde{O}(k^2)$ $3$-RLDCs of Gur–Minzer–Weissenberg–Zheng (`arXiv:2512.12960`, STOC 2026).
3. **Theorem 3 (Linear RLDCs & RLCCs over $\mathbb{F}_p$ with Multiplicative Imperfect Completeness):** Complementing Grigorescu–Kumar–Manohar–Mon (`arXiv:2511.02633v2`, STOC 2026, Theorems 2, 4.1, 5.2)—who proved $p^{-\lfloor q/2 \rfloor}$ at $c = 1$ (even adaptively) with an *additive* $-3(1-c)$ loss for $c < 1$—proves that any nonadaptive linear $(q, \delta, c, s)$-RLDC/RLCC over $\mathbb{F}_p$ with arbitrary $c \in (0, 1]$ collapses to a linear, nonadaptive, perfect-completeness $q$-LDC/LCC whenever $s < c \cdot s_{\mathrm{lin}}(q, p)$, where $s_{\mathrm{lin}}(2m, p) = \frac{p^2-1}{2p-1} p^{-m}$ and $s_{\mathrm{lin}}(2m+1, p) = (1 - p^{-2}) p^{-m}$. This gives **multiplicative** imperfect completeness for all $c > 0$ and a $\frac{p^2-1}{2p-1} \approx \frac{p}{2}$ gain over $p^{-m}$ for even $q \ge 4$, $p \ge 3$ (while explicitly noting that at $c = 1$ for odd $q$, $(1-p^{-2})p^{-m} < p^{-m}$ is below `2511.02633v2`).

## Reproduction

- **Compile PDF:** `python -c "import typst; typst.compile_with_warnings('Paper.typ', output='Paper.pdf')"` (0 errors, 0 warnings).
- **Run verification suite:** `python verify_rldc_collapse.py` (exits `0`).
