# Infinite Width Hierarchy, Exact Formula-Depth Thresholds, and Exponential Lower Bounds for Non-Monotone Set-Multilinear ABPs Over Every Field

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_nonmonotone_smabp.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and self-contained verification script (`verify_nonmonotone_smabp.py`) establishing an infinite non-monotone width hierarchy, exact formula-depth width thresholds, and exponential/subexponential lower bounds for **non-monotone, unordered, syntactically set-multilinear algebraic branching programs (smABPs)** over **every field $\mathbb{F}$** (including $\mathrm{char}(\mathbb{F}) = 2$).

### Main Results

1. **Theorem 1 (Strict Infinite Width Hierarchy & Exact Depth-$2d$ Formula Threshold):** Over every field $\mathbb{F}$, for every integer $d \ge 1$:
   - Every alternating depth-$2d$ ($\mathrm{sm}\Sigma\Pi\cdots\Sigma\Pi_{2d}$) set-multilinear formula of size $S$ is simulated by a width-$(2d+1)$ smABP of length $O(S)$.
   - For $d = 1$, $f_2(X_1, X_2) = \sum_{a=1}^3 x_{1,a} x_{2,a}$ has width-$3$ length $4$ but cannot be computed by any width-$2$ smABP of any length.
   - For every $d \ge 2$, an explicit uniform p-family $F_{d,m}(X, Y)$ has depth-$2d$ formula size and width-$(2d+1)$ smABP length $O_d(N^{k+1}) = \mathrm{poly}(N)$, yet every non-monotone unordered width-$2d$ smABP requires super-quasipolynomial length $\exp(\Omega_d((\log N / \log\log N)^{d/(d-1)})) = N^{\omega(1)}$.
   - Combined with Theorem 2, this establishes
     $$\mathrm{smVBP}_2 \subsetneq \mathrm{smVBP}_3 \subsetneq \mathrm{smVBP}_4 \subsetneq \mathrm{smVBP}_5 \subseteq \mathrm{smVBP}_6 \subsetneq \mathrm{smVBP}_7 \subseteq \cdots \subsetneq \mathrm{smVF}.$$
2. **Theorem 2 (Strict Exponential Separation $\mathrm{smVBP}_3 \subsetneq \mathrm{smVBP}_4$ on Uniform Block Size $D = 2$):** For every even $n \ge 6574$, there exists (non-uniformly via the probabilistic method) a set-multilinear polynomial $G_{\mathcal{A}}(Y, X)$ on uniform size-$2$ blocks with width-$4$ smABP length $7n(n + \lceil \log_2(7n) \rceil) = O(N^2)$ and width-$3$ smABP length $\ge \sqrt{5/8}\, 2^{n/12 - 1/2}$.
3. **Theorem 3 (Exponential $D^{\Omega(n)}$ Lower Bounds for Low Widths $w = 3, 4$):** For any full-rank-under-specialization polynomial (including the explicit non-crossing-matching polynomial $\widetilde{F}_{\mathrm{NCM}}$), width $3$ requires length $(1 - 6/D) D^{n/2} + 2$ and width $4$ requires length $2\sqrt{1 - 10/D}(D/4)^{n/4} + 2$.
4. **Theorem 4 (Subexponential All-Width Lower Bounds):** For every constant width $w \ge 3$, the explicit $\mathrm{smVNP}$ polynomial $\mathrm{NW}^{(k,k+1)}_{n,B}$ requires width-$w$ smABP length $\exp(\Omega(n^{1/\lfloor (w-1)/2 \rfloor}))$, exponentially improving the quasipolynomial $n^{\Omega(\log n / \log w)}$ bound implied by Raz (2004, 2009) and beating Raz up to super-constant width $w \le \frac{\log n}{(1+\varepsilon)\log\log n}$.

## Reproduction

- **Compile PDF:** `python -c "import typst; typst.compile_with_warnings('Paper.typ', output='Paper.pdf')"` (0 errors, 0 warnings).
- **Run verification suite:** `python verify_nonmonotone_smabp.py` (exits `0`).
