# A $(5/2 - o(1))n$ Full-Basis Circuit Lower Bound for Binary-Encoded 3-SAT

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_threesat_lb.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and independent Python verification script (`verify_threesat_lb.py`) proving that every acyclic Boolean circuit over the full binary basis $B_2$ deciding binary-encoded $\mathrm{3\text{-}SAT}_n$ (in the model of Yianni and Allahyar, `arXiv:2611.30887`) has size at least $(5/2 - o(1))n$.

### Main Results

1. **Theorem 1 (Weighted Gate Elimination + Full-Degree Lower Bound):** For any Boolean function $F : \{0,1\}^N \to \{0,1\}$ over $N = B \cdot w'$ variables partitioned into $B$ blocks of $w'$ variables with full algebraic degree $\deg_{\mathbb{F}_2}(F) = N$ and block-freezable $4$-mixedness (parameter $k \in \{1, \dots, w' - 5\}$), every $B_2$-circuit $C$ computing $F$ satisfies
   $$2 L(C) + M(C) \ge 4\big(N - B(k + 4)\big) \qquad \text{and} \qquad M(C) \ge N - 1,$$
   and hence $|C| = L(C) + M(C) \ge \frac{5}{2} N - 2 B(k + 4) - \frac{1}{2}$.
2. **Theorem 2 (Improved Circuit Lower Bound for Binary-Encoded 3-SAT):** For every integer $w \ge 30$, $m = 2^w - 1$, and $n = 3m(w+1)$, every acyclic $B_2$-circuit $C$ computing $\mathrm{3\text{-}SAT}_n$ satisfies
   $$|C| \ge \frac{5}{2} n - \frac{27}{2} m \lceil \log_2 w \rceil - 91 m = \frac{5}{2} n - \left(\frac{9}{2} + o(1)\right)\frac{n \log_2 \log_2 n}{\log_2 n}.$$
   This improves the leading constant for binary-encoded 3-SAT from $\frac{17}{7} \approx 2.42857$ (`arXiv:2611.30887`) to $\frac{5}{2} = 2.5$ and reaches the natural ceiling of the full-degree plus weighted gate-elimination method of Kojevnikov and Kulikov (2010).

## Reproduction

- **Run verification checks:** `python verify_threesat_lb.py`
- **Compile manuscript:** `typst compile Paper.typ Paper.pdf` (or via Python `typst.compile_with_warnings("Paper.typ")`).
