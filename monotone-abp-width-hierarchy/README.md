# Optimal-Exponent Width Hierarchy for Monotone Algebraic Branching Programs and Exact Formula-Depth Width Threshold

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_mabp_hierarchy.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and verification script (`verify_mabp_hierarchy.py`) resolving both factor-of-2 gaps left open by Dörfler and Rogovskyy (`arXiv:2611.06608`, November 2026) for constant-width monotone algebraic branching programs (mABPs).

### Main Results

1. **Theorem 1 (Optimal-Exponent Width-$w$ mABP Depth Lower Bound for $\mathrm{imm}_{k,n}$):** Via a **hold-chain two-step width-drop Master Recurrence** ($c \to c - 2$ per recursion level inside the overlap window of two hold-chains), we improve the root degree in the depth lower bound for $\mathrm{imm}_{k,n}$ from $w - 2$ to the exact optimal value $d = \lfloor (w - 1) / 2 \rfloor$ for every $w \ge 3$:
   - **$w = 3$** ($n \ge 3, k > 10$): $L > (1 - 10/k)\, k^{n-1}$.
   - **$w = 4$** ($n \ge 3, k > 14$): $L > \sqrt{1 - 14/k}\, (k/2)^{(n-1)/2}$ (matching the explicit width-$4$ checkpoint upper bound $O(n k^{\lceil n/2 \rceil})$ up to a factor of $2$ in the base, and illustrating the **width-four boundary**: exponential depth $k^{\Theta(n)}$ persists at $w = 4$, while subexponential depth $k^{O(\sqrt{n})}$ first appears at $w = 5$).
   - **$w \ge 5$** ($n \ge 3^d + 2, k \ge 16(w-2)$): $L > \frac{k}{\sqrt{2}(w-2)} \left(\frac{k}{8(w-2)}\right)^{\frac{1}{2}\lfloor (n-2)^{1/d}\rfloor - 2}$ where $d = \lfloor (w - 1) / 2 \rfloor$.
2. **Proposition 1 (Matching Ping-Pong and Width-$4$ Checkpoint Upper Bounds):** Every alternating depth-$2e$ ($\Sigma\Pi\cdots\Sigma\Pi$) monotone formula of leaf size $S$ is computed by an explicit Ping-Pong width-$(2e+1)$ mABP of depth at most $2S$, yielding width-$(2e+1)$ depth $O(n k^{e(\lceil n^{1/e}\rceil - 1)}) = k^{O(n^{1/e})}$ for $\mathrm{imm}_{k,n}$ and proving optimality of $d = \lfloor (w-1)/2 \rfloor$ for every $w \ge 3$. An explicit width-$4$ checkpoint mABP achieves depth at most $n k^{\lceil n/2 \rceil} + 2$.
3. **Theorem 2 (Exact Single-Integer Depth-$2d$ Monotone Formula Width Threshold):** Closes Dörfler–Rogovskyy's $(d - 1 \text{ vs } 2d + 1)$ gap to the exact single integer **$(2d \text{ vs } 2d + 1)$** for every $d \ge 1$:
   - Every alternating depth-$2d$ monotone formula of leaf size $S$ is simulated by a width-$(2d+1)$ mABP of depth $O(S)$.
   - For $d = 1$, $F_1 = x_1 x_2 + x_3 x_4 + x_5 x_6$ separates width $2$ from width $3$ across all depths (monotone counterpart of Allender–Wang 2011/2016).
   - For $d \ge 2$, the explicit homogeneous set-multilinear polynomial $F_{d,n}(X, Y) = \mathrm{imm}_{k,n}(X) + \sum_{r=1}^M \prod_{j=1}^n y_j^{(r)}$ ($k = 32d$, $n = t^d$, $M = k^{d(t-1)}$) has $N = (n-2)k^2 + 2k + M n = \Theta(Mn)$ essential variables, depth-$2d$ monotone formula size $S = 2Mn < 2N$ ($S/N \to 2$), and width-$(2d+1)$ mABP depth $O(N)$, while every width-$2d$ mABP requires superpolynomial depth $N^{\Omega((\log N)^{1/(d-1)})}$.

## Reproduction

- **Compile PDF:** `python -c "import typst; typst.compile_with_warnings('Paper.typ', output='Paper.pdf')"` (0 errors, 0 warnings).
- **Run verification suite:** `python verify_mabp_hierarchy.py` (exits `0`).
