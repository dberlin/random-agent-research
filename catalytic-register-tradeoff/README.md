# Register–Access Trade-Offs and Exact Two-Register Tightness for Catalytic Register Programs

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_catalytic_rp.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and exact literal elementary-instruction verification script (`verify_catalytic_rp.py`) establishing register–access trade-offs and exact two-register tightness for passive-output catalytic register programs over a field $K$ (in the operator framework of Vinciguerra, `arXiv:2609.18692`).

### Main Results

1. **Lemma 1 (Unitriangular Derivation Conjugation):** For $t \ge 2$, $d \ge 1$, and $\mathrm{char}(K) = 0$ or $\mathrm{char}(K) > \max(d, t-1)$, any locally nilpotent triangular derivation $D = a\partial_{R_1} + b\sum_{\ell=1}^{t-2} R_\ell\partial_{R_{\ell+1}} + P(R_1,\dots,R_{t-1})\partial_{R_0}$ with $a \in K^\times$ and $\mathrm{wt}(P) \le d - 1$ satisfies $\exp(xD) = \Psi^{-1} \circ (R_1 \leftarrow R_1 + ax) \circ \Psi$ on states, using $2(t-1)$ elementary register-only instructions and $1$ input access.
2. **Theorem 1 (Simultaneous $O(\sqrt{d})$ Registers and Accesses for Arbitrary Dense Polynomials):** For every $t \ge 2$, $k \ge 1$, and $\mathrm{char}(K) = 0$ or $\mathrm{char}(K) > d := k(t-1)+1$, every univariate polynomial $p(x) \in K[x]$ of degree at most $d$ is computed by a passive-output catalytic register program with $t$ registers and $L = 2k + 2$ input accesses (equivalently, $L \le 2\lceil\frac{d-1}{t-1}\rceil + 2$ accesses, achieving $O(\sqrt{d})$ registers and $O(\sqrt{d})$ accesses simultaneously at $t = \lceil\sqrt{d}\rceil + 1$).
3. **Theorem 2 & Corollary 4.2 (Sharpened $L = 2k$ Monomial Families):** Over $\mathrm{char}(K) = 0$ and for all $t \ge 2$, explicit rational parameterizations compute $x^{3t-2}$ in $L = 6$ accesses and $x^{4t-3}$ in $L = 8$ accesses, and affine rescaling $s_j \mapsto B + C s_j$ extends both to every field with $\mathrm{char}(K) > k(t-1)+1$ ($t \ge 3$) with no sporadic-prime exceptions. Moreover, over any field containing a primitive $k$-th root of unity $\zeta$ with $\mathrm{char}(K) = 0$ or $> k(t-1)+1$ and $|K| > 2k$, a general root-of-unity family computes $x^{k(t-1)+1}$ in $L = 2k$ accesses for every $k \ge 2$ (recovering Vinciguerra's $L = 4$ at $k = 2, \zeta = -1$ and saving $2$ accesses over Theorem 1 for all $k \ge 2$).
4. **Theorem 3 (Exact Minimal Access Complexity for $t = 2$ Registers):** Over every field $K$ with $\mathrm{char}(K) = 0$ or $2 \le d < \mathrm{char}(K)$ (including finite fields $\mathbb{F}_q$ in function semantics), the minimal number of input accesses for a $2$-register passive-output catalytic program to compute a degree-$d$ polynomial ($d \ge 2$) is exactly $L = d + 1$, proved via commuting differential operators $\prod_{a\in S}(\partial_x - a\partial_R)$ and a matching Vandermonde walk valid whenever $|K| \ge L$.

## Reproduction

- **Compile manuscript:** `python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"`
- **Run literal elementary-instruction verification:** `python verify_catalytic_rp.py`
