# Exact Sum-of-Squares Degree of Sylvester's Law of Inertia and Quantitative Archimedean Phase Transitions

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_sylvester_sos.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and verification suite (`verify_sylvester_sos.py`) completely determining the Sum-of-Squares (SoS) proof complexity of **Sylvester's Law of Inertia**:

$$\mathcal{S}(A, p, q) : \quad X_+ X_+^\top - X_- X_-^\top = A, \qquad X_+ \in \mathbb{R}^{n \times p},\; X_- \in \mathbb{R}^{n \times q},$$

for a symmetric matrix $A \in \mathbb{R}^{n \times n}$ with positive inertia $n_+(A) > p$, together with exact, zero-gap quantitative Archimedean phase transitions for both norm-constrained Sylvester $\mathcal{S}_R(n, p, q)$ ($\|X_-\|_F^2 \le R^2$) and Kunisky–Yu's **Norm-Constrained Weak Rank Principle** $\mathrm{NormWRank}_r^{n, B}(I_n)$ ($X Y^\top = I_n,\; \|X\|_F^2 + \|Y\|_F^2 \le B$, `arXiv:2611.05250v1`).

### Main Results

1. **Theorem 1 (Dual Upper Bounds for Arbitrary Symmetric $A$):** For all $n > p \ge 0$, $q \ge 0$, and every symmetric $A \in \mathbb{R}^{n \times n}$ with $n_+(A) > p$,
   $$\deg_{\mathrm{SoS}}\!\left(X_+ X_+^\top - X_- X_-^\top = A\right) \;\le\; \min(2p + 2,\; 4q + 4).$$
2. **Theorem 2 (Complete Exact SoS Degree for All $q \ge 0$):** For all integers $n > p \ge 0$ and $q \ge 0$ with $p + q \ge 1$, and every symmetric positive semidefinite (PSD) matrix $A \in \mathbb{R}^{n \times n}$ with $\mathrm{rank}(A) > p$,
   $$\deg_{\mathrm{SoS}}\!\left(X_+ X_+^\top - X_- X_-^\top = A\right) \;=\; \min(2p + 2,\; 4q + 4).$$
   Every increment $q \to q + 1$ produces a sharp discontinuous $+4$ staircase ($4 \to 8 \to 12 \to 16 \to \cdots \to 4q + 4$) for all $p \ge 2q + 1$, strictly doubling the Weak Rank pullback lower bound $2q + 2$ across the entire intermediate regime $1 \le q < p$. More generally, for arbitrary symmetric $A$ with $n_+(A) > p$ and $n_-(A) \le q$, setting $q' := q - n_-(A)$ ($p + q' \ge 1$), $\min(2p + 2, 4q' + 4) \le \deg_{\mathrm{SoS}}(\mathcal{S}(A, p, q)) \le \min(2p + 2, 4q + 4)$, with exact equality $2p + 2$ whenever $2q' + 1 \ge p$.
3. **Proposition 3 (Degree-$8$ Barrier for Fixed $X_-^\top X_- = B$):** Whenever $1 \le q < p < n$ and $X_-^\top X_- = B \succ 0$ is fixed, $\mathcal{S}(I_n, p, q) \cup \{X_-^\top X_- = B\}$ admits an explicit degree-$8$ SoS refutation $\mathrm{Tr}((H - \frac{n-q}{p-q} P_W^\perp)^2) \equiv -\frac{(n-q)(n-p)}{p-q} < 0$, explaining structurally why a full-dimensional random negative factor $X_- = R Y$ is essential to surpass degree $8$.
4. **Theorem 4 & Corollary 4b (Exact Degree-$4$ Phase Transition of $\mathrm{NormWRank}_r^{n, B}(I_n)$ and General-$q$ $\mathcal{S}_R(n, p, q)$):** For $n > r \ge 2$, $R_{*,4}^2(n, r) := \frac{n - r + \sqrt{(n - r)(n r - r)}}{r - 1}$, and $B_*(n, r) := 2n + 4 R_{*,4}^2(n, r)$, $\mathrm{NormWRank}_r^{n, B}(I_n)$ has exact SoS degree $2$ for $B < 2n$, $4$ for $2n \le B < B_*(n, r)$ (and for all $B \ge 2n$ when $r = 1$), and $\ge 6$ for all $B \ge B_*(n, r)$ (including the exact equality endpoint $B = B_*(n, r)$ via a closed-form $O(n)\times O(r)\times\{\pm 1\}^2$-invariant pseudo-expectation), closing Kunisky–Yu's degree-$4$ gap with zero slack and improving their degree-$4$ threshold from $\Theta(\sqrt{n})$ to $\Theta(n)$ for fixed $r$. Likewise, for all $q \ge 1$, $\mathcal{S}_R(n, p, q)$ admits a degree-$4$ refutation iff $R^2 < R_{*,4}^2(n, p)$ (independent of $q$).
5. **Theorem 5 (Shifted-Chebyshev Degree-$4D$ Upper Bound):** For all $n > r \ge 1$, $q \ge 1$, $D \ge 1$, $R > 0$ ($B = 2n + 4 R^2$), whenever $(n - r)\sinh^2(2D\,\operatorname{arcsinh}(1/R)) > r$, both $\mathcal{S}_R(n, r, q)$ and $\mathrm{NormWRank}_r^{n, B}(I_n)$ admit an explicit degree-$4D$ SoS refutation, yielding
   $$\deg_{\mathrm{SoS}}\!\big(\mathrm{NormWRank}_r^{n, B}(I_n)\big) \;\le\; \deg_{\mathrm{SoS}}\!\big(\mathcal{S}_R(n, r, r)\big) \;\le\; 4\left\lceil \frac{1}{2}\sqrt{R^2 + 1}\,\operatorname{arcsinh}\!\left(\sqrt{\frac{r}{n - r}}\right) \right\rceil.$$
   This strictly improves Kunisky–Yu Theorem 2.6 for all $R^2 \ge r$, collapsing the $B = C n$, fixed-$r$ degree from $O(\sqrt{C n}\log C)$ to $O(\sqrt{C r}) = O(1)$.
6. **Theorem 6 & Corollary 6b (Exact Degree-$6$ Phase Transition & Complete $\{4, 6, 8\}$ Phase Diagram of $\mathcal{S}_R(n, p, 1)$):** For all $n > p \ge 3$, with $R_{*,6}^2(n, p) := \max(R_{\mathrm{B3}}^2(n, p), R_{\mathrm{B4}}^2(n, p))$ (equaling $R_{\mathrm{B3}}^2$ for $p \in \{3, 4, 5\}$ and $R_{\mathrm{B4}}^2$ for $p \ge 6$, with exact tie $2$ at $(6, 5)$),
   $$\deg_{\mathrm{SoS}}\!\big(\mathcal{S}_R(n, p, 1)\big) = \begin{cases} 4 & \text{if } 0 \le R^2 < R_{*,4}^2(n, p), \\ 6 & \text{if } R_{*,4}^2(n, p) \le R^2 < R_{*,6}^2(n, p), \\ 8 & \text{if } R^2 \ge R_{*,6}^2(n, p), \end{cases}$$
   including both exact equality endpoints $R^2 = R_{*,4}^2$ and $R^2 = R_{*,6}^2$ (even under $\|y\|_2^2 = R^2$). As a corollary, $R^2 \ge R_{*,6}^2(n, p) \implies \deg_{\mathrm{SoS}}(\mathcal{S}_R(n, p, q)) \ge 8$ for all $q \ge 1$.

## Reproduction

- **Compile PDF:** `typst compile Paper.typ Paper.pdf` (or via Python `typst.compile_with_warnings("Paper.typ", output="Paper.pdf")`).
- **Run verification suite:** `python verify_sylvester_sos.py` (exits `0`).
