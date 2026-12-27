# Exact Sum-of-Squares Degree of Sylvester's Law of Inertia and Quantitative Archimedean Phase Transitions

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_sylvester_sos.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and exact-arithmetic verification suite (`verify_sylvester_sos.py`) determining the Sum-of-Squares (SoS) proof complexity of **Sylvester's Law of Inertia**: refuting the indefinite symmetric factorization

$$\mathcal{S}(A, p, q) : \quad X_+ X_+^\top - X_- X_-^\top = A, \qquad X_+ \in \mathbb{R}^{n \times p},\; X_- \in \mathbb{R}^{n \times q},$$

for a symmetric matrix $A \in \mathbb{R}^{n \times n}$ with positive inertia $n_+(A) > p$. Unlike the Weak Rank Principle $X Y^\top = A$ (Kunisky–Yu, `arXiv:2611.05250v1`, Theorem 2.1), whenever $p + q \ge \mathrm{rank}(A)$ the system $\mathcal{S}(A, p, q)$ is satisfiable over $\mathbb{C}$ (Nullstellensatz and Polynomial Calculus degree $\infty$), making it a purely real semi-algebraic principle interpolating between Tight Frame ($q = 0$, degree $4$) and Weak Rank ($q \ge p$, degree $2p + 2$).

### Main Results

1. **Theorem 1 (Dual Upper Bounds for Arbitrary Symmetric $A$):** For all $n > p \ge 0$, $q \ge 0$, and every symmetric $A \in \mathbb{R}^{n \times n}$ with $n_+(A) > p$,
   $$\deg_{\mathrm{SoS}}\!\left(X_+ X_+^\top - X_- X_-^\top = A\right) \;\le\; \min(2p + 2,\; 4q + 4).$$
2. **Theorem 2 (Exact SoS Degree for $q = 1$: Discontinuous Jump $4 \to 8$):** For all $n > p \ge 0$ and every symmetric PSD $A \in \mathbb{R}^{n \times n}$ with $\mathrm{rank}(A) > p$,
   $$\deg_{\mathrm{SoS}}\!\left(X_+ X_+^\top - y y^\top = A\right) \;=\; \min(2p + 2,\; 8),$$
   proved for $p \ge 3$ via an explicit $O(p)$-Weingarten pseudo-expectation $\tilde{\mathbb{E}}_R$, rational-function continuation (Lemma C), and a complete $O(n)\times O(p)$-isotypic decomposition at degree $6$.
3. **Theorem 3 (Exact Quantitative Archimedean Degree-$4$ Threshold):** For all $n > p \ge 2$ and $R \ge 0$, $\mathcal{S}_R(n, p) : X_+ X_+^\top - y y^\top = I_n,\; \|y\|_2^2 \le R^2$ admits a degree-$4$ SoS refutation if and only if
   $$R^2 \;<\; R_*^2(n, p) \;:=\; \frac{n - p + \sqrt{(n - p)(n p - p)}}{p - 1},$$
   and satisfies $\deg_{\mathrm{SoS}}(\mathcal{S}_R(n, p)) \ge 6$ if and only if $R^2 \ge R_*^2(n, p)$ (sharp at the exact equality endpoint $R^2 = R_*^2(n, p)$, even under $\|y\|_2^2 = R_*^2$).
4. **Theorem 4 (General $q \ge 0$ with $p + q \ge 1$):** For all $n > p \ge 0$, $q \ge 0$ with $p + q \ge 1$, and every symmetric PSD $A$ with $\mathrm{rank}(A) > p$: $\deg_{\mathrm{SoS}} = 2p + 2$ (exact) if $q \ge p$, and $2q + 2 \le \deg_{\mathrm{SoS}} \le \min(2p + 2, 4q + 4)$ if $1 \le q < p$, with an analogous extension to arbitrary symmetric $A$ when $q \ge n_-(A)$ and $p + (q - n_-(A)) \ge 1$. (When $p = q = 0$, $\mathcal{S}(A, 0, 0)$ has zero variables and $\deg_{\mathrm{SoS}} = 0$.)

## Reproduction

- **Compile PDF:** `typst compile Paper.typ Paper.pdf` (or via Python `typst.compile_with_warnings("Paper.typ", output="Paper.pdf")`).
- **Run verification suite:** `python verify_sylvester_sos.py` (exits `0`).
