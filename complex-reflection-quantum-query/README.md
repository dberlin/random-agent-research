# Exact and Bounded-Error Quantum Query Complexity of Complex Reflection Groups $G(m, p, N)$ and Classical Weyl Groups $D_N$

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_complex_reflection.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and computational verification suite (`verify_complex_reflection.py`) determining the unambiguous (Las Vegas) and asymptotic bounded-error quantum query complexity of group oracle identification for the imprimitive complex reflection groups $G(m, p, N)$ and the classical Weyl groups $D_N = G(2, 2, N)$ under their natural $N$-dimensional unitary representation $\rho$ in the controlled-oracle model $I \oplus \rho(g)$ of Copeland–Pommersheim (`arXiv:1812.09428`) and Bae (`arXiv:2604.13554`).

### Main Results

1. **Theorem 1 (Exact Distance, First-Appearance Multiplicity, and $Q_{\mathrm{LV}}$ for $G(m, 1, N)$):** For every $m \ge 1$, $N \ge 2$, and $\boldsymbol{\lambda} = (\lambda^{(0)}, \dots, \lambda^{(m-1)}) \in \widehat{G(m, 1, N)}$ ($n_r = |\lambda^{(r)}|$, $s_0 = n_0 - \lambda^{(0)}_1$),
   $$d_T(\mathbf{1}, \boldsymbol{\lambda}) = m s_0 + \sum_{r=1}^{m-1} r n_r, \qquad Q_{\mathrm{LV}}(G(m, 1, N)) = \max\bigl\{m(N - 1),\; (m - 1)N\bigr\},$$
   with an exact first-appearance multiplicity formula generalizing Bae's $(2N - 3)!!$ at $m = 2$ and a bottleneck phase transition at $N = m$.
2. **Theorem 2 (Bidirectional / With-Inverse Oracle Identification on $G(m, 1, N)$):** With controlled access to both $\rho(g)$ and $\rho(g)^\dagger$ ($m \ge 2, N \ge 2$),
   $$d_T^{\pm}(\mathbf{1}, \boldsymbol{\lambda}) = 2 s_0 + \sum_{r=1}^{m-1} \min(r, m - r)\, n_r, \qquad Q_{\mathrm{LV}}^{\pm}(G(m, 1, N)) = \max\!\left\{2(N - 1),\; \lfloor m/2 \rfloor N\right\}.$$
   For $m \ge 4$, the exact forward-to-bidirectional ratio is $\max\{m(1 - 1/N), m - 1\} / \lfloor m/2 \rfloor$ (e.g., $3/2$ at $m = 4, N = 2$), converging asymptotically as $N \to \infty$ to $2$ (even $m \ge 4$) and $\frac{2m}{m - 1}$ (odd $m \ge 5$).
3. **Theorem 3 (All Imprimitive Subgroups $G(m, p, N)$ and Classical Weyl Groups $D_N$):** For every $p \mid m$, $H = G(m, p, N)$, and every irreducible constituent $\mu$ of $\operatorname{Res}_H^G(\boldsymbol{\lambda})$, $d_H(\mathbf{1}, \mu) = \min_{0 \le k < p} d_{G(m, 1, N)}(\mathbf{1}, \boldsymbol{\lambda} \otimes \eta^k)$. Completing all infinite families of classical Weyl groups ($A_{N-1}, B_N/C_N, D_N$), for all $N \ge 2$,
   $$Q_{\mathrm{LV}}(D_N) = \max\!\left\{N,\; \left\lfloor \frac{3N}{2} \right\rfloor - 2\right\},$$
   with a maximizing-shape uniqueness transition at $N = 6$ (unique $\operatorname{sgn}$ orbit for $N = 2, 3$; four maximizing orbits at $N = 4, 5$; unique balanced column-pair orbit $((1^{\lfloor N/2 \rfloor}), (1^{\lceil N/2 \rceil}))$ for $N \ge 6$, splitting into two distinct irreducible constituents $\mu_+, \mu_-$ of equal multiplicity $\frac{(3a - 2)!}{2^{a-1}(a - 1)! a!}$ for even $N = 2a$).
4. **Theorem 4 (Exact Asymptotic Bounded-Error Complexity $Q_\delta$ and Resolution of Bae's Conjecture):** For every $m \ge 1$, $N \ge 2$, and $\delta \in (0, 1)$,
   $$Q_\delta(G(m, 1, N)) = \frac{m + 1}{2} N \pm O\!\left(m\sqrt{N \log(1/\delta)}\right), \qquad Q_\delta(D_N) = \frac{3}{2} N \pm O\!\left(\sqrt{N \log(1/\delta)}\right).$$
   This sharply resolves Bae's conjecture (`arXiv:2604.13554`) linking bounded-error complexity to tensor-product graph eccentricity $Q_{\mathrm{LV}}$: $Q_\delta(B_N) / Q_{\mathrm{LV}}(B_N) \to 3/4$ and $Q_\delta(G(m, 1, N)) / Q_{\mathrm{LV}}(G(m, 1, N)) \to \frac{m + 1}{2m} \to 1/2$, whereas $Q_\delta(D_N) / Q_{\mathrm{LV}}(D_N) \to 1$.

## Reproduction

- **Compile PDF:** `typst compile Paper.typ Paper.pdf` (or via Python `typst.compile_with_warnings("Paper.typ", output="Paper.pdf")`).
- **Run verification suite:** `python verify_complex_reflection.py` (exits `0`).
