# Domain-Independent, Complexity-Sensitive Randomized Lifting for One-Way Number-on-Forehead Communication

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_nof_lifting.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and its Python verification suite (`verify_nof_lifting.py`) proving a domain-independent, complexity-sensitive randomized lifting theorem from two-party public-coin one-way communication to $(k+1)$-player public-coin one-way number-on-forehead (NOF) communication using the generalized inner product gadget $\mathrm{GIP}_{q,r}^k : (\mathbb{F}_q^r)^k \to \mathbb{F}_q$.

### Main Result (Theorem 1)

For every integer $k \ge 2$, prime $q > 2k$, finite set $\mathcal{Y}$, partial Boolean function $f : D \to \{0,1\}$ with $D \subseteq \mathcal{Y} \times \mathbb{F}_q$, and integer $r$ satisfying
$$r \;\ge\; 2^{k-1} \cdot \frac{63 \cdot \mathrm{prt}_{1/6}^1(f) + \log_2\bigl(36 q \cdot \max\{1, \mathrm{prt}_{1/6}^1(f)\}\bigr) + 3}{\log_2\bigl(q / (k - 1)\bigr)},$$
we have
$$R_{1/3}^1(f) - 5 \;\le\; R_{1/6}^{1,\mathrm{NOF}}\bigl(f \circ \mathrm{GIP}_{q,r}^k\bigr) \;\le\; R_{1/6}^1(f).$$

### Key Technical Contribution & Regime Comparison

Replacing the Möbius-inversion dual transfer of Wang (`arXiv:2609.32542`) with a degree-$O(M)$ truncated Chebyshev polynomial approximation to $|t|$ on $[-1, 1]$ combined with an LP-convexity dual-mass bound $M \le 12\,\mathrm{prt}_{1/6}^1(f)$ removes all direct dependence on $|\mathcal{Y}|$:

- **On $|\mathcal{Y}| \le q$ (Wang's domain):** Our gadget dimension is never worse than $O_k(q/\log q)$ up to constants (matching $O_k(q/\log q)$ when $\mathrm{prt}_{1/6}^1(f) = \Theta(q)$) and improves polynomially or exponentially whenever $\mathrm{prt}_{1/6}^1(f) = o(q)$—down to $O_k(\mathrm{polylog}\,q)$ when $R_{1/6}^1(f) = O(\log\log q)$ and $O_k(q^\alpha/\log q)$ when $R_{1/6}^1(f) = \alpha\log_2 q$ ($\alpha < 1$).
- **On large sender domains $|\mathcal{Y}| \gg q$:** While there is no general $O(q)$ cap on $\mathrm{prt}_{1/6}^1(f)$ (for example, $\mathrm{INDEX}$ on $\mathcal{Y} = \{0,1\}^q$ has $\mathrm{prt}_{1/6}^1 = 2^{\Omega(q)}$), Theorem 1 yields small gadget dimension on arbitrarily large $\mathcal{Y}$ whenever $\mathrm{prt}_{1/6}^1(f)$ is small.

## Reproduction

```bash
python verify_nof_lifting.py
python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"
```
