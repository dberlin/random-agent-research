# Domain-Independent, Complexity-Sensitive Randomized Lifting for One-Way Number-on-Forehead Communication

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_nof_lifting.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and its Python verification suite (`verify_nof_lifting.py`) proving a domain-independent, complexity-sensitive randomized lifting theorem from two-party public-coin one-way communication to $(k+1)$-player public-coin one-way number-on-forehead (NOF) communication using the generalized inner product gadget $\mathrm{GIP}_{q,r}^k : (\mathbb{F}_q^r)^k \to \mathbb{F}_q$.

### Main Result (Theorem 1)

For every integer $k \ge 2$, prime $q > 2k$ (in fact $q > k - 1$ suffices), nonempty finite set $\mathcal{Y}$, partial Boolean function $f : D \to \{0,1\}$ with $D \subseteq \mathcal{Y} \times \mathbb{F}_q$, letting $V := \mathrm{prt}_{1/4}^1(f) \ge 1$, and integer $r$ satisfying
$$r \;\ge\; 2^{k-1} \cdot \frac{82\sqrt{V} + \log_2(256 q V) + 6}{\log_2\bigl(q / (k - 1)\bigr)},$$
we have
$$R_{1/3}^1(f) - 5 \;\le\; R_{1/6}^{1,\mathrm{NOF}}\bigl(f \circ \mathrm{GIP}_{q,r}^k\bigr) \;\le\; R_{1/6}^1(f).$$

### Key Technical Contribution & Regime Comparison

Replacing the Möbius-inversion dual transfer of Wang (`arXiv:2609.32542`) with the bivariate Chebyshev polynomial approximation
$$Q(u, v) := 4 P_{2L}\!\left(\frac{\sqrt{u}+\sqrt{v}}{2}\right) P_{2L}\!\left(\frac{\sqrt{u}-\sqrt{v}}{2}\right)$$
to $|u - v|$ on $\{u, v \ge 0 : u + v \le 1\}$ paired with a linear dual shift that cancels the $a(u+v)$ error term identically reduces the residual error quadratically to $O(\delta^2) = O(1/L^2)$ and cancels the dual mass $M$ unconditionally in the final ratio:

- **On $|\mathcal{Y}| \le q$ (Wang's domain):** Since $V \le |\mathcal{Y}| \le q$, Theorem 1 yields $r = O_k(\sqrt{q}/\log q)$ **even in the worst case** $V = \Theta(q)$—a **quadratic $\sqrt{q}$ improvement** over Wang's $O_k(q/\log q)$—and improves further to $O_k(q^{\alpha/2}/\log q)$ when $R_{1/4}^1(f) = \alpha\log_2 q$ and $O_k(\mathrm{polylog}\,q)$ when $R_{1/4}^1(f) = O(\log\log q)$.
- **On large sender domains $|\mathcal{Y}| \gg q$:** While there is no general $O(q)$ cap on $V$ (for example, $\mathrm{INDEX}$ on $\mathcal{Y} = \{0,1\}^q$ has $V = 2^{\Omega(q)}$), Theorem 1 has no direct dependence on $|\mathcal{Y}|$ and yields small gadget dimension on arbitrarily large $\mathcal{Y}$ whenever $\mathrm{prt}_{1/4}^1(f)$ is small.

## Reproduction

```bash
python verify_nof_lifting.py
python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"
```
