# Sub-Exponential Constant-Query Locally Correctable Codes Over Arbitrary Abelian Groups and Fields

Standalone manuscript and verification suite constructing the first **sub-exponential constant-query locally correctable codes (LCCs) over arbitrary abelian groups** $(G, +)$ via a single universal, division-free, $\mathbb{Z}$-linear code and non-adaptive decoder, together with a simultaneous sharpening of Stade's $3$-query abelian-group LCC:

1. **Sub-Exponential Constant-Query LCCs Over Arbitrary Abelian Groups (Theorem 1):** For every $d \ge 1$, $m \ge 1$, and abelian group $(G, +)$, the degree-$d$ integer-valued polynomial code $\mathcal{C}_{m,d,L}(G) \subseteq G^{\{0,\dots,L-1\}^m}$ with $k = d(d+2)m + d$, $L = d(d+2)(m+1) = k + d(d+1)$, $K = \binom{m+d}{d}$, and $N = L^m$ satisfies:
   - **Split injectivity over $\mathbb{Z}$:** Lower unitriangular evaluation matrix on $\{\beta \in \mathbb{Z}_{\ge 0}^m : |\beta| \le d\}$ ($\det M = 1$), giving $|\mathcal{C}_{m,d,L}(G)| = |G|^K$ and exact $\mathbb{F}$-dimension $K$ over every field $\mathbb{F}$ of any characteristic (even when $d \ge \operatorname{char}(\mathbb{F})$).
   - **Sub-exponential blocklength:** $m = (d!K)^{1/d} + O_d(1)$, hence $\log_2 N = \frac{(d!)^{1/d}}{d} K^{1/d}\log_2 K + O_d(K^{1/d})$ (at $d = 2$: $21$ queries, $N = 2^{O(\sqrt{K}\log K)}$).
   - **Universal division-free local correction:** Non-adaptive $\mathbb{Z}$-linear $(q(d), \delta(d))$-LCC with $q(d) = (2^{d+1}-1)(d+1)$ and $\delta(d) = \frac{1}{3e \cdot q(d)}$, combining multivariate $(d+1)$-st finite differences, exact integer Lagrange extrapolation $\ell_{d,t}(k) = (-1)^{d-t}\binom{k}{t}\binom{k-t-1}{d-t} \in \mathbb{Z}$, and coordinatewise injective Euclidean-division wrapping.
   - **Constant relative minimum distance:** Every nonzero codeword has Hamming weight $\ge \frac{N}{(1+1/m)^m q(d)} > \frac{N}{e \cdot q(d)}$.
2. **Sharpened $3$-Query $\mathbb{Z}$-Linear LCC Over Arbitrary Abelian Groups (Theorem 2):** For every $n \ge 1$, $k \ge 2$, and abelian group $G$, $f_c(x) = \sum_{i=1}^n x_i c_i$ on $\{0,\dots,k-1\}^n$ ($K = n$, $N = k^n$) is a non-adaptive $\mathbb{Z}$-linear $(3, \delta)$-LCC with $\delta = \frac{1}{9}\left(\frac{k-1}{k}\right)^n$:
   - At $k = n + 1$: $N = (n+1)^n$ (shorter than Stade's $(5n)^n$ by $\left(\frac{5n}{n+1}\right)^n > 5^n / e$ for all $n \ge 1$) and $\delta > \frac{1}{9e} \approx 0.04087 > \frac{1}{25}$ for all $n \ge 1$ ($> 2.45\times$ Stade's $1/60$).
   - At $k = 5n$: $N = (5n)^n$ and $\delta = \frac{1}{9}\left(1 - \frac{1}{5n}\right)^n \ge \frac{4}{45} \approx 0.08889 > \frac{1}{12}$ for all $n \ge 1$ ($> 5.33\times$ Stade's $1/60$), increasing monotonically to $\frac{1}{9e^{1/5}} \approx 0.09097$ as $n \to \infty$.

## Files

- `Paper.typ` — Typst manuscript source.
- `Paper.pdf` — Compiled manuscript (0 errors, 0 warnings).
- `verify_abelian_group_lcc.py` — Unified Python verification suite covering split injectivity over $\mathbb{Z}$ and $\mathbb{F}_2$ ($d \ge \operatorname{char}(\mathbb{F}_2)$), Lemmas 1.1 & 1.2 and extreme corners over cyclic groups and non-cyclic $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}$, coordinatewise injectivity and smoothness, adversarial $1$-error decoding, exact minimum Hamming weight, and Theorem 2 finite-$n$ bounds.

## Reproducing

```bash
python verify_abelian_group_lcc.py
python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"
```
