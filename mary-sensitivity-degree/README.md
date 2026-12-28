# Closing the $m$-ary Sensitivity-vs-Degree Gap via Hamming-Code Covering Lifts and Imbalanced $m$-ary Tribes

Standalone manuscript and verification suite closing the open factor-$(m - 1)$ sensitivity-vs-degree gap of Asensio, Filmus, García-Marco, and Knauer (*Journal of Graph Theory*, Vol. 112, no. 3, 2026, pp. 296–305; `arXiv:2505.08951v2`) from both sides:

1. **Alphabet-Independent Sensitivity Lower Bound (Theorem 1 & Corollary 1):** For every heterogeneous product domain $\Omega = A_1 \times \cdots \times A_n$ ($A_i \subset \mathbb{R}$, $m_i = |A_i| \ge 2$, $m_i' = 2^{\lfloor \log_2 m_i \rfloor}$) and every finite $B \subset \mathbb{R}$,
   $$s(f) \ge \frac{1}{2}\sqrt{\deg(f)}$$
   with strict inequality whenever $\deg(f) \ge 1$. For Boolean-valued $f : \Omega \to \{0,1\}$ and every nonzero monomial of support $S$, $s_0(f) s_1(f) \ge \sum_{i \in S} m_i' / 2$. On uniform domains $A^n$, this strengthens $\deg(f)/(m-1)$ to the variable-support degree $\deg_{\mathrm{var}}(f_b)$, yields $s(f) > \frac{1}{\sqrt{2}}\sqrt{\deg(f)}$ when $m = 2^k$ ($\deg(f) \ge 1$), and recovers Huang's exact $s(f) \ge \sqrt{\deg(f)}$ when $m = 2$.
2. **Exact Tight Upper Bound via Imbalanced $m$-ary Tribes (Theorem 2):** For every $m \ge 2$, finite $A, B \subset \mathbb{R}$ ($|A| = m$, $|B| \ge 2$), $\ell \ge 1$, and $n \ge \ell^2 (m - 1)$, the Imbalanced $m$-ary Tribes function $F_{m,\ell} : A^n \to B$ achieves exact equality $\deg(F_{m,\ell}) = \ell^2(m - 1)^2$ and $s(F_{m,\ell}) = \ell(m - 1) = \sqrt{\deg(F_{m,\ell})}$ (with $s_0 = s_1 = \ell(m - 1)$ for $B = \{0,1\}$), shrinking the multiplicative gap from $m - 1$ to a universal constant $< 2$ ($< \sqrt{2}$ for $m = 2^k$, and $1$ for $m = 2$).

## Files

- `Paper.typ` — Typst manuscript source.
- `Paper.pdf` — Compiled manuscript (0 errors, 0 warnings).
- `verify_mary_sensitivity.py` — Standalone Python verification script checking Hamming-code covering maps and Simplex weights ($k = 1..4$), sensitivity preservation and lifted Fourier degree, exhaustive enumeration of all non-constant Boolean functions on $H(2, 3)$ and $H(2, 4)$, exact rational (`Fraction`) Vandermonde verification of Theorem 1 on heterogeneous non-equally-spaced grids (including constant edge cases), exact rational verification of Theorem 2 on non-equally-spaced alphabets, universal constant $c(m) > 1/2$ for $m \in [2, 1000]$, and the $\mathrm{ADDR}_6$ variable-support check.

## Reproducing

```bash
python -W error -B verify_mary_sensitivity.py
python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"
```
