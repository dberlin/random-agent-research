# Tight Query Complexity of Testing Unate Distributions with Subcube Conditioning

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and computational verification script (`verify_unate_subcond.py`) resolving the `SUBCOND` query complexity of testing unateness of probability distributions over $\{-1, +1\}^n$ at $\widetilde{\Theta}(n / \varepsilon^2)$.

## Main Results

1. **Theorem 1 & Corollary 1 (Sharp Directed $L_2$ Poincaré Inequality & Unateness Bias Bound):** For every $u : \{0, 1\}^n \to \mathbb{R}$,
   $$\min_{w \in \mathcal{M}_n} \mathbb{E}_{x}[(u(x) - w(x))^2] \le \frac{1}{4} \sum_{i=1}^n \mathbb{E}_{e \in E_i}[(\partial_i^- u(e))^2]$$
   with sharp constant $1/4$ (10-line induction, discrete hypercube counterpart to Ferreira Pinto Jr., `arXiv:2404.17882`). Applied to the Hellinger amplitude $u(x) = \sqrt{2^n p(x)}$, every distribution $\varepsilon$-far from all unate distributions satisfies $\sum_{i=1}^n \min(B_i^+, B_i^-) \ge 2\varepsilon^2$.
2. **Theorem 2 (Two-Sided-Error $\widetilde{O}(n/\varepsilon^2)$ `SUBCOND` Unateness Tester):** Using only full-cube samples and $1$-dimensional subcube queries, tests unateness with $O\!\left(\frac{n \log n \cdot \log^4(n/\varepsilon)}{\varepsilon^2}\right)$ queries, improving Lee–Nadimpalli–Qiao–Rubinfeld (`arXiv:2607.01573`, $\widetilde{O}(n^{3/2})$) by a $\sqrt{n}$ factor (and yielding an elementary KMS-free $O(n \log^3(n/\varepsilon)/\varepsilon^2)$ monotonicity tester).
3. **Theorem 3 (Unconditional $\Omega(n / (\varepsilon^2 \log^3 n))$ Full-`SUBCOND` Lower Bound):** Any adaptive two-sided-error $\varepsilon$-tester for unateness (or monotonicity) in the unrestricted full `SUBCOND` model ($1 \le |F| \le n$) requires $q > \frac{\lfloor n/2 \rfloor}{4{,}147{,}200\, \lceil \log_2(4\lfloor n/2\rfloor)\rceil^3 \varepsilon^2} = \Omega\!\left(\frac{n}{\varepsilon^2 \log^3 n}\right)$ queries.
4. **Theorem 4 (Log-Free Mixed-Query Lower Bound for $k$-Dim `SUBCOND`):** Any adaptive two-sided-error $\varepsilon$-tester making $m$ unconditional samples and $q$ $k$-dimensional subcube queries requires either $m > \frac{10^{-4} n}{14400 \varepsilon^2}$ or $q > \frac{10^{-4} n}{14400 k \varepsilon^2}$, removing all $\log n$ factors for $k = O(1)$.

## Verification

Run the standalone verification script:

```bash
python verify_unate_subcond.py
```

Compile the Typst manuscript to PDF:

```bash
python -c "import typst; pdf, warnings = typst.compile_with_warnings('Paper.typ'); assert not warnings, warnings; open('Paper.pdf', 'wb').write(pdf)"
```
