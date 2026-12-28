# Sub-Exponential Waring Rank Debordering Without the Logarithmic Factor

Standalone manuscript and verification suite proving sub-exponential Waring rank debordering bounds without the $\log r$ factor in the exponent:

1. **Theorem 1 (Full Non-Homogeneous Cactus Debordering):** For every homogeneous polynomial $f \in \mathbb{C}[x_0, \dots, x_n]_d$ ($d \ge 1$) of cactus rank $r = \mathrm{cr}(f) \ge 1$ (arbitrary, possibly non-homogeneous and non-smoothable $0$-dimensional apolar schemes),
   $$\mathrm{WR}(f) \le d \cdot 2^{10\sqrt{r}}, \qquad \text{and asymptotically } \mathrm{WR}(f) \le d \cdot 2^{(2\sqrt{5} + o(1))\sqrt{r}} \approx d \cdot 2^{4.472\sqrt{r}}.$$
2. **Corollary 1 (Border Waring Rank in Stable Range $d \ge r - 1$ & Non-Wild Forms):** For every homogeneous form of border Waring rank $\underline{\mathrm{WR}}(f) = r$ with $d \ge r - 1$ (or more generally any non-wild form satisfying $\mathrm{cr}(f) \le \underline{\mathrm{WR}}(f)$), $\mathrm{WR}(f) \le d \cdot 2^{10\sqrt{r}}$ (asymptotically $d \cdot 2^{(2\sqrt{5} + o(1))\sqrt{r}}$), removing the $\log r$ factor from Shpilka (`arXiv:2502.03150`).
3. **Theorem 2 (Degree-Free Partial-Derivative Bound):** For every nonzero homogeneous $f \in \mathbb{C}[x_1, \dots, x_n]_d$ ($d \ge 1$) with total partial-derivative dimension $r = \dim(\partial^* f)$ and $s = \dim(\partial^1 f)$ essential variables,
   $$\mathrm{WR}(f) \le \binom{s + d - 1}{d} \le 2^{4.27\sqrt{r}} \le 2^{6\sqrt{r}},$$
   sharpening to $2^{\sqrt{8r}}$ for $s \le d - 1$.
4. **Proposition 3 (Binary-Form Lifting for Arbitrary Cactus Rank):** For arbitrary (possibly non-smoothable) cactus rank $c = \mathrm{cr}(f)$ and all $d \ge 1$, $\mathrm{WR}(f) \le d \cdot 4^{c - 1}$.

## Files

- `Paper.typ` — Typst manuscript source.
- `Paper.pdf` — Compiled manuscript (0 errors, 0 warnings).
- `verify_cactus_debordering.py` — Self-contained numerical and algebraic verification suite covering all lemmas, endpoint checks, finite/analytic closures, non-homogeneous Gorenstein examples, explicit telescoping Waring reconstruction, Theorem 2, and Proposition 3.

## Reproducing

```bash
python verify_cactus_debordering.py
python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"
```
