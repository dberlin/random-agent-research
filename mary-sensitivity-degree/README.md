# Exact Sensitivity-vs-Degree Bounds on $m$-ary Product Domains via Fourier-Duplication Spectral Signings and Imbalanced $m$-ary Tribes

Standalone manuscript and verification suite closing the open factor-$(m - 1)$ sensitivity-vs-degree gap of Asensio, Filmus, García-Marco, and Knauer (*Journal of Graph Theory*, Vol. 112, no. 3, 2026, pp. 296–305; `arXiv:2505.08951v2`) **completely to exact constant $1$** from both sides:

1. **Exact Weighted Spectral Sensitivity Theorem (Theorem 1 & Corollary 1):** For every heterogeneous product domain $\Omega = A_1 \times \cdots \times A_n \subset \mathbb{R}^n$ ($m_i = |A_i| \ge 2$), every finite codomain $B \subset \mathbb{R}$, every coordinate weight vector $c \in \mathbb{R}^n$, and every nonzero monomial of $f$ (or of any indicator $f_b$) with variable support $S \subseteq [n]$, the weighted spectral sensitivity $\lambda_c(f) = \|A_c(f)\|_{\mathrm{op}}$ satisfies
   $$\lambda_c(f)^2 \ge \sum_{i \in S} c_i^2 (m_i - 1).$$
   At unit weights $c = \mathbf{1}$, choosing a maximum-total-degree nonzero monomial yields the exact Huang bound $s(f) \ge \lambda(f) \ge \sqrt{\deg(f)}$ for all $f : \Omega \to B$, and for Boolean-valued $f : \Omega \to \{0,1\}$, $s_0(f) s_1(f) \ge \lambda(f)^2 \ge \sum_{i \in S}(m_i - 1) \ge \deg(f)$. On uniform domains $A^n$, this strengthens to $s(f) \ge \lambda(f) \ge \sqrt{(m-1)\deg_{\mathrm{var}}(f)} \ge \sqrt{\deg(f)}$. (The Fourier-duplication spectral construction and its weighted original-graph strengthening originate from independent review, `side-notes/threshold-joins.md`, §84.)
2. **Exact Tight Upper Bound via Imbalanced $m$-ary Tribes (Theorem 2):** For every $m \ge 2$, finite $A, B \subset \mathbb{R}$ ($|A| = m$, $|B| \ge 2$), $\ell \ge 1$, and $n \ge \ell^2 (m - 1)$, the Imbalanced $m$-ary Tribes function $F_{m,\ell} : A^n \to B$ achieves exact equality $\deg(F_{m,\ell}) = \ell^2(m - 1)^2$ and $s(F_{m,\ell}) = \lambda(F_{m,\ell}) = \ell(m - 1) = \sqrt{\deg(F_{m,\ell})}$ (with $s_0 = s_1 = \ell(m - 1)$ for $B = \{0,1\}$), closing the multiplicative gap to **identically $1$** for all $m \ge 2$.
3. **Elementary Coding-Theoretic Route via Hamming-Code Covering Lifts (Theorem 3):** Retains the self-contained black-box reduction to Huang's binary theorem via binary Hamming/Simplex codes ($s_0(f) s_1(f) \ge \sum_{i \in S} m_i' / 2 > \frac{1}{4}\deg(f)$ and $s(f) > \frac{1}{2}\sqrt{\deg(f)}$), together with the Plotkin-bound optimality remark.

## Files

- `Paper.typ` — Typst manuscript source.
- `Paper.pdf` — Compiled manuscript (0 errors, 0 warnings).
- `verify_mary_sensitivity.py` — Standalone Python verification script directly verifying the Fourier-duplication operator ($D^2 = M I$, $DZ = -ZD$, $|V_1^+| - |V_1^-| = \delta$, fiber-grouped partial matching, $\sqrt{M} \le \|C\|_{\mathrm{op}} \le \lambda_c(g)$), Theorem 1 (weighted, unweighted, and asymmetric Boolean bounds across all nonzero monomials on heterogeneous non-equally-spaced grids with exact `Fraction` Vandermonde arithmetic), exhaustive checks on $H(2, 3)$ and $H(2, 4)$, Theorem 2 ($s_0 = s_1 = s = \lambda = \sqrt{\deg}$), Theorem 3 (Hamming-code lifts and Simplex weights), and the $\mathrm{ADDR}_6$ and $\mathrm{OR}_5$ remarks.

## Reproducing

```bash
python -W error -B verify_mary_sensitivity.py
python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"
```
