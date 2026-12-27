# Tight $\Omega(n \log n)$ Quantum Edge-Query Lower Bound for Column-Permuted Half Graphs and Permutation Parity

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_half_graph.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and numerical verification suite (`verify_half_graph.py`) resolving the open conjecture of Mande, Sanyal, and Zamaraev (`arXiv:2507.03151v1`, July 2025; `v2`, Sept. 2026) that the bounded-error quantum edge-query complexity of learning column-permuted half graphs $\mathcal{C}_n$ is $\Theta(n \log n)$.

### Main Results

1. **Theorem 1 (Tight Quantum Query Lower Bound for $\mathcal{C}_n$ and Permutation Parity):** Let $f : S_n \to \mathcal{Y}$ be any transposition-sensitive function (including learning $f(\tau) = \tau$ and 1-bit permutation parity $f(\tau) = \mathrm{sgn}(\tau)$), with edge oracle $(M_\tau)_{i,j} = \mathbf{1}_{i \ge \tau(j)}$. For any quantum algorithm with a fixed worst-case query cap $T$:
   - **Worst-case error $\varepsilon \in [0, 1/2)$:**
     $$T \;\ge\; \frac{1 - 2\sqrt{\varepsilon(1 - \varepsilon)}}{2\pi}\big(n H_{n-1} - (n - 1)\big) \;>\; \frac{1 - 2\sqrt{\varepsilon(1 - \varepsilon)}}{2\pi}(n \ln n - n + 1) \quad (n \ge 2).$$
   - **Uniform average-case error $\bar{\varepsilon}$ under fixed query cap $T$:** For any right-$S_n$-equivariant $f$ (including learning and parity) and all $\bar{\varepsilon} \in [0, 1/2)$, coherent column symmetrization gives the exact same sharp factor $\frac{1 - 2\sqrt{\bar{\varepsilon}(1 - \bar{\varepsilon})}}{2\pi}(n H_{n-1} - (n - 1))$. For arbitrary transposition-sensitive $f$ and $\bar{\varepsilon} \in [0, 1/4)$, the direct potential bound gives $\frac{1 - 2\sqrt{\bar{\varepsilon}}}{2\pi}(n H_{n-1} - (n - 1))$.
2. **Corollary 1 (Resolution of $\mathsf{Q}(\mathcal{C}_n) = \Theta(n \log n)$ and 1-Bit Parity):** Resolves the open conjecture $\mathsf{Q}(\mathcal{C}_n) = \Theta(n \log n)$ of Mande–Sanyal–Zamaraev (`arXiv:2507.03151`, §§1.1.2 and 5), proves that even 1-bit permutation parity $\mathrm{sgn}(\tau)$ requires $\Theta(n \log n)$ quantum edge queries, and gives a stronger proof of $\mathsf{Q}(\mathcal{H}_n) = \Omega(n \log n)$ (already proved via comparison sorting in `arXiv:2507.03151`, Lemma 4.6) holding already on $\mathcal{C}_n \subset \mathcal{H}_n$ and for 1-bit parity.
3. **Corollary 2 (Rectangular $m \times n$ Column-Injection Half Graphs):** For all integers $m \ge n \ge 2$ and $\varepsilon \in [0, 1/2)$, the $\varepsilon$-error quantum edge-query complexity of learning an injection $\tau : [n] \hookrightarrow [m]$ from $(M_\tau)_{i,j} = \mathbf{1}_{i \ge \tau(j)}$ is $\Theta(n \log m)$, obtained by combining Theorem 1 ($\Omega(n \log n)$) with a block-diagonal ordered-search adversary ($\Omega(n \log(m/n))$ for $m \ge 2n$).

## Reproduction

- **Verify numerically:**
  ```bash
  python verify_half_graph.py
  ```
- **Compile the manuscript:**
  ```bash
  python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"
  ```
