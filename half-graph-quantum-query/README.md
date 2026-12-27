# Tight $\Omega(n \log n)$ Quantum Edge-Query Lower Bound for Column-Permuted Half Graphs and Permutation Parity

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_half_graph.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and numerical verification suite (`verify_half_graph.py`) resolving the open conjecture of Mande, Sanyal, and Zamaraev (`arXiv:2507.03151v1`, July 2025; `v2`, Sept. 2026) that the bounded-error quantum edge-query complexity of learning column-permuted half graphs $\mathcal{C}_n$ is $\Theta(n \log n)$.

### Main Results

1. **Theorem 1 (Tight Quantum Query Lower Bound for $\mathcal{C}_n$ and Permutation Parity):** Let $f : S_n \to \mathcal{Y}$ be any transposition-sensitive function (including learning $f(\tau) = \tau$ and 1-bit permutation parity $f(\tau) = \mathrm{sgn}(\tau)$), with edge oracle $(M_\tau)_{i,j} = \mathbf{1}_{i \ge \tau(j)}$.
   - **Worst-case and uniform average-case error (fixed query cap $T$):** For **every** transposition-sensitive $f$ (no equivariance needed) and every uniform average-case error $\bar{\varepsilon} \in [0, 1/2)$ (and hence worst-case error $\varepsilon \in [0, 1/2)$),
     $$T \;\ge\; \frac{1 - 2\sqrt{\bar{\varepsilon}(1 - \bar{\varepsilon})}}{2\pi}\big(n H_{n-1} - (n - 1)\big) \;>\; \frac{1 - 2\sqrt{\bar{\varepsilon}(1 - \bar{\varepsilon})}}{2\pi}(n \ln n - n + 1) \quad (n \ge 2).$$
   - **Expected queries under classical stopping:** For any quantum query algorithm with classical stopping (stopping time $Q$) achieving uniform average-case error $\bar{\varepsilon} \in [0, 1/2)$, the uniform mean query count satisfies the exact same lower bound:
     $$\frac{1}{n!}\sum_{\tau \in S_n} \mathbb{E}_\tau[Q] \;\ge\; \frac{1 - 2\sqrt{\bar{\varepsilon}(1 - \bar{\varepsilon})}}{2\pi}\big(n H_{n-1} - (n - 1)\big).$$
2. **Corollary 1 (Resolution of $\mathsf{Q}(\mathcal{C}_n) = \Theta(n \log n)$ and 1-Bit Parity):** Resolves the open conjecture $\mathsf{Q}(\mathcal{C}_n) = \Theta(n \log n)$ of Mande–Sanyal–Zamaraev (`arXiv:2507.03151`, §§1.1.2 and 5), proves that even 1-bit permutation parity $\mathrm{sgn}(\tau)$ requires $\Theta(n \log n)$ quantum edge queries, and gives a stronger proof of $\mathsf{Q}(\mathcal{H}_n) = \Omega(n \log n)$ (already proved via comparison sorting in `arXiv:2507.03151`, Lemma 4.6) holding already on $\mathcal{C}_n \subset \mathcal{H}_n$ and for 1-bit parity.
3. **Theorem 2 (Unified Left-Swap & Regular Circular-Weight Bounds for Rectangular $m \times n$ Column-Injection Half Graphs):** For all integers $2 \le n \le m$, a single unified left-swap adversary $\widetilde{W}$ on all injections $\mathcal{I}_{n,m}$ yields, for worst-case error $\varepsilon \in [0, 1/2)$,
   $$T \;\ge\; \frac{1 - 2\sqrt{\varepsilon(1 - \varepsilon)}}{2\pi}\left(1 - \frac{(m-n)(m-n-1)}{m(m-1)}\right)\big(m H_{m-1} - (m - 1)\big) \;=\; \Omega(n \log m)$$
   (and the same lower bound on the uniform mean expected query count $\frac{1}{|\mathcal{I}_{n,m}|}\sum_{\tau \in \mathcal{I}_{n,m}} \mathbb{E}_\tau[Q]$ under classical stopping), recovering $n H_{n-1} - (n-1)$ identically at $m = n$, growing as $\sim 2n \ln m$ for $m \gg n$, and matching the $n\lceil \log_2 m \rceil$ binary-search upper bound across all $2 \le n \le m$. Moreover, a regular circular-weight variant $\widehat{W}$ (exact row sum $2n H_{m-1}$, $\|\widehat{W} \circ D_{i,j}\|_{\mathrm{op}} < 4\pi$) extends the lower bound to **uniform average-case error** $\bar{\varepsilon} \in [0, 1/2)$ on $\mathcal{I}_{n,m}$:
   $$\overline{T} \;\ge\; \frac{1 - 2\sqrt{\bar{\varepsilon}(1 - \bar{\varepsilon})}}{4\pi}\, n H_{m-1}$$
   under both fixed query caps and classical stopping.

## Reproduction

- **Verify numerically:**
  ```bash
  python verify_half_graph.py
  ```
- **Compile the manuscript:**
  ```bash
  python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"
  ```
