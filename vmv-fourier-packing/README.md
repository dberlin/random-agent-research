# Log-Free Adaptive Query-with-Sketch Lower Bounds for Vector-Matrix-Vector via Fourier Packing

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) establishing unconditional, log-free lower bounds for $1$-bit Vector-Matrix-Vector multiplication over $\mathbb{F}_2$ ($\mathrm{VMV}_m$: $(u, v) \mapsto u^\top M v \in \mathbb{F}_2$) in the Query-with-Sketch model $\mathrm{QwS}(r, t)$ of Garg–He–Li–Papakonstantinou–Yang (`arXiv:2609.18024`), where an arbitrary (possibly non-linear) $r$-bit sketch is read for free and the query algorithm makes at most $t$ adaptive bit-probes to $M$.

Relative to Chakraborty–Kamma–Larsen (STOC 2018, Theorem 1.3, which proved $r \cdot t = \Omega(m^3 / \log m)$ for $m \le r \le m^2/4$ and $t = \Omega(m^2 / \log m)$ for $r < m$ for $\mathbb{F}_2$ $1$-bit $\mathrm{VMV}_m$, extending to $1/64$ average error) and Ramamoorthy–Rashtchian (ITCS 2020), our Fourier-packing proofs:
- remove the $\log m$ factor across the entire non-trivial trade-off $r = \Omega(\min(m^2, m^3/t))$ for $0 \le t \le m^2/100$ (between the trivial endpoints $(r = m^2, t = 0)$ and $(r = 0, t = m^2)$), with explicit finite-$m$ constants;
- handle exponentially small advantage $\gamma \ge 2^{-m/8 - 1}$ in the **fully randomized, uniform average-case** setting (over independent uniform $M, u, v$) with zero amplification or $\log m$ losses.

### Main Results

1. **Theorem 1 (General Fourier-Packing Lower Bound for $\mathrm{QwS}(r, t)$):** For any linear query set $\mathcal{Q} \subseteq \mathbb{F}_2^N$ and any code $\mathcal{C} \subseteq \mathcal{Q}^{(k)}$ with $d_H(\mathcal{C}) > 2kt$, any deterministic-sketch $\mathrm{QwS}(r, t)$ structure achieving worst-case advantage $\gamma \in (0, 1/2]$ satisfies $r \ge \log_2 |\mathcal{C}| - 2k \log_2(1/(2\gamma))$.
2. **Lemma 2 (Explicit Finite-$m$ Low-Rank Code):** For all $m \ge 4$ and $1 \le k \le \lfloor m/4 \rfloor$, there exists a linear subspace $\mathcal{C} \subseteq \mathbb{F}_2^{m \times m}$ of matrices of rank $\le k$ with $|\mathcal{C}| = 2^{k \lfloor m/2 \rfloor}$ and $d_H(\mathcal{C}) > m^2/50$.
3. **Theorem 3 (Sharp Finite-$m$ Deterministic-Sketch Bounds for $\mathrm{VMV}_m$, $m \ge 8$):**
   - *Zero-error adaptive $\mathrm{QwS}(r, t)$:* $r \ge \frac{1}{13} m^2$ for $0 \le t \le m/25$, $r \cdot t \ge \frac{1}{450} m^3$ for $m/25 < t \le m^2/100$, and $r < \lfloor m/2 \rfloor \implies t > m^2/100$.
   - *Worst-case advantage $\gamma \ge 2^{-m/8 - 1}$:* $r \ge \frac{1}{32} m^2$ for $0 \le t \le m/25$, $r \cdot t \ge \frac{7}{7200} m^3$ for $m/25 < t \le m^2/100$, and $r < \frac{7}{36} m \implies t > m^2/100$.
4. **Theorem 4 (Fully Randomized Uniform Average-Case Bound for $\mathrm{VMV}_m$, $m \ge 32$):** For all $0 \le t \le m^2/100$, any fully randomized $\mathrm{QwS}(r, t)$ data structure achieving uniform average-case correlation $\mathbb{E}_{M, u, v, R}[T_{u, v, S(M, R)}(M, R)(-1)^{u^\top M v}] \ge 2\gamma$ with $\gamma \ge 2^{-m/8 - 1}$ satisfies
   $$r \;\ge\; 0.048\, m \cdot \min\!\left(\frac{m}{64},\, \frac{m^2}{200 t}\right)$$
   (interpreting $m^2/(200 t) = +\infty$ at $t = 0$, giving $r \ge 0.00075\, m^2$ for $0 \le t \le \frac{8}{25} m$, $r \cdot t \ge 0.00024\, m^3$ for $\frac{8}{25} m < t \le m^2/100$, and $r < 0.048\, m \implies t > m^2/100$).
5. **Corollary 5 (Systematic $w$-Bit Cell-Probe & Bipartite Subset-Pair Edge Parity):** Substituting $t = w \cdot t_{\mathrm{cell}}$ yields the corresponding systematic cell-probe bounds, and identifying $M$ with a bipartite biadjacency matrix yields identical bounds for bipartite subset-pair edge parity ($|E(S_u, S_v)| \bmod 2$).

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile_with_warnings("Paper.typ", output="Paper.pdf")`).
