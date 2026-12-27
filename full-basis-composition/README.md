# Super-Counting Formula Lower Bounds Over the Full Binary Basis $B_2$: Random Outer Functions to the $1.5k$ Separator Limit and Explicit $\mathrm{MOD}_m$ for All $m \ge 3$

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the manuscript (`Paper.typ`, compiled to `Paper.pdf`) establishing super-counting formula lower bounds over the full binary basis $B_2$ for compositions $h(R_1(x^{(1)}), \dots, R_k(x^{(k)}))$ of independent uniform random Boolean functions $R_1, \dots, R_k : \{0,1\}^u \to \{0,1\}$ ($N = 2^u$), together with three structural barriers characterizing the limits of single 1-separator and random-hypergraph even-cover methods.

### Main Results

1. **Theorem 1 (Random Outer Functions Approaching the $1.5k$ 1-Separator Limit):** For every $\tau \in (0, 1/2)$, there exist $k_0(\tau) \in \mathbb{N}$ and $u_0(\tau) \in \mathbb{N}$ (independent of $k$) such that for every $k \ge k_0(\tau)$, a $1 - o_k(1)$ fraction of outer functions $h : \{0,1\}^k \to \{0,1\}$ satisfy: for all $u \ge u_0(\tau)$, a $1 - o_u(1)$ fraction of i.i.d. uniform $R_1, \dots, R_k$ satisfy
   $$L_{B_2}\!\big(h(R_1(x^{(1)}), \dots, R_k(x^{(k)}))\big) > \left(\frac{3}{2} - \tau\right) k \cdot \frac{2^u}{\log_2(2ku)}.$$
   The $1.5k$ threshold is explicitly a **1-separator method limit**, not a conjectured upper bound for random outer $h$.
2. **Theorem 2 (Explicit $\mathrm{MOD}_m$ for Every $m \ge 3$, Purely Algebraic):** For every integer $m \ge 3$, there exist constants $k_0(m)$ (a large absolute constant, roughly $10^8$ at $m = 3$) and $u_0(m)$ (independent of $k$) such that for all $k \ge k_0(m)$ and all $u \ge u_0(m)$, a $1 - o_u(1)$ fraction of i.i.d. uniform $R_1, \dots, R_k$ satisfy
   $$L_{B_2}\!\big(\mathrm{MOD}_m(R_1(x^{(1)}), \dots, R_k(x^{(k)}))\big) > 1.037\, k \cdot \frac{2^u}{\log_2(2ku)}.$$
   The proof is purely algebraic and computer-free, combining Kővári–Sós–Turán 4-cycles, $\mathbb{Z}_m^4$ subgroup stabilization (with minimal-generator bound $\sum_{i=1}^k (1 - q_i) \le (4\log_2 m) M(m)$), an algebraic classification of cosets $c + W \subseteq B_m$, and a 2-pair entropy bound.
3. **Theorem 3 (Sharp Structural Barriers):**
   - *(a) Orthogonal-tuple entropy wall for $\mathrm{MOD}_3$ (and all symmetric outer $h$):* For fixed $\ell \ge 2$ and $2^{\ell+1} \mid k$, a fixed-half / free-half uniform-joint-type construction yields $\ge 2^{\frac{\ell}{2} k N} / (kN/2 + 1)^{2^\ell}$ $2\ell$-tuples with $\bigoplus_{t=1}^{2\ell} F_{R^{(t)}} \equiv 0$ identically and all $\binom{2\ell}{2}$ pairwise Hamming distances equal to $\frac{1}{2} k N$, capping single-XOR / 2-regular even-cover counting strictly below $\lambda = 1.5$.
   - *(b) 1-separator $1.5k$ method limit:* At $\lambda = 1.5$, a $1/3$–$2/3$ split puts $\alpha_2 = 1.0$, allowing the context $C$ alone to memorize $R$ so that the bipartite graph is a forest of stars with no cycles.
   - *(c) Random hypergraph Moore first-moment limit at $2k$:* In a random $r$-partite $r$-uniform hypergraph with $|V_i| = 2^{\alpha_i k N}$ ($\sum \alpha_i = \lambda$) and $2^{kN}$ i.i.d. uniform edges, any fixed degree-$\ge 2$ pattern $F$ has $\mathbb{E}[\# F] \le 2^{e(1 - \lambda/2) k N} \to 0$ for every $\lambda > 2$.

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
