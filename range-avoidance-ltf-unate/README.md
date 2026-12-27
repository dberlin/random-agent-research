# Linear-Algebraic Range Avoidance for Threshold, Polynomial-Threshold, and Unate/Monotone $\mathsf{NC}^0_k$ Circuits

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) giving unconditional $\mathsf{FP}$ and uniform $\mathsf{NC}^2$ range avoidance algorithms for depth-1 threshold circuits, sparse polynomial-threshold circuits, and unate/monotone $k$-local circuits (including variable $k \le n$), together with an explicit constructive characterization of monotone/unate $k$-junta PTF degree and conditional hardness barriers.

### Main Results

1. **Theorem 1 ($\mathsf{MIXED}(\mathsf{LTF}, \mathsf{ETHR})\text{-}\mathsf{Avoid}$ at Optimal Stretch $m \ge n + 1$):** For unbounded-fan-in depth-1 circuits mixing strict/non-strict rational linear threshold gates and exact threshold gates, a string $y \in \{0,1\}^m \setminus C(\mathbb{R}^n)$ is computable in deterministic polynomial time $\mathsf{FP}$ and uniform $\mathsf{NC}^2$ at the strictly optimal stretch $m = n + 1$, via a single integer kernel vector of the first $n + 1$ weight normals and Farkas sign orientation.
2. **Theorem 2 (Exact Worst-Case PTF Degree of Monotone and Unate $k$-Juntas):** For every integer $k \ge 2$,
   $$\max_{f \in \mathrm{mon}\text{-}\mathsf{NC}^0_k} \deg_{\mathrm{PTF}}(f) \;=\; \max_{f \in \mathrm{unate}\text{-}\mathsf{NC}^0_k} \deg_{\mathrm{PTF}}(f) \;=\; \left\lfloor \frac{k}{2} \right\rfloor,$$
   proved constructively via an explicit $O(k)$-bit integer multilinear PTF for the upper bound and an explicit parity-on-antichain witness for tightness.
3. **Theorem 3 (Sparse $\mathsf{MIXED}(\mathsf{PTF}_d, \mathsf{EPTF}_d)\text{-}\mathsf{Avoid}$ and Variable-$k$ $\mathsf{unate}\text{-}\mathsf{NC}^0_k\text{-}\mathsf{Avoid}$):**
   - For arbitrary $d \ge 1$, $\mathsf{MIXED}(\mathsf{PTF}_d, \mathsf{EPTF}_d)\text{-}\mathsf{Avoid}$ is in $\mathsf{FP}$ and uniform $\mathsf{NC}^2$ whenever $m \ge |\mathcal{M}| + 1$, where $\mathcal{M}$ is the set of distinct nonempty monomial supports appearing after multilinearization (in particular, whenever $m \ge D_{\min(d,n)}(n) := \sum_{i=0}^{\min(d,n)} \binom{n}{i}$).
   - For any $2 \le k \le n$ (constant or variable when local gates are given as truth tables or evaluable in $\mathsf{NC}^2$), $\mathsf{unate}\text{-}\mathsf{NC}^0_k\text{-}\mathsf{Avoid}$ and $\mathsf{mon}\text{-}\mathsf{NC}^0_k\text{-}\mathsf{Avoid}$ are in $\mathsf{FP}$ and uniform $\mathsf{NC}^2$ at stretch $m \ge \sum_{i=0}^{\lfloor k/2 \rfloor} \binom{n}{i} = \Theta(n^{\lfloor k/2 \rfloor})$, recovering Kuntewar–Sarma (APPROX/RANDOM 2025, `arXiv:2503.17114`) at $k = 3$ without hypergraph Turán theory, generalizing to $\mathsf{unate}\text{-}\mathsf{NC}^0_3$ in $\mathsf{NC}^2$, and cutting the stretch exponent from $k - 1$ to $\lfloor k/2 \rfloor$ for all $k \ge 4$.
4. **Theorem 4 (Depth-1 vs. Depth-2 Threshold Hardness Barrier):** Every $k$-local Boolean function admits a $k$-CNF with at most $2^{k-1}$ clauses, yielding $\mathsf{NC}^0_k \subseteq \mathsf{AND}_{2^{k-1}} \circ \mathsf{LTF}$. In particular, $\mathsf{NC}^0_3 \subseteq \mathsf{AND}_4 \circ \mathsf{LTF}$, so while depth-1 $\mathsf{MIXED}(\mathsf{LTF}, \mathsf{ETHR})\text{-}\mathsf{Avoid}$ is in uniform $\mathsf{NC}^2$ at optimal stretch $m = n + 1$, solving depth-2 $(\mathsf{AND}_4 \circ \mathsf{LTF})\text{-}\mathsf{Avoid}$ at stretch $m = n + O(n^{2/3})$ implies explicit rigid matrices (via Gajulapalli–Golovnev–Nagargoje–Saraogi, APPROX/RANDOM 2023, Theorem 1).

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
