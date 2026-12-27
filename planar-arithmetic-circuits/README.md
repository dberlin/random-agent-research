# Tight $\Theta(n^{3/2})$ Complexity for Multi-Output Planar Arithmetic Circuits and $\Theta(n^2)$ for Multi-Output Formulas

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_planar_circuits.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and computational verification script (`verify_planar_circuits.py`) determining the tight complexity of computing explicit linear transformations by multilective (repeated-input) planar arithmetic circuits and multi-output arithmetic formulas over arbitrary fields under formal-polynomial semantics.

### Main Results

1. **Theorem 1 ($\Omega(n^{3/2})$ Planar Arithmetic Circuit Lower Bound):** Over every field $\mathbb{F}$, any multi-output planar arithmetic circuit (unbounded fan-in $+/\times$, arbitrary field constants, nonlinear intermediate cancellations, formal-polynomial semantics) computing $y = Ax$ for a matrix $A \in \mathbb{F}^{m \times n}$ with pairwise distinct rows and the $(\alpha,\gamma)$-submatrix-rank property has size
   $$s \;\ge\; \frac{\alpha\sqrt{\lfloor(1-\gamma)n\rfloor}}{64}\,m \;=\; \Omega(m\sqrt{n}).$$
   This yields $\Omega(n^{3/2})$ lower bounds for the character table $A_G$ of **every** finite abelian group $G$ of order $n$ over **every** splitting field $\mathbb{F}$ (via a four-line translation-averaging column-basis proof—covering $H_n$ over every field of $\mathrm{char}(\mathbb{F}) \ne 2$ and $F_n$ over every field containing a primitive $n$-th root of unity), Cauchy matrices ($|\mathbb{F}| \ge 2n$), and row-generator matrices $A = G_{\mathrm{col}}^T \in \mathbb{F}_q^{K \times N}$ of explicit asymptotically good linear codes (e.g., Justesen codes over $\mathbb{F}_2$), improving Ramya–Shastri (`arXiv:2509.11322`, Theorem 40, $\Omega(n^{4/3})$) by a polynomial factor $n^{1/6}$.
2. **Theorem 2 (Matching $O(n^{3/2})$ Explicit Planar Linear Circuit Upper Bound for All Finite Abelian Groups):** For every finite abelian group $G$ of order $n = m_1 m_2$ over every splitting field $\mathbb{F}$, there is an explicit fan-in-$2$ multi-output planar linear circuit of size **exactly** $2 m_1 n + 3 m_2 n$ with a crossing-free 2D straight-line embedding computing $A_G x$ (unifying $F_n$, $H_n$, and all mixed-radix abelian Fourier transforms via subgroup-coset decomposition). For balanced factorizations $m_1, m_2 = \Theta(\sqrt{n})$—including all squares $n = m^2$ (size $5 n^{3/2}$) and all powers of two $n = 2^k$ (size $5 n^{3/2}$ for even $k$ and $\frac{7}{\sqrt{2}} n^{3/2} \approx 4.950\,n^{3/2}$ for odd $k$)—this establishes $\mathrm{Size}_{\mathrm{planar}}(A_G) = \Theta(n^{3/2})$ over every splitting field (in contrast to $\Theta(n^2)$ for generic $n \times n$ matrices over infinite fields).
3. **Theorem 3 & Corollary 3.1 (Treewidth $\le k$, Tight $\Theta(n^2)$ Multi-Output Formulas, Genus $\le g$, & Sharpened Baur–Strassen):**
   - For treewidth $\le k$, $s \ge \frac{\alpha\lfloor(1-\gamma)n\rfloor}{16(k+1)} m = \Omega(mn/k)$ for all $n, m, k \ge 1$. At $k = 1$ (multi-output formulas) and $m = n$, this removes the $\log n$ factor from Ramya–Shastri Theorem 44 ($\Omega(n^2/\log n)$), yielding tight $\Theta(n^2)$ complexity and an unconditional $\Omega(\sqrt{n})$ separation from planar circuits on $H_n$ and $F_n$.
   - For orientable genus $\le g$, $s \ge \frac{\alpha\sqrt{\lfloor(1-\gamma)n\rfloor}}{24 c_g} m = \Omega(m\sqrt{n}/\sqrt{g+1})$ for all $n, m \ge 1, g \ge 0$, where $c_g = 6\sqrt{g} + 2\sqrt{2} + 1$.
   - Sharpened Baur–Strassen failures: $\Omega(n^{3/2})$ for planar circuits and $\Omega(n^2)$ for multi-output formulas (improving Ramya–Shastri Corollaries 45–46).

## Reproduction

- **Verify constructions and potentials:** `python verify_planar_circuits.py`
- **Compile PDF:** `typst compile Paper.typ Paper.pdf` (or via Python `typst.compile_with_warnings("Paper.typ", output="Paper.pdf")`).
