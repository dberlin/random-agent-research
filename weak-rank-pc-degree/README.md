# Exact Polynomial Calculus Degree of the Weak Rank Principle: An Asymptotic Factor-of-2 Separation from Sum-of-Squares and Nullstellensatz

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) determining the exact Polynomial Calculus ($\mathrm{PC}$) degree of the Weak Rank Principle $\mathrm{WRank}_{m, r}(A)$ ($XY = A$ with $\mathrm{rank}(A) > r$) over **every field $\mathbb{F}$ of arbitrary characteristic**, establishing an asymptotic factor-of-2 degree separation from Sum-of-Squares ($\mathrm{SoS}$) and Nullstellensatz ($\mathrm{NS}$) over $\mathbb{R}$, and proving a general Syzygy Rigidity Theorem for matrix multiplication $XY$ over every field.

### Main Results

1. **Theorem 1 (Exact $\mathrm{PC}$ and $\mathrm{NS}$ Degrees of $\mathrm{WRank}_{m, r}(A)$):** For $m > r \ge 1$ and $A \in \mathbb{F}^{m \times m}$ with $\mathrm{rank}(A) > r$:
   - $\mathrm{Deg}_{\mathrm{PC}/\mathbb{F}}(\mathrm{WRank}_{m, r}(A)) = r + 2$ over **every field $\mathbb{F}$ of arbitrary characteristic** and for all $r \ge 1$, doubling the $\frac{r}{2} + 1$ lower bound of Galesi–Grochow–Pitassi–She (CCC 2023, Theorem 1.5) to its exact value over every field.
   - $\mathrm{Deg}_{\mathrm{NS}/\mathbb{F}}(\mathrm{WRank}_{m, r}(A)) = 2r + 2$ over every characteristic-$0$ field (with upper bound $2r + 2$ over every field).
2. **Corollary 1.1 (Asymptotic Factor-of-2 Separation over $\mathbb{R}$):** Combining Theorem 1 with Kunisky–Yu (`arXiv:2611.05250`),
   $$\mathrm{Deg}_{\mathrm{PC}/\mathbb{R}}(\mathrm{WRank}_{m, r}(A)) = r + 2 \;<\; 2r + 2 = \mathrm{Deg}_{\mathrm{SoS}}(\mathrm{WRank}_{m, r}(A)) = \mathrm{Deg}_{\mathrm{NS}/\mathbb{R}}(\mathrm{WRank}_{m, r}(A)),$$
   giving an asymptotic factor-of-2 separation ($(2r + 2)/(r + 2) \to 2$) between dynamic $\mathrm{PC}$ and static $\mathrm{SoS}$/$\mathrm{NS}$ over $\mathbb{R}$.
3. **Theorem 2 (Syzygy Rigidity of Matrix Multiplication $XY$ over Every Field):** Over **every field $\mathbb{F}$** (arbitrary characteristic) and for all $m, r \ge 1$, every homogeneous syzygy $\sum_{i,j} q_{i,j} (XY)_{i,j} = 0$ with $\deg(q_{i,j}) \le r - 1$ is a Koszul syzygy, whence $\mathrm{PC}_{r+1}(XY - I_m) = \mathrm{NS}_{r+1}(XY - I_m)$. The proof is completely elementary via an outer-multidegree decomposition and a weighted monomial order making the leading monomials of $(XY)_{i,j}$ pairwise coprime.
4. **Corollary 3 (Right-Inverse $\implies$ Left-Inverse $\mathrm{PC}$ Lower Bound):** For every $n \ge 2$ and **every field $\mathbb{F}$** (arbitrary characteristic), deriving any entry $(YX)_{a,b} - \delta_{a,b} = 0$ from $XY = I_n$ requires $\mathrm{PC}$ degree at least $n + 2$. For $n = 2$, this bound is tight over every field $\mathbb{F}$ (including $\mathrm{char}(\mathbb{F}) = 2$) via an explicit 3-step $\mathbb{Z}$-derivation in $\mathrm{PC}_4(XY - I_2)$.

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
