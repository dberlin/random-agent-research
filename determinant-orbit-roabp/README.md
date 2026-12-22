# The determinant and the Pfaffian in affine orbits of read-once oblivious algebraic branching programs

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean: elementary bound, end to end](Orbit.lean) · [Lean: row-order upper bound](Upper.lean) · [Lean: Laplace test minor](Laplace.lean) · [Lean: compression](Compression.lean) · [Lean: band cells](Band.lean) · [Lean: Pfaffian counts](PfaffianCount.lean)

## Abstract

Let $\mathrm{Det}_d$ be the determinant of a $d\times d$ matrix of independent variables. Over every field, every read-once oblivious algebraic branching program (ROABP) that computes $\mathrm{Det}_d(Ax+b)$ for an invertible affine change of variables, in any variable order, has width at least $B_{\lfloor d/2\rfloor}=\Omega(2^d/\sqrt d)$, where $B_t$ is an explicit count of pairs of subsets of $\{1,\ldots,t\}$. The bound survives any number of dummy variables added before the change of variables, and without dummy variables it holds for the Zariski closure of the union of these orbits in each space of bounded degree. The row order gives width $\binom{d+1}{\lfloor(d+1)/2\rfloor}$, so the minimum width over the affine orbit is $\Theta(2^d/\sqrt d)$; in the number $n=d^2$ of variables this is an explicit $2^{\Omega(\sqrt n)}$ lower bound for orbits of ROABPs. A shorter argument, a sharp simultaneous compression of matrix spaces, gives $\binom{2r}r$ with $r\approx(1-1/\sqrt2)d$. For $2\le d\le8$ a computer-assisted certificate gives the exact minimum of the cut rank over pairs of half-dimensional spaces: $2,4,6,18,20,68,70$.

For the Pfaffian $\mathrm{Pf}_n$ of an $n\times n$ skew-symmetric matrix of variables, the least ROABP width over all affine orbits, orders and finite paddings is $\Theta(\phi^n/\sqrt n)$, $\phi$ the golden ratio, attained by the row order. Here the best single cut gives only $\Theta(2^{0.69202n}/\sqrt n)$; the width bound comes from three nested cuts. The constants in the Pfaffian bounds are absolute but astronomically small.

## Coefficient rank and cuts

Across any position of an ROABP of width $w$ the computed polynomial is a sum of $w$ products of a prefix polynomial and a suffix polynomial, also after an affine substitution. So $w$ bounds the rank of $\mathrm{Det}_d(Z+A+B)$ across $A\in U$, $B\in V$, where $U$, $V$ are the spans of the prefix and suffix images, maximized over the translation $Z$. The maximum over $Z$ matters: at $Z=0$ with $U=V$ the rank can be small.

## The elementary bound

The rank of $\det(S+T)$ across two $r\times r$ matrices of variables is $\binom{2r}r$ (Laplace expansion, over every field). If $\dim U>(r-1)(2d-r+1)$, then over an infinite field some $X\in K^{d\times r}$, $Y\in K^{r\times d}$ satisfy $YUX=\mathrm{Mat}_r$; the threshold is sharp (the first $r-1$ rows or the first $r-1$ columns), and the compression is simultaneous for finitely many spaces. With Sylvester's identity this gives width at least $\binom{2r}r$ for the largest admissible $r$. The bound is tight at $d=2,4$.

## The sharpened bound

A simultaneous torus degeneration and shears reduce any pair of spaces to two north-west Ferrers diagrams with complementary sizes. A band of cells lies in every such diagram with at least $dt$ cells, and pairs of increasing matchings inside the band give a nonsingular minor of size $B_t$. Counting gives $B_t\ge c\,4^t/\sqrt t$; the proved constant is $4^{-8192}$, so the closed form only beats the elementary bound from $d=39566$, while the exact $B_{\lfloor d/2\rfloor}$, computed by `Check.py`, beats it for every $d$ with $46\le d\le96$ and for a few smaller $d$ (first at $d=6$, then at $d=16,17,20$ and others).

## Small cases and scope

The exact minima for $d\le8$ are certified over $\mathbb Q$ by `FerrersMin.py`; that the minimum is $\binom d{d/2}$ for every even $d$ is a conjecture. The lower bound covers padding by dummy variables only; an injective map into unboundedly many variables is not covered, slices cover up to about $d^2/2$ extra variables, the border version holds only for the closure in the unpadded setting, and polynomially many dummy variables together with border approximation destroy the bound.

## The Pfaffian

The Pfaffian bound is proved directly and is not inherited from the determinant by restriction. Simultaneous congruence $X\mapsto QXQ^\top$ and a torus degeneration reduce nested systems of spaces to shifted graphs. Missing-edge estimates give strips of edges that every dense or sparse shifted graph of a given size contains; a paired-rim minor whose blocks are disjointness matrices on deletion-closed families gives rank at least the number of indices that pass two matching tests, and concentration counts them. The exact witness $R(S_d,K_M)=\sum_{t\le d,\,t\equiv d}\binom Mt$ (star against clique) gives the matching upper bounds at single cuts. The deletion closure is necessary. The separation $0.69202<\log_2\phi=0.69424$ is asymptotic and invisible at computable sizes.

| $n$ | row order, boundaries | row order, all cuts | min at $(h,N-h)$ | min at $(h,h)$ | nested min–max |
|---:|---:|---:|---:|---:|---:|
| 4 | 3 | 3 | 2 | 2 | 2 |
| 6 | 7 | 10 | 7 | 6 | 7 |
| 8 | 16 | 25 | 20 | 20 | 20 |
| 10 | 42 | 63 | 40 | 38 | 54 |

Ranks at one pseudo-random shift modulo $2^{61}-1$ and $2^{31}-1$ (for the exhaustive $n=10$ values only $2^{61}-1$); lower bounds in those characteristics, not certified.

## Formal proof

The Lean files prove, with no `sorry`, `axiom` or `native_decide` (each theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`, printed by `Headline.lean`):

| Statement | Lean theorem | File |
|---|---|---|
| A nonsingular test minor of the coefficient matrix has at most $w$ rows if $g$ is a sum of $w$ separated products (any field) | `DetOrbit.Sep.card_le_of_testMinor` | `Basic.lean` |
| Cut lemma: an ROABP of width $w$ is a sum of $w$ products across every prefix | `DetOrbit.Roabp.sep_cut`, `DetOrbit.Roabp.card_le_width_of_testMinor` | `Basic.lean` |
| $\det(S+T)$ needs $\binom{2r}r$ separated products; an ROABP reading $S$ before $T$ has width $\ge\binom{2r}r$ (any field) | `DetOrbit.choose_le_of_sep_det_sumMat`, `DetOrbit.choose_le_width_det_sumMat` | `Laplace.lean` |
| Simultaneous compression above $(r-1)(2d-r+1)$ (infinite field) | `DetOrbit.exists_compress`, `DetOrbit.exists_compress_one` | `Compression.lean` |
| Band cells lie in every north-west diagram with $\ge dt$ cells; $2^t\le B_t\le\binom{2t}t$; matchings counted by $B_t$ use band cells only | `DetOrbit.mem_of_band`, `DetOrbit.two_pow_le_B`, `DetOrbit.B_le_choose`, `DetOrbit.bandPair_cells_mem` | `Band.lean` |
| Substitutions that respect the cut preserve separated decompositions, also into an extension field | `DetOrbit.Sep.aeval` | `Orbit.lean` |
| Proposition `pr:elementary`: if $\dim U,\dim V>(r-1)(2d-r+1)$, then the cut rank of $\det(Z+A+B)$, tested on families of $r^2$ matrices of $U$ and of $V$, is at least $\binom{2r}r$ (infinite field) | `DetOrbit.choose_le_of_cutRankLE` (with `DetOrbit.CutRankLE`) | `Orbit.lean` |
| Choice of the cut, and every ROABP in any order computing $\det(Z_0+\sum_s x_sL_s)$ with the $L_s$ spanning $\mathrm{Mat}_d$ has width $\ge\binom{2r}r$ when $(r-1)(2d-r+1)<\lfloor d^2/2\rfloor$ (any field) | `DetOrbit.exists_prefix_finrank`, `DetOrbit.choose_le_width_detAff` | `Orbit.lean` |
| **Theorem `th:elementary`**: every ROABP over any field, in any order, on $d^2+p$ variables computing $\mathrm{Det}_d(\rho(Ax+b))$ with $A$ invertible has width $\ge\binom{2r}r$, $r=d-\lfloor\sqrt{\lceil d^2/2\rceil}\rfloor$ | `DetOrbit.elementary_bound` | `Orbit.lean` |
| Programs on a larger state space with small active sets are ROABPs; the recursive row minors are the minors on the first $i$ rows | `DetOrbit.Roabp.exists_of_supported`, `DetOrbit.rowMinor_eq_det`, `DetOrbit.rowMinor_univ` | `Upper.lean` |
| **Proposition `pr:upper`**: over every field, $\mathrm{Det}_d$ ($d\ge1$) has an ROABP of width $\binom{d+1}{\lfloor(d+1)/2\rfloor}$ in the row order with factor entries of degree $\le1$ | `DetOrbit.exists_roabp_det_rowOrder` | `Upper.lean` |
| Row-order register count $D_k$ for the Pfaffian, $\binom{n-k}k\le D_k\le2^{n-k}$, the values for $n=10$ by `decide` | `DetOrbit.card_states`, `DetOrbit.choose_le_D`, `DetOrbit.D_le_two_pow`, `DetOrbit.D_ten` | `PfaffianCount.lean` |
| Disjointness on a deletion-closed family factors through inclusion matrices; shifted graphs and the dense criterion | `DetOrbit.disjoint_eq_sum_downset`, `DetOrbit.single_pair_block`, `DetOrbit.dense_iff` | `PfaffianCount.lean` |

Together, `elementary_bound` and `exists_roabp_det_rowOrder` give the main theorem with the lower bound $\binom{2r}r$ in place of $\max\{\binom{2r}r,B_t\}$.

Not formalized: the translated cut as a separate statement for every dimension $m\le\lfloor d^2/2\rfloor$ (only the cut needed for the elementary bound is proved, inside `choose_le_width_detAff`); the lower bound $B_t$, that is, the degeneration, the algebra of the band minor and the counting estimate; the upper end for row spaces (Proposition `pr:rows`); the small-case certificate; the border argument; and the Pfaffian itself beyond the combinatorial lemmas above. The Formalization section of the paper lists the exact statements.

## References

1. R. Andrews, J. Armand, P. Dwivedi, M. R. D. Hansen, N. Limaye, S. Srinivasan and S. Tavenas. [On closure properties of read-once oblivious algebraic branching programs](https://doi.org/10.4230/LIPIcs.ITCS.2026.9). ITCS 2026; [arXiv:2509.10725](https://arxiv.org/abs/2509.10725).
2. V. Bhargava and A. Tengse. [Explicit commutative ROABPs from partial derivatives](https://arxiv.org/abs/2407.10143). arXiv:2407.10143 (2024).
3. M. A. Forbes and A. Shpilka. [Quasipolynomial-time identity testing of non-commutative and read-once oblivious algebraic branching programs](https://arxiv.org/abs/1209.2408). FOCS 2013.
4. M. Jansen, Y. Qiao and J. Sarma M. N. [Deterministic black-box identity testing $\pi$-ordered algebraic branching programs](https://doi.org/10.4230/LIPIcs.FSTTCS.2010.296). FSTTCS 2010.
5. M. Mahajan and V. Vinay. Determinant: combinatorics, algorithms, and complexity. Chicago Journal of Theoretical Computer Science 1997.
6. N. Nisan. Lower bounds for non-commutative computation. STOC 1991.
7. C. Saha and B. Thankey. [Hitting sets for orbits of circuit classes and polynomial families](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2021.50). APPROX/RANDOM 2021.
8. I. R. Shafarevich. Basic Algebraic Geometry 1. Springer, 2013.

## Reproduction

| File | Contents |
|---|---|
| `FerrersMin.py` | Certificate for the exact minima, $d\le8$, over $\mathbb Q$. `python -I FerrersMin.py` (about ten seconds); output `FerrersMin-output.txt`. |
| `Check.py` | Finite checks of the lemmas, the values of $B_t$ and the comparisons of Section 6. `python -I Check.py` (about a minute); output `Check-output.txt`. |
| `Pfaffian.py` | Small Pfaffian values. `python -I Pfaffian.py` (a few seconds), `python -I Pfaffian.py --n10` (adds the exhaustive $n=10$ values; about six and a half minutes); output `Pfaffian-output.txt`. |

All scripts use only the Python standard library and are deterministic.

Run `tectonic main.tex` to produce `main.pdf` (distributed as [paper.pdf](paper.pdf)).

In a checkout that has the shared Lean 4.36 packages:

```sh
lake --packages=../.lake/v436/local.json build
```

Elsewhere: `lake exe cache get` then `lake build` (Lean 4.36.0, Mathlib at the revision in `lakefile.toml`).
