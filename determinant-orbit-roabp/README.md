# The determinant and the Pfaffian in affine orbits of read-once oblivious algebraic branching programs

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean: headline theorems](Headline.lean) · [Lean: main theorem](Sharp.lean) · [Lean: elementary bound](Orbit.lean) · [Lean: row-order upper bound](Upper.lean) · [Lean: Laplace test minor](Laplace.lean) · [Lean: compression](Compression.lean) · [Lean: band cells](Band.lean) · [Lean: Pfaffian counts](PfaffianCount.lean)

## Abstract

Let $\mathrm{Det}_d$ be the determinant of a $d\times d$ matrix of independent variables. Over every field, every read-once oblivious algebraic branching program (ROABP) that computes $\mathrm{Det}_d(Ax+b)$ for an invertible affine change of variables, in any variable order, has width at least $B_{\lfloor d/2\rfloor}=\Omega(2^d/\sqrt d)$, where $B_t$ is an explicit count of pairs of subsets of $\{1,\ldots,t\}$. The bound survives any number of dummy variables added before the change of variables, and without dummy variables it holds for the Zariski closure of the union of these orbits in each space of bounded degree. The row order gives width $\binom{d+1}{\lfloor(d+1)/2\rfloor}$, so the minimum width over the affine orbit is $\Theta(2^d/\sqrt d)$; in the number $n=d^2$ of variables this is an explicit $2^{\Omega(\sqrt n)}$ lower bound for orbits of ROABPs. A shorter argument, a sharp simultaneous compression of matrix spaces, gives $\binom{2r}r$ with $r\approx(1-1/\sqrt2)d$. For $2\le d\le8$ a computer-assisted certificate gives the exact minimum of the cut rank over pairs of half-dimensional spaces: $2,4,6,18,20,68,70$.

For the Pfaffian $\mathrm{Pf}_n$ of an $n\times n$ skew-symmetric matrix of variables, the least ROABP width over all affine orbits, orders and finite paddings is $\Theta(\phi^n/\sqrt n)$, $\phi$ the golden ratio, attained by the row order. Here the best single cut gives only $\Theta(2^{0.692017\ldots n}/\sqrt n)$; the width bound comes from three nested cuts. The constants in the Pfaffian bounds are absolute but astronomically small.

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

The Lean files prove every numbered theorem, proposition and lemma of the paper, except for the items listed under "Exceptions" below. There is no `sorry`, `axiom` or `native_decide`. Each headline theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; `Headline.lean` prints the axioms for each of them. The paper's section "Formalization" lists every file and theorem.

| Statement | Lean theorem | File |
|---|---|---|
| **Theorem th:main**: width $\ge\max\{\binom{2r}r,B_{\lfloor d/2\rfloor}\}$, any field, order and padding; $B_t$ estimates; row-order upper bound; $\Theta(2^d/\sqrt d)$ as explicit inequalities | `main_theorem`, `main_theta` | `Sharp.lean` |
| Theorem th:sharp; Lemmas le:torus, le:shear, le:nw, le:bandrank, le:count | `sharp`, `cutLE_lead`, `cutLE_rowMove`, `exists_nw`, `B_le_of_cutLE_NW`, `B_ge` | `Sharp.lean`, `Rank.lean`, `BandRank.lean`, `Count.lean` |
| Theorem th:elementary, Proposition pr:elementary, Lemma le:compress, Proposition pr:upper | `elementary_bound`, `choose_le_of_cutRankLE`, `exists_compress`, `exists_roabp_det_rowOrder` | `Orbit.lean`, `Compression.lean`, `Upper.lean` |
| Lemmas le:rank, le:R, le:translated (all $m$), le:sum | `exists_testMinor_of_not_sep`, `sep_map_eval_zero`, `CutLE.map_toLin'`, `exists_cut_pair`, `exists_nested_cuts`, `laplace_rank_eq` | `Rank.lean`, `Scan.lean`, `DetExtras.lean` |
| **Theorem th:border** (Zariski closure), under the cited hypothesis `GrassmannElimination` | `border` | `Border.lean` |
| Propositions pr:rows, pr:slice | `rows_rank_eq`, `slice_bound` | `DetExtras.lean` |
| Proposition pr:small for $d\le6$ (kernel `decide`), Lemma le:identity | `small_exact`, `small_bound`, `small_identity` | `Small.lean` |
| Proposition pr:small at $d=7$, $\mu_7=68$ | `small_exact_7`, `small_bound_7` | `SmallD7.lean`, `SmallCorner.lean` |
| Lemma le:blocks, including the separated signs and coverage of all nonzero coefficients | `Block.Matching.entry`, `Block.Matching.covers` | `SmallLink.lean`, `SmallBlocks.lean` |
| **Theorem th:pf** (A): half-cut and single-cut bounds $\Theta(\beta_n)$ | `pf_A_half_cut_lower`, `pf_A_max_cut_lower`, `prescribed_cut_upper_algClosed`, `half_cut_upper_algClosed` | `Headline.lean`, `PfLower.lean`, `PfExact.lean` |
| **Theorem th:pf** (B): nested cuts on $J_3$, $\Theta(\phi^n/\sqrt n)$ | `pf_B_three_cuts_lower`, `pf_B_all_cuts_lower`, `pf_nested_upper` | `Headline.lean`, `PfLower.lean` |
| **Theorem th:pf** (C): width $\Theta(\phi^n/\sqrt n)$ for every field and padding; top homogeneous component; border version | `pf_C_width_theta`, `pf_C_width_lower_top`, `pf_border_lower`, `pf_border_upper` | `Headline.lean`, `PfLower.lean`, `PfBorder.lean` |
| Exact formula (pfexact); Lemmas le:pfshift, le:rim, le:strips; matching tests and counting | `pfexact_upper`, `pfexact_lower`, `pfshift_nested`, `card_le_of_admissible`, `strips_a`, `strips_b`, `mixedBound_holds`, `sparseBound_holds`, `denseBound_holds` | `PfExact.lean`, `PfShift.lean`, `PfRim.lean`, `PfStrips.lean`, `PfCount.lean` |
| Pfaffian algebra: matching definition, which agrees with the permutation sign; transvection invariance; row-order program | `pfaff`, `sign_listing_eq`, `pfaff_transvection`, `exists_roabp_pf_upper` | `Pfaffian.lean`, `PfUpper.lean` |

Exceptions:
- The two border statements assume `GrassmannElimination K`, the main theorem of elimination theory for products of Grassmannians (Shafarevich, Ch. 1 §5.2, §4.1). It is passed in as an explicit hypothesis; it is neither an axiom nor proved in Lean.
- Only $\mu_8=70$ in Proposition pr:small remains computer-assisted (`FerrersMin.py`), not kernel-checked.
- The numbered remarks are not formalized.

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
