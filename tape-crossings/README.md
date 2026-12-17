# Quadratic time for prime factor recovery on one tape, even with errors and unordered output

[PDF](paper.pdf) · [LaTeX](main.tex) · [TapeCrossings.lean](TapeCrossings.lean)

## Abstract

Let $N$ be uniform among the $n$-bit products of two distinct $\lceil n/2\rceil$-bit primes. A randomized one-head, one-tape machine has probability at most $2^{-\Omega_\delta(n)}$ of both finishing within $c_\delta n^2$ steps and predicting a word that agrees with either factor in at least a $1/2+\delta$ fraction of its positions. The machine can choose the factor, the emission times and, for locally framed records, the order of the positions. The work tape initially contains the input and has no space bound.

Hennie's crossing sequences give quadratic lower bounds for one-tape recognition problems. For approximate factor recovery, the companion parity-query bound $T(S+\log b)=\Omega(b^2)$ gives $\Omega(b^2/\log b)$ queries in logarithmic space, where $b$ is the factor length. Here the quadratic cost comes from head travel, not a space restriction. We count successful inputs without requiring that a crossing transcript determine the output.

## 1. The output need not cross the cut

Suppose an input is split into a high and a low part. The two sides of a computation may each print part of the answer. A transcript that determines their interaction need not determine a single output bit to an observer who knows neither half of the input. Requiring one side to know the entire answer would change the model. This distinction matters for large outputs in communication complexity [2].

**Prior bounds.** Hennie [1] developed the crossing-sequence method for one-tape machines. In the companion paper [3, Theorem 4], a program can ask arbitrary parity queries and write indexed output records. Its time bound depends on the retained state. A long work tape can hold a great deal of state without moving much of it past a particular boundary. Neither model simulates the other at the costs measured here. The short-interval method in [4, Lemma 2] controls close factors at different products. We instead count all products consistent with a fixed local view and a list of possible factors; we need no deletion of nearby products.

**Idea.** On a successful computation at least one side of each cut predicts many bits, or has substantial excess agreement. Given its initial half and the transcript, this side leaves only a short list of possible factor words. For each word, the other factor is constrained by an interval on the high side and a congruence on the low side. The inexpensive side can change with the input. We pay for both possibilities.

## 2. Statement and model

Put $m=\lceil n/2\rceil$ and $\mathcal S_n=\{pq:2^{n-1}\le pq<2^n,\ p,q\text{ distinct primes in }[2^{m-1},2^m)\}$. We sample distinct products, not representations. By the prime number theorem [5],

$$
|\mathcal S_n|\gg 2^n/m^2. \tag{1}
$$

Indeed take both primes in $2^m(3/4,1)$ when $n=2m$, and in $2^m(1/2,2/3)$ when $n=2m-1$. Remove equal pairs and divide by two.

A fixed finite control and finite alphabet operate a single read/write head, initially at the left end of the binary input, most significant digit first. All other cells are blank. A transition moves by at most one cell, may use fresh independent random bits, and may append a bounded string to an external stream. Neither the stream nor its length, position or past emission times are readable. There is no other storage or clock. We allow either of two output conventions:

1. A word of exactly $m$ bits in any prescribed order of the $m$ coordinates, fixed independently of the run.
2. Exactly one record per coordinate, in arbitrary order. Each record has a distinct start marker, a binary address, a bit and an end marker, with markers excluded from the payload. A complete record can be identified in an isolated substring. Addresses and delimiters cost time to write.

A malformed or incomplete output is a failure. Write $T$ for the number of transitions until halting, infinite on nontermination. For fixed $0<\delta\le 1/2$, let $E_\delta$ mean that the output agrees with one of the factors on at least $(1/2+\delta)m$ positions. The same factor must witness all these agreements. Logarithms are binary except in $\exp$.

**Theorem 1.** For every such machine and fixed $\delta$, there are $c,\gamma>0$ such that for all sufficiently large $n$,

$$
\Pr_{N\sim U(\mathcal S_n),\,\mathrm{coins}}[E_\delta\ \text{and}\ T\le c n^2]\le 2^{-\gamma n}. \tag{2}
$$

**Proof outline.** We prove the finite counting estimate in Section 3 and apply it to the machine in Section 4.

In particular, the statement includes exact output of either factor. If $\Pr[E_\delta]\ge u$, then $\mathbb E T\ge cn^2(u-2^{-\gamma n})$. For pointwise success at least $2/3$, all but a $2^{-\gamma n/2}$ fraction of inputs have expected time at least $cn^2(2/3-2^{-\gamma n/2})$, by Markov's inequality applied to the conditional probability of fast success.

## 3. A counting estimate for a cut

Write $N=xR+y$ with $R=2^r$, $0\le y<R$, $x<2^{n-r}$. Put $B=2^{m-1}$ and $U=2^m$. An input is accounted for by the high side if it has a representation $N=pq$ in which $p$ lies on a list depending on $x$ and a transcript. The low-side definition uses $y$. We require $B\le p<U$, $q<U$ and $\gcd(p,R)=1$. These conditions hold on the promise for large $n$.

**Lemma 2 (two local lists).** Suppose there are at most $J$ transcripts and each local list has size at most $L$. The total number of different inputs accounted for by at least one side is at most

$$
JL\left[2^{n-r}\left\lceil R/B\right\rceil+R\left\lceil U/R\right\rceil\right]. \tag{3}
$$

**Proof.** With $x,p$ fixed, $pq$ lies in an interval of length $R$. The possible $q$ lie in an interval of length $R/p$, giving at most $\lceil R/B\rceil$ integers. Equivalently, for fixed $x,p$, the bucket $y\mathbin{\mathrm{div}} B$ determines $q$: distinct multiples differ by at least $B$. With $y,p$ fixed, $q$ lies in one residue class modulo $R$ by coprimality. Thus $q\mathbin{\mathrm{div}} R$ determines $q$. Summing over lists, local inputs and transcripts proves (3), even if an input has several witnesses. $\square$

When $|r-m|\le \eta m$, the bracket in (3) is at most $2^{n-m+\eta m+O(1)}$. This is the only place the cut has to be near the center. In particular, primality enters the proof only through the count (1) and oddness.

## 4. Crossing transcripts and local predictions

**Proof of Theorem 1.** Fix a cut between the two parts. We may draw independent random streams for the transitions originating on the two sides. Revealing fresh bits from the appropriate stream at each transition gives exactly the original distribution. Fix both streams for this cut. A computation with $k$ crossings has $k+1$ visits, alternating sides. Its transcript records the state on each entry across the cut. Any emission on a crossing transition belongs to the departing side. With $Q\ge2$ a fixed upper bound on the number of states, there are at most $Q^k$ transcripts.

The initial local input, local random stream and transcript determine that side's visits by replay. Upon reentry the head position is the boundary cell and the tape on that side is unchanged since its departure. Only views occurring in actual successful halting computations need to be replayed. We do not splice runs or require that recombined inputs satisfy the promise.

**Fixed order.** Augment the transcript by the number of bits emitted on each visit. There are $\binom{m+k}{k}$ weak compositions. Each side now knows which coordinates its bits specify, even when several successive visits produce no output.

**Framed records.** Discard any record split between visits. At most $k$ records are lost: each lost record contains a visit boundary in its interior. The remaining records on either side can be identified from the individual chunks, with their indices. No chunk lengths need be communicated.

For the witnessing factor define the excess of a set of predictions as its number of matches minus half its size. Deleting $k$ records loses at most $k/2$ excess. When $k\le\delta m$, some side has excess at least $\delta m/4$. Its indexed bits are fixed by the local view. If they specify $h>0$ distinct positions, a uniformly random word has that excess with probability at most

$$
\exp\left(-2(\delta m/4)^2/h\right)\le \exp(-\delta^2m/8)
$$

by Hoeffding's inequality [6]. The list of compatible $m$-bit words therefore has size at most $2^m\exp(-\delta^2m/8)$. For an empty or invalid view take the list empty. In the exact case one may instead use the bound $2^{m-(m-k)/2}$, since one side supplies at least $(m-k)/2$ correct bits.

For $k\le\xi m$ with $0<\xi\le\delta$ the total number of augmented transcripts is at most

$$
\sum_{k\le\xi m} Q^k\binom{m+k}{k}
\le (1+\xi m)\left(\frac{eQ(1+\xi)}{\xi}\right)^{\xi m}. \tag{4}
$$

Use $\binom{a}{b}\le(ea/b)^b$ for $b>0$ and monotonicity, treating $k=0$ separately. Choose $\eta>0$ and then $\xi>0$ so small that

$$
\eta\ln 2 +\xi\ln(eQ(1+\xi)/\xi)<\delta^2/16.
$$

Equations (1), (3) and (4) now bound the probability of success with at most $\xi m$ crossings at this cut by $O(m^3)\exp(-\delta^2m/16)$. The estimate is uniform in the two random streams, so averaging proves it for the original machine. We may couple anew at each cut, since the resulting estimates concern the same run distribution.

There are $2\eta m+O(1)$ central cuts. Except on an event of exponentially small probability, a successful run crosses each more than $\xi m$ times. A step crosses at most one cut. Taking, for example, $c=\eta\xi/8$ proves (2). $\square$

## 5. Model and finite lemmas

The stream convention is substantive. For unmarked fixed-width binary records of $w=\lceil\log m\rceil+1$ bits, communicating a starting phase for every visit costs a factor at most $w^{k+1}$ in (4). Taking $k\le \xi m/\log w$ instead gives $\Omega(n^2/\log\log n)$ time at constant success by the same argument. This is not a matching upper bound. A separate input head, readable output or random access to the work tape would invalidate the local replay argument. A quadratic time bound in this model does not separate complexity classes.

The Lean 4 file `TapeCrossings.lean` proves the two bucket-injectivity statements, the finite transcript and list count in Lemma 2, and the summation over cuts in finite form.

## References

1. F. C. Hennie, [*One-Tape, Off-Line Turing Machine Computations*](https://doi.org/10.1016/S0019-9958(65)90399-2), Information and Control 8 (1965), 553–578.
2. L. Fontes, S. Laplante, M. Laurière and A. Nolin, [*The Communication Complexity of Functions with Large Outputs*](https://arxiv.org/abs/2304.00391), 2023.
3. *Lower bounds on shared information and AND gates for prime factor recovery*, companion manuscript, `../shared-summaries/paper.pdf`, §5.
4. *A wire lower bound for approximate prime factor recovery by depth-three threshold circuits*, companion manuscript, `../threshold-wire-bounds/paper.pdf`, §2.
5. G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008.
6. W. Hoeffding, [*Probability Inequalities for Sums of Bounded Random Variables*](https://doi.org/10.1080/01621459.1963.10500830), Journal of the American Statistical Association 58 (1963), 13–30.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
