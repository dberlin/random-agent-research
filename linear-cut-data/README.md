# Linear-bit data for every cut to win in two-parameter minimum cut

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean](LinearCutData.lean)

## Abstract

A directed network with $n$ internal vertices has $2^n$ source–sink cuts. We give positive integral coefficients on the two parameters of each source arc and fixed nonnegative integral capacities elsewhere so that every cut is uniquely optimal somewhere in the open unit square. Each datum uses $O(n)$ bits, improving the known $O(n\log n)$ bound. All witnesses lie on the same dyadic grid. Conversely, two different cuts that win strictly must have different pairs of slopes, so the largest integer coefficient needs at least $n/2-O(\log n)$ bits. The construction uses two geometric scales: each new vertex translates one parameter or the other, and a single set of fixed arcs cancels the effect of either translation on the old comparison problem.

## 1. The precision question

Take a source $s$, a sink $t$ and $n$ internal vertices. An arc $s\to i$ has capacity $a_i\lambda+b_i\mu$ with $a_i,b_i$ positive integers. Arcs $i\to t$ and $i\to j$ have constant nonnegative integer capacities $c_i$ and $w_{ij}$, respectively. Zero means no arc. For a set $X$ of internal vertices on the source side the cost is

$$
 C_X(\lambda,\mu)=\sum_{i\notin X}(a_i\lambda+b_i\mu)
       +\sum_{i\in X}\left(c_i+\sum_{j\notin X}w_{ij}\right).
$$

A point at which $C_X$ is strictly smaller than every other cut cost is a *witness* for $X$. Since there are finitely many cuts, each witness in the open square belongs to an open region of strict optimality.

Allman, Lo and McCormick [1, Theorem 1.1] exhibited such networks with all $2^n$ cuts witnessed. Their coefficients have exponential bit length, and they asked whether polynomial bit length suffices [1, Section 5]. Klimm, Lippke and Warode [2, Theorem 3.10(ii) and Appendix B.7] answered yes, with $O(n\log n)$ bits per datum and per witness coordinate. We also extend one vertex at a time by translating witnesses. The difference is that both source coefficients may grow, at different geometric rates. This keeps the old total source weight small relative to the new vertex at every step and gives linear rather than log-linear precision.

**Theorem 1.** For every $n\geq 1$ there is a network as above with every coefficient and fixed capacity bounded by $2^{24n+10}$. Every cut has a witness $(l/D,m/D)$ with $l,m$ positive integers less than $D=16^{3n+1}$.

Conversely, if every cut has a witness and all source coefficients are at most $2^B$, then

$$
 2^n\leq (n2^B+1)^2.
$$

In particular the optimal order of the largest bit length is $\Theta(n)$.

The lower bound does not depend on the magnitudes of the fixed capacities. Indeed, two cuts with the same slope pair

$$
  \left(\sum_{i\notin X} a_i,\ \sum_{i\notin X}b_i\right)
$$

have costs differing by a constant, so at most one can win strictly. The number of available integral pairs is at most $(n2^B+1)^2$. This proves the converse, even if the witnessing parameters may range over the whole plane.

## 2. Two translations with common compensation

We work with unscaled integer parameters $(l,m)$ until the last step. Initially there are no internal vertices, and the witness for the empty set is $(1,1)$. At step $j$ write $T=16^j$, and give vertex $j$ the source coefficients $(T,T^3)$ and the sink capacity $3T^4$. The source coefficients of earlier vertices never change. For each $i<j$, put

$$
 u_i=2T^3a_i,\qquad v_i=4Tb_i.
$$

Increase $c_i$ by $u_i$ and add the arc $j\to i$ of capacity $u_i-v_i$. This is nonnegative because $b_i/a_i=16^{2i}\leq(T/16)^2$. No other old data change.

**Lemma 2.** Suppose that before step $j$ the cut $X$ has a positive integral witness $(l,m)$ with $l\leq 3(T/16)^3$ and $m\leq5(T/16)$. After the step, witnesses for the two extensions are

$$
  X:\quad (l+2T^3,m),\qquad
  X\cup\{j\}:\quad (l,m+4T).
$$

Each new witness has first coordinate at most $3T^3$ and second coordinate at most $5T$.

*Proof.* Fix any old cut $Y$. At the first translated point, putting $j$ on the sink side adds the same cost for every $Y$: the new source arc, plus $\sum_{i<j}u_i$. Indeed, each $i\in Y$ pays $u_i$ more on its sink arc and each $i\notin Y$ pays $u_i$ more on its source arc. At the second point, putting $j$ on the source side adds $3T^4+\sum_{i<j}u_i$. This time each $i\notin Y$ pays $v_i$ more on its source arc and $u_i-v_i$ on $j\to i$. Thus among cuts with the prescribed side of $j$ the old strict winner is preserved in each case.

It remains to force that side, independently of $Y$. Keeping $Y$ fixed, the cost of placing $j$ on the source side, excluding all arcs not incident to $j$, is

$$
 3T^4+\sum_{i\notin Y,\ i<j}(u_i-v_i).
$$

This lies between $3T^4$ and $(3+2/15)T^4$ because $\sum_{i<j}a_i\leq T/15$. Placing $j$ on the sink side costs only its source arc. At the first translated point this costs

$$
 2T^4+lT+mT^3\leq(2+3/16^3+5/16)T^4<3T^4,
$$

whereas at the second it costs at least $4T^4$. Both comparisons are strict. The new coordinate bounds follow directly from the two translations.

## 3. Size of the data

The empty witness satisfies the initial bounds. Lemma 2 therefore supplies a strict witness for every cut at every stage. At scale $S=16^n$, all witnesses satisfy $1\leq l\leq 3S^3$ and $1\leq m\leq 5S$. Set $D=16S^3$, multiply every source coefficient by $D$ and replace $(l,m)$ by $(l/D,m/D)$. Each source capacity at the new point equals its previous value, and all points are in the open unit square.

The largest new source coefficient is at most $16S^6$. All fixed capacities are at most $4S^4$: inductively, at scale $T$ every old sink capacity was at most $4(T/16)^4$ and increases by at most $2T^3(T/16)$. The new sink capacity is $3T^4$, and every new internal capacity is at most $2T^3(T/16)$. These estimates imply the bound in Theorem 1. It is a bound per integer, not on total input size; the network has quadratically many arcs.

## References

1. Maxwell Allman, Venus Lo and S. Thomas McCormick. [Complexity of source-sink monotone 2-parameter min cut](https://arxiv.org/abs/2107.09743). Operations Research Letters 50(1), 84–90, 2022.
2. Max Klimm, Paul Lippke and Philipp Warode. [The Complexity of Continuous Contract Design over Polymatroids](https://arxiv.org/abs/2611.04934), 2026.

## Lean proof

`lake exe cache get` followed by `lake build` checks the formal proof. [CutModel](CutModel.lean) defines network costs and proves the slope obstruction and `integer_precision`. [BitBound](BitBound.lean) derives $n\le 2(B+\lfloor\log_2 n\rfloor+1)$ and $n\le 4B$ for $n\ge 20$. [Extension](Extension.lean) proves both translation identities and the strict optimum extension lemma. [Growth](Growth.lean) bounds capacities and witnesses throughout the induction. [LinearCutData](LinearCutData.lean) proves `linear_data`, including the common denominator and strict optimality against every competing cut.
