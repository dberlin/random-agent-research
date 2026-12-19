# A cubic bit lower bound for internal capacities in two-parameter minimum cut

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean](CutCapacityTail.lean)

## Abstract

In a two-parameter network with $n$ internal vertices, suppose each of the $2^n$ cuts is uniquely cheapest somewhere. We prove that $\Omega(n^2)$ internal arcs each require $\Omega(n)$ bits of capacity, even if the terminal data are arbitrary reals and cost nothing to specify. The resulting $\Omega(n^3)$ bound matches the total cost of the known construction with $O(n)$ bits per entry. We assume fixed integer internal capacities, fixed sink capacities and linear source capacities with a common direction of strict increase. We pair vertices in slope order to select a family of cuts. Submodularity forces their witnesses to give distinct answers to single-vertex marginal comparisons. Counting those answers bounds the number of large entries.

## What must be large?

Let $V$ be a set of $n$ internal vertices. The arc from the source to vertex $i$ has capacity $a_i x+d_i y$ and the arc from $i$ to the sink has fixed capacity $c_i$. Write $w_{ij}$ for the total nonnegative integer capacity from $i$ to $j$ within $V$, with zero for missing arcs. The cost of placing $S\subseteq V$ on the source side is

$$
 C_p(S)=\sum_{i\notin S}(a_i x+d_i y)+\sum_{i\in S} c_i+
         \sum_{i\in S,\ j\notin S}w_{ij},\qquad p=(x,y).
$$

We require $a_i>0$. We impose no sign or integrality condition on $d_i,c_i$ and allow witnesses anywhere in the plane. Thus the lower bound also applies when all capacities must be nonnegative in a specified parameter domain. A cut wins at $p$ if it is the unique minimizer of $C_p$.

**Theorem 1.** Suppose $n\ge1024$ and every cut wins at some point. Put $b=\lfloor n/64\rfloor$. Then

$$
 \#\{(i,j):i\ne j,\ w_{ij}\ge 2^b\}\ \ge\ 14b^2,
 \qquad \sum_{i\ne j}\ell(w_{ij})\ \ge\ 14b^2(b+1),
$$

where $\ell(0)=0$ and $\ell(t)=1+\lfloor\log_2 t\rfloor$ for positive integers $t$.

Allman, Lo and McCormick [ALM] constructed networks with every cut winning and asked about polynomial precision. Klimm, Lippke and Warode [KLW, Theorem 3.10] gave a construction with $O(n\log n)$ bits per datum. A linear-bit construction [Linear] gives an $O(n^3)$ upper bound on the sum in Theorem 1. The lower bound therefore has the right order for writing the capacities separately. It is not a lower bound on the length of a program generating the entries.

Counting distinct sums of source slopes can force a large source coefficient when those coefficients are integers. It says nothing about the internal capacities. Here the only integers are on internal arcs: making all the terminal data arbitrarily precise does not remove the cubic cost.

## Distinguishing witnesses by marginal values

Let $F$ be any real-valued submodular function on subsets of $V$, so that

$$
 F(S\cup T)+F(S\cap T)\le F(S)+F(T).
$$

Write $P_i(p)=a_i(x+r_i y)$ with $a_i>0$, and put $P_A(p)=\sum_{i\in A}P_i(p)$. A witness for $S$ makes $S$ the unique minimizer of $F(A)-P_A(p)$. For $i\notin T$ write $\Delta_i(T)=F(T\cup\{i\})-F(T)$.

**Lemma 2.** If $p,q$ witness $S,T$ respectively and $A=S\setminus T$ is nonempty, then

$$
 P_A(q)<F(S\cup T)-F(T)<P_A(p).
$$

*Proof.* Compare $T$ with $S\cup T$ at $q$ for the first inequality. Compare $S$ with $S\cap T$ at $p$ for $P_A(p)>F(S)-F(S\cap T)$, and use submodularity.
∎

**Theorem 3.** Suppose every subset has a witness. Let $L\subseteq V$ have at least $4k$ elements. For each $i\in L$ let $D_i$ be any finite set containing all $\Delta_i(T)$ for $i\notin T$. Then

$$
 2^k\le\left(1+\sum_{i\in L}|D_i|\right)^2.
$$

*Proof.* Order $L$ by nondecreasing $r_i$, breaking ties arbitrarily. Choose a subset by reading a binary word of length $k$. At each step reserve the two leftmost and two rightmost remaining vertices, include the left pair for zero or the right pair for one, and remove all four from consideration. Include no other vertices.

Take two different words. At the first differing bit, name their subsets $S,T$ so that $S$ took the left pair. Let $i,j$ be the extreme left and right vertices at that step. Then $i\in S\setminus T$, $j\in T\setminus S$, and

$$
 r_i\le r_l\le r_j\quad(l\in S\setminus T),\qquad
 (S\setminus T)\setminus\{i\}\ne\varnothing.
$$

The second left vertex ensures nonemptiness. Earlier choices cancel, and all later choices are inside the interval.

Let $p,q$ be witnesses for $S,T$. Suppose they agree on the truth of every comparison $P_l\le d$ for $l\in L$ and $d\in D_l$. Consider a third witness $z$ for

$$
 U=(S\cap T)\cup\{i,j\}.
$$

Since $U\setminus T=\{i\}$, Lemma 2 gives $P_i(q)<\Delta_i(T)<P_i(z)$. Agreement gives $P_i(p)\le\Delta_i(T)$. Similarly $U\setminus S=\{j\}$ gives $P_j(p)<P_j(z)$. Thus both endpoint prices rise strictly from $p$ to $z$. The change divided by $a_l$ is affine in $r_l$, so every price in $S\setminus U$ rises strictly. Yet Lemma 2 applied to $S,U$ gives $P_{S\setminus U}(z)<P_{S\setminus U}(p)$. This contradiction distinguishes the words.

Finally $m=\sum_{i\in L}|D_i|$ comparisons give at most $(m+1)^2$ answer patterns. Write them as $x\le h_j(y)$ with $h_j$ affine. Record a lowest line among those satisfying the comparison, or a null symbol if there is none. For a fixed recorded line $h_s$ the answers are precisely $h_s(y)\le h_j(y)$. Complement the comparisons whose truth can only change from true to false as $y$ increases. The resulting sets of true indices are nested, hence determined by their cardinalities, including at ties. There are at most $m+1$ choices for each record and its cardinality.
∎

## Counting large internal entries

Take $r_i=d_i/a_i$ and let $F(S)$ be the fixed part of the cut cost. Subtracting the common sum of source capacities gives $F(S)-P_S(p)$. The identity

$$
 F(S)=\sum_{i\in S}\left(c_i+\sum_j w_{ij}\right)-\sum_{i,j\in S}w_{ij}
$$

shows submodularity, since the indicator that both endpoints belong to $S$ is supermodular. In particular, for $i\notin T$,

$$
 \Delta_i(T)=c_i+\sum_j w_{ij}-w_{ii}-\sum_{j\in T}(w_{ij}+w_{ji}).
$$

The first three terms are independent of $T$.

*Proof of Theorem 1.* Put $H_i=\{j:w_{ij}\ge2^b\text{ or }w_{ji}\ge2^b\}$. In the final sum above, membership in $T$ on $H_i$ gives at most $2^{|H_i|}$ choices. All other terms together give a nonnegative integer at most $2n2^b$. Thus we may take

$$
 |D_i|\le 2^{|H_i|}(2n2^b+1).
$$

Let $L$ consist of vertices with $|H_i|\le b$. If $|L|\ge36b$, Theorem 3 with $k=9b$ gives

$$
 2^{9b}\le\big(1+n2^b(2n2^b+1)\big)^2\le 2^{8b+4}.
$$

Indeed $b\ge16$ and $n<64(b+1)\le 2^b$. This is impossible. Consequently more than $28b$ vertices have $|H_i|>b$. Even discarding a possible loop, each has at least $b$ other neighbors with a large arc in one direction. Each large directed arc accounts for at most two incidences. This proves the arc count, and each such entry needs at least $b+1$ bits.
∎

## Formal proof

The Lean theorem `CutTail.capacity_tail` starts with the directed cut cost and proves both inequalities of Theorem 1, using the binary length `Nat.size`. Theorem 3 is `CutTail.marginal_bound`. Neither statement assumes distinct slope ratios or general position of witnesses.

## References


**[ALM]** Maxwell Allman, Venus Lo and S. Thomas McCormick. *Complexity of source-sink monotone 2-parameter min cut*. Operations Research Letters 50, 84–90, 2022. [arXiv:2107.09743](https://arxiv.org/abs/2107.09743).

**[KLW]** Max Klimm, Paul Lippke and Philipp Warode. *The Complexity of Continuous Contract Design over Polymatroids*. [arXiv:2611.04934](https://arxiv.org/abs/2611.04934), 2026.

**[Linear]** *Linear-bit data for every cut to win in two-parameter minimum cut*. [Manuscript and Lean proofs](../linear-cut-data/).
