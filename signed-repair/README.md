# Reducing negative mass with fixed pair marginals

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean](SignedRepair.lean)

## Abstract

A signed table on binary strings is given explicitly. One row has weight $-1$ before normalization; every two-bit cell is positive and the first-order moment matrix is positive definite. We prove an NP-hard dichotomy: either an integral redistribution removes the negative weight, or no real redistribution preserving all pair marginals reduces it at all. The dichotomy persists when the error in each marginal is bounded by any fixed fraction less than one of the mass removed. At one, cancellation always suffices. We also give sharp bounds on the size of a single improving move and on the number of affine pieces of continuous repair maps.

## 1. Improvement without a prescribed gain

A table is a list of distinct strings $x\in\{0,1\}^n$ with nonzero rational weights $p_x$ summing to one. Absent rows have weight zero. Put

$$
 e(x)=(1,(x_i)_i,(x_ix_j)_{i<j}),\quad Ap=\sum_x p_x e(x),\quad
 \nu(p)=\sum_x\max\{-p_x,0\}.
$$

The vector $Ap$ records precisely the mass and all one- and two-bit marginals, since each two-bit cell is a linear combination of these entries. A repair is a nonnegative table with the same moments. An improvement is a table $q$ with $Aq=Ap$ and $\nu(q)<\nu(p)$. There is no prescribed gain, nor any restriction to the original support.

Signed extensions of marginal data occur in the study of negative probabilities [1]. Ordinary realizability asks for membership in a correlation polytope [2]. Caprara et al. [3] study, among other questions, bounds on the number of generators and scaled membership under a cone promise. Here the input supplies an almost nonnegative representation, and an output can retain nearly all its negative mass.

**Theorem 1.** Deciding whether a table admits an improvement is NP-complete. Hardness holds with polynomially bounded integral counts before normalization, just one count $-1$, strictly positive two-bit cells and a positive definite matrix $\sum_x p_x(1,x)(1,x)^\top$. In the yes case of the reduction there is a repair with integral counts; in the no case the given table minimizes negative mass even over the reals.

**Corollary 2.** There is a polynomial-time algorithm returning some explicit improvement whenever a one-negative table admits a repair if and only if $\mathrm P=\mathrm{NP}$. This holds even with the two positivity conditions of Theorem 1.

**Proof.** On reduction instances, run the algorithm and verify the answer, rejecting invalid output. For the converse, write each weight as a difference of nonnegative variables and minimize the sum of the negative parts subject to the moment equations. There is an optimal basic solution with at most $1+n+\binom n2$ nonzero variables. Clearing the input denominators and applying the determinant bound to a nonsingular submatrix gives polynomial bit length. This proves NP membership as well. If $\mathrm P=\mathrm{NP}$, prefix queries on the bounded certificate recover a repair whenever one exists. $\square$

## 2. The tight rows

Given a graph and $K\ge2$, ask if there is a clique of size at least $K+1$. We may assume $K$ is at most the original order. Add a disjoint $K$-clique $D$ and an isolated vertex $s$. For each nonedge extend its endpoints greedily to a maximal independent set. Use the distinct sets $A$ as helpers $H_A$. All contain $s$. Ordinary items are graph vertices of weight one; helpers weigh $K-1$. Charge one for each ordinary nonedge and for $H_A,i$ with $i\notin A$, and $K-1$ for two helpers. All other pairs are free.

For an item set $S$ let $W(S)$ and $Q(S)$ be total weight and pair charge, with totals $T,Q$ on all items. Include two control bits $a,b$ in the $n$ bits and put

$$
 h=(1-a-b)W(S)+Kab+Q(S),\qquad M=T+Q.
$$

The row $z$ with controls $00$ and all items gives $h(z)=M$, the maximum since $T>K$. Negative rows require $11$ and score $W(S)-Q(S)>K$. With $t\ge1$ helpers their own score is $(K-1)(t-\binom t2)\le K-1$; ordinary items outside the intersection each pay at least one, and $u$ inside contribute at most $u-\binom u2\le1$. Without helpers, deleting an endpoint of a nonedge never lowers the score. Thus any negative row yields a clique of size at least $K+1$, and such a clique of exactly that size gives a row $y$ with $h(y)=-1$.

We use the tight-row basis of the companion paper [4]. We give its construction and a quantitative bound here. List the following rows $Z$:
1. Empty $00,01,10$, each singleton at $01,10$, and each free pair at $01$.
2. In layer $11$, each $H_A,s$; for each $i\ne s$ one $H_A,i$ with $i\in A$; and $D$.
3. Still at $11$, one $H_A,i,j$ for each nonedge $ij$ inside a chosen $A$; one $H_A,i,j$ for each $i\notin A$ with a neighbor $j\in A$; and $H_A,H_B,s$ for every helper pair.

Maximality gives the required neighbors. Every row has $h=0$.

**Lemma 3.** If $u\cdot h=0$, then $u=\sum_{r\in Z}\alpha_r e(r)$ with $|\alpha_r|\le 200n^4\|u\|_\infty$. Integral $u$ gives integral coefficients. Here $h$ also denotes the coefficient vector.

**Proof.** For each $r$ solve for a quadratic $f$ taking value one on $r$, zero on the other listed rows, with linear coefficient $l_s=0$. We bound the coefficients for any prescribed evaluations of absolute value at most one. The constant is bounded by one and each control coefficient by two. Each control-item coefficient is $-l_i$ plus an error at most two by subtracting the empty row. Each free-pair coefficient has magnitude at most four by a second difference.

Writing $c$ for the $ab$ coefficient, on a listed $11$ row with $k$ items we therefore have

$$
 \left|c-\sum_{i\in S} l_i+\sum_{ij\text{ charged in }S}p_{ij}\right|
 \le 6+4k+4\binom k2,
$$

where $p_{ij}$ are the remaining pair coefficients. Hub rows determine $c-l_{H_A}$ within $18$ of zero, and the other member rows give $|l_i|\le36$ for ordinary items. The clique row determines $c$ with $|c|\le 6+40K+4\binom K2$. This fixes each helper coefficient. Each final triple has just one charged pair, so it determines that coefficient. These bounds give magnitude at most $200n^2$ for every coefficient, using $n\ge K+3$. Every step solves with unit pivot. The same elimination works for arbitrary prescribed $l_s$; the extra unit row at $s$ thus completes an integral basis. The coefficient of that extra row for $u$ is $u\cdot h=0$. Each other coefficient is $u\cdot f$ for its corresponding system, giving the stated bound. $\square$

## 3. The gap and the drift threshold

Work in unnormalized units. Take $C=1000n^4(1+M)$ and

$$
 p=C\sum_{r\in Z}\delta_r-\delta_z.
$$

Divide by $C|Z|-1$ when probabilities are required. Each pair realizes all four patterns on $Z$: empties and singletons handle the control layers and the sparse item patterns, and every item pair occurs together either as a free pair or in a charged triple. The control pair uses $D$ for $11$. Hence every cell remains positive. For an affine function $f$,

$$
 f(z)=f(00,\varnothing)+\sum_i\big(f(01,\{i\})-f(01,\varnothing)\big).
$$

Cauchy–Schwarz bounds its square by $(1+2n)n\sum_{r\in Z}f(r)^2$. The listed empties and singletons span the affine coordinates. Since $C>(1+2n)n$, this proves strict positive definiteness.

**Proof of Theorem 1.** If no larger clique exists, $0\le h\le M$. Any representation $q$ of the same moments satisfies

$$
 -M=\sum_x q_xh(x)\ge -M\nu(q).
$$

Conversely, for $h(y)=-1$ apply the lemma to $u=e(z)+Me(y)$. Then $\sum_{r\in Z}(C-\alpha_r)\delta_r+M\delta_y$ is a nonnegative integral repair. In fact any strict improvement has a positive-weight row with $h<0$, since otherwise the same displayed bound applies. This also gives witness recovery directly from an explicit improvement. $\square$

**Theorem 4.** On a no instance the least maximum error per unit of negative mass removed is

$$
 \frac{M}{Q+3T+K}\quad\text{for raw nonconstant moments},\qquad
 \frac{M}{Q+2T+K}\quad\text{for individual two-bit cells}.
$$

Both values hold for any prescribed removal between zero (excluded) and one, with mass fixed. The second value is attainable without changing singletons.

**Proof.** Removing $\Delta$ increases the evaluation of $h$ by at least $M\Delta$. Scale changes to unit maximum error and write $d_i,t_{ij}$ for changes in singletons and joint ones. The raw maximum is the sum of absolute coefficients $Q+3T+K$. It is attained by $d_i=1$ for items, $d_a=d_b=0$, $t_{ij}=1$ for item pairs, $t_{ab}=1$ and $t_{ia}=t_{ib}=-1$. For cell error the bounds $|t_{ia}|,|d_i-t_{ia}|\le1$ and their analogues for $b$ imply $d_i-t_{ia}-t_{ib}\le2-|d_i|$. This gives the second denominator, attained by the same pair changes with all singleton changes zero.

For either direction $v$ with mass coordinate zero and denominator $B=h\cdot v$, apply the lemma to $e(z)-(M/B)v$. The coefficients sum to one and are bounded by $C$. Using weights $C-\alpha_r$ on $Z$ gives a full repair of the negative weight with exactly the asserted drift. Interpolation with $p$ gives every smaller gain. $\square$

**Corollary 5.** For any fixed $0\le c<1$, allowing error at most $c\Delta$ in each raw moment, each pair cell or each pair marginal in total variation still leaves the improvement problem NP-hard. At $c=1$ there is a polynomial-time full removal for any signed probability table.

**Proof.** Pad with $r$ disjoint $K$-cliques instead of one. If there are $p'$ helpers and the original order is $v$, then $T=v+rK+1+p'(K-1)$ and $Q\ge\binom r2K^2+(K-1)\binom{p'}2$. Taking $r$ a sufficiently large constant multiple of $v+1$ makes the raw ratio exceed $c$, uniformly in $p'$. Both other error bounds control every raw coordinate. At one, erase the negative entries and remove the same mass from positive entries. Every test with values in $[0,1]$ changes by at most the mass erased. $\square$

## 4. The support of one improving move

**Theorem 6.** For $n\ge3$, the smallest universal bound on the number of changed rows in one strict improvement of a repairable one-negative table is $2+n+\binom n2$.

**Proof.** Write $D=1+n+\binom n2$. A direction from the table to a repair lies in $\ker A$ and is positive at the negative row. Fix that coordinate to one by rescaling, keep the coordinate signs, and set its zero entries to zero. A basic feasible solution to these equations with sign constraints has support at most $D+1$. A sufficiently small step along it introduces no new negative entries and strictly improves the table.

For sharpness, before normalization take count $C>\binom{n-1}2$ at the empty set and each pair, and $-1$ at the full set. Add one at the full set, subtract one at each pair, add $n-2$ at each singleton and subtract $\binom{n-1}2$ at the empty set. Direct counting preserves every moment and repairs the table.

In any improving change let $t>0$ be the increment at the full set. Total debits outside the original support are strictly less than $t$. The moment $x_ix_j$ forces a debit at its own pair. With $k=\sum_i x_i$, the test $x_i(k-2)$ vanishes on the original positive support, has maximum $n-2$ at the full set and is negative only at singleton $i$. Hence that singleton must be credited. Finally $(k-1)(k-2)/2$ is nonnegative, zero on pairs and maximal at the full set. Its conservation forces a debit at the empty set. These changes total $D+1$. $\square$

## 5. Continuous repair maps

Consider all real tables of mass one with at most one negative entry and realizable moments, in the coordinates indexed by all $2^n$ strings. A retraction $R$ returns a repair and fixes every probability table. Say it uses $L$ affine formulas if at each input the result agrees with one of $L$ fixed affine maps. The sets where each is used need not form a prescribed partition.

**Theorem 7.** Among continuous retractions the minimum number of affine formulas is $2^{\Theta(n^3)}$. The lower bound holds even when the only permitted negative location is fixed.

**Proof.** Split the bits into a prefix of length $k=\lfloor 2n/3\rfloor\ge3$ and a tail of length $l=n-k$. For every prefix pair $ij$, choose a donor with precisely these two prefix bits set and an arbitrary tail. Complete the donor set by all rows with empty prefix and tail weight at most two, and all with singleton prefix and tail weight at most one. The resulting set $S$ is a basis: the prefix-pair coordinates determine the donor coefficients, then mixed coordinates and prefix singletons determine the singleton-prefix coefficients, and the remaining system is triangular on the tail.

Let $p_S$ be uniform on $S$ and $z$ have all prefix bits and no tail bits set. Along $p_S+t(\delta_{\varnothing}-\delta_z)$, sufficiently small positive $t$ is repairable: invert the basis, whose initial coefficients are strictly positive. Some one formula recurs along a sequence tending to zero. By continuity it gives $p_S$ at the endpoint. Its slope in this common direction must be at most $-1$ at every donor: the total for that prefix pair falls by $t$, and every other contributor begins at zero. A formula recurring for a different donor choice must have nonnegative slope at the missing donor. Thus at least $2^{l\binom k2}$ formulas are necessary. These paths require only ordinary basis inversion to repair.

For the upper bound take positive costs $c_x,d_x$ and maximize

$$
 c\cdot r-d\cdot u,\qquad 0\le r\le p_+,\quad u\ge0,\quad A(r+u)=Ap,
$$

where $p_+$ is the coordinatewise positive part. Return $r+u$. Feasibility follows from realizability and the mass equation gives compactness. If $p\ge0$, taking $r=p,u=0$ is uniquely optimal.

The dual minimizes $\lambda\cdot Ap+\sum_x(p_x)_+\max\{c_x-e(x)\cdot\lambda,0\}$ subject to $e(x)\cdot\lambda\ge-d_x$. Subdivide by $e(x)\cdot\lambda=c_x$. Every closed cell is pointed since the normals span; a minimum occurs at a vertex. Choose costs outside the finite union of proper hyperplanes making a dependent set of ties consistent. Each vertex then has exactly $D=1+n+\binom n2$ independent ties. By complementary slackness, away from ties $r_x$ is zero or its cap according to the reduced cost, and $u_x$ is zero. The $D$ remaining variables are determined by the moment equations. This proves uniqueness even at zero caps. Each vertex gives one affine formula per closed input sign region, applicable on the closed subset where its solution is feasible, since complementarity then proves optimality. The formulas agree on overlaps by uniqueness, giving continuity. There are at most $(1+2^n)\binom{2^{n+1}}D$ formulas, as required. $\square$

This count concerns affine maps in table coordinates, not the time needed to select a formula or the size of a circuit on a sparse binary encoding.

## 6. Formalization

`SignedRepair.lean` proves the signed expectation bound, extraction of a positive row of negative score, the drift inequality for a bounded statistic, simultaneous correction from a row certificate and the affine square estimate. The graph construction, bounds on inverse coefficients, complexity classification and the support and retraction theorems are mathematical arguments above.

## References
1. S. Abramsky and A. Brandenburger. [*An operational interpretation of negative probabilities and no-signalling models*](https://arxiv.org/abs/1401.2561). 2014.
2. I. Pitowsky. [*Correlation polytopes: their geometry and complexity*](https://doi.org/10.1007/BF01594946). Mathematical Programming 50 (1991), 395–414.
3. A. Caprara, F. Furini, C. Gentile, L. Liberti and A. Lodi. [*Hardness of some optimization problems over correlation polyhedra*](https://arxiv.org/abs/2605.02896). arXiv:2605.02896.
4. *Recognizing facets of correlation and cut polytopes*. Companion paper, Section 3.
