# How many bits must interact to put a cube in convex position?

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean](CubeInteractions.lean)

## Abstract

A map of the Boolean cube into $\mathbb R^d$ puts two bits in interaction if changing one can change the vector increment from the other. Suppose that each of the $2^p$ inputs must uniquely minimize some linear functional of the image. For $p>d\ge3$, the fewest interactions are obtained by dividing the bits as evenly as possible among $d-1$ blocks and interacting precisely the pairs within each block. This is optimal even against maps of unrestricted degree. The lower bound uses just three of the four settings of a potentially interacting pair. The upper bound needs only one nonlinear output coordinate.

## The extremal problem

Write a binary word as the subset $X$ of its one positions in a set $I$ of $p$ labels. A map $F:2^I\to\mathbb R^d$ is *exposed* if, for each $X$, there is a linear functional $L_X$ satisfying

$$
 L_X F(X)<L_X F(Y)\qquad(Y\ne X).
$$

In particular two inputs cannot have the same image. This condition arises when the measurement of a pure input must distinguish it even from distributions on other inputs: applying $L_X$ rules out any such distribution with mean $F(X)$. Conversely, separation from the convex hull of the other finitely many images gives the functional.

Write $X+i=X\cup\{i\}$. Distinct $i,j$ interact if, for some $X$ disjoint from $\{i,j\}$,

$$
 F(X+i+j)-F(X+j)\ne F(X+i)-F(X).
$$

The graph $G$ may record exactly these interactions or any superset. We count unordered edges. For a scalar function this is the usual test for joint appearance in its multilinear representation; see Boros and Hammer [1] for the pseudo-Boolean setting. For a vector function one takes the union over the output coordinates. An arbitrary function on a block of bits may cost many interactions even if it is easy to compute. The cost here is not circuit size.

**Theorem 1.**
Let $p>d\ge3$, put $r=d-1$, and write $p=rt+m$ with $0\le m<r$. The least possible number of interactions in an exposed map is

$$
 (r-m)\binom t2+m\binom{t+1}2=tp-r\binom{t+1}2.
$$

For example, ten bits mapped to four real coordinates require twelve interacting pairs: six in a block of four and three in each of two blocks of three. An affine map on any independent set of bits forces its size to be at most $d$. This observation alone would suggest four blocks rather than three. What rules out that saving is a restriction on sets that are one edge away from independent.

## A triangle and independent bits

Minkowski sums provide a useful comparison. For disjoint noninteracting groups, choosing a label from each group gives a sum of vectors, up to a common translation. All choices must be exposed. General obstructions to attaining the product of the vertex counts include Sanyal's theorem [3], whose hypothesis of at least $d+1$ vertices per summand does not cover the segment factors here. The following elementary argument treats precisely the small factors needed in this problem.

**Lemma 2.**
If $s+2$ bits induce at most one edge, then $s+2\le d$.

*Proof.*
Choose two bits containing the only possible edge and allow the three settings $00,10,01$. Fix all bits outside the chosen $s+2$ to zero. Each remaining bit $i$ has a constant vector increment $v_i$ on this restriction: remove the other one positions successively, using the vanishing mixed differences. After a translation the images have the form

$$
 z+\sum_{i\in X}v_i,\qquad z\in\{0,A,B\},\quad X\subseteq [s].
$$

All labels are exposed, so the three choices of $z$ are distinct. Suppose there is a nontrivial dependence

$$
 \alpha_0\,0+\alpha_1 A+\alpha_2 B+\sum_i c_i v_i=0,
 \qquad \alpha_0+\alpha_1+\alpha_2=0.
$$

The extra coefficient $\alpha_0$ is free to enforce the second equation. Negate the relation if necessary so at most one $\alpha$ is negative. Choose that point as $z$, or any point if all three coefficients vanish. Take $X=\{i:c_i<0\}$ and a functional exposing $(z,X)$ as minimum. Each nonzero $c_i$ gives $c_i L(v_i)>0$ by comparing with the flip of $i$. The contribution of the three points is a nonnegative combination of strict increases away from $z$, positive unless all three coefficients vanish. This contradicts the dependence. Thus $A,B,v_1,\ldots,v_s$ are independent.
∎

## Counting the edges

By Lemma 2, the complement contains no $K_{d+1}$ minus an edge. The required extremal count is the one-edge case of Dirac's extension of Turán's theorem [2, Theorem 3]. We give the counting argument as well, including its small-order exception.

For an induced graph of order $u$ with $e$ edges we claim, for all integers $k\ge0$,

$$
 2e\ge 2ku-rk(k+1),
\tag{1}
$$

except possibly when $k=1$ and the graph is an independent set of size $r+1$. The case $k=0$ is immediate. For $k\ge1$ remove a maximum independent set of size $s$, leaving $v=u-s$ vertices. By the lemma $s\le r+1$. If $s\le r$, each remaining vertex has a neighbor in the removed set. Induction at $k-1$ on the remaining graph, which cannot be exceptional, gives

$$
 2e\ge 2v+2(k-1)v-r(k-1)k\ge 2ku-rk(k+1).
$$

If $s=r+1$, each remaining vertex has at least two neighbors in the set by Lemma 2. Hence $2e\ge4v$. For $v\le k$ and $k\ge2$ this suffices, since

$$
 4v-2k(v+r+1)+rk(k+1)=rk(k-1)-2k-2(k-2)v\ge0.
$$

For $k=1$ it suffices if $v\ge1$, leaving just the stated exception. If $v>k$, apply induction at $k-1$ and add $4v$; this exceeds the required bound by $2(v-k)$. Even in the exceptional induction case the loss is only two, covered by this surplus. This proves (1). Taking $u=p$ and $k=t$ proves the lower bound.

## A matching lift

Partition the bits into $r$ blocks $B_j$ of the indicated balanced sizes. Give the bits distinct powers of two $w_i$, and set

$$
 a_j(X)=\sum_{i\in X\cap B_j}w_i,\qquad F(X)=\big(a(X),\|a(X)\|^2\big).
$$

The vector $a(X)$ determines $X$ by uniqueness of binary expansion. For the functional $(z,h)\mapsto h-2a(X)\cdot z$ the increase from $X$ to $Y$ is exactly $\|a(Y)-a(X)\|^2$. No cross-block pair interacts, and the final coordinate has mixed difference $2w_iw_j$ for any pair in a common block. This proves Theorem 1.

## Formal statement

 In `CubeInteractions.lean`, `threshold` characterizes every feasible budget $b$ of ordered incidences by $2tp\le b+rt(t+1)$. A budget graph is allowed to overestimate the interactions. Taking the actual interaction graph gives the same minimum. The proof includes the geometric obstruction, the finite graph inequality and the attaining map.

## References

1. E. Boros and P. L. Hammer. Pseudo-Boolean optimization. *Discrete Applied Mathematics* 123 (2002), 155--225. [doi:10.1016/S0166-218X(01)00341-9](https://doi.org/10.1016/S0166-218X(01)00341-9).
2. G. A. Dirac. Extensions of Turán's theorem on graphs. *Acta Mathematica Academiae Scientiarum Hungaricae* 14 (1963), 417--422. [doi:10.1007/BF01895726](https://doi.org/10.1007/BF01895726).
3. R. Sanyal. Topological obstructions for vertex numbers of Minkowski sums. [arXiv:math/0702717](https://arxiv.org/abs/math/0702717).

## Reproduction

Run `lake exe cache get` and `lake --wfail build` here to check the theorem and print its axioms. Run `tectonic main.tex` to produce `main.pdf`, distributed as [paper.pdf](paper.pdf).
