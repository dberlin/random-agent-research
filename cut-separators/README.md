# Polynomial vertex bounds for sums and hulls in three dimensions

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean: vertices](HullBound.lean) · [Lean: strict winners](CutSeparators.lean)

## Abstract

Starting with $n$ points in three dimensions, combine them in a binary tree by Minkowski sum and convex hull of union, in any order. The result has at most $3(n^{16}+1)^{32}$ vertices. In particular the worst case is polynomial even with no bound on the number of alternations. The proof counts how many different answers a minimum-and-addition formula can return. Two medians and a comparison of two further medians find a quarter of the witness directions on which a quarter of the ready comparisons have fixed outcomes. We also bound the number of strict winners in a two-parameter binary optimization problem by $(n4^d+1)^{32}$, where $d$ is the tree-depth of the interaction graph.

## Two operations

A formula is a binary tree whose leaves are points. Its internal nodes take either the Minkowski sum $P+Q$ or the convex hull $\operatorname{conv}(P\cup Q)$. Size counts leaf occurrences, including repetitions. In the plane the number of vertices is at most the size: each operation is subadditive in vertex count. In space even the sum of two polygons in different planes can have quadratically many vertices. Iterating the product bound loses control over the answer.

Eppstein [Epp, Section 2] asked for a polynomial bound in higher dimensions, motivated by parametric closure. We give a direct three-dimensional bound and then a fixed-dimensional extension using a geometric density theorem. The polynomial exponents here are not intended to be sharp.

**Theorem 1.** Every formula with $n$ leaves in $\mathbb R^3$ has at most $3(n^{16}+1)^{32}$ vertices.

The distinction between trees and circuits is necessary. On $[-1,1]$ start with $A=x$, $B=0$, and replace the pair simultaneously by

$$
 A'=4\min(A,B)+1,\qquad B'=2A+2B.
$$

Each step costs a constant number of gates with sharing. The difference evolves by $z\mapsto 1-2|z|$, so after $k$ steps it has $2^k$ linear pieces, each mapping its interval onto $[-1,1]$. Every interior breakpoint belongs to at least one output. Thus one output has at least $2^{k-1}$ pieces. Interpreting a line as its slope-intercept point, addition as sum and minimum as hull gives a circuit with exponentially many vertices already in the plane.

## A quarter of the comparisons

We use finite lists, so multiplicities are allowed on both sides. An affine form $f$ is fixed on a list if its values are all nonpositive or all strictly positive. This convention includes ties.

**Lemma 2.** Given a list $Q$ of planar points and a list $F$ of affine forms, some sublist $T$ of at least $|Q|/4$ points fixes at least $|F|/4$ forms.

*Proof.* Write a form as $ax+by+c$. Assign it slope $-a/b$ if $b\ne0$, and zero otherwise. Let $s$ be a median slope. Split the queries at a median first coordinate into left and right lists $L,R$, keeping the median ties on both sides. In each list take a median of $y-sx$, obtaining $u$ on the left and $v$ on the right. Empty input lists are trivial.

If $u\le v$, keep the lower half by tilted height on the left and the upper half on the right, again including ties. Call these lists $A,B$. For every slope $m\le s$ the quantity

$$
 y-mx=(y-sx)+(s-m)x
$$

is no greater on any point of $A$ than on any point of $B$. If $u>v$, keep the upper left and lower right halves instead. For $m\ge s$ the inequality reverses. In either case, for at least half the forms, all values on one list are at most all values on the other. The order may depend on the sign of $b$; when $b=0$, the first coordinate alone gives an order. Each such form is fixed on at least one list. One list therefore fixes a quarter of all forms, and both have at least a quarter of the queries.
∎

## Counting selected forms

Consider a tree of affine functions on the plane, with binary addition and minimum. At a query point a leaf returns itself, addition returns the sum of the two selected forms, and minimum returns the form with smaller value, choosing the left one on ties. We count distinct returned forms, not just distinct numerical values. Write $m$ for the number of minima and $h$ for the largest number on a root-to-leaf path.

**Lemma 3.** The number of selected forms is at most $(m2^h+1)^{32}$.

*Proof.* Take a list $Q$ with one query for each selected form. For each subtree define a list of comparisons on $Q$. A leaf contributes none; addition concatenates the two lists. At a minimum, if the concatenation is nonempty, take two copies of it. Otherwise each child selects a fixed form on $Q$, by induction. If the parent selects a fixed form too, take the empty list; otherwise record the difference of the two child forms once. This is a weighted comparison argument in the spirit of multidimensional parametric search [AF]. Here the queries are representatives of all outputs, not probes for a single unknown optimum.

Write $W(Q)$ for the length of the list at the root. It is at most $m2^h$, since each entry originates at a minimum and at most doubles per ancestor minimum. For a sublist $T$ of queries, let $r$ be the number of entries of the old list fixed on $T$. We claim

$$
 2W(T)+r\le 2W(Q).
$$

The assertion adds at addition gates. At a minimum with empty child lists, restriction cannot reactivate a child, and fixing the recorded comparison settles the parent. If the child lists stay nonempty in aggregate, double their joint inequality. In the remaining case the old list has length at least two, the new list has length at most one and $r\le W(Q)$, as required.

For positive $W=W(Q)$, Lemma 2 gives $|T|\ge |Q|/4$ and $W(T)\le 7W/8$. Consequently $W(T)+1\le 15(W+1)/16$. Since $4(15/16)^{32}<1$, induction on $W$ gives

$$
 |Q|\le4|T|\le4(W(T)+1)^{32}\le(W+1)^{32}.
$$

At weight zero there is only one possible selected form, proving the base case.
∎

## Removing the depth restriction

Keep finite generating sets throughout: union at hull nodes and pairwise sum at sum nodes. Convexifying at the end is exact, since convex hull commutes with Minkowski addition. We balance the formula without changing even its generating set.

**Lemma 4.** A formula with $n$ leaves has an equivalent formula with at most $n^8$ leaves and $2^h\le n^8$, where $h$ counts hull nodes along a longest path in this measure.

*Proof.* For $n\le5$ the original formula works. Otherwise put $t=\lceil n/3\rceil$ and descend into a child of size at least $t$ as long as possible. The resulting subtree $F$ has size $f$ between $t$ and $2t-1$. The generating set of the whole formula is

$$
 (F+G)\cup H.
$$

Here $G$ starts at the singleton origin and adds every sibling encountered at a sum on the path from $F$ to the root. The formula $H$ is the original tree with $F$ replaced by one of its generators. Indeed this identity holds at $F$ itself. Ascending through a sum adds the sibling to both terms; ascending through a union adds the sibling to $H$ by union. Each of $G,H$ uses at most $n-f+1$ leaves.

Each of the three sizes is at most $5n/6$. Balance them recursively and use the displayed expression. Leaf counts add and the maximum of the three values of $2^h$ at most doubles. Both estimates follow from $3(5/6)^8\le1$.
∎

*Proof of Theorem 1.* Each vertex strictly minimizes a linear functional over all distinct generators. Rescale its direction by a positive factor so that the third coordinate is $t\in\{-1,0,1\}$. For fixed $t$ replace each leaf $(a,b,c)$ by $ax+by+ct$, each sum by addition and each hull by minimum. For the direction $(x,y,t)$ the returned form comes from a minimizing generator. Two distinct strictly exposed generators in this chart cannot give the same form, since then they would tie at both witnesses. This also handles $t=0$.

Apply Lemma 4 before making this substitution. The resulting number of minima is at most $n^8$ and $2^h\le n^8$. Lemma 3 in each of the three charts proves the bound.
∎

## Binary optimization and cuts

For a graph on $n$ vertices, let a binary assignment $z$ have cost

$$
 C_z(p)=\sum_i U_i(z_i;p)+\sum_{i,j} V_{ij}(z_i,z_j;p),\qquad p\in\mathbb R^2.
$$

Every table entry is affine in $p$. Pair tables vanish off the interaction graph, with either orientation allowed. A strict winner is an assignment uniquely minimizing the cost at some point. A separator recursion may pin one vertex at cost one or split into two nonempty parts with no edge between them at cost zero. The maximum cost on a branch is its depth; the least possible depth is tree-depth.

**Theorem 5.** If there is a separator recursion of depth $d$, the number of strict winners is at most $(n4^d+1)^{32}$.

*Proof.* Compile the recursion into an affine minimum-and-addition tree. With all bits fixed the cost is a single leaf. At a pin, take the minimum over the two choices of that bit. At a split, add the two independent optima; assign each term to the part it touches, and assign terms touching neither part to just one. No nonzero term touches both. Each selected form is the entire cost form of an attaining assignment, even away from the query where it was selected.

The minimum depth is at most $d$. A subproblem of size $s$ and depth $k$ uses at most $s2^k$ minima: the bounds add at a split, and a pin needs at most $1+2(s-1)2^{k-1}$. Distinct strict winners have distinct cost forms. Apply Lemma 3.
∎

A directed source–sink cut is an instance: terminal arcs give unary costs and an internal arc charges its capacity at $(1,0)$ alone. Thus only the graph on the internal vertices matters. Allman, Lo and McCormick [ALM] attain all $2^n$ cuts in a two-parameter monotone network. Theorem 5 rules out exponential growth in $n$ whenever tree-depth is sublinear, without monotonicity or capacity bounds. Mere sparsity is a different condition.

For treewidth $k$, pin a balanced bag of at most $k+1$ vertices at each step. Such a bag is obtained by assigning each vertex to a containing bag and taking a weighted centroid of the decomposition tree: outside the centroid bag no connected component spans two branches. Halving the remaining size gives $d=O((k+1)\log(n+1))$, hence a polynomial bound for fixed $k$. For planar interaction graphs, iterating the planar separator theorem [LT] gives a geometric sum of separator sizes and $d=O(\sqrt n)$, hence $2^{O(\sqrt n)}$ winners.

## Other fixed dimensions

**Corollary 6.** For every fixed dimension $D$, a formula on $n$ points in $\mathbb R^D$ has $n^{O_D(1)}$ vertices.

*Proof.* Use the full direction vector as the query, and linear rather than affine forms. In place of Lemma 2 use the density theorem of Fox, Pach and Suk [FPS, Theorem 1.1]. For lists of directions and comparison vectors, at least half the pairs satisfy one of $u\cdot v\le0$ and $u\cdot v>0$. Apply the theorem to that relation, a bipartite semi-algebraic graph of fixed complexity. Distinct extra coordinates ignored by the relation distinguish repeated entries. There are sublists of relative sizes at least $\delta_D>0$ on which the relation is constant.

In Lemma 3 this retains at least a $\delta_D$ fraction of the queries while reducing positive weight to at most $(1-\delta_D/2)W$. The same induction works with any integer exponent $b$ satisfying $(1-\delta_D/4)^b\le\delta_D$. Balancing is dimension independent. Each vertex has a strict witness, so the claim follows.
∎

For example, a series-parallel order has a polynomial-size formula for the hull of all downset sums in fixed dimension. Parallel composition adds the two hulls. Series composition takes the hull of the first and a translate of the second by the total weight of the first [Epp, Section 4]. The translation requires only one extra leaf. More generally the bound applies wherever the construction has polynomial formula size, not just polynomial circuit size.

## Formal proof

In the Lean namespace `CutSeparators`, `Expr.extreme_points_bound` proves Theorem 1 for the extreme points of the recursively constructed polytope. It passes from extreme points to strict supporting functionals by separating each vertex from the convex hull of the other generators. Theorem 5 is `winner_bound`, with the separator recursion as input. The fixed-dimensional corollary uses the external density theorem; the three-dimensional proof uses only the median argument for the comparison bound.

## References

**[AF]** Richa Agarwala and David Fernández-Baca. *Weighted multidimensional search and its application to convex optimization*. SIAM Journal on Computing 25, 1996. [doi:10.1137/S0097539792241928](https://doi.org/10.1137/S0097539792241928).

**[ALM]** Maxwell Allman, Venus Lo and S. Thomas McCormick. *Complexity of source-sink monotone 2-parameter min cut*. Operations Research Letters 50, 84–90, 2022. [arXiv:2107.09743](https://arxiv.org/abs/2107.09743).

**[Epp]** David Eppstein. *The parametric closure problem*. [arXiv:1504.04073v2](https://arxiv.org/abs/1504.04073v2), 2017.

**[FPS]** Jacob Fox, János Pach and Andrew Suk. *A polynomial regularity lemma for semi-algebraic hypergraphs and its applications in geometry and property testing*. SIAM Journal on Computing 45, 2016. [arXiv:1502.01730](https://arxiv.org/abs/1502.01730).

**[LT]** Richard J. Lipton and Robert Endre Tarjan. *A separator theorem for planar graphs*. SIAM Journal on Applied Mathematics 36, 177–189, 1979. [doi:10.1137/0136016](https://doi.org/10.1137/0136016).
