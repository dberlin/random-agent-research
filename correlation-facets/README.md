# Recognizing facets of correlation and cut polytopes

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean](CorrelationFacets.lean)

## Abstract

Recognizing facets of the correlation polytope and of the complete-graph cut polytope is $\mathrm{DP}$-complete under polynomial many-one reductions. In correlation coordinates at most six coefficient values suffice, including zero. The reduction maps a graph and an integer $K$ to a quadratic inequality which is valid precisely when the clique number is at most $K$ and defines a facet precisely at equality. Given a $K$-clique, one can list tight rows forming an integral basis of the kernel of the normal, whether or not the inequality is valid.

## 1. Recognition and tight rows

Write $d=n+\binom n2$ and

$$
 e(x)=(1,(x_i)_i,(x_ix_j)_{i<j}),\qquad x\in\{0,1\}^n.
$$

Dropping the first coordinate and taking the convex hull gives $\mathrm{COR}(n)$. Its dimension is $d$: the rows of weight at most two form a triangular matrix with diagonal one when subsets are ordered by size. We identify an affine inequality with a multilinear polynomial $h$ of degree at most two, written $h\ge0$. If $h$ is nonzero and valid, it defines a facet exactly when the rows $e(x)$ with $h(x)=0$ have rank $d$.

Pitowsky [1] studied membership and raised the question of deciding whether an inequality gives a facet. Membership supplies a point, not a proposed supporting hyperplane. Papadimitriou and Yannakakis [2] introduced $\mathrm{DP}$ and treated clique facets; Chen and Zhu [3] proved completeness for knapsack facets. Here the polytope is specified by its order alone. All coefficients are given explicitly as binary rationals.

**Theorem 1.** Facet recognition for $\mathrm{COR}(n)$ is $\mathrm{DP}$-complete, even on integral inputs whose coefficients belong to
$\{0,1,-1,K-1,1-K,K\}$ for one input-dependent integer $K\ge 2$. Facet recognition for $\mathrm{CUT}(n+1)$ is also $\mathrm{DP}$-complete.

For membership in $\mathrm{DP}$, a violating row certifies invalidity, and $d$ independent tight rows certify rank at least $d$. Reject the zero polynomial. Exact rank is computable in polynomial time. The rest of the proof constructs the reduction.

## 2. A quadratic inequality

Let $G$ be a nonempty simple graph with an isolated vertex $s$ and at least two vertices. One may append such a vertex to any nonempty graph without changing its clique number. For each nonedge of distinct vertices, extend its endpoints greedily to a maximal independent set. Keep the distinct sets in a family $\mathcal A$. Every member contains $s$ and every vertex belongs to a member. Write $H_A$ for the helper item associated with $A$. The ordinary items are the vertices of $G$.

Give ordinary items weight one and helpers weight $K-1$. Charge one for an ordinary nonedge, one for a pair $H_A,i$ with $i\notin A$, and $K-1$ for two distinct helpers. All other pairs are free. For the selected items $S$ let $W(S)$ be their total weight and $Q(S)$ their total pair charge. With two additional bits $a,b$ put

$$
 h_K(a,b,S)=(1-a-b)W(S)+Kab+Q(S).
$$

There are polynomially many coordinates and all coefficients are in the displayed set.

**Lemma 2.** For any integer $K\ge1$, the inequality is valid if and only if $\omega(G)\le K$.

**Proof.** Only the layer $a=b=1$ can be negative. Its score $W-Q$ must be at most $K$. Without helpers, delete an endpoint of an induced nonedge until none remain. Each deletion loses one unit of weight and saves at least one unit of charge. Thus the maximum score without helpers is $\omega(G)$.

With $t\ge1$ helpers selected, their contribution is $(K-1)(t-\binom t2)\le K-1$. Every ordinary item outside the intersection of their sets incurs at least one charge. The $u$ selected items inside lie in an independent set, hence contribute at most $u-\binom u2\le1$. This proves the bound. $\square$

## 3. An integral basis at equality

Fix a clique $D$ of size $K$. The following list $Z$ uses a control word followed by the selected items. Choose one indicated witness whenever a choice is offered.

1. Use $00,01,10$ with no items; use $01$ and $10$ with each singleton. Use $01$ with each free pair.
2. In layer $11$, take $H_A,s$ for each helper. For each $i\ne s$ take $H_A,i$ for one $A$ containing $i$. Also take $D$ without helpers.
3. For each ordinary nonedge $ij$, take $H_A,i,j$ with $i,j\in A$. For each $i\notin A$, take $H_A,i,j$ with $j\in A$ adjacent to $i$; maximality gives such a $j$. For each pair of helpers take $H_A,H_B,s$.

Each row is tight by direct substitution. In the last group each row contains exactly one charged pair. With $v$ items the three group sizes sum to $3+2v+v+\binom v2=d$.

**Lemma 3.** The matrix with rows $e(x)$ for $x\in Z$, followed by the unit row on the linear coordinate of $s$, is unimodular. In particular the tight rows in $Z$ are an integral basis of $\{u\in\mathbb Z^{d+1}:u\cdot h_K=0\}$, where $h_K$ denotes its coefficient vector.

**Proof.** Solve for an arbitrary quadratic $f$ from the indicated evaluations and the prescribed coefficient $l_s$. The first three evaluations give its constant term and the two control coefficients. If $l_i$ denotes an item coefficient, each mixed control singleton solves for its control-item coefficient as $-l_i$ plus known terms. Free-pair evaluations then give every free-pair coefficient. After subtraction of known terms the expression on layer $11$ is

$$
 c-\sum_{i\in S}l_i+\sum_{ij\text{ charged in }S}p_{ij},
$$

where $c$ is the coefficient of $ab$. The hub rows give $c-l_{H_A}$ from $l_s$. The other helper-member rows give every remaining ordinary $l_i$. The clique row gives $c$, hence all helper coefficients. Finally each remaining row solves for its sole charged coefficient. No division is used. Thus every integral right hand side has a unique integral solution. The last row evaluates to one on $h_K$ and the others to zero, proving the kernel assertion. $\square$

**Proof of Theorem 1.** When $\omega(G)=K$, validity and the basis lemma give a facet. If $\omega(G)<K$, then $h_K$ is the average of the two valid polynomials $h_{K-1}$ and $h_{K+1}$. These are independent, by their ordinary linear coefficients and their $ab$ coefficients. Both vanish at every tight row of the average, ruling out a facet. If $\omega(G)>K$ the inequality is invalid.

Reduce from the $\mathrm{DP}$-complete ordered pair problem SAT–UNSAT [2]. For a CNF formula $F$ with $m\ge2$ clauses, take the graph of literal occurrences with edges between consistent occurrences from different clauses. Add a disjoint $(m-1)$-clique. The clique number is $m-1+[F\text{ satisfiable}]$. Tautological clauses allow padding. For $F,G'$ with $m,r$ clauses, join two copies of the first graph and one of the second, adding every edge between copies. Append the isolated vertex. The clique number is

$$
 2(m-1)+(r-1)+2[F\text{ satisfiable}]+[G'\text{ satisfiable}].
$$

Taking $K=2(m-1)+(r-1)+2$ tests exactly the required ordered pair.

For the cut polytope fix vertex $0$ outside the chosen side. Put $y_{0i}=x_i$ and $y_{ij}=x_i+x_j-2x_ix_j$. This bijection of vertices extends to a linear isomorphism, with $x_ix_j=(y_{0i}+y_{0j}-y_{ij})/2$ in the inverse coordinate map. It preserves facets and has polynomial encoding cost in either direction. $\square$

## 4. Formalization

`CorrelationFacets.lean` proves the helper score estimate from the two charge counts, the mixed-layer subtraction, the rigidity of the reduced equations over an arbitrary abelian group, and the arithmetic of the ordered pair test. The selection of graph witnesses, the integral basis argument for arbitrary right hand sides and the complexity reductions are given above.

## References
1. I. Pitowsky. [*Correlation polytopes: their geometry and complexity*](https://doi.org/10.1007/BF01594946). Mathematical Programming 50 (1991), 395–414.
2. C. H. Papadimitriou and M. Yannakakis. [*The complexity of facets (and some facets of complexity)*](https://doi.org/10.1145/800070.802199). STOC 1982, 255–260.
3. R. Chen and H. Zhu. [*The complexity of recognizing facets for the knapsack polytope*](https://arxiv.org/abs/2211.03311). arXiv:2211.03311.
