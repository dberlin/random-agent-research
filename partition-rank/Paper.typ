#set document(title: "Disjoint boxes and essential partition rank over every field", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Disjoint boxes and essential partition rank \
over every field]

Daniel Berlin \ 26 December 2026]

*Abstract.* Let $T$ be an order-$d$ array over any field. Suppose its restriction to every product of pairwise disjoint coordinate sets has partition rank at most $r$. Then its entries on tuples of distinct labels agree with a single array of partition rank at most $C_d r$. The constant depends only on the order, not on the field or the side lengths. More generally, one can prescribe the pairs of slots on which equality is forbidden by an arbitrary graph. This proves the case of #link("https://arxiv.org/html/2207.08030v3#S11.Thmtheorem7")[Karam’s Conjecture 11.7] in which all bipartitions are allowed. We neither treat all families of partitions nor obtain a nearly linear dependence of $C_d$ on $d$.#footnote[Expected sources: #link("https://github.com/dberlin/random-agent-research/tree/main/partition-rank")[github.com/dberlin/random-agent-research/partition-rank].]

The main issue is that the decompositions seen on different boxes can use different cuts and factors. A selector records the inequality on one edge. We remove that edge, construct a completion in one higher order, and recover the target on a diagonal. The diagonal of a low partition-rank array need not have low partition rank. The vanishing forced by the selector is what makes recovery possible.

A single random box detects high essential rank throughout a polynomial family, simultaneously over all field extensions. We first prove this over infinite fields and then pass to arbitrary fields using one indeterminate. The proof chooses a cut before solving any equations from a decomposition on that cut. A common rational parametrization then works on all compatible boxes. For a linear pencil, differentiating one rational completion produces common factors on the specified tuples.

Over finite fields we replace exact parametrization by a single subtraction whose error has small analytic rank on every admissible box. The comparison theorems of #link("https://arxiv.org/abs/2611.30721v2")[Chen and Ye] turn this into a contraction of the maximum box rank. We use those results only for the finite-field argument.

#let pr = math.op("PR")
#let rk = math.op("rank")
#let supp = math.op("supp")

= Completion and simultaneous sampling over infinite fields

Let $G$ be a simple graph on $[d]$, $d >= 2$. Slot $j$ has a finite set $Q_j$ of labels. A tuple $x$ is _valid_ if $x_i != x_j$ on every edge $i j$; a box $X = (X_j)_(j in [d])$, with $X_j subset.eq Q_j$, is _admissible_ if $X_i$ and $X_j$ are disjoint on every edge. We allow empty sides. Write $T[X]$ for the restriction of an array to the product of the sides. Over a field $F$, the partition rank $pr_F (T)$ is the least number of summands
$ A(x_I) B(x_(I^c)), quad emptyset != I subset.neq [d], $
needed to express $T$. The cut may differ from summand to summand. We set
$ E_(G,F)(T) = min_(B " agrees with " T " on valid tuples") pr_F (B). $
We call such a $B$ a completion. We may pad all axes to the same finite label universe by zero: a presentation extends by padding each factor, and restricts by restricting each factor. This preserves both the completion minimum and the maximum rank on admissible boxes. We also use the multilinear extension in any chosen slots: a vector there gives the corresponding linear combination of coordinate evaluations.

*Theorem (linear completion).* There is a constant $C_d$ such that for every infinite field $F$,
$ max_(X " admissible") pr_F (T[X]) <= E_(G,F)(T) <= C_d max_(X " admissible") pr_F (T[X]). $
The first inequality is restriction. For the complete graph these quantities are the disjoint and essential partition ranks in #link("https://arxiv.org/pdf/2207.08030v3#page=5")[Karam, Definition 1.5]. His Theorem 1.7 gives a qualitative implication for general partition families. For partition rank, #link("https://arxiv.org/pdf/2209.04932")[Gowers and Karam, Theorem 1.10] use this implication in the form of a threshold function. Our bound makes that threshold linear in the requested rank. The second inequality gives #link("https://arxiv.org/pdf/2207.08030v3#page=58")[Conjecture 11.7] over infinite fields for the family of *all bipartitions*, with lower-bound constant $1\/C_d$. In order four this means the three pair cuts together with all four singleton cuts, not the pair cuts alone. No bound on side lengths is imposed.

*Sampling rule.* For each edge and each label, independently assign the label to one of the two endpoints with equal probabilities. Keep a label in its original side if every incident edge assigned it to that side. The resulting box $X$ is admissible. On the complete graph one may instead assign each label independently to one uniform slot. Indeed, in the edge experiment on the padded universe at most one slot receives the label from all its incident edges. By symmetry, assigning an unused label to a uniform slot gives the second experiment and only enlarges the sides.

*Theorem (simultaneous sampling).* Let $F$ be infinite and $b$ a nonnegative integer. Suppose the entries of $T(u)$ are polynomials over $F$ of total degree at most $b$ in $t$ scalar variables. There are $C,c>0$ depending only on $d,b$ such that, for $H >= C(t+1)$, except with probability at most $exp(-c H)$, the same sample satisfies
$ E_(G,K)(T(u)) >= H quad ==> quad pr_K (T(u)[X]) >= c E_(G,K)(T(u)) $
for every extension $K$ of $F$ and every $u in K^t$. Both ranks are taken over $K$; there is no assertion that either rank is unchanged by extension.

The difficulty is that a low-rank decomposition on a box need not make sense on another box. We first sample on one edge. We will have a uniform guarantee for a polynomial family of matrices *before* we use the sampled decomposition to choose a member of that family. To pass to several edges we keep one extra index, then recover the desired diagonal using a common rational parametrization on all remaining admissible boxes.

For comparison, #link("https://arxiv.org/pdf/2603.11038#page=2")[Moshkovitz and Zhu, Theorem 1.1] treats matrices of multilinear forms without the disjointness condition, using products that separate the two matrix indices. The geometric-to-partition rank comparison in #link("https://arxiv.org/pdf/2605.04859#page=4")[Chen and Ye, Theorem 1.8(b)] assumes a perfect infinite field. The infinite-field argument below does not use a rank comparison. The ordinary small-side restriction result for full partition rank in #link("https://arxiv.org/pdf/2612.35562#page=2")[Methawisal, Theorem 1.2] concerns a single tensor over a perfect field, not completion on prescribed tuples.

== A cut for a polynomial family of matrices

For a matrix $M$ with labelled rows and columns, let $delta(M)$ be the largest size of a nonsingular minor with disjoint row and column labels. Equivalently it is the largest rank of a restriction to disjoint sides. A fair cut assigns each label independently to the row or column side with equal probabilities.

*Lemma (first nonzero minors).* Suppose the entries of $M(v)$ are polynomials of total degree at most a nonnegative integer $D$ in $q$ variables over any field $L_0$. For an integer $N >= q+1$, put $L = 4096(D+1)N$. Except with probability at most $exp(-N)$, a fair cut $Y$ satisfies
$ delta(M(v)) >= L quad ==> quad rk(M(v)[Y]) >= L\/16 $
for all evaluations over all extensions of $L_0$.

_Proof._ In any ordered list of polynomials of degree at most $D L$, mark an index if it is the first nonvanishing index at some evaluation in some extension. The marked polynomials are linearly independent over $L_0$: in a nontrivial relation evaluate at a witness for the last index with nonzero coefficient. All earlier terms vanish and the last does not. Hence there are at most $B = binom(D L+q,q)$ marks. The evaluations need not lie in a common field.

Apply this observation to the ordered determinants of all disjoint $L$-minors. For each marked pair $I,J$ of row and column sets, expose only the choices on $J$. With failure probability at most $exp(-L\/16)$ at least $L\/4$ columns survive. Here and below, for the number $W$ of heads in $n$ fair independent tosses, Markov's inequality applied to $2^(-W)$ gives
$ Pr(W < n\/4) <= 2^(n\/4) (3\/4)^n <= exp(-n\/16). $
Take the first $L\/4$ survivors in a fixed order. At each evaluation witnessing $I,J$, these columns are independent on $I$. Order the subsets of $I$ of size $L\/4$ and use the same polynomial argument on the corresponding square minors of these columns. There are at most $B$ possible first nonsingular row sets. Given the exposed choices, all the coins on $I$ are still independent and fair because $I$ misses $J$. Each of the possible row sets retains at least $L\/16$ rows except with probability at most $exp(-L\/64)$. Surviving rows are independent on the chosen columns. This argument conditions separately for each marked pair, not on the union of their column sets.

The total failure probability is bounded by
$ B exp(-L\/16) + B^2 exp(-L\/64) <= 2 B^2 exp(-L\/64) <= exp(-N). $
Indeed $B <= binom(D L+N,N) <= [e(4096 D(D+1)+1)]^N$, so $ln B <= (10+2D)N$ by $ln(1+D) <= D$. This also covers $q=0$.

== Rational solutions and mixed coefficients

We use two elementary facts about infinite fields. A nonzero polynomial is nonzero at some ground-field point, by induction on the number of variables and the univariate root bound. Thus finitely many nonzero denominators can be avoided at once. Also, an identity of rational functions holds if it holds wherever a given nonzero product of denominators and auxiliary polynomials is nonzero: otherwise multiply that product by the numerator of the difference.

*Lemma (affine probes).* Over an infinite field $K$, consider at most $r$ equations, each saying that a scalar multilinear form on a nonempty subset of $k$ vector slots is zero. Let $a_j$ be a vector in slot $j$ and $U_j$ a matrix of the same height with $r$ columns, all their entries independent indeterminates over $K$. There are vectors $v_j in K(a,U)^r$ such that $z_j = a_j + U_j v_j$ solve the equations.

_Proof._ Group each equation by the last slot it uses. The group at $j$ reads $M_j (z_(<j)) z_j = 0$. Any solution through group $j-1$ extends to a solution by setting all remaining vectors to zero. Among all solutions over $K$ choose $z^ast$ maximizing, in lexicographic order starting with slot one, the tuple of ranks
$ m_j = rk M_j (z^ast_(<j)). $
The zero solution is available and only finitely many rank tuples occur. Choose row and column sets $I_j,P_j$ giving an invertible minor of size $m_j$. We have $sum_j m_j <= r$. Empty minors have determinant one.

Use the first $m_j$ columns $U'_j$ of $U_j$, putting all unused coordinates of $v_j$ equal to zero. Determine the active coordinates in increasing order by
$ R_j = M_j (z_(<j))[I_j,:], quad v'_j = -(R_j U'_j)^(-1) R_j a_j. $
At $a=z^ast$ and $U'_j$ equal to the coordinate injection on $P_j$, the formulas are regular and all $v'_j$ vanish, successively. Thus the domain where these inversions succeed is nonempty. At any ground-field point of this domain suppose the preceding equations have been solved with the chosen ranks. Extension by zeros shows that the next rank cannot exceed $m_j$, by lexicographic maximality. It cannot be smaller since $R_j U'_j$ is invertible. The selected rows therefore span, and solving them solves the whole group. Induction and the rational identity principle prove the assertion. The indeterminates may be shared by many systems; the solutions are allowed to differ.

*Lemma (mixed coefficient with corrections).* Let $W(y;z_1,dots,z_k)$ be an array evaluated multilinearly in the $z$ slots, with at least one further slot $y$ (possibly a tuple). Suppose
$ z_j (h) = z_j^0 + h_j + sum_(nu=1)^(n_j) w_(j nu) c_(j nu)(h), $
where the $w_(j nu)$ are fixed vectors, and the scalar rational functions $c_(j nu)$ are regular and zero at $h=0$. The $h_j$ may range over coordinate subspaces of their slots. Write $cal(C)_S$ for extraction of the coefficient of $product_(j in S) s_j$ after substituting $s_j h_j$ for each $h_j$ and expanding at zero. The difference between $cal(C)_([k]) W(y;z(h))$ and $W(y;h)$ on these subspaces is a sum of at most $(2^k-1) sum_j n_j$ partition products. Moreover, for any two rational functions $A(i;h),B(j;h)$ regular at zero, the full mixed coefficient of $A(i;h) B(j;h)$ costs at most $2^k$ products separating $i$ and $j$.

_Proof._ In the formal expansion each occurrence of a coordinate from $h_j$ brings one factor of $s_j$. Thus $cal(C)_S$ yields a multilinear function of exactly the indicated slots, independent of the others, also for quotients: a denominator with nonzero constant term has a formal inverse by geometric expansion. For the two-factor assertion the coefficient is
$ sum_(S subset.eq [k]) (cal(C)_S A(i;h)) (cal(C)_([k] without S) B(j;h)). $
Both factors have a slot even for $S=emptyset$ or $S=[k]$.

In the first assertion replace the $z_j (h)$ by $z_j^0+h_j$ one at a time, leaving all other expressions as functions of the original $h$. By multilinearity the difference at step $j$ is a sum over $nu$ of $c_(j nu)(h)$ times the evaluation with $w_(j nu)$ inserted at slot $j$. In the coefficient formula the scalar must receive a nonempty $S$ since its constant term is zero. The complementary factor still contains $y$. The final uncorrected coefficient is $W(y;h)$ by multilinearity. This proves the count, including $k=0$ with the empty coefficient understood as the constant term. No factorials are used.

== One edge and a selector

Write $i,j$ for the labels at the two ends of a distinguished edge and $x$ for the remaining $k=d-2$ slots. Introduce a new slot $a$ ranging over the whole label universe. Define the array
$ D(u)(i,j,a,x) = (bb(1)_(a=i) - bb(1)_(a=j)) T(u)(i,j,x). $

*Lemma (one edge).* For every integer $r >= t+1$, except with probability at most $exp(-r)$ over the fair cut of these two sides, the following holds simultaneously over all extensions $K$ of $F$ and all $u in K^t$. If the cut tensor has partition rank at most $r$, then the entries with $i != j$ admit a completion of rank at most $A_(d,b) r$, and the entire selector array $D(u)$ has rank at most $2 A_(d,b) r$. Here and below the rank of an array means partition rank over the field of evaluation.

_Proof._ Contract the ordinary slots against $z$ to obtain the matrix $M_u (z)$ with entries $T(u)(i,j;z)$. Use the indeterminates of the affine probe lemma, writing $alpha$ for the probe centers. Apply the first-minor lemma over $F(alpha,U)$ to the polynomial matrix $M_u (alpha+U v)$, with separate affine substitutions in each slot. The parameters are $u$ and the $v_j$; the total degree is at most $b+k$. Take
$ q=t+k r, quad N=q+r+1 <= (k+2)r, quad L=4096(b+k+1)N. $
Fix a successful cut. For any extension $K$ and parameter $u$, take the probe indeterminates still independent over $K$. Then $K(alpha,U)$ extends the coefficient field used to select the cut.

Now use a length-at-most-$r$ presentation of the cut tensor over $K$. A product separating the endpoints has matrix rank at most one after any contraction. For each product with the endpoints together impose vanishing of its opposite factor, a multilinear form on a nonempty set of ordinary slots. The affine probe lemma supplies rational $v_j$ solving all these equations. For this choice the matrix on the cut has rank at most $r < L\/16$. The uniform guarantee therefore gives
$ m := delta(M_u (alpha+U v)) < L. $
The order of choices matters: the equations, and hence the evaluation $v$, may depend on the cut.

Abbreviate the resulting matrix over $K(alpha,U)$ by $M$. We recall the matrix completion argument of #link("https://arxiv.org/pdf/2207.08030v3#page=13")[Karam, Proposition 4.1, pp. 13–14]. Take a largest invertible disjoint $m$-minor $P=M[I,J]$ and start with
$ C = M[:,J] P^(-1) M[I,:], $
using zero when $m=0$. Pivot rows and columns agree with $M$ directly. For any other off-diagonal position with $i in.not J$ and $j in.not I$, adjoining its row and column gives a disjoint border of size $m+1$. Its determinant is zero, and elimination of $P$ gives $M[i,j]=C[i,j]$. Restore the existing rows labelled by $J$ and then the existing columns labelled by $I$ to their original values, each operation adding rank at most $m$. This exclusion is necessary for the border to be disjoint. The resulting matrix agrees off the diagonal and is a sum of at most $3m$ rational outer products.

Choose a point $(alpha^0,U^0)$ over $K$ regular for every factor of these products and all $v_j$. Fix $U=U^0$ and vary $alpha=alpha^0+h$. The contraction vectors become
$ z_j (h) = z_j (0)+h_j + U_j^0 (v_j (alpha^0+h,U^0)-v_j (alpha^0,U^0)). $
Take the full mixed coefficient of the completed matrix. The outer products cost at most $3m dot 2^k$ partition products. Off the diagonal this coefficient is that of $T(u)(i,j;z(h))$. Apply the correction part of the mixed coefficient lemma to this last expression on the *whole* array, with $y=(i,j)$, and subtract the resulting error products everywhere. We have one completion, of cost at most
$ 3 dot 2^k L + (2^k-1) k r <= A_(d,b) r, $
where we may take $A_(d,b)=3 dot 2^k dot 4096(b+k+1)(k+2)+(2^k-1) k$. Finally multiply each product twice, adjoining the selector to the factor containing the indicated endpoint and subtracting the second product. The multiplier vanishes on the diagonal. This proves the bound for $D(u)$ with its selector slot left free, not just a bound for each selector value.

== Returning a selector on a graph

*Lemma (diagonal return).* Let $B(i,a,x)$ have partition rank $p$ over an infinite field $K$, where $i,a$ have a common label universe and $x$ has $ell >= 1$ slots. Let $H$ be a graph on the ordinary slots and $J subset.eq [ell]$. Suppose $B(i,a,x)=0$ whenever $x$ is $H$-valid, $i != a$, and both $i,a$ avoid all $x_j$ with $j in J$. Then the diagonal $T(i,x)=B(i,i,x)$ on $H$-valid $x$ with $i$ avoiding those neighbors has a completion of rank at most $R_ell p$, where one may take
$ R_ell = 4^binom(ell+1,2) + (2^ell-1) + (ell+1)(2 ell+1). $

_Proof._ The case $p=0$ is immediate. From a length-$p$ presentation take the scalar factors opposite the pair $i,a$ in products keeping the pair together. As in the one-edge lemma, their vanishing gives at most $p$ multilinear equations on ordinary contraction vectors $z$, and on their common zero set $B(-,-;z)$ has matrix rank at most $p$. If $z$ is supported on an $H$-admissible box, the matrix restricted on both axes to the complement of the neighboring sides is diagonal, by the vanishing hypothesis and multilinearity. There are at most $p$ nonzero diagonal entries there. These observations apply over extensions as well.

_A sparse center._ Group the equations by last slot, as $M_j (z_(<j)) z_j=0$. This time maximize the rank tuple
$ m_j = rk M_j (z^0_(<j))[:,A_j] $
lexicographically over *all* $H$-admissible boxes $A$ and all solutions $z^0$ over $K$ supported on them. Zero vectors and empty sides are permitted. Fix minors with rows $I_j$ and columns $P_j subset.eq A_j$ witnessing these ranks. Again $sum_j m_j <= p$.

Keep the box fixed and thin one vector at a time. With all the other vectors fixed, the equations using this vector are at most $p$ homogeneous linear equations. Solve for at most $p$ pivot coordinates as linear functions of the remaining free coordinates on its side. These pivots need not be the sets $P_j$. Each entry of every chosen minor is at most linear in this vector. The product of their determinants, after substitution, therefore has degree at most $sum_j m_j <= p$ in the free coordinates and is nonzero at the present solution. Select a monomial with nonzero coefficient and set all free coordinates outside its support to zero. That monomial survives, so the restricted polynomial is nonzero at some point over $K$. The resulting vector has at most $2p$ nonzero coordinates. No chosen rank fell, and no rank can have risen without a lexicographic improvement. Repeating for every slot preserves the solution and the minors. Put
$ C_j = supp(z_j^0) union P_j, quad L_0 = union.big_j C_j, quad abs(L_0) <= (2 ell+1)p. $
The box of the $C_j$ is admissible since each is contained in $A_j$.

_One chart for every remaining box._ Call labels outside $L_0$ fresh. For free vectors $h_j$ on all fresh coordinates define recursively
$ R_j = M_j (z_(<j))[I_j,:], quad c_j = - (R_j [:,P_j])^(-1) R_j (z_j^0+h_j), $
$ z_j = z_j^0+h_j + iota_(P_j) c_j, $
where $iota_(P_j)$ inserts the pivot coordinates. Inductively the formulas are regular at zero and $c_j (0)=0$. This defines a single chart even though not every fresh tuple is valid.

Fix any fresh admissible box $X$ for $H$ and restrict the $h_j$ to it. The enlarged sides $C_j union X_j$ are admissible: there are no old–fresh coincidences. At any ground-field point where the successive inversions work, assume the earlier equations hold and earlier ranks on these enlarged sides equal their chosen values. The partial solution extends by zeros on the enlarged box. By maximality over boxes the current restricted rank is at most $m_j$; the pivot gives the reverse inequality. Thus the chosen rows span on the enlarged side and the formula solves the entire current group. Induction proves all equations there. Since the domain contains zero, these are rational identities on $X$. The coefficients used to obtain them were fixed before choosing $X$.

_Counting rows._ For fresh $i$ let $S(i;h)$ be the full mixed coefficient of $B(i,i;z(h))$. On the fresh axes $S-T$ costs at most $(2^ell-1) sum_j m_j$ products by the mixed coefficient lemma, now with $i$ in the complementary factor. For each fresh admissible $X$, work over the rational function field of its free coordinates. Outside $L_0 union union.big_(j in J) X_j$ at most $p$ diagonal entries of $B(-,-;z(h))$ are nonzero, by the matrix observation on the enlarged box. All chart denominators are units at zero, so setting the other fresh coordinates to zero commutes with mixed coefficient extraction. A zero rational entry has zero mixed coefficient. Thus at most $p$ such rows of $S$ are nonzero on $X$.

For every row of $S$ with a nonzero valid entry choose one such tuple. Run the edge sampling rule on the fresh domains for the graph obtained from $H$ by adjoining the row adjacent to $J$. A fixed witness survives with probability $4^(-m)$, where $m$ is the number of edges of this graph: on each edge its two distinct labels require two independent choices. Repetitions on nonedges cause no dependence between edges. In every outcome at most $p$ witnesses survive, by the row bound on the sampled ordinary box and avoidance by the sampled row side. Expectation bounds the number of chosen rows by $4^m p$.

Keep $S$ only on these rows, paying one singleton product per row, and subtract the global expression for $S-T$. This agrees with $T$ on every valid fresh tuple. Extend by zero. To restore entries on tuples meeting $L_0$, assign each to its first exceptional slot in a fixed order and the label there. Each such class costs one singleton product, the indicator of that label times a function of all other slots enforcing the first-occurrence rule and giving the desired values. This costs at most $(ell+1) abs(L_0)$ more. Since $m <= binom(ell+1,2)$, the stated constant follows.

== Graph induction and the tail estimate

*Lemma (one threshold).* Write $m$ for the number of edges. There is an integer $K_(d,b,m) >= 1$ such that for every integer $r >= t+1$, with failure probability at most $m exp(-r)$, simultaneously over all extensions $K$ and parameters $u$,
$ pr_K (T(u)[X]) <= r quad ==> quad E_(G,K)(T(u)) <= K_(d,b,m) r. $

_Proof._ Induct on $m$ for all arities. Take $K_(d,b,0)=1$ since the sample is then the whole box. Delete an edge with labels $i,j$ and add an isolated selector $a$ to form $G'$. Use the induction hypothesis on the selector array $D(u)$ of the one-edge lemma. It has unchanged parameter degree and the entire selector side survives. Use threshold $r'=2 A_(d,b) r$. The failure probability is at most $(m-1) exp(-r')$.

Condition on the choices for the reduced graph. On the resulting original sides use the independent remaining edge cut and the one-edge lemma for the restricted original family, with the full selector universe. Its failure probability is at most $exp(-r)$. Off both failures, final sampled rank at most $r$ implies rank at most $r'$ for the reduced sample of $D(u)$. Thus there is a completion $B$ of $D(u)$ for $G'$ of rank at most $K_(d+1,b,m-1) r'$.

In the return lemma take $H$ to be the graph induced by all original slots except the one carrying $i$, and $J$ to be *all* its original neighbors, including the slot carrying $j$. For $H$-valid ordinary labels and $i$ avoiding these neighbors, $B$ agrees with $D(u)$ for every $a$. If $a != i$ also avoids the neighbors, both indicators are zero. If $a=i$, the difference of indicators is one. The return lemma now gives the desired completion with
$ K_(d,b,m) = 2 A_(d,b) R_(d-1) K_(d+1,b,m-1). $
The two failure probabilities sum to at most $m exp(-r)$, and the recursion never uses arity greater than $d+m$.

_Proof of the two theorems._ Write $M=binom(d,2)$ and $P=max_(0 <= m <= M) K_(d,b,m)$. For linear completion take $t=b=0$. If the maximum admissible rank $s$ is zero, singleton boxes force every valid entry to vanish. Otherwise take $r=M s$. The failure bound is at most $M exp(-M)<1$, and every sample has rank at most $s$. Hence $C_d=M P$ (using $b=0$) suffices.

For sampling put $r_0=floor(H\/(2P))$ and assume $H >= 4P(t+1)$, so $r_0 >= t+1$. Apply the lemma to the same sample for every integer $r >= r_0$. The union bound is
$ sum_(r >= r_0) M exp(-r) <= (e M)/(1-exp(-1)) exp(-H\/(2P)). $
This is at most $exp(-H\/(4P))$ once $H >= 4P ln(e M\/(1-exp(-1)))$. Off the union of failures, take any extension and evaluation with $s=E_(G,K)(T(u)) >= H$. At $r=floor(s\/(2P))$ we have $s>P r$, so sampled rank exceeds $r$ and is at least $s\/(2P)$. This proves the assertion with $c=1\/(4P)$ and $C=4P max(1,ln(e M\/(1-exp(-1))))$.

*Corollary (independent coordinates).* The same conclusion holds for ordinary partition rank when each coordinate of each axis is kept independently with probability at least a fixed $rho>0$, with constants also depending on $rho$.

_Proof._ Tag each label by its axis so all tuples become valid. Uniform slot assignment on the complete graph then keeps coordinates independently at density $1\/d$. Repeat on surviving sides with fresh randomness for $n >= 1$ rounds, where $d^(-n) <= rho$. In round $j$ apply the theorem conditionally at threshold $c^(j-1)H$, using $0<c<=1$. For $H >= c^(1-n) C(t+1)$ each threshold is large enough. The retained fraction is at least $c^n$ simultaneously, except with probability at most $n exp(-c^n H)$. For $H >= 2 c^(-n) ln n$ this is at most $exp(-c^n H\/2)$. Finally couple the independent sample of density $d^(-n)$ to the requested larger probabilities by independent enlargement. Restriction monotonicity preserves the conclusion.

== A linear pencil with fixed factors

*Corollary (generic box hypothesis).* Let $F$ be infinite and $T(h) = sum_(j=1)^t h_j T_j$ with $T_j$ over $F$ and $h_j$ indeterminates. Suppose that for every admissible box $X$,
$ pr_(F(h))(T(h)[X]) <= r. $
There are $s <= 2 C_d r$ fixed arrays $A_n$ over $F$ on nonempty proper sets of slots $I_n$, and arrays $B_n (w)$ on the complementary slots depending $F$-linearly on $w$, such that on all valid tuples
$ T(w)(x) = sum_(n=1)^s A_n (x_(I_n)) B_n (w)(x_(I_n^c)). $
This is a polynomial identity in $w$, so the same factors work over every extension.

_Proof._ Apply linear completion over the infinite field $F(h)$, treating $T(h)$ as one tensor. There are at most $C_d r$ products $U_n (h) V_n (h)$ of rational arrays on complementary nonempty sets whose sum agrees with $T(h)$ on the valid tuples. Choose $h^0 in F^t$ at which all their entries are regular, by avoiding the finite product of denominators. Substitute $h=h^0+z w$ and take the coefficient of $z$ at zero. The left side is $T(w)$ by linearity. Each product contributes
$ U_n (h^0) D_w V_n (h^0) + D_w U_n (h^0) V_n (h^0), $
where $D_w$ denotes this first-order coefficient. It is linear in $w$ by expansion of the numerator and inverse denominator at a regular point. In each term the undifferentiated factor is fixed, and both slot sets remain proper and nonempty. Interchanging the two sides of the second product gives the claimed form in every characteristic.

The hypothesis asks for decompositions over the rational function field itself. A pointwise bound only for $h in F^t$ supplies separate decompositions at those points, not a given rational choice of their factors. We do not infer the generic hypothesis from that pointwise statement. Infinitude was used to choose regular points and preserve nonzero minors; no perfectness or extraction of roots is required.

#let ar = math.op("AR")
#let gr = math.op("GR")
#let wt = math.op("wt")
#let bias = math.op("bias")

= Returning from a selector over finite fields

Keep the graph, the label sets and the notions of validity, admissibility and completion from the infinite-field argument. We now work over a finite field.

*Theorem F (finite fields).* Using Chen–Ye v2, Theorem 1.1 and Corollary 7.4, there is a constant $C_d$ such that, over every finite field, every such $T$ has a completion of partition rank at most $C_d r$, where
$ r = max_(B " admissible") pr(T|_B). $
For the complete graph this is the all-bipartitions case of #link("https://arxiv.org/pdf/2207.08030v3#page=58")[Karam, Conjecture 11.7], over finite fields. No assertion for arbitrary families of partitions is needed or implied.

We remove one edge by adding a slot, called a selector. To undo this operation we must take a diagonal of a low-rank completion. Taking a diagonal need not preserve partition rank. Instead we will subtract one low-rank table so that the error is small on _every_ admissible box. This permits induction on $r$ without any need to reconcile different completions on overlapping boxes.

== Rank estimates and the one-edge lift

Let $F$ have $q$ elements. For a multilinear form $S$ of order $t>=2$, set $bias(S)$ equal to the probability that contracting independent uniform vectors in all but one slot gives the zero functional. This does not depend on the omitted slot: by character orthogonality it is the average of $chi(S)$ over all inputs, for any nontrivial additive character $chi$ of $F$. It is positive, and we set $ar(S)=-log_q bias(S)$. For matrices this is ordinary rank, by counting kernel vectors.

A linear substitution in one slot can only decrease analytic rank: omit that slot in the probability formula. Analytic rank adds on direct sums by independence, hence is subadditive by restriction to the diagonals. In particular extending a table by zero preserves analytic rank. When $z$ comprises at least two slots, we have
$ bias(S(y,z)) = bb(E)_y bias(S(y,-)), $
where the left side denotes the bias of the whole form. If the contractions on a subspace of the $y$-space of codimension $c$ all have analytic rank at most $b$, the right side is at least $q^(-c-b)$. Thus the whole form has analytic rank at most $b+c$.

We use two comparisons from Qiyuan Chen and Ke Ye, #link("https://arxiv.org/pdf/2611.30721v2")[_Partition rank is linearly equivalent to analytic rank over finite fields_, v2]. By #link("https://arxiv.org/pdf/2611.30721v2#page=2")[Theorem 1.1], uniformly in $q$ and the dimensions,
$ ar(S) <= pr(S) <= A_t ar(S). $
The geometric rank $gr(S)$ is the codimension over an algebraic closure of the locus of contractions giving the zero functional in the last slot. By #link("https://arxiv.org/pdf/2611.30721v2#page=16")[Corollary 7.4], $pr(S) <= A'_t gr(S)$ over finite fields, with $A'_t=(t-1)A_t$. These comparisons are external inputs.

*Lemma F1 (one edge).* Let $F$ be a finite field. Distinguish a slot with label $i$, write $lambda=(lambda_1,...,lambda_(d-1))$ for the other labels, and fix an edge from the distinguished slot to slot $j$. Delete the edge and add an isolated selector with label $c$. On every box admissible for this new graph, the table
$ L(i,c,lambda) = (bold(1)_(c=i) - bold(1)_(c=lambda_j)) T(i,lambda) $
has partition rank at most $K_d r$, where $K_d$ depends only on $d$.

*Proof.* Fix the original sides of the reduced box and allow the full selector side. If $r=0$, the assertion follows entry by entry: the lift vanishes on equal endpoint labels and singleton admissible boxes force every other contributing entry to vanish. For $r>=1$, extend the scalars to an algebraic closure of $F$. Every fair cut separating the two endpoints gives a box admissible for the original graph, so the cut tensor has partition rank at most $r$ even over this closure. The infinite-field one-edge lemma with $t=b=0$ has failure probability at most $exp(-r)<1$. It gives partition rank at most $2 A_(d,0) r$ for the entire lifted box over the closure.

Its geometric rank is at most this number. Indeed, kill the factor avoiding the last slot in each product. These are homogeneous equations of positive degree with a common zero at the origin. Their common zero locus has codimension at most their number by the height theorem. It lies in the locus of zero contractions. Corollary 7.4 applied over the original field now gives $K_d=2 A'_(d+1) A_(d,0)$. Restricting the selector does not increase rank. This comparison concerns a *fully specified* array. It does not descend a choice of unspecified diagonal entries. #h(1fr) $square$

== The diagonal and a sparse center

Return to finite $F$. Let $k>=1$, let $H$ be a graph on $[k]=brace.l 1,...,k brace.r$, and let $N subset.eq [k]$. Adjoin a row slot to $H$ adjacent precisely to $N$; call this the target graph. Let $D(i,c,lambda)$ be an order-$(k+2)$ table with the same alphabet for the row $i$ and the copy $c$. Suppose
$ D(i,c,lambda)=0 $
whenever $lambda$ is valid for $H$, both $i$ and $c$ differ from every $lambda_j$ with $j in N$, and $i!=c$. Set $T_0(i,lambda)=D(i,i,lambda)$ on the entire product, and put $p=pr(D)$.

*Lemma F2 (simultaneous approximate diagonal).* There is a constant $B_k$ such that for every $eta>0$ and $q>=Q(k,eta)$ there is a single table $U$ satisfying
$ pr(U)<=B_k p, quad ar((T_0-U)|_B)<=eta p quad "for every admissible target box" B. $
In particular neither the threshold nor the cost per term depends on the rank or the label sets.

We prove the lemma in stages. In the ordinary slots use vector inputs $x=(x_1,...,x_k)$. A system of multilinear equations here consists of scalar forms, each on some nonempty subset of the slots, required to vanish. Two elementary operations will be used repeatedly.

*Thinning.* Suppose a solution in a fixed box of $b$ equations makes a polynomial nonzero, of total degree at most $e$ in each vector slot separately. We can retain this property with at most $b+e$ labels per slot. Fix all but one vector. The constraints involving it are homogeneous linear equations, so at most $b$ pivot coordinates are linear functions of the free coordinates. After substitution, reduce each scalar variable by $X^q=X$. This preserves values and does not increase total degree. The resulting polynomial is nonzero at the current point. Set all free coordinates outside the support of one nonzero monomial to zero. That monomial remains, and individual degrees are below $q$, so the univariate root bound applied successively gives a point with nonzero value. At most $e$ free coordinates and $b$ pivots are used. Repeat in each slot.

*Refinement.* At a solution $a$ of a system on $h$ slots, replace each equation by all its nonempty partial evaluations: keep a nonempty subset of its arguments variable and insert the corresponding $a_i$ elsewhere. The system grows by a factor at most $2^h-1$. For every new solution $x$ and every $u in F^h$, the tuple
$ a+u ⊙ x := (a_i+u_i x_i)_(i=1)^h $
solves the old system, by expansion, including the constant term at $a$. This is #link("https://arxiv.org/pdf/2611.30721v2#page=7")[Chen–Ye, Lemma 4.4].

*Lemma F3 (Hamming reduction).* If $q>k$, after deleting $O_k(p)$ labels from every axis there are at most $2^k p$ multilinear equations on the ordinary slots such that on every remaining admissible box with row side $I$, every supported solution $x$ satisfies
$ wt(T_0(-,x)|_I) <= k p/(q-k), $
where $wt$ counts nonzero coordinates.

*Proof.* Start with a length-$p$ product presentation of $D$. Whenever a term keeps $i,c$ together, impose the vanishing of its opposite factor, which has nonempty support among the ordinary slots. For any solution, $D(-,-,x)$ then has matrix rank at most $p$, since every remaining term separates $i,c$. On $I times I$ it is diagonal by admissibility and the vanishing assumption. Its diagonal is $T_0(-,x)|_I$, hence has weight at most $p$.

Maximize this weight over all admissible boxes and supported solutions, obtaining $m<=p$. Keep the $m$ witnessing rows and thin the maximizing input $a$ using the product of their entries, of degree at most $m$ per slot. Each $a_j$ now uses at most $2p$ labels. Empty products are one. Refine the equations at $a$ and delete the union of its supports and the witnessing labels from _every_ axis.

Take any remaining box and supported refined solution $x$ with $w$ nonzero output coordinates there. Enlarge the ordinary sides by the corresponding supports of $a$ and the row side by the witnessing rows. Old sides were compatible, new sides are compatible, and old labels are disjoint from all new labels. Thus this is an admissible box for the original maximum. For every $t in F$ the input $a+t x$ solves the initial equations. On each old witness the output polynomial in $t$ has nonzero constant term, and on each of the $w$ new witnesses it has nonzero coefficient of $t^k$. Counting nonzero entries over all $t$ gives
$ (m+w)(q-k)<=m q. $
This yields the claim, including when $m=0$. #h(1fr) $square$

== Interpolation with the pivot columns fixed

We give the version of kernel interpolation needed below. Rather than interpolating all coefficients at once as in #link("https://arxiv.org/pdf/2611.30721v2#page=9")[Chen–Ye, Lemma 5.2], we interpolate only after applying the output map. This allows us to keep the actual coordinate pivots and to apply their differential Schur complement estimate directly.

*Lemma F4 (output interpolation).* Let $h>=1$, let $W,E$ be finite-dimensional spaces, and let $M(u):W->F^b$ and $C(u):W->E$ be polynomial matrices of degree at most one in each of $u_1,...,u_h$. Choose $0 in Delta subset.eq F$ with $s=abs(Delta)>h$, and put
$ Omega=brace.l t bold(1)_J : t in Delta, J subset.eq [h] brace.r, quad abs(Omega)=1+(2^h-1)(s-1), $
where $bold(1)_J$ is the indicator vector. Suppose $rk M(xi)<=ell=rk M(0)$ on $Omega$. Fix $ell$ rows $I$ and coordinate columns $P$ with $M(0)[I,P]$ invertible. With $iota_P$ the coordinate inclusion, define
$ Q(u)=1-iota_P M(u)[I,P]^(-1) M(u)[I,:]. $
Here $1$ denotes the identity and empty pivots give zero correction. Brackets before an expression extract a formal Taylor coefficient at zero. For all $y$ in a subspace of $W$ of codimension at most $h 2^(h-1) ell/(s-h)$, there exist $v_xi in ker M(xi)$ such that
$ [u_1 dots.c u_h] C(u) Q(u)y = sum_(xi in Omega) C(xi) v_xi. $

*Proof.* Let $pi$ be the quotient of $E$ by $sum_(xi in Omega) C(xi)(ker M(xi))$. Stack $pi C(u)$ below the selected rows $M(u)[I,:]$, with the pivot columns first. At each sample $xi$ every row of the stack annihilates $ker M(xi)$, so its rank is at most $ell$, with equality at zero. Write the stack in blocks as $mat(A,B;D,E')$ with $A=M(u)[I,P]$. Then
$ pi C(u) Q(u) = mat(0, E'-D A^(-1) B). $
The mixed coefficient of this Schur complement has rank at most $h 2^(h-1) ell/(s-h)$ by #link("https://arxiv.org/pdf/2611.30721v2#page=7")[Chen–Ye, Lemma 4.3]. Take the kernel in $W$ of the mixed coefficient of $pi C(u) Q(u)$, including the zero pivot columns. On this kernel the required representation follows from the definition of the quotient. In particular the pivot block need not be invertible at any sample other than zero.

For completeness, the estimate follows by writing $S=E'-D A^(-1) B$. For each nonempty $J subset.eq [h]$, let $gamma$ be the rank of the stack at $t bold(1)_J$ over $F(t)$. A nonzero minor of order $gamma$ has degree at most $abs(J) gamma$ and vanishes to order at least $gamma-ell$ at each $t in Delta$: constant row operations at that value make at least this many rows vanish. Hence
$ rk_(F(t)) S(t bold(1)_J)=gamma-ell <= abs(J) ell/(s-h). $
The alternating sum $sum_(J subset.eq [h]) (-1)^(h-abs(J)) S(t bold(1)_J)$ cancels all monomials missing a variable. Dividing by $t^h$ gives a regular matrix whose value at zero is the desired mixed coefficient. Specialization cannot increase rank; use subadditivity, $S(0)=0$, and $sum_J abs(J)=h 2^(h-1)$. #h(1fr) $square$

== Eliminating a slot on all boxes at once

At an intermediate stage write the current table as $R(x,y,z)$. The $h$ slots $x$ and one slot $y$ still carry equations; $z$ consists of the row and all previously released slots. The graph on all slots is unchanged. The $b$ current equations split as
$ Gamma_0(x)=0, quad L(x)y=0, $
with each row of $L$ multilinear on a possibly empty subset of the $x$-slots. On every current admissible box and for every supported solution, suppose the output $R(x,y,-)$ restricted to the $z$-sides has weight at most $beta$ if $z$ is just the row, and analytic rank at most $beta$ otherwise. Lemma F3 starts this invariant with $R=T_0$ restricted to the surviving sides.

*Lemma F5 (one elimination).* For integers $h>=1$ and $h<s<=q$, we can delete $O_k(b)$ labels from every axis, replace $R$ on the remaining axes by $R'$ at partition cost at most $2^h b$, and leave at most $2^h b$ equations on $x$ alone. The same invariant holds with output slots $(y,z)$, now in analytic rank, with bound
$ beta' = (h 2^(h-1) b)/(s-h) + (1+(2^h-1)(s-1)) beta. $
For $h=0$ we can finish with cost at most $b$, at most $b$ labels deleted per axis, and $beta'=beta$.

*Proof.* First take $h>=1$. Maximize $ell=rk L(a)[:,Y]$ over compatible sides of the $x$-slots and the $y$-side $Y$, and over supported $a$ satisfying $Gamma_0$. Ignore the $z$-sides, equivalently take them empty. Choose row and column sets $I,P$ of an invertible minor of order $ell$, with $P subset.eq Y$. Thin $a$ preserving this determinant: its degree in any one vector is at most $ell<=b$, so each center uses at most $2b$ labels. Delete all center labels and all of $P$ on every axis. On the _pre-deletion_ space of $y$ define the fixed rational map
$ Q(w)=1-iota_P L(w)[I,P]^(-1) L(w)[I,:]. $
It is regular at $a$. On the remaining domains set
$ R'(x,y,z)=[u_1 dots.c u_h] R(a+u ⊙ x,Q(a+u ⊙ x)y,z). $
This defines one table before any future box is chosen. It is multilinear: every occurrence of a coordinate of $x_j$ in the formal expansion carries one $u_j$, and conversely. Replacing $Q$ by the identity recovers $R$ on these domains. For each pivot the difference comes from the product of the corresponding scalar correction on $y$ and the value of $R$ with that pivot vector in the $y$-slot. In extracting the mixed coefficient, assign each $u_j$ to one of the two factors. Each assignment gives one partition product, since one side contains $y$ and the other all of $z$. Thus the cost is at most $2^h ell$. The remaining equations are the refinement of $Gamma_0$ at $a$, restricted to the surviving sides.

Now fix an arbitrary surviving admissible box and a supported solution $x$ of these new equations. Enlarge its earlier sides by the respective center supports, its $y$-side by $P$, and leave its $z$-sides unchanged. The old center and pivots were compatible by the maximization, and none of their labels occurs on any fresh side. The enlarged box is therefore admissible. Write $W$ for the enlarged $y$-space and $E$ for the space of output tables on the chosen $z$-sides. Apply Lemma F4 to
$ M(u)=L(a+u ⊙ x)|_W, quad C(u)v=R(a+u ⊙ x,v,-)|_z quad (v in W), $
where $|_z$ denotes restriction to those output sides. Both matrices have individual degrees at most one. Refinement gives $Gamma_0(a+u ⊙ x)=0$ for every $u$, so maximality bounds $rk M(u)$ by $ell$ everywhere on $F^h$, with equality at zero. Crucially, $Q(a+u ⊙ x)$ preserves $W$ and restricts to the exact projection of Lemma F4, because the pivots are in $W$.

Intersect the subspace from Lemma F4 with the fresh $y$-space; its relative codimension is at most $h 2^(h-1) ell/(s-h)$. For every $y$ there,
$ R'(x,y,-)|_z=sum_(xi in Omega) R(a+xi ⊙ x,v_xi,-)|_z. $
All inputs on the right solve the previous equations in the enlarged box. Only the subspace and this representation depend on the chosen box and $x$, not the correction to $R$.

If $z$ is just the row, the sum has weight at most $abs(Omega) beta$. A linear subspace of dimension $m$ contains a vector of weight at least $m$: prescribe ones on $m$ independent coordinate functionals. Thus the matrix rank on the good subspace is at most $abs(Omega) beta$. Restoring its codimension costs at most that codimension in matrix rank. If $z$ has at least two slots, subadditivity gives analytic rank at most $abs(Omega) beta$ for each such $y$. The bias average then restores the codimension at the same cost. Both cases give the stated bound.

Finally, if $h=0$, choose a full-rank minor of the constant matrix $L$ and delete its pivot labels on every axis. Use the same projection formula, now constant, and set $R'(y,z)=R(Q y,z)$. The correction uses at most $b$ slices. Since the selected rows span all rows, $Q y in ker L$ and lies on the fresh side enlarged by the pivots. The preceding weight or bias argument applies to the full fresh $y$-space with one summand. This includes $k=1$, when this is the first and only elimination. #h(1fr) $square$

This is a simultaneous version of the elimination step of #link("https://arxiv.org/pdf/2611.30721v2#page=10")[Chen–Ye, Lemma 5.4]. There the output has at least two slots and the domain is fixed. Here the initial one-slot output requires the Hamming estimate, and a pivot choice local to each box would not define a single subtraction.

== Quantitative return and absorption

*Proof of Lemma F2.* Apply Lemma F3 and then Lemma F5 for $h=k-1,...,0$. The equation counts, total number of deleted labels and total partition cost are all $O_k(p)$, independently of the interpolation sizes. Choose an integer $n>2k$, take $q>=n^(2^k)$, and for $h>=1$ use $s_h=n^(2^(h-1))$. The additive cost in the analytic rank bound at step $h$ is $O_k(p/s_h)$. Its amplification at subsequent steps is at most
$ O_k(product_(1<=t<h) s_t)=O_k(s_h/n). $
The initial bound $k p/(q-k)$ is amplified by at most $O_k(n^(2^(k-1)-1))$. Thus the final analytic rank on each surviving box is $O_k(p/n)$. Choose $n$ in terms of $k,eta$ only.

On the final surviving product, the difference between $T_0$ and the final remainder is a sum of the successive corrections restricted to that product. Extend this difference by zero. On entries meeting a deletion, instead set $U$ equal to $T_0$, assigning each such entry to its first exceptional slot in a fixed order. This takes at most one slice per deleted label per slot. The residual on each original box is now the zero extension of the residual on its surviving subbox. This proves both bounds with $B_k$ independent of $eta$. #h(1fr) $square$

*Proof of Theorem F.* First prove the assertion over sufficiently large finite fields, by induction on the number of edges simultaneously for all orders. Both the constant and the field threshold may depend on the order and edge count. With no edges the full product is admissible. Otherwise lift one edge as in Lemma F1. By the fewer-edge assertion at order $d+1$, the lift has a completion $D$ with
$ p=pr(D)<=K r $
for a constant $K>=1$ fixed once the earlier threshold is met. This induction increases the order at most once per original edge.

Take $k=d-1$, let $H$ be the induced graph on the ordinary slots and let $N$ be the _original_ neighbors of the row, including $j$. On the tuples in the vanishing hypothesis of Lemma F2, the lift agrees with $D$ and both indicators vanish. On a valid original tuple, setting $c=i$ makes their difference one and still gives agreement. Thus $T_0$ agrees with $T$ on all valid tuples.

Fix $eta=1/(2 A_d K)$ and raise the field threshold to include $Q(k,eta)$. Lemma F2 gives _one_ $U$ of partition rank at most $B_k K r$. On every original admissible box $B$, Theorem 1.1 gives
$ pr((T-U)|_B)<=A_d ar((T_0-U)|_B)<=A_d eta p<=r/2. $
Induct now on the nonnegative integer $r$ for this graph over this same field. For $r=0$, singleton boxes show that zero is a completion. For $r>0$, add $U$ to a completion of $T-U$ given by this inner induction. The bound $2 B_k K r$ closes, since the two contributions are at most $B_k K r$ each. Taking the maximum over the finitely many edge counts gives a threshold $Q_d$ and a large-field constant depending only on $d$.

For a smaller field, extend _once_ to $E=bb(F)_(q^m)$ with $m$ minimal such that $q^m>=Q_d$. Then $m<=max(1,ceil(log_2 Q_d))$. The original box presentations remain valid over $E$. Complete there, and apply an $F$-linear functional $phi:E->F$ with $phi(1)=1$ entrywise. This fixes every specified value. For a product $f g$ in the completion, expand $f=sum_(j=1)^m e_j f_j$ in an $F$-basis of $E$. Then
$ phi(f g)=sum_(j=1)^m f_j phi(e_j g), $
using at most $m$ products over $F$ on the same cut. The loss is therefore bounded in terms of $d$ alone. It is essential here that the extension degree does not grow with $r$. #h(1fr) $square$

= One sampling rule over all fields

*Theorem (uniform sampling after scalar extension).* Let $F$ be any field. Use the comparisons of #link("https://arxiv.org/pdf/2611.30721v2")[Chen–Ye v2, Theorem 1.1 and Corollary 7.4] for finite fields. Let $T(u)$ have total degree at most $b$ in $t$ parameters and order $d>=2$. For constants $c,C>0$ depending only on $d,b$ and every $H>=C(t+1)$, one draw from the edge sampling rule satisfies, except with probability at most $exp(-c H)$,
$ E_(G,K)(T(u)) >= H quad ==> quad pr_K (T(u)[X]) >= c E_(G,K)(T(u)) $
simultaneously for all extensions $K$ of $F$ and all $u in K^t$. The constants do not depend on the field size. The independent-coordinate corollary also holds over every field, with constants depending additionally on the retention probability lower bound.

_Proof._ Let $z$ be a new indeterminate. Use the infinite-field sampling theorem *once* over $F(z)$. For any extension $K$ of $F$, the same event applies over $K(z)$, in particular at every parameter tuple over $K$. To see why this suffices, fix such an evaluation $S=T(u)$. We claim that for a constant $D_d>=1$,
$ E_(G,K)(S) <= D_d E_(G,K(z))(S). $
For infinite $K$ specialize the finitely many rational factors of an optimal completion away from their poles. The specified entries are constant in $z$, so $D_d=1$ suffices in this case.

For finite $K$, each admissible box $Y$ has all its entries specified. Corollary 7.4 and the bound of geometric rank by partition rank give
$ pr_K (S[Y]) <= A'_d gr(S[Y]) <= A'_d pr_(K(z)) (S[Y]) <= A'_d E_(G,K(z))(S). $
Here geometric rank is unchanged by field extension: extending the coefficients of the defining ideal preserves its dimension. Apply Theorem F over $K$ to the maximum over $Y$. This proves the claim with $D_d=max(1,C_d A'_d)$, without specializing a completion at a point of a finite field.

Use threshold $H/D_d$ over $F(z)$, increasing the required lower bound on $H$ by $D_d$. On its simultaneous event the sampled rank over $K(z)$ is at least the infinite-field fraction times $E_(G,K)(S)/D_d$. The sampled rank over $K$ can only be larger. Dividing the infinite-field constant $c$ by $D_d$ accounts for both the fraction and the failure exponent. No union bound over fields or values is needed. The argument for independent coordinates is unchanged after tagging labels by slot. #h(1fr) $square$

*Acknowledgments.* PartitionCore and the focused partition-rank investigation independently found the graph argument. The latter also supplied the selector and finite-field proofs.

= Formal coverage

The Lean proof is partial. `PartitionRank.GraphWitness.card_le` forces both endpoint bits on each edge to accept a witness. Saving the overwritten bits makes the encoding injective and gives the factor $4^m$, even with repeated labels on nonedges.

`PartitionRank.Cost` counts products on proper bipartitions. `PartitionRank.restore` charges one slice per exceptional role-label pair. In `PartitionRank.completion`, let an array of cost $c$ leave discrepancies in at most $p$ rows on each admissible box avoiding $L_0$. The theorem gives a completion of cost at most $c+d abs(L_0)+4^m p$. The rows may vary by box. In the diagonal argument use the zero extension of $T-S$ as the initial array.

The first-minor estimate, affine probes, construction of the chart and its mixed coefficients, graph induction, simultaneous sampling, pencil result and finite-field argument are not yet formalized.
