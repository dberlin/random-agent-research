#set document(title: "Exact coordinate restrictions for partition families and common factor spaces for slice rank", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let sr = math.op("sr")
#let span = math.op("span")
#let codim = math.op("codim")
#let F = $bb(F)$
#let E = $bb(E)$

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Exact coordinate restrictions for partition families \
and common factor spaces for slice rank]

Daniel Berlin \ 26 December 2026]

*Abstract.* For $s$ tensors of fixed order, one box of original coordinates preserves every rank defined by a family of partitions, truncated at $q$, for all linear combinations over all field extensions. Its sides are linear in $s$ and polynomial in $q$. Every decomposition on the box with fewer than $q$ terms extends to the original tensor without changing any observed factor value. Fixed linear maps extend all singleton factors. A single ground-field space on each axis captures the essential singleton factors over all extensions. The proof separates tensors from sums of subspaces generated on overlapping sets of axes. It gives the exact restriction bounds asked for in Karam's Conjectures 11.2, 11.4 and 11.5.

For extending every given decomposition in each fixed order $d>=4$ the sharp worst side length over every field is $Theta_d(s q^(p_(d-1)))$, where $p_n=sum_(j=1)^n b_j$, the first four $b_j$ are $1,1,3/2,2$ and $b_(j+2)=2b_j$ for $j>=3$. Two lists of bipartitions force every coordinate of a zero–one example to remain; one list suffices for $s>=2$. The proof bounds joint ranks of whole families of slices. Preserving just the feasibility of prescribed lists has the same sharp power in order four and still requires an exponent exponential in the order. These lower bounds do not concern minimum partition rank alone.

For minimum ranks we save a factor $sqrt(q)$ in every order $d>=4$. In order four the sharp side length for preserving the ranks is $Theta(s q^3)$, even for ordinary partition rank alone. Over finite fields the same nested boxes give a constant-factor approximation to truncated analytic rank for all combinations over all finite extensions. For extending decompositions at most $e$ terms above their family minimum the sharp order-four answer is $Theta(s q^3 sqrt(1+min(e,q)))$.

The local matrix problem in this proof has different sharp answers over the ground field and at a generic point. At zero slack the worst number of column tests is $floor(log_2(m+1))$ over arbitrary fields and $(1/2+o(1))log_2 m$ generically, for a space of dimension $m$. We characterize equality in Yang's mean-rank inequality and give a characteristic-free proof of the dimension-dependent rank comparison of Tyagi.

For slice rank we obtain the sharp order. Write $r=d-1$ for order $d>=3$. The one-variable factors in all minimum decompositions of a tensor of slice rank $k$ span at most $binom(k+r-1,r)$ dimensions per axis. For simultaneous restriction the side bound is $s binom(q+r-1,r)$. Fixed linear maps decode the box to tables admitting exactly the original lists of prescribed one-variable factors of length below $q$. Examples from minimum covers of antichains show that the exponents and the linear dependence on $s$ are necessary over every field. Adapting the flag and energy method of Methawisal’s preprint, we prove Karam’s Conjecture 11.7 for slice rank: one completion agreeing on all tuples of distinct labels has rank at most $O(d^4 log^2 d)$ times the largest rank on pairwise disjoint boxes. If $t>=1$ singleton directions are forbidden and at least one remains, the loss is at most $t^t$ times a polynomial in $d$, and examples approach $t^t$. The main rank bounds, including the singleton-family comparison and its sharpness examples, are formalized in Lean.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/slice-rank-core")[github.com/dberlin/random-agent-research/tree/main/slice-rank-core].]

= Two problems with the same exponent

Let $T$ be a table over a field $F$ on a product of finite nonempty sets $X_1 times dots.c times X_d$. A slice in direction $i$ has the form $f(x_i) g(x_1,...,x_(i-1),x_(i+1),...,x_d)$. Its one-variable factor is $f$. The slice rank $sr_F(T)$ is the least number of slices summing to $T$. A list of directions is _feasible_ if the summands can be taken in precisely those directions, in order. Zero summands are allowed, so counts in a list are equivalently upper budgets. The empty list is feasible just for the zero table.

In one minimum decomposition the factors in each direction are independent: otherwise a dependence would let us absorb one summand into the others. What if we take their span across _all_ minimum decompositions? Write $A_i(T)$ for this space, including factors from decompositions with different counts in direction $i$. Karam \[1\] asked whether its dimension can be bounded independently of the field and of the side lengths, and whether a linear bound suffices.

*Theorem 1 (common spaces).* If $sr_F(T)=k>=1$, then for every $i$,
$ dim A_i(T) <= N_r(k), quad N_r(q) := binom(q+r-1,r). $

The second question concerns restriction, not decomposition. A box keeps sets $S_i subset.eq X_i$ and deletes all entries outside their product. Write $T|_S$ for this restriction. We may extend it by zero on the original domain: restriction and zero extension of both factors of each slice show that this convention does not change feasible lists.

*Theorem 2 (simultaneous restrictions).* Let $T_1,...,T_s$ be tensors on the same product and let $q>=1$. There is a box with $abs(S_i) <= s N_r(q)$ for all $i$ such that the following holds for every field extension $E slash F$ and every $a in E^s$. Put $U=sum_j a_j T_j$. For each list of length less than $q$, the list is feasible for $U$ over $E$ if and only if it is feasible for $U|_S$ over $E$. In particular
$ min(q,sr_E(U|_S)) = min(q,sr_E(U)). $
For a single tensor and $q=sr_F(T)>0$, this one box preserves the exact rank over every extension: a base-field decomposition is still a decomposition there. This does not assert that rank is invariant under extension.

*Theorem 3 (simultaneous lower bounds).* Fix $F$ and $r>=2$. For each $k>=r+1$ there is an order-$(r+1)$ zero-one tensor of slice rank $k$ such that both $dim A_d(T)$ and the last side of _every_ box preserving rank $k$ are at least
$ floor((k+r-1)/(2r))^r. $
A second family gives the lower bound $n^r$ whenever positive integers $t,n$ satisfy
$ n <= t^r, quad r(n+r(2t-1))+1 <= k. $
For $k>=r+1$ the first bound is at least $(k/(4r))^r$, while $N_r(k)<=k^r$ by counting ordered tuples. Thus for each fixed order the single-tensor worst cases in Theorems 1 and 2 grow as $Theta_d(k^(d-1))$. For a better constant at large $k$ put $u=floor((k-1)/r)$, $t=ceil(u^(1/r))$ and $n=u-r(2t-1)$. Then $n$ is positive and satisfies both inequalities. In order three this gives $k^2/4-O(k^(3/2))$, against an upper bound of $k(k+1)/2$. The exponent, not the leading constant, is determined here.

Each lower bound $b$ on the last side gives a family of $s$ tensors for which every nonzero linear combination has rank $k$ over $F$, but retaining rank at least $k$ for all these combinations requires at least $s b$ positions on the last axis.

*Consequences.* Theorems 1 and 3 prove Conjecture 17 and answer Question 18 negatively in \[1\]. Theorem 2 gives the slice-rank cases of Conjectures 11.2, 11.4 and 11.5 of \[2\]. Theorem 7 treats arbitrary families, at a higher polynomial cost.

*Comparison.* Karam's finite-field theorem \[1, Theorem 12\] bounds the number of minimum decompositions up to equivalence. Theorem 1 bounds a space, not that number. For restrictions, Gowers's example in \[2, Proposition 2.1\] has rank four but no side-four box of rank four. For antichain supports Karam \[5, Corollary 2.8(iii)\] gives an exponential side bound for exact retention. Methawisal \[3\] obtains a positive fraction of the rank with linear sides, even with a single ordering for varying thresholds. Theorem 3 explains why one cannot replace the fraction by exact retention at that scale.

= Capturing many spaces with one polynomial

Regard $T$ as the multilinear form with this coefficient table on $V_i=F^(X_i)$. A factor is then a linear functional. We use the following form of the vanishing criterion of Sawin and Tao \[4, Lemma 1\]. Given lists of functionals in each slot, a decomposition using those factors exists if and only if $T$ vanishes on the product of their common kernels. Necessity follows by evaluation. For sufficiency, pick a basis of each factor span from the list and extend it to a dual basis. In the resulting expansion each nonzero coefficient has a listed basis factor in some slot; otherwise evaluation on the corresponding primal basis tuple contradicts vanishing. Assign each coefficient to one such factor and collect. Unused factors have zero partners.

Distinguish slot $d$ as the output. For subspaces $H_i subset.eq V_i$ in the other slots set
$ a=sum_(i=1)^r codim H_i, quad U(H)=span brace.l T(h_1,...,h_r,-) : h_i in H_i brace.r subset.eq V_d^*, quad m=dim U(H). $
The $a$ equations cutting out these spaces and a basis of $U(H)$ give a decomposition of length $a+m$ by the criterion. Conversely, start with a minimum decomposition and take the kernels of its input factors. The output factors span a space containing $U(H)$, by contraction. If containment were strict, replacing the output factors by a basis of $U(H)$ would save a slice. Thus they span precisely $U(H)$ and $a+m=k$.

*Lemma 4 (shared parameters).* For any $q>=1$ there is a space of dimension at most $N_r(q)$ over a rational function field over $F$ containing the scalar extensions of all $U(H)$ with $a+m<=q$.

*Proof.* Let $K$ be the rational function field over $F$ in the entries of matrices $B_i:K^q -> V_i ⊗_F K$, all independent indeterminates. Extend the multilinear form to $K$. Use the _same_ vector of $q$ formal variables $z$ in every slot. The polynomial
$ P(z) = T(B_1 z,..., B_r z,-) $
is homogeneous of degree $r$. Let $L$ be the $K$-span of its coefficient vectors. There are $N_r(q)$ monomials: each is indexed by a multiset of $r$ column indices. This groups the terms of the multilinear expansion by addition only; no factorial needs to be invertible.

Fix one tuple $H$ with $m>0$. Write $D$ for the direct sum of the quotient maps $V_i -> V_i slash H_i$ and $B$ for the vertical stack of the $B_i$. Choose bases in the quotients. The first $a$ columns of $D B$ form an invertible matrix $R$ over $K$: specialize the first $a$ columns of $B$ to lifts of the standard basis. For $1<=j<=m$ correct column $a+j$ by putting
$ z^((j)) = e_(a+j) - iota R^(-1) D B e_(a+j), $
where $iota$ includes the first $a$ positions. For $a=0$ no correction is needed. Now $D B z^((j))=0$, so $P(z^((j)))$ belongs to $U(H)$ after scalar extension, as well as to $L$.

Choose $m$ tuples in the product of the $H_i$ whose contractions form a basis of $U(H)$. In addition to the first $a$ specializations above, set the next $m$ columns of $B$ to these tuples. The corrections vanish, $R$ is the identity, and some $m$-row minor of the outputs is nonzero. Hence the outputs were independent over $K$. They span the extended $U(H)$. The specializations may differ with $H$; the coefficient space $L$ never changes. This also proves the assertion for finite ground fields, since the argument concerns formal identities rather than polynomial functions on $F^q$. #h(1fr) $square$

*Proof of Theorem 1.* Apply Lemma 4 with $q=k$. The preceding minimality argument places every output factor in one of the captured spaces. Independence of vectors over $F$ persists over $K$ by a nonzero minor. Thus their total span has dimension at most $N_r(k)$. Any slot can serve as output. #h(1fr) $square$

= Deleting coordinates uniformly

*Proof of Theorem 2.* Work on the current box, initially the full product. Choose one axis as output. Use the same matrices $B_i$ in Lemma 4 for all $s$ tensors. The sum of their coefficient spaces has dimension at most $s N_r(q)$. If the output axis has more positions, some nonzero linear functional $p$ over $K$ kills this sum. Choose a position $v$ with $p_v != 0$ and delete it.

Only now choose an extension $E slash F$ and a linear combination of the tensors over $E$. The relations still hold over the corresponding rational function field over $E$, and $p_v$ stays nonzero. Each coefficient vector for the combination is the same combination of the individual coefficient vectors, so $p$ kills them all. Apply Lemma 4 over $E$ to this tensor. Every residual with $a+m<=q$, including those defined using new subspaces over $E$, lies in the kernel of $p$ after scalar extension. In particular the coordinate projection deleting $v$ is injective on each such residual: the kernel of projection is the line through $e_v$.

Suppose a list of length $ell<q$ is feasible after deletion, with $b$ slices in the output direction. Take the kernels of the other factors over $E$ and form their residual on the table _before_ deletion. Its projection has dimension at most $b$, so its dimension $m$ is at most $b+1$. Thus
$ a+m <= (ell-b)+(b+1) <= q. $
The injectivity just proved gives $m<=b$. Use a basis of this residual in the output direction, retaining the prescribed input factors, and fill unused slots with zero slices. The vanishing criterion restores the list. Restriction always gives the forward implication.

Repeat until all sides meet the bound. Each step reduces total side length and preserves every required equivalence. Recompute the coefficient space for the current table at each step. No runtime bound for the symbolic selections is needed. #h(1fr) $square$

= Retaining the factors themselves

Deleting a position changes the space in which the factors live. Zero extension need not repair this: a nonzero factor may have had a nonzero entry at the missing position. Instead, we choose linear maps back to the original spaces.

*Theorem 2′ (prescribed factors).* Under the hypotheses of Theorem 2 one may choose a box of the same size and linear sections $D_i:F^(S_i) -> F^(X_i)$ of coordinate restriction. Apply the sections on their respective axes to the restricted tables, obtaining $T'_j$. For every $E slash F$ and $c in E^s$, the two tables
$ sum_j c_j T_j quad "and" quad sum_j c_j T'_j $
admit exactly the same lists of fewer than $q$ prescribed pairs $(i,f)$ with $f in E^(X_i)$. Only the partners of the factors may change.

Thus for a combination of rank $k<q$ one recovers all its minimum factor lists on the original alphabets, not just the counts per axis. For a single rank-$k$ tensor use $q=k+1$ for this guarantee. The sections depend on the input family; this is not reconstruction of the original entries outside the box.

*Proof.* Maintain active positions on each axis and sections whose images contain every corresponding fibre of the current tables. Initially take the identity maps. The current tables agree with the originals on the active box.

If an axis has more than $s N_r(q)$ active positions, take the polynomial relation from the proof of Theorem 2 on the current tables, using only active rows on this axis. Clear denominators. Its dot product with any affordable residual vector over any extension field is identically zero. Since that vector is constant in the indeterminates, each monomial coefficient of the relation kills it too. Take a nonzero coefficient vector $a$ and normalize it at an active position $u$ so $a_u=1$. This gives one equation over $F$, before choosing the extension or the combination.

Let $D$ be the current section in this direction and put $b=D e_u$. Apply
$ C y = y - (a^top y)b $
on every fibre in this direction. The other active entries are unchanged. As $a$ is supported on active positions, $a^top b=1$, so $C D$ kills $e_u$ and factors through deletion of $u$, giving the new section. Sections on different axes commute. This maintains both invariants and also shows that the final tables are obtained from the original box by applying the sections.

Fix a combination and a prescribed list of length $ell<q$, with $h$ output factors. Impose the other factors' kernel equations and write $R$ for the residual before the step. After the step it is $C R$. If either table admits the list, then $R$ or $C R$ lies in the span of the $h$ factors, by the vanishing criterion. In either case $dim R<=h+1$ and the total cost is at most $ell+1<=q$. Thus $a$ kills $R$, so $C R=R$ and the same factors work in both tables. Iterate. #h(1fr) $square$

= Supports with many indispensable coordinates

Use disjoint sets of vertices for the axes. Each edge consists of one vertex per axis, and the tensor is one on the edges and zero elsewhere. A cover is a set of vertices meeting every edge. Suppose the vertices have integer weights so that for each ordered pair of distinct edges some coordinate of the first has strictly smaller weight. Breaking ties arbitrarily gives an antichain in the product order.

*Lemma 5 (Sawin and Tao \[4, Proposition 4\]).* On such a support slice rank equals minimum cover size.

*Proof.* Assign each edge to a covering vertex and group by that vertex. The corresponding factor is its coordinate indicator. Conversely take the kernel spaces from a decomposition and choose echelon bases in increasing weight order. If an edge consisted entirely of pivot positions, evaluation on the corresponding basis vectors would isolate that edge: every other edge has a strictly earlier position in some slot. This contradicts vanishing. The nonpivot positions therefore cover, at total cost at most the length of the decomposition. #h(1fr) $square$

Call a last-axis vertex _critical_ if it occurs in some minimum cover. Such a cover must have an edge hit only there. Consequently the coordinate indicator occurs in a minimum decomposition, and deleting that position lowers the cover number by at least one. Any further restriction still has smaller rank. Distinct critical vertices thus count toward both lower bounds at once.

*Initial construction.* Take $t>=1$. In each of the first $r$ parts put vertices $X^i_j$ for $1<=j<=t$. For each tuple $e in {1,...,t}^r$ put the edge
$ (X^1_(e_1),...,X^r_(e_r), W_e) $
with its own last vertex $W_e$. Mark these $t^r$ last vertices. For each $i$ put a separate list $A_j$ on another of the first $r$ axes and a list $B_j$ on the last axis, suppressing $i$ in these labels. Add the pairs
$ A_j B_j, quad X^i_j A_j, quad X^i_j B_l quad (j != l " for the third kind"). $
Complete each pair with fresh private vertices in every missing part. To check the antichain condition, regard the $W_e$ also as private completions. Give all nonprivate vertices distinct positive integer codes, and each private vertex minus the sum of the codes on its edge. If one edge were coordinatewise below another, its nonprivate codes, with zero for missing entries, could only increase. At a missing position of the upper edge both vertices must be private, forcing the sum not to increase. Hence the partial edges agree, and so do their completions.

First replace every selected private filler of a pair by a real endpoint of that pair. This keeps the marks unchanged and cannot increase the unmarked cost. In the resulting cover, for one block $i$, let $m$ count the omitted $X$ vertices. If $m=0$, the matching $A_j B_j$ costs $t$ more, for a total of at least $2t$. If just $X^i_j$ is omitted, we must select $A_j$ and every $B_l$ with $l!=j$. These suffice together with the other $X$ vertices, at cost $2t-1$. If $m>=2$, all $B$ vertices and the $m$ corresponding $A$ vertices are forced, at cost at least $2t$ in all.

Thus every cover uses at least $b=r(2t-1)$ unmarked vertices. At equality in all block costs, some $X$ is omitted in each block, and their tuple forces an extra $W_e$. Conversely any prescribed tuple can be the omitted one, and adding just its mark completes the cover. The minimum is $b+1$ and every mark is critical. Adding disjoint edges on new vertices increases the minimum by one per edge without losing any critical marks. Order each new edge above the preceding support in one slot and below it in another. Taking $t=floor((k+r-1)/(2r))$ and padding to $k$ proves the first part of Theorem 3.

= Reusing the construction at the same order

The preceding construction spends about two vertices per available choice in each block. We now bring this cost down to one plus a term tending to zero.

*Lemma 6 (recursion).* Suppose an order-$(r+1)$ antichain has minimum cover size $b+1$, has $n>=1$ distinct marked critical vertices on the last axis, and every cover pays for at least $b$ unmarked vertices. There is an antichain of the same order with the same properties for
$ b' = r(n+b), quad n'= n^r. $

*Proof.* Take $r$ disjoint copies of the given support, on the same axes. Write $Y^i_j$ for mark $j$ in copy $i$. Add new $X^i_j$ in axis $i$ and new primary edges indexed by tuples of these choices, with fresh marked vertices $W_e$ as before. In block $i$ add a link from each $X^i_j$ to $Y^i_j$, privately completed in all other slots. Only the new $W_e$ are marked in the resulting support.

For the order, place all inner vertices in middle intervals, retaining their internal order. Order the copies forwards on each of the first $r$ axes and backwards on the last. Place the $X$ vertices above all inner vertices, increasing in $j$ within a block. Place link fillers below all inner vertices, decreasing in $j$ within a block, and place $W_e$ below all inner vertices in decreasing order of $sum_i e_i$.

Distinct copies are incomparable by their opposite orders. A link has both a high vertex and a low filler since $r>=2$; a primary edge has high vertices and a low last vertex. Both are therefore incomparable with inner edges. A link and a primary edge are incomparable at a filler and the last slot. Links in different blocks have distinct high slots, while links in the same block have opposite orders at their high slot and a filler. Finally, strict increase of any primary index without a decrease of another strictly decreases the last weight. This proves the antichain condition.

In each block the $n$ disjoint links cost at least $n$, in addition to at least $b$ inner vertices outside their marked endpoints. If every $X$ of a block is selected, its inner copy costs at least $b+1$ in addition to the $n$ selected vertices. Otherwise, when every block misses an $X$, a tuple of omissions forces a new mark. Hence the unmarked cost is at least $b'$ and the total is at least $b'+1$. For any prescribed tuple $e$, take all $X$ vertices except the specified one in each block and choose an inner optimum containing $Y^i_(e_i)$. This covers the links. Only the primary edge indexed by $e$ remains, and $W_e$ covers it. #h(1fr) $square$

*Completion of Theorem 3.* Retain any $n<=t^r$ marks of the initial construction, removing only the designation from the others. This cannot reduce the unmarked cost. Apply Lemma 6 and add disjoint edges to reach the requested rank. Lemma 5 and the critical-vertex observation give both conclusions on this one tensor. #h(1fr) $square$

*The family multiplier.* Give each coordinate a tag in ${1,...,s}$. Tensor $T_j$ ignores the tags except on the last axis, where it equals the original tensor when the tag is $j$ and is zero otherwise. A combination with coefficients $a_j$ pulls back the original tensor along the maps forgetting the tags and multiplies by the coefficient indexed by the last tag. Neither operation increases slice rank: absorb the multiplier into the factor containing the last variable. Fixing all tags to an index with nonzero coefficient recovers a nonzero multiple of the original tensor, so the rank is exactly $k$. For a box preserving each $T_j$, the last positions carrying tag $j$ must project to at least $b$ original positions. Otherwise restricting the original last axis to their projection would already drop rank, and copying, weighting and further restricting could not restore it. Summing over tags gives $s b$. #h(1fr) $square$

= Exact restrictions for arbitrary partitions

For a partition $pi$ of the axes a term of type $pi$ is a product $product_(B in pi) f_B(x_B)$ with one arbitrary function per block. A list is feasible if the tensor is a sum with one term of each indicated type. For a nonempty family $R$ of partitions write $rho_R$ for the minimum length using only members of $R$. This minimum exists by expansion in point masses. In particular, allowing every bipartition gives ordinary partition rank. As for slices, a restriction can be extended by zero: mask each factor on its own block.

Set
$ e_0=0, quad e_(n+1)=1+floor(n/2)e_n, quad C_r(q)=q^(r e_r). $

*Theorem 7.* For $s$ tensors of order $d>=2$, put $r=d-1$. At every threshold $q>=1$ there is a box $S$ with sides at most $s C_r(q)$ such that, for every extension $E slash F$ and every $a in E^s$, the table $U=sum_j a_j T_j$ and its restriction have exactly the same feasible lists of length less than $q$. Thus, simultaneously for every nonempty family $R$,
$ min(q,rho_R(U|_S))=min(q,rho_R(U)). $

For example, this first recurrence gives $s q^6$ and $s q^12$ in orders four and five. The order-four assertion covers the two crossing cuts $12|34$ and $13|24$ together. No grouping of variables is required. Theorem 12 extends the very factors given on the box. Theorems 13 and 14 improve the bounds in these two orders to the sharp powers for extension.
Theorems 22 and 23 give matching powers for extension in all orders $d>=4$.

Moreover the boxes can be chosen nested in $q$. Start with the entire domain for all sufficiently large thresholds. Descending from $q+1$ to $q$, apply Theorem 7 to the tensors already restricted to the current box. Feasibility for lists shorter than $q$ is preserved at both stages. The new box lies inside the previous one and satisfies the original bound at $q$, with no loss for nesting.

The rank statement gives Conjecture 11.4 (also 3.8) of \[2\]. Take $s=1$ for 11.2; taking $q$ equal to the original rank even preserves the exact rank over every extension, since a base-field decomposition remains available. For 11.5, take $G_(d,R)(q)=q$ and $F_(d,R)(q)=C_r(q)$ and test the nonzero base-field combinations. These bounds do not give full-rank boxes of side $q$ as in 11.3.

*Comparison.* Karam \[2, Proposition 3.7\] gives the optimal $s q$ for ordinary tensor rank. For general families his Theorem 1.4 and Proposition 7.1 allow different input and output rank thresholds. For full partition rank Draisma and Karam \[7\] give polynomial bounds with different thresholds over arbitrary fields; Methawisal \[3\] obtains proportional retention with linear sides over perfect fields. Over a fixed finite field, qualitative detection on bounded coordinate sets also follows from Blatter, Draisma and Rupniewski \[6\]: feasibility of a given list is preserved by linear maps on the separate axes. Here the thresholds coincide, the side bound is polynomial and independent of the field, and one choice works over all extensions.

== Separating a tensor from generated subspaces

On a set $A$ of axes write $V_D$ for the space of tables on the axes in $D subset.eq A$, including $V_emptyset=F$. Write products on disjoint axes as ordinary multiplication. Consider
$ M=sum_(j=1)^t g_j V_(D_j), quad g_j in V_(A without D_j). $
The supports of different generators can overlap in any way. A linear map on each axis acts on a product by applying the corresponding maps separately to its two factors. By the _transformed system_ we mean the sum generated by the transformed $g_j$ with arbitrary multipliers on the new axes.

*Lemma 8.* Over an infinite field, for any finite list of failures $T in.not M$ on the same $n$ axes, possibly with different systems of at most $t$ generators, there are common linear maps to spaces of dimension at most $(t+1)^(e_n)$ on each axis preserving every failure. Their entries may be required to lie in any specified infinite subfield.

*Proof.* Pad with zero generators. The assertion on no axes is immediate. Assume it for $n$ axes with width $b=(t+1)^(e_n)$ and consider $n+1$ axes. Choose an axis with letters $z$ and call the other axes $A$. We show how to remove one letter if the current size exceeds
$ (t+1)b^floor(n/2)=(t+1)^(e_(n+1)). $

First consider one failure. In the space $M+F T$, those generators with the chosen axis in their free multiplier allow an arbitrary contribution from the same local generated space $L$ independently in every row. All other multipliers are shared between rows. Include $T$ with a scalar multiplier. Modulo $L$, the resulting arrays of rows are precisely
$ z mapsto sum_i C_(i z) u_i mod L, quad C_(i z) in V_(A without D_i), quad u_i in V_(D_i), $
with at most $t+1$ summands. Denote this linear space of arrays by $W$.

Call a direction $a$ safe if $W$ contains no nonzero array $z mapsto a_z w$ with $w in V_A slash L$. Suppose every coordinate direction is unsafe. For each $y$ choose shared multipliers $u_(i y)$ realizing an array supported just at $y$, nonzero there. Then
$ H_(z y)=sum_i C_(i z) u_(i y) in L quad "if and only if" quad z != y. $
By induction compress the $n$ axes simultaneously for all diagonal failures against $L$. The off-diagonal memberships persist by linearity and the product rule. One functional killing the transformed $L$ is nonzero on all transformed diagonal entries: finitely many proper hyperplanes cannot cover a vector space over an infinite field. Applying it gives an invertible diagonal matrix. Each summand contributes a matrix of rank at most
$ min(b^abs(D_i),b^(n-abs(D_i))) <= b^floor(n/2), $
by factoring the pairing through either factor space. Rank subadditivity contradicts the number of letters.

Thus each failure separately has a safe direction. Safety means that the map $w mapsto (a_z w)_z mod W$ on $V_A slash L$ is injective. A maximal minor witnessing this is a nonzero polynomial in $a$. The product of one such minor per failure and all the coordinates of $a$ is still nonzero. Even with coefficients in the larger field, it cannot vanish on the entire grid over an infinite subfield. Thus we can take a common safe direction over that subfield with no zero coordinate.

Normalize $a_u=1$ at a chosen letter $u$. Replace row $z$ by row $z$ minus $a_z$ times row $u$, and remove the now zero row $u$. If a transformed target were representable, subtract the original shared terms with the multipliers in that representation. The residual rows modulo $L$ would have the form $a_z w$, with $w$ the residual at $u$. They belong to $W$ by construction, so all vanish. The local terms would then complete the original representation, a contradiction. Repeat on any oversized axis. #h(1fr) $square$

== Choosing original coordinates before choosing the field

*Lemma 9.* On one output axis of $s$ tensors with $r$ other axes, at most $s C_r(q)$ positions can have the following property: some combination over some extension has every other row in a generated space with at most $q-1$ generators, but this row outside it. The combination, field and space may all depend on the position.

*Proof.* Choose one witness per such position. Embed their finitely many fields into a common infinite extension compatibly over $F$. For two fields one can quotient their tensor product over $F$ by a maximal ideal, then iterate and adjoin an indeterminate. Membership in a fixed generated space is linear solvability, so nonmembership persists: apply a linear retraction onto the smaller field to any proposed multipliers.

Use Lemma 8 on the $r$ input axes for the exceptional rows of these witnesses. Each position now has a tuple of $s$ transformed rows in a space of dimension at most $s(q^(e_r))^r$. These tuples are independent. Indeed, to isolate a given position, combine the components using its witness coefficients and reduce modulo its transformed generated space. This linear test kills every other tuple but not that one. #h(1fr) $square$

*Proof of Theorem 7.* On any oversized axis delete a position not exceptional in Lemma 9. If a combination on the remaining box has a prescribed representation of length below $q$, let $B_j$ be the block containing the output axis in term $j$. The product of the other factors of that term is a generator $g_j$. Its free multiplier uses the axes of $B_j$ other than the output. Every surviving row belongs to this generated space. By the choice of the position so does the deleted row. Use its multipliers to fill the missing values of the $B_j$ factors. This restores the entire list. Restriction gives the other implication. Repeat on the current box until the size condition holds. Finally the truncated rank depends only on which lengths below $q$ are feasible using the chosen family. #h(1fr) $square$

== Essential singleton factors

*Theorem 10 (one space over the ground field).* Fix an axis $i$. There is a space $Y_i subset.eq F^(X_i)$ of dimension at most $s C_r(q)$ with the following property. For every $E slash F$ and every combination $U$ over $E$, consider all expressions
$ U=f(x_i) H(x_1,...,x_(i-1),x_(i+1),...,x_d) + W $
where $W$ realizes a list of fewer than $q$ partitions over $E$ and $U$ does not realize that list. Every such $f$ belongs to the $E$-span of $Y_i$. This includes every singleton factor in every minimum decomposition of length at most $q$, even as the extension, combination and allowed family vary.

*Proof.* Form the generated space $M$ from a realization of $W$ as in Theorem 7. Then the rows satisfy
$ U_v - f(v)H in M quad (v in X_i), quad H in.not M. $
Indeed, membership of $H$ would let us realize $U$ by choosing the multipliers row by row. For a singleton in a minimum decomposition, delete its term and take $H$ to be the product of its other factors.

We prove the bound for all profiles $f$ satisfying these row conditions for _any_ system of fewer than $q$ generators. Let $A subset.eq F^(X_i)$ be their common annihilator: $sum_v a_v f(v)=0$ in the field of each profile. Finitely many profiles suffice to define $A$, since each strict decrease of the intersection lowers its dimension. As in Lemma 9, amalgamate their fields into $K$ over $F$. Adjoin an indeterminate $u$ and use Lemma 8 over $K(u)$ for the failures $H in.not M$, with the common maps chosen over $F(u)$. Write $P$ for their product.

Over $F(u)$ the map
$ a mapsto (P(sum_v a_v (T_j)_v))_(j=1)^s $
has rank at most $s C_r(q)$. Every kernel vector annihilates each selected profile: take the corresponding combination and reduce modulo the transformed $M$, where the class of $P(H)$ is nonzero. Clear a common denominator in $F[u]$ and compare powers of $u$ over $K$. Every coefficient vector lies in $A$, so the kernel lies in the $F(u)$-span of $A$. Thus $codim A <= s C_r(q)$. Take $Y_i=A^perp$: over each $E$, the solutions of the same ground-field linear equations are exactly its scalar extension. #h(1fr) $square$

== Decoding with prescribed singleton blocks

*Theorem 11 (prescribed values).* In Theorem 7 one can choose a box with the same side bound and linear sections of its coordinate restrictions, as in Theorem 2′. For every extension and combination, the original and decoded tables admit exactly the same lists of fewer than $q$ partitions with _every singleton factor prescribed_ on its original axis and, simultaneously, every block factor prescribed on its own retained coordinates. The lists need not be minimal.

*Proof.* On the current tables choose an oversized axis $i$. Take a nonzero ground-field functional $a$ supported on its active letters annihilating the space of Theorem 10, including all the profiles in its proof. Normalize $a_u=1$ at an active letter. For any combination $U$, put $Delta=sum_v a_v U_v$. We show that replacing each row $U_v$ by $U_v-b_v Delta$ for any vector $b$ preserves the required tests.

Suppose a realization is given at either endpoint. Form the row system $M$ from its factors off the blocks containing $i$. Let $L$ be the sum of just the terms with nonempty free domain, so that we may adjust their multipliers without touching a singleton. The other terms have scalar multipliers. For $c=0$ or $c=b$, according to the endpoint, we have $U_v-c_v Delta in M$ for all $v$.

We claim $Delta in L$. Otherwise take a functional $lambda$ vanishing on $L$ with $lambda(Delta)=1$. Project by $x mapsto x-lambda(x) Delta$. The image of $M$ is again a system of the same length: keep $L$ and project only the generators with scalar multipliers. This new space excludes $Delta$ and contains every $U_v-lambda(U_v) Delta$. Hence $v mapsto lambda(U_v)$ is a profile from Theorem 10. Its pairing with $a$ is both zero and $lambda(Delta)=1$, a contradiction.

Express $Delta$ using only the adjustable terms. Adding or subtracting $b_v$ times their multipliers now moves the realization to the opposite endpoint without changing any singleton factor, including on the other axes. As in Theorem 2′, take $b$ to be the current section applied to the coordinate vector at $u$, delete $u$ from the active set, and update the section. The section identity gives $b_v=0$ at each surviving letter. Only factors containing $i$ change, and their corrections vanish whenever their $i$-coordinate survives, regardless of all other coordinates. Thus the move preserves each block's own restriction, in either direction. Iterate, recomputing the space of profiles on the current tables. #h(1fr) $square$

== Extending a given decomposition

*Theorem 12 (extension from the box).* Let $S$ and $D_i$ be the box and sections of Theorem 11. Put $S_B=product_(i in B) S_i$. Over any extension $E slash F$, let $U$ be any combination of the original tables. Suppose that on the box we are given
$ U|_S = sum_(j=1)^ell product_(B in pi_j) a_(j,B), quad a_(j,B):S_B -> E, quad ell < q. $
There are factors $u_(j,B)$ on the full blocks giving this same sum of products for $U$, with
$ u_(j,B)|_(S_B) = a_(j,B) quad "for every" j,B. $
For singleton blocks one can simultaneously take $u_(j,{i})=D_i a_(j,{i})$, extending the scalars of $D_i$ to $E$.

*Proof.* First extend the given decomposition to the decoded table. Release one axis $i$ at a time. In each product apply $D_i$ along the unique block containing $i$. Every other factor is independent of that coordinate and passes unchanged through the linear combination. The resulting sum therefore agrees with the decoded table on the enlarged domain: this table agrees with $U$ on the box and its fibres are fixed by the sections. No observed value changes. After all axes have been released, use Theorem 11 backwards, prescribing the resulting singleton functions everywhere and the original data $a_(j,B)$ on each $S_B$. This gives the required realization of $U$. #h(1fr) $square$

In particular, for the crossing cuts $12|34$ and $13|24$, all four supplied matrices extend together, entry for entry on their respective submatrices. There is no requirement that the extensions of the larger factors be linear functions of the supplied matrices, or that a lift be unique.

= The sharp exponent for lists in order four

*Theorem 13.* In order four one can replace $C_3(q)$ in Theorems 7 and 10–12 by
$ 3 q^3 floor(sqrt(2q)). $
Conversely, over every field and for all sufficiently large $q$, some $s$ tensors require $Omega(s q^(7/2))$ coordinates on one axis even to preserve feasibility of a single prescribed list for each tensor. The same lower bound holds for the common space in Theorem 10.

== Low-rank matrix tests

Put $r=floor(sqrt(2q))$. We first improve the width in Lemma 8 on three axes to $B=q r$ for systems of fewer than $q$ generators.

On two axes, the annihilator of any local system $L$ of fewer than $q$ generators is spanned by matrices of rank at most $r$. To see this, separate any $T in.not L$. A nonzero constant generator with both axes free is impossible. Quotient each axis by the span of the generators supported on that axis alone. The kernel on the product is the sum of the two singleton cylinders, as one sees in adapted bases. Thus the image of $T$ lies outside the span of the remaining fixed matrices. Together with $T$ these span a space of dimension at most $q$.

Over an infinite field, a matrix space of dimension less than $binom(m+2,2)$ is detected injectively by at most $m$ row and column contractions in total. Induct from $m=0$. If some row contraction has image of dimension at least $m+1$, use it and apply induction to its kernel. Otherwise the images of all coordinate rows have dimension at most $m$. The same $m$ generic column contractions are injective on each of these finitely many spaces, by nonvanishing of minors. This proves the claim. Since $q<binom(r+2,2)$, a functional separating the image of $T$ from the fixed matrices pulls back to a sum of at most $r$ rank-one functionals. Pulling back through the singleton quotients does not increase rank. Separation of every outside vector proves the spanning assertion.

In the one-axis step of Lemma 8 choose a finite spanning set of these functionals on the other two axes. Fix one such $lambda$. Applying it row by row to $W$ gives a space of scalar columns of dimension at most $q r$: a shared multiplier on one axis contributes at most the matrix rank of $lambda$, and a scalar or a multiplier on both axes contributes at most one. Choose a direction $a$ outside all these spaces for all the systems. This is possible when there are more than $B$ rows, also over the specified infinite subfield, by the polynomial argument of Lemma 8. If $(a_z w)_z in W$, then every $lambda$ kills $w$, so $w=0$ in the quotient. This proves safety. Iterate on the three axes.

== Three sets of probes

We now separate all the selected failures by one linear map with at most $3 B q^2$ scalar outputs. It need not be a product of three maps. After the preceding compression pad each axis to $B$ coordinates. Take independent generic changes of basis and retain entries where at least two of the three indices are at most $q$. Call these indices low.

For each failure quotient out the singleton generators as before. If their spans have dimensions $a_i$, eliminate the first $a_i$ coordinates on axis $i$ using these spans. Their initial minors are invertible in generic coordinates. Explicitly, subtract from each later coordinate a combination of the first $a_i$ coordinates killing the span. Thus zero on the retained entries implies zero on the corresponding quotient entries, now with $q-a_i$ low indices. The resulting coordinates are generic on each quotient: conditional on the initial pivot functionals, the correction maps each later functional surjectively onto the annihilator of the span. The three choices are independent.

Consider the residual $R$ of the target minus any proposed representation on the compressed product, after these quotients. Write the three quotient spaces as $A,B',C$. At a fixed coordinate $c$ of $C$, the matrix $R_c$ belongs to
$ S_c + U_c ⊗ B' + A ⊗ V_c. $
Here $S_c$ is spanned by the target slice, fixed full slices and the generators on $A,B'$; $U_c,V_c$ are the slice spans of generators on $A,C$ and $B',C$, respectively. The sum of the three dimensions is at most $q-sum_i a_i$. These spaces do not depend on the proposed multipliers.

If $R_c$ vanishes on the low rows and on the low columns, then $R_c=0$. Indeed, eliminate $U_c,V_c$ by their first row and column pivots. On the quotient each low width remaining is at least $dim S_c$. The low rectangle detects the image of $S_c$: any $h$-dimensional matrix space is detected by $h$ pairs of row and column evaluations, since such evaluations span the dual, and generic rectangles of widths at least $h$ contain such tests. Thus $R_c$ belongs to the two cylinders. In the adapted coordinates it is supported on the pivot rows or columns, where it is zero. The elimination uses only low pivots, so preserves vanishing on the two strips.

These tests hold simultaneously. Conditional on the basis of $C$, the other two bases are generic, and the same reasoning applies cyclically. There are finitely many slices and systems. All pivot and injectivity requirements are nonvanishing minors after clearing denominators, so the bases may again be chosen over the specified infinite subfield.

For low $c$ both strips vanish by the choice of probes. Thus the entire slice vanishes. Applying this on each axis gives zero wherever even one index is low. Now both strips vanish for arbitrary $c$, so every slice is zero. The discarded singleton cylinders restore membership on the compressed product, which was impossible. Hence the probe map $P$ satisfies $P(T) in.not P(M)$ for every selected failure.

The proofs of Lemma 9 and Theorem 10 use only this separation property and the output dimension of $P$. The former counts independent tuples; the latter uses the coefficients of a kernel over $F(u)$. Thus both bounds improve to $3s B q^2$. The deletion, nesting and factor extension arguments then apply unchanged.

== A list that requires more than cubic side length

Fix $k>=2$, set $t=k^2$, and take three input spaces $X,Y,Z$ of dimensions $t+k,t+k,t k+1$. Describe a bipartition by its block away from the output axis. Use the list
$ t " copies of " X, quad t " of " Y, quad k^2-1 " of " X Y, quad t " of " X Z. $
It has length $4t-1$. Feasibility says precisely that the output rows lie in a common generated space of this type.

No such space is the whole product. Quotient $X,Y$ to dimension $k$ killing the respective singleton generators. Some nonzero matrix functional $lambda$ kills the $k^2-1$ projected pair generators on $X Y$. Contracting with it maps the product onto $Z$, but each generator on $X Z$ with its free $Y$ multiplier contributes at most $k$ dimensions. Their total is less than $dim Z$.

Conversely, let $lambda$ be any matrix functional of rank $k$ on $X,Y$, and $alpha$ any nonzero functional on $Z$. The hyperplane killed by $lambda ⊗ alpha$ is generated by this list. Use bases for the left and right kernels of $lambda$ as the singleton generators. On the two $k$-dimensional quotients use a basis of the hyperplane annihilated by $lambda$ for the pair generators. It remains to generate $ker alpha$ after contraction. Divide a basis of that kernel into $t$ groups of $k$ vectors. In paired bases for the nonsingular pairing, an $X Z$ generator with those vectors as its $k$ rows produces their span on contraction as the $Y$ multiplier varies. Lift back to the original spaces.

Rank-$k$ matrices span the dual matrix space over every field. Each matrix unit is the difference of two rank-$k$ matrices: use a partial permutation matrix with the desired row occupied and desired column unused, and add the unit. Hence the displayed product functionals contain a basis of the full dual. Use its dual basis as the output rows of a tensor. All rows together fail the list, but omitting any one leaves rows inside the corresponding generated hyperplane. A further restriction cannot destroy the resulting realization. Every list-preserving box must therefore retain all $(t+k)^2 (t k+1)$ output positions.

Each coordinate indicator on that axis is also a factor as in Theorem 10: realize the other rows with zero at the omitted row and add it back as one term. For $s$ tensors place disjoint copies on the output axis, zero elsewhere. Taking $k=floor(sqrt(q/4))$ proves both lower bounds. This example does not exclude shorter decompositions with a different list. #h(1fr) $square$

= Extending the factors in order five

*Theorem 14.* In order five one may replace $C_4(q)$ in Theorems 7 and 10–12 by $O(q^(11/2))$. Over every field the smallest worst-case side bound for Theorems 11 and 12 is $Theta(s q^(11/2))$. The lower bound holds even if the extension need not use prescribed linear sections for singletons.

The distinction between a list and a decomposition matters here. An omitted row can have a different obstructing system from every other omitted row. We force the factors specifying that system to remain visible.

== Pivot coordinates

Work over an infinite field and use independent generic bases on the input axes. Concretely, first use matrices of independent indeterminates, and work over their rational function field. Order the tuples of positive coordinate indices by increasing product, breaking ties lexicographically in a fixed axis order. Comparisons within a fibre agree with the induced order on the varying axes.

For a subspace $M$ call an index a pivot if its evaluation on $M$ is independent of all earlier evaluations. Write $I(M)$ for the pivot set. At a nonpivot $z$ subtract from evaluation at $z$ its unique expression on $M$ in earlier pivot evaluations. The resulting functional $lambda_(M,z)$ annihilates $M$.

The pivots form a downset for coordinatewise comparison. Otherwise lower a pivot index on one axis to get a nonpivot. Exchange the two basis rows on that axis in its dependence equation, using the corresponding automorphism of the rational function field. Each earlier index stays earlier than the original pivot: if it used the lower row, cancel the common index in the comparison, and otherwise it stays unchanged or decreases. This contradicts independence.

As in Theorem 13 quotient out singleton generators first. Use at most $q$ generators counting the target as one full generator. Every surviving fixed support has at least two axes. For a pivot $x$ the whole initial rectangle ending at $x$ consists of pivots. Its volume is therefore at most the sum, over generators, of the products of its free side lengths. Writing $x_(1) <= ⋯ <= x_(n)$ for the sorted indices on $n$ axes gives
$ x_(1) x_(2) <= q. $

For a proper subset $S$ of the axes let $M_S$ be generated on $S$ by the generators of $M$ fixed entirely within $S$. Then $I(M_S)$ times the whole complementary grid consists of pivots of $M$: restrict a proposed dependence to the local system times arbitrary complementary tables and isolate the complementary coordinate. In particular the unique new pivot of $M+F T$ for $T in.not M$ projects to a nonpivot of every such $M_S$. There is exactly one new pivot because independence persists on enlarging a space and the dimensions differ by one.

== A bound on the next index

Set $B_2=q$. Call a tuple admissible if its two smallest indices have product at most $q$ and $x_(j)<=B_j$ for $j>=3$. Let $R_k$ bound the matrix ranks, across every cut, of the functionals $lambda_(M,z)$ on $k$ axes for admissible nonpivots $z$ of systems with fewer than $q$ generators. Use nondecreasing widths with $B_(k+1)>=q R_k$.

We claim that the new pivot is admissible and that a functional at any admissible nonpivot is supported on admissible indices. Here and below the target, when included, is counted separately from the fewer than $q$ generators of $M$.

Suppose a pivot of the system under consideration has its $k$ smallest indices on $S$, with admissible tuple $z$ there, and all other indices larger than $B_(k+1)$. If $z$ is not a local pivot, apply
$ lambda_(M_S,z) ⊗ e_y^* $
for every complementary index $y$ in the initial complementary rectangle. These tests are independent on the system: each leading coordinate is a distinct pivot by the downset property, and the corrections use earlier coordinates. Local generators contribute zero. Each other generator has a fixed axis outside $S$. Expand the functional across the cut between its fixed and free axes inside $S$. Each of the at most $R_k$ products leaves just one fixed tensor times arbitrary free coefficients outside $S$. Thus, if the complementary rectangle has volume $V$ and smallest side $b$, each generator contributes rank at most $R_k V/b$. Even $q$ generators give less than $V$, a contradiction.

This proves the claim for the new pivot by taking the first violated width. For the support claim, argue successively through the widths. The pair condition already holds on every pivot and on the designated nonpivot. If a support entry violates the next width, fix its complementary indices as above. The resulting nonzero fibre annihilates $M_S$, so it contains a nonpivot of $M_S$ with nonzero coefficient. The designated nonpivot cannot occur in this fibre: too many indices are large. Thus the entry is an ambient pivot. The preceding widths already hold throughout the support, so its $S$ indices are admissible and are its $k$ smallest. This is exactly the contradiction just proved. The induction uses only ranks on strictly smaller sets of axes.

On two axes every supported entry is in the first $floor(sqrt(q))$ rows or columns, giving $R_2=2 floor(sqrt(q))$. On three axes consider the flattening with rows indexed by the last axis. The first $q$ rows cost at most $q$ in rank. In later rows all pivot pairs on the other axes are inside the low square. Each such pair occurs at all first $q$ row indices by downward closure. The low cube sees at most $(q-1)q$ dimensions from the generators, so at most $q-1$ distinct pairs occur there from the later rows. The designated nonpivot adds at most one. If a side is short, truncate the cube; if the row axis is short there are no later rows. Thus $R_3=2q$ works simultaneously across the three cuts.

Take $B_3=2q floor(sqrt(q))$ and $B_4=2q^2$. The new pivot's functional separates the target from the system on the admissible entries. Undo the singleton quotients using the low pivots of Theorem 13. This increases each index bound by at most $q$ and only uses earlier indices for corrections. A common region is the union over axis permutations of boxes with sides
$ 2q, quad 2q, quad B_3+q, quad B_4+q. $
It has $O(q^(11/2))$ entries. The generic quotient coordinates are justified as in Theorem 13. For each failure keep a nonzero maximal minor of the augmented evaluation matrix on the common region; the rank without the target cannot increase on specialization. Together with the basis determinants these finitely many conditions can be met over the specified infinite subfield. Thus the same probes work simultaneously and the proofs of Lemma 9 and Theorems 10–12 apply.

== A pencil with a large matrix rank

Let $A,B,C$ have dimensions $2,t,t+1$. Use $t-1$ generators on $A B$ and $t+2$ on $A C$. Their cylinders have total dimension at most
$ (t-1)(t+1)+(t+2)t=2t(t+1)-1. $
One choice generates exactly the kernel of the functional $L$ with two matrix slices $[I_t space 0]$ and $[0 space I_t]$. Indeed, take bases of the kernels of contraction into $C^*$ and $B^*$, respectively. The displayed matrices have no common right kernel and the first has full row rank, so these are the stated numbers of generators.

Any other functional annihilating the cylinders has slices $L_i H=G L_i$ for common matrices $H,G$: each contraction factors through the corresponding surjective contraction of $L$. Thus the first $t$ rows of $H$ are $[G space 0]$ and the last $t$ are $[0 space G]$. The overlap makes each diagonal of $G$ constant, with zeros below the first entry of its first column and above the last entry of its last column. Hence both matrices are scalar and the annihilator is a line. In particular the rank across $B | A C$ is $t$. No restriction on characteristic is used.

== Linking two sectors

Put $t=k^2$, $k>=2$. Use input axes $X,Y,C,D$ with
$ X=X_0 ⊕ X_1 ⊕ X_(star), quad Y=Y_0 ⊕ Y_1 ⊕ Y_(star), quad C=C_0 ⊕ C_1, quad dim D=t^2+1, $
where the sums are direct. The dimensions on the two sectors $(X_i,Y_i,C_i)$ are respectively
$ (t+k,t+k,t k+1), quad (2,t+1,t), $
and $dim X_(star)=dim Y_(star)=t+1$. On the first sector use any of the basis functionals $L_0$ from Theorem 13, and on the second use the pencil $L_1$ just constructed, with its rank-$t$ axis on $C_1$. Extend both by zero. Extend their kernel generators by zero on the fixed blocks, leaving the multipliers arbitrary. Each embedded kernel is in the generated space by using sector-supported multipliers. The sum $L_0+L_1$ annihilates the whole space because each fixed block is nonempty and confined to its sector.

Choose $v_i$ in sector $i$ with $L_i(v_i)=1$. Add the generator $v_0-v_1$ on $X Y C$. On the direct sum of the two pure sectors this generates, together with the previous terms, the kernel of $L_0+L_1$. We make no assertion that it generates every mixed-sector entry.

For a coordinate functional $delta$ on $D$, add $t$ generators on $C_1 D$ (extended to $C D$). Group a basis of $ker delta$ into $t$ batches of $t$ vectors. As in Theorem 13, the rank-$t$ pairing of $C_1$ with $X_1 Y_1$ realizes each batch under contraction with $L_1$. Every generator is now annihilated with all its multipliers by $(L_0+L_1) ⊗ delta$. On the first sector times $D$ they generate exactly $ker(L_0 ⊗ delta)$: transfer the residual $v_0$ coefficient to $v_1$ by the link, generate its $D$ vector in the second sector, and subtract the kernel residual there.

Use the dual basis to the $L_0 ⊗ delta$ on the first sector times $D$ as the primary output rows. There are
$ (t+k)^2(t k+1)(t^2+1) $
such rows. For any one of them the corresponding system contains every other primary row but not that row.

== Making every input coordinate visible

For each coordinate pair $(i,j)$ of $X,Y$ outside $X_0 times Y_0$ add one fresh output row, a point mass at $(i,j,c,d)$. On $X_(star) times Y_(star)$ choose the labels $c,d$ to cover all coordinates of $C,D$ respectively; $(t+1)^2$ pairs suffice. Elsewhere use a fixed $c_0$ in $C_0$ and any fixed $d_0$.

Write $x=dim X$, $y=dim Y$. The list of $x-1$ singleton slices on $X$ and $y-1$ on $Y$ is infeasible. Otherwise nonzero forms on $X,Y$ killing their respective singleton spans would have product annihilating every row. The primary rows span the first sector times $D$, and the added rows test every remaining pair, so this product would be zero. Deleting any coordinate of $X$ or $Y$ makes the list feasible. Deleting any coordinate of $C$ or $D$ empties some marked pair; cover every other pair by the coordinate slices avoiding that pair. Thus even preserving this one list forces all input coordinates to remain.

The witness system for any primary row can include all marker rows. Add singleton generators for $X_(star),Y_(star)$, and coordinate pair generators on $X_1$ with $c_0$ and on $Y_1$ with $c_0$. All are annihilated by the same separating functional. The total length is
$ (4t-1)+(2t+1)+1+t+2(t+1)+2+(t+1)=10t+6. $
Both lists have length below $12t+8$. If a primary row is omitted, realize the remaining rows with its system. All fixed blocks lie on the fully retained input axes. Extending this decomposition would have to keep those generators unchanged, which the omitted row forbids. Disjoint output copies give the factor $s$; choose $k=floor(sqrt((q-8)/12))$ for large $q$. This also forces the bound for Theorem 11: apply the sections to the factors of the restricted decomposition to obtain a decomposition of the decoded tensor, then prescribe those traces on the original tensor. This proves Theorem 14. The argument does not rule out a different realization of the same list. #h(1fr) $square$

In fact this particular linked list works on the full tensor if the factors may be reselected: replace the link by $v_0$. The entire first sector is then generated. Thus the obstruction to extending given factors is not by itself an obstruction to realizing their list.

= How the exponent grows with the order

*Theorem 15.* Write $n=d-1>=2$. In Theorems 7 and 10–12 one can take a side bound $O_n(s q^(c_n))$ with $c_n=O((3/2)^n)$. For every field, preserving prescribed lists alone requires $Omega_n(s q^(l_n))$ in the worst case, where
$ l_(2m+2)=3 dot 2^m-1, quad l_(2m+3)=9/2 dot 2^m-1 quad (m>=0). $
The lower bound also holds for Theorem 10. In particular no polynomial in the order can bound the necessary exponent.

*Upper bound.* Continue the pivot construction. For $n$ axes, all admissible entries lie in the union of the $n!$ permuted boxes of widths $q,q,B_3,...,B_n$. Write $V_n$ for the volume of one such box. Assign overlaps to just one box. Each part of a normal relation has rank at most $sqrt(V_n)$ across every cut, by taking the smaller matrix dimension. Thus we may take
$ B_(n+1)=max(B_n,ceil(q n! sqrt(V_n))). $
The probe count after restoring the singleton pivots is $O_n(V_n)$ since all widths are at least $q$. For instance, starting at $c_4=11/2$, one may take $c_(n+1)=1+3c_n/2$: the exponent of $B_4$ is at most $1+c_4/2$ and this inequality persists. This gives the claimed growth rate.

== Packing equations on new axes

For the lower bound we construct, on the $n$ inputs, a list of fixed supports for which no system spans the whole product but one system generates a hyperplane. Put $t=k^2$, with $k>=2$. Costs below are $O_n(t)$. The annihilator of a generated space is described by equations: fixing a generator imposes one scalar equation for each coordinate of its free multiplier.

Start with axes $X,Y$ of dimensions $t+h k,t+k$, where $h=2^m$. Use $t$ singleton generators on each, and $h k^2-h$ pair generators. For _any_ choice quotient the axes to dimensions $h k,k$ killing the singletons. It suffices to find a nonzero annihilator on this quotient, as its pullback kills the original system. We do all subsequent dimension counts on the quotient, including the count of free $Y$ coordinates. The annihilator has dimension at least $h$. In a chosen realization take the singleton spans to be the full quotient kernels. Choose the pair generators to leave precisely $h$ forms, each the identity pairing of $Y$ with its own block of $k$ coordinates in $X$. Contracting these forms by the $k$ coordinate vectors on $Y$ gives $h k$ independent forms on $X$.

Maintain a set $J$ of free axes with product dimension $r$, initially $Y$ with $r=k$. If the distinguished residual forms are $L_1,...,L_b$, all $b r$ contractions by coordinate vectors on $J$ are independent on the other axes. The same holds with any subset of $J$: fix the omitted coordinates in a proposed dependence. Consequently one new generator free on that subset, fixed on the remaining old axes and on a new axis, can impose _arbitrary_ equations on the $b$ residual coefficients along the new axis, as many as the subset product. Indeed the independent forms give a surjection onto the desired scalar values, separately at each new coordinate. On any other new axis the multiplier remains free, so the same equations act separately at each of its coordinates.

When $b=2L$, append axes of sizes $a=t r+1$ and $a+1$. For each pair of residual forms impose the pencil equations above: $a-1$ on the first new axis and $a+2$ on the second. In an arbitrary realization the old annihilator had dimension at least $2L$. Whatever the new generators, the remaining dimension is at least
$ L(2a(a+1)-(a-1)(a+1)-(a+2)a)=L. $
In the distinguished realization there is one surviving form per pair, with the two old coefficients given by $[I_a space 0]$ and $[0 space I_a]$. Include the first new axis in $J$. The contractions are again independent: in a relation, take the coefficient of each contraction of the first old form of each pair. The first matrix then gives all the coefficients separately. The new product dimension is $r a=r(t r+1)$.

The shift by one makes the packing exact. For each pair use $t$ batches of size $r$ on each new axis, with all of the old $J$ free. This accounts for $a-1$ equations on each. For the last three equations on the second axis fix every old axis, giving three batches of size one. There are no unused slots, as required for the dimension lower bound in arbitrary realizations.

After $m$ steps one form remains in the distinguished realization. For odd $n$ append one more axis of size $t r+1$. Use $t$ generators with free axes $J$ to impose $t r$ equations leaving one coordinate. Every realization still has a nonzero annihilator. Lifting the distinguished generators through the initial quotients gives the entire hyperplane because the singleton cylinders supply their kernel.

== Turning a hyperplane into required rows

The orbit of a nonzero form under independent invertible maps on the axes spans the whole dual, even over the two-element field. Indeed the span of invertible matrices contains each off-diagonal matrix unit by subtracting the identity from a transvection. It is closed under multiplication, so contains the diagonal units too; dimension one is immediate. Acting with matrix units on a nonzero coefficient gives every coordinate form.

Select a basis from this orbit and take its dual as the output rows. The whole basis cannot lie in a system of the prescribed type. Omitting one row leaves the others in a realizable hyperplane. As in Theorem 13, this gives both the list obstruction and the coordinate indicators in Theorem 10. Disjoint output copies multiply both bounds by $s$.

Initially the volume has exponent two in $t$. For $n=2$ it suffices to start with a one-point quotient and no pair generators, then add the same $t$ singletons on each axis. At step $j$, starting with $j=0$, the two new axes each have exponent $(3/2)2^j$ since $r$ changes to $r(t r+1)$. The optional final axis has exponent $(3/2)2^m$. Summation gives the displayed $l_n$. With $K_n t$ an upper bound for the list length take $k=floor(sqrt((q-1)/K_n))$ for all sufficiently large $q$. #h(1fr) $square$

= The sharp extension bound in order six

*Theorem 16.* In order six the worst-case side length for Theorems 11 and 12 is $Theta(s q^(17/2))$ over every field. The upper bound also applies to Theorems 7 and 10. For lists alone Theorem 15 gives a lower bound of order $s q^8$.

== Summing the ranks of the two large indices

It suffices for the upper bound to take $R_4=O(q^2)$ in the pivot argument. Consider a normal relation on four axes at an admissible nonpivot. Singleton cuts already have rank at most $B_4=2q^2$ by the support assertion. For a cut into two pairs the entries with an entire side low (indices at most $q$) have rank at most $2q^2$, by assigning the overlap to one side. Every remaining entry has exactly two high indices, one on each side. It suffices to treat the cut $A D | B C$ and the region $q<c<=d$, with $c,d$ on $C,D$ respectively. There are only constantly many choices of axes and orderings.

Write $I=I(M)$ and let $J$ be the projection to $A B$ of pivots with both $C,D$ indices high. Assume these high indices exist on both axes. The downset $J$ is contained in the low square. Moreover $abs(J)<=q-1$: the product of $J$ with the low $C D$ square consists of pivots, and the low four-dimensional box sees at most $(q-1)q^2$ dimensions. All local pivots of $M_(A B)$ are in $J$ by the local product property.

For $c>q$ let $Z_c$ consist of local nonpivots $z$ with $(z,c,c) in I$. Let $W_c$ be the span of their local normal relations, regarded as matrices on $A B$. Put $w_c=dim W_c=abs(Z_c)$ and let $r_c$ be the larger of the dimensions of the joint row span and joint column span of these matrices. Their common support is contained in $J$.

We claim $c w_c<=q r_c$. Assume $w_c>0$. All $w_c c^2$ tests
$ lambda_(M_(A B),z) ⊗ e_i^* ⊗ e_j^*, quad z in Z_c, quad 1<=i,j<=c, $
are independent on $M$: they have distinct leading pivots by downward closure. Each generator contributes at most $c r_c$ dimensions. A generator on $A B$ contributes zero. One fixing one low and one high axis uses at most $r_c$ directions on its free low axis for each free high index. Fixing both low axes and one high axis costs at most $c$; fixing one low and both high axes costs at most $r_c$. A generator on $C D$ alone contributes at most $w_c<c$ since its high matrix is fixed. A full generator costs one. These cases prove the claim.

Let $u(j)$ and $v(j)$ be the sizes of row and column $j+1$ of $J$, zero beyond the grid. For every $j>=0$,
$ r_c <= j w_c + u(j)+v(j). $
Indeed the first $j$ rows of each basis matrix cost at most $j w_c$ dimensions altogether, and all later rows are supported on the first $u(j)$ columns. Apply the same argument to columns. Taking $j=floor(c/(2q))$ absorbs the first term into $r_c/2$. Each $j$ occurs at most $2q$ times and each sequence sums to $abs(J)$. Hence
$ sum_(c>q) r_c <= 8q abs(J) <= 8q^2. $

Set aside the $C D$ fibre containing the designated nonpivot, if present; it costs at most $q$ in rank here. Each remaining $A B$ matrix at $(c,d)$ annihilates the local system, since its multipliers can be isolated at that pair. Its local nonpivot coordinates lie in $Z_c$ by downward closure from $d$ to $c$. Thus it belongs to $W_c$: subtract the indicated normal relations and an annihilator supported only on local pivots must vanish. At fixed $c$ the $B$ directions therefore have joint dimension at most $r_c$, bounding the rank across $A D | B C$. Summation proves the required rank bound on the same relation for every cut. Consequently $B_5=O(q^3)$ and the common probe count is $O(q^2 B_3 B_4 B_5)=O(q^(17/2))$.

== Linking a second time

Use the four-axis construction in Theorem 14 before adding any markers or starred summands. It costs $(4t-1)+(2t+1)+1+t=7t+1$ generators. Write $P=X_0 ⊗ Y_0 ⊗ C_0 ⊗ D$ for its primary subspace. For each member of a basis of $P^*$ we have a form on the whole product killing the system, whose kernel on $P$ is generated there. This is all the first sector of a link needs.

Adjoin a separate sector, by direct sums on the four axes, of respective dimensions $2k,k,t k,t k+1$. Use the distinguished construction of Theorem 15 with $h=2$ directly on the initial quotients. It gives a hyperplane whose defining form has rank $k dot t k=t^2$ across $Y C | X D$. It costs $2t-2$ pair generators and at most $t$ and $t+1$ batches for the two pencil axes. Here the last batches may use zero equations to fill unused slots: only this chosen hyperplane, not a statement for arbitrary generators, is needed.

Link the two systems by one generator on all four axes, as before. Append an axis $E$ of dimension $t^3+1$. To generate the kernel of a coordinate functional on $E$ after contraction, use $t$ generators on $Y C E$ in the new sector, with $t^2$ vectors per batch. The argument with $v_0-v_1$ shows that the resulting system contains all but one of the dual basis rows on $P ⊗ E$ and excludes the remaining one. Its length is at most
$ (7t+1)+(4t-1)+1+t=12t+1. $

Adjoin $2t$ fresh coordinates to each of $X,Y$ and $t$ to $C$. For each $X Y$ pair outside $X_0 times Y_0$ add $t$ point masses on separate new output rows, with distinct $C$ labels at that pair. For pairs with both coordinates fresh choose the labels to cover every coordinate of $C,D,E$ separately. There are $4t^3$ slots; the three axis lengths are $2t k+2t+1,t^2+t k+2,t^3+1$, respectively. Cycling through each alphabet independently suffices. At all other marked pairs use the fresh $C$ labels. The $5t$ fresh singleton generators cover these markers and are killed by the extended forms.

With $x=dim X,y=dim Y$, consider the list with $x-1,y-1,t-1$ singleton slices on $X,Y,C$. If feasible, contracting by nonzero forms killing the $X,Y$ singleton spans leaves at most $t-1$ directions on $C$. Choose an $X Y$ pair where the product of these forms is nonzero. On a primary pair the span of the primary rows gives every direction on $C_0$ after contraction and evaluation on $D,E$. On any other pair its separate marker rows give $t$ independent directions. Both are impossible. Deleting a coordinate on $C,D$ or $E$ removes a marker from some doubly fresh pair. Avoid this pair with the $X,Y$ slices and cover its remaining markers with at most $t-1$ slices on $C$. Deletion on $X$ or $Y$ is immediate.

Thus all inputs must remain, again pinning every fixed generator. Both lists have length less than $18t$ for $k>=2$. The number of compulsory output rows per copy is
$ (t+k)^2(t k+1)(t^2+1)(t^3+1). $
Taking $k=floor(sqrt(q/18))$ and disjoint copies proves the lower bound. #h(1fr) $square$

= A smaller common probe in order four

*Theorem 17.* In Theorem 13 one may also use the bound
$ C_3(q) = binom(2q+1,3) + 12/35 sqrt(8/27) q^(7/2). $
In particular the leading coefficient in the upper bound drops from $3 sqrt(2)$ to $8 sqrt(2)/(35 sqrt(3))$. We do not assert that this coefficient is optimal.

*Proof.* We use the generic pivot coordinates of Section 9 on three input axes. The improvement comes from charging the rank of a matrix and the position of a specified entry to the _same_ set of pivots.

For each failure quotient out the singleton generators, of span dimensions $a,b,c$ on the three axes. Count the target as one full generator. Write $d$ for the number of generators fixed on the first two axes, $h$ for those fixed on either other pair and $g$ for those fixed on all three. Thus $Q=d+h+g<=q-a-b-c$. A generator fixed on no axis must be zero and may be discarded. Write $M$ for the quotient system before adding the target. The normal functional at the new pivot kills $M$, detects the target and is supported entirely on pivots of the augmented space.

Consider a nonzero entry of this functional. Permute the axes so that its indices $x,y,z$ have $z$ largest. Every raw entry used on undoing the singleton quotients has indices $X<=a+x$, $Y<=b+y$, $Z<=c+z$. If $z<=q$, then $x y<=Q$ by the pivot rectangle bound and $x+y<=Q+1$. Thus $X+Y+Z<=2q+1$.

Suppose $z>q$. Let $J$ be the fibre of the augmented pivots at level $z$, and $j=abs(J)$. Write $r$ for the matrix rank of the functional at this level. We claim
$ j z <= d z + h j + g, quad z <= h r + g, quad 2(x+y-1) + (r-2)_+^2 <= 2j. $
Here $v_+=max(v,0)$. For the first inequality the augmented space interpolates arbitrary values on $J times [z]$: by downward closure these are independent pivot evaluations. Each crossing generator uses at most $j$ distinct multiplier entries there. For the second inequality contract on the first two axes with the level-$z$ matrix. The result can be any column on $[z]$, by prescribing one entry per level and setting the others on $J$ to zero. The $d$ generators contribute nothing, since the functional kills them with arbitrary multipliers on the third axis. Each crossing generator contributes at most $r$ dimensions. Finally $J$ contains the first row and column out to $y$ and $x$. Deleting these lines leaves rank at least $u=(r-2)_+$. Its supporting downset contains the triangle of positive indices with sum at most $u+1$: a missing pair $(i,j')$ would cover the support by the first $i-1$ rows and $j'-1$ columns. This costs at least $u^2/2$ additional places.

Since $z>Q$, the first inequality gives $j<=Q$ by moving $h j$ to the left. Put $H=Q-j$. Then
$ h(z-j) + g(z-1) <= H z. $
Multiply $z<=h r+g$ by $z-j$. Since $j,r>=1$, this gives $z(z-j)<= r H z$, hence $z<= j+r H$. Combining with the rank charge gives
$ X+Y+Z <= 2q+1 + H u, quad 2H + u^2 <= 2(q+1-X-Y). $
Indeed $x+y<=j+1$ and $r<=u+2$. By the arithmetic-geometric mean inequality on $H,H,u^2$,
$ 27 (X+Y+Z-2q-1)_+^2 <= 8(q+1-X-Y)_+^3. $

Take the simplex of positive triples with sum at most $2q+1$ and the three regions beyond it given by this inequality, one for each choice of the last axis. No ordering of the restored coordinates is required. The simplex has $binom(2q+1,3)$ points. For each orientation the number of additional entries is at most
$ sqrt(8/27) sum_(X,Y>=1) (q+1-X-Y)_+^(3/2) <= sqrt(8/27) 4/35 q^(7/2). $
Indeed each summand without its prefactor is the midpoint value of the convex function $(q-s-t)_+^(3/2)$ on the unit square ending at $(X,Y)$. Integrating over the positive quadrant gives the bound.

The region is independent of the failure. As in Section 9 the nonzero augmented minors on it survive a common specialization over the specified infinite subfield. The resulting map separates the failures simultaneously. Lemma 9 and the argument for Theorem 10 therefore give the stated bound, and the same deletion and extension steps apply. #h(1fr) $square$

== Compressing the three arms together

*Theorem 18.* In order four one can also use
$ C_3(q) = 7193/24696 sqrt(8/27) q^(7/2) + O(q^3). $
This saves a fraction $1-35965/42336$ of the leading term of Theorem 17. The new probe is linear but its outputs need not be individual entries in any product basis.

*Proof.* Put $K=sqrt(8/27)$. Keep the entire cube with sides $2q$. Outside the cube orient each entry by its high axis, say the third. In the notation of Theorem 17, $Z>2q$ implies $z>q$, and the other quotient indices are at most $q$ by the pivot rectangle bound. Keeping the singleton dimensions in that proof gives
$ Z <= c+j+r H <= 2q+H u <= 2q+K(q+1-a-b-c-x-y)^(3/2). $
Here $2H+u^2<=2(q+1-a-b-c-x-y)$. In band $n q < Z-2q <= (n+1)q$, $n>=0$, set
$ L=floor(q+1-(n q/K)^(2/3)). $
Only bands with $L>=2$ matter. Every required entry satisfies
$ a+b+c+x+y <= L, quad X+Y<=L, quad X<=L-b-c, quad Y<=L-a-c. $
These inequalities hold also for entries introduced by undoing the quotient. In particular each band has three triangles of low coordinates, one per orientation. A system needing any part with $max(X,Y)>(1-t)L$ has two singleton dimensions summing to less than $t L$, though the pair can depend on the orientation.

*What can be omitted.* Process the three triangles together, in portions whose successive unions are downward closed in both low indices. At each stage use one linear map on the current portion, common to all failures still relevant. Require injectivity only on the image of each augmented space subject to zero entries in the cube and earlier portions of this band. These are finitely many subspaces. A generic map with as many outputs as their largest dimension is injective on each: preserve a maximal minor for a basis of each image. Relevance conditions below are nested, so every system tested at a stage has been tested at all earlier stages. Thus zero probe outputs imply zero entries up through every stage needed for separation.

Here is a bound on that dimension. In the third arm, at each $X>a,Y>b$ use the evaluation corrected on all three axes by the initial singleton pivots. Corrections on the high axis use only the cube. Corrections on the two low axes use only earlier or current entries. On the conditional space these are therefore tests of the current portion alone, with distinct leading entries and triangular lower terms. They annihilate the singleton cylinders. All remaining generators together give at most $3q^2$ dimensions in the test values: each free axis has at most $q$ positions per arm in a band, and the corrected free factors are evaluated at those positions. Consequently one may subtract the number of such tests from the number of entries, adding back $3q^2$ per portion. With short axes one may pad the original tables and fixed factors by zeros before starting: a representation after padding would restrict to one before padding.

*The area calculation.* Normalize low coordinates and singleton dimensions by $L$, writing $a,b,c$ again for the normalized dimensions. In each unit triangle the area saved counts points above both corresponding singleton dimensions. For a lower bound increase the largest dimension until $a+b+c=1$. This preserves any constraint on the sum of the two smallest. The full saved area over the three triangles is then $(a^2+b^2+c^2)/2$.

Write $w=1-max(X,Y)$ and $y=min(X,Y)$ in normalized coordinates, and let $E_t$ denote $w<t$ in all three triangles. Put
$ e=1/(14 sqrt(12)), quad p=15e, quad m=13e, quad r=7e, quad k=m/2. $
Use the upward closed tail
$ D: quad w<p quad "and" quad (y>r " or " w<m). $
Process first its complement, then $D without E_k$, then $E_t without E_(t/2)$ for $t=k,k/2,k/4,...$ . Stop when $t L<=1$, since the integer tail is then empty. The core needs only $a+b+c<=1$ before normalization. For the second portion the two smallest dimensions must sum to at most $p$, and for each subsequent shell at most $t$. These are necessary conditions for needing any entry in that tail.

For the core the saved area removed with $D$ is at most $sum_(d in (a,b,c)) G(d)$, counting repetitions, where
$ G(d)=(p-d)_+^2-2(p-m)(r-d)_+. $
This counts the two sectors with smaller coordinate subject to $d$, ignoring the constraint on the larger coordinate. When two dimensions are below $p$, each such $G(d)$ is at most $(1/3-d)^2$ and the largest squared deviation covers both. When just one is below $p$, the excess of the full saving over $1/6$ is at least $3/4 (1/3-d)^2$. On $[0,r]$ and $[r,p]$ the difference $G(d)-3/4 (1/3-d)^2$ is convex, and at $0,r,p$ it is at most $e^2$ (at $r$ use $97>=56 sqrt(3)$). Thus the core saves at least $1/6-e^2$.

For the remaining portions sort $a>=b>=c$ and put $s=b+c<=p$. On $0<=y<=w<p$ the six sectors together have saving multiplicity
$ (1+bold(1)_(w<s))(bold(1)_(y>b)+bold(1)_(y>c)). $
Indeed the largest dimension cannot be assigned to the smaller coordinate; if assigned to the larger coordinate it requires $w<s$. Integrating gives the saving on $E_t$, for $t<=p$:
$ F_t=cases(t^2-t s+b^2+c^2 & "if " s<=t, (t-b)_+^2+(t-c)_+^2 & "if " s>=t). $
For a relevant dyadic shell $s<=t$. If $s<=t/2$, subtraction gives $F_t-F_(t/2)=3t^2/4-t s/2>=t^2/2$. Otherwise replace the two positive-part squares in $F_(t/2)$ by ordinary squares to obtain the same bound. These shells save $2k^2/3$ in total, up to the final rounding.

It remains to price the stepped portion. Removing $E_p without D$ subtracts $(2e+(s-m)_+)sum_(d in (b,c))(r-d)_+$ by the multiplicity formula. Subtract also $F_k<=sum_(d in (b,c))(k-d)_+^2$. The saving on $D without E_k$ is therefore at least
$ p^2/2 + sum_(d in (b,c)) ((d-k)_+^2-2e(d-r)_+) - (s-m)_+ sum_(d in (b,c))(r-d)_+. $
The summands in parentheses are nonnegative: for $d>=r$ each is $(d-r-e/2)^2$. If both dimensions are at least $r$, the last term vanishes; if both are at most $r$ it costs at most $e^2/4$. In the mixed case write $b=r+v,c=r-u$. When $s>m$ the excess over $p^2/2$ is at least
$ (v-e/2)^2-(e+v-u)u = (v-(e+u)/2)^2+3/4 (u-e)^2-3/4 e^2. $
Adding the three savings gives at least
$ 1/6-e^2+p^2/2-3/4 e^2+2k^2/3 = 2/9+11/3136. $
The original area is $3/2$, leaving the stated fraction.

Each portion has a bounded number of straight edges. Counting lattice cells meeting these edges costs $O(L+1)$ per layer, hence $O(q^2)$ per band per portion, including the generator allowance. There are $O(sqrt(q))$ bands and $O(log(2q))$ portions per band. The omitted end of the geometric series costs only $O(1)$ per layer. The sum of the uncompressed band volumes is at most $(12K/35)q^(7/2)+O(q^3)$: integrate $3/2 (q-(z/K)^(2/3))_+^2$ over $z>=0$; using left endpoints at spacing $q$ costs at most one initial band by monotonicity. Rounding $L$ changes this by $O(q^(5/2))$. This proves the bound. The common choice over a prescribed infinite subfield follows by keeping one separating augmented minor per failure in the composite map, as in Theorem 17. #h(1fr) $square$

= Generic tests and the height of a pivot

A specified functional and a generic functional can require different ranks. In this section _dense on the dual_ means that no nonzero polynomial in the values on a basis vanishes on all the tests. Work over an infinite field, extending scalars first if necessary.

*Theorem 19.* On every $D$-dimensional space of rectangular matrices the restrictions of matrices of rank at most $floor(sqrt(D))$ are dense on the dual. This is sharp on a full square. In particular let
$ M_(i j) = sum_(l=1)^a A_(i l) B_(j l)^top + sum_(l=1)^b U_(j l) C_(i l)^top $
be matrices of one shape, where all $A_(i l),B_(j l),U_(j l),C_(i l)$ are column vectors. Let $D$ denote the dimension of the span of the $M_(i j)$. For every linear functional $f$ on that span, over _any_ field,
$ "rank"([f(M_(i j))]_(i,j)) <= (a+b) floor(sqrt(D)). $
Equality occurs, for example, for all matrix units of a square, $a=1,b=0$, and the trace.

*Proof.* If the dimension is less than $(a+1)(b+1)$, some $a$ row contractions and $b$ column contractions together detect every nonzero member. Indeed, if some coordinate row has image dimension at least $b+1$, take it and induct on its kernel with one fewer row. This case cannot occur at $a=0$. Otherwise the same $b$ generic columns detect every coordinate row, by simultaneous nonvanishing of finitely many minors.

Take both budgets equal to $m=floor(sqrt(D))$. Regard the contractions as the columns of $U,V$. The derivative of $(U,V) arrow.r U V^top$ maps onto the dual after restriction: its annihilator in the space is precisely the common kernel just excluded. This suffices in every characteristic. Translate any proposed polynomial relation to the image point; its lowest nonzero homogeneous part would vanish after substitution of the surjective linear part. For the second assertion preserve a nonzero minor by a rank-$m$ test. Each simple test contributes rank at most $a+b$ by factoring the two sums. Scalar extension preserves both ranks and the span dimension. #h(1fr) $square$

== Several axes at once

*Lemma 20.* On $k>=2$ axes let $S$ be the sum of $d$ spaces each generated by one fixed tensor with at most one free axis, together with at most one further fixed tensor. Tests of rank at most $m=max(1,d)$ on _each_ single-axis flattening are dense on $S^*$. For $k>=3$ and $d>0$ this universal cap cannot be decreased.

*Proof.* Pad short axes by zero. Use generic coordinates and compare the lists of pairs (index, axis name) sorted in decreasing order, lexicographically. Cancelling a common pair preserves order, so the downset proof of Section 9 applies. A pivot rectangle of largest side $z$ has volume at most $d z+1$. Hence at most one index exceeds $m$. For any given high index on one axis, the number of pivot tuples there is at most $m$: each occurs at all levels up to that index and the other indices are low. For $d=0$ the conclusion is immediate.

Parametrize the tests by an arbitrary core of side $m$ on every axis, acted on by one rectangular matrix per axis. At the coordinate inclusions, varying the core tests the whole low cube. Process the high (index, axis) pairs in increasing order. On tensors vanishing on the cube and all earlier high blocks, the current low slice ranges over a space of dimension at most $m$: its dimension is the number of new pivots there. Earlier tuples with two high indices add no pivots. Varying the corresponding row of the inclusion tests this slice against the $m$ slices of the core, without touching any other one-high block. A generic core detects each of these conditional spaces: for one block its slices are arbitrary, and finitely many open conditions can be met together. The derivative is therefore onto the dual, as in Theorem 19. For sharpness take $d$ independent fixed tensors with one common free axis of length at least $d$. The resulting values form a generic matrix of rank $d$ on that cut. #h(1fr) $square$

== Isolating a high corner

Use the order of Lemma 20 on the singleton quotients. Take the normal separator at the new pivot of the augmented space as in Theorem 17: it kills the original space and is supported on augmented pivots. The support condition is essential. Suppose the low axes form a proper nonempty subset and the remaining axes have indices $z_i$ in a nonzero entry of this separator. Assume every one of these indices exceeds every low index in its fibre of nonzero entries. Write $b=min_i z_i$, $V=product_i z_i$. Work on the high rectangle with those sides, and on the low box of indices strictly below $b$. Let $S$ be the local space on this low box from the generators fixed entirely on low axes. We may further project each low axis linearly, provided the nonzero functional slice factors through those projections. Use $S$ for its projected image as well.

For a generic decomposable direction $v$ in the high rectangle, the augmented space contains, after these restrictions and projections, a tensor $w(v) ⊗ v$ with $w(v) in.not S$. Indeed take the last nonzero low entry of the functional at the high corner. It is an augmented pivot. Choose an augmented tensor vanishing at all earlier entries and nonzero there. At every other point of the high rectangle its entire low box vanishes, since decreasing a high coordinate takes precedence over any change of low coordinates. The corner slice pairs nontrivially with the functional slice, which kills $S$. Now vary the first $z_i$ basis rows on each high axis by independent invertible combinations. The pivot pattern persists on a nonempty open set by maximality of all generic prefix ranks. The fixed low functional slice still pairs nontrivially with a choice of corner slice: solve by the same nonzero minor as at the identity, keeping free variables fixed. Undoing these changes gives the assertion, since inverse images of the last coordinate vectors range densely over the product directions.

Suppose tests given by a polynomial parametrization have rank at most $R$ across every required nontrivial low cut, with $R>=1$, and are dense on the dual of $S+F w$ for each such extra vector $w$. If $h$ generators meet a high axis and split the low axes, and $g$ more meet a high axis without splitting the low axes, then
$ b <= h R + g. $
Indeed after contraction by a test, the nonlocal generators have combined image dimension at most $(h R+g)V/b$: each fixes at least one high coordinate axis, and splitting the low axes costs at most its test rank. The local generators need not vanish under the test.

To remove their contribution, regard evaluations of low tensors as polynomials in the test parameters. Write $L_0$ for the evaluations of $S$. Among nonempty open sets of admissible direction parameters choose one minimizing the dimension of the span $L$ of $L_0$ and the evaluations of its chosen $w(v)$. Shrinking to any further nonempty open set leaves that span unchanged. We can choose $V$ finite groups of directions, each spanning $L$ by its evaluations modulo $L_0$, so that every transversal is a basis of the high rectangle. At each step avoid the finitely many spans of earlier partial transversals; decomposable directions span the high space.

If $b>h R+g$, the determinant of any $V$ contracted nonlocal columns vanishes identically. Apply this to lifts of a transversal, subtracting their local terms. Modulo sums of products containing a local evaluation, the determinant is a nonzero scalar times the product of the $V$ chosen evaluations. Thus, writing powers for spans of products,
$ L^V = L_0 L^(V-1). $
This is impossible. If $D=dim S>0$, iteration bounds $dim L^n$ by $dim L^(V-1) binom(n-V+D,D-1)$ for $n>=V$. Yet even one extra vector gives $D+1$ algebraically independent evaluations by density, so $dim L^n>=binom(n+D,D)$. For $D=0$ the product identity already contradicts a nonzero evaluation. This proves the inequality.

== Consequences for orders four and five

*Theorem 21.* In Theorems 7 and 10–12 one may take
$ C_3(q) = binom(2q+1,3) + 12/35 sqrt(4/27) q^(7/2), $
or, with the band compression,
$ C_3(q) = 7193/24696 sqrt(4/27) q^(7/2) + O(q^3). $
In order five, at every nonzero entry of this normal separator, the two largest quotient indices in increasing order are at most
$ max(q, max_(0<=d<=q) (q-d) floor(sqrt(d+1))), quad max(q, floor(q^2/4)) $
respectively. The maxima use integer $d$. These are upper bounds, not claims of optimal leading coefficients for the common box.

*Proof.* In Theorem 17 order triples by increasing sum of $4^(i-1)$ over their three indices $i$, breaking ties lexicographically. Thus decreasing the largest index dominates every change among strictly smaller indices. Choose the common basis to maximize the ranks of all sets of entry readings of each augmented space, and also to give faithful initial singleton readings. These are finitely many open conditions. On each quotient the same maximality holds under permutations of the surviving indices and under invertible mixing of a high prefix: the quotient is represented by tensors vanishing on the discarded slabs, since correcting those slabs subtracts singleton terms. Append the slab readings to each requested set of entries and subtract their rank. Permutations or mixing on the surviving coordinates preserve the slab kernel, so maximality upstairs suffices. Swapping two comparable positions axis by axis gives downward closure: an entry earlier than the smaller position remains earlier than the larger one after the swaps.

At level $z>q$, every pair in $J$ lies strictly below $z$ on both axes by the pivot rectangle bound. Put
$ ell=j+1-x-y, quad k=1+floor(sqrt(ell)). $
The first $k$ rows and first $k$ columns cover $J$, clipping at the available lengths. Otherwise downward closure gives a $k times k$ square off the first row and column, in addition to the $x+y-1$ places on those two lines. This contradicts $k^2>ell$.

These readings detect the local space $S$. Indeed a nonzero local matrix on the low square lifts to a tensor concentrated at level $z$. Its first nonzero low entry is a pivot there: entries outside the low square at this level come later. The same readings detect $S+"span"{w(v)}$ for every lifted direction above. The functional is supported on the cross and kills $S$ but not $w(v)$, so a combination vanishing on the cross has zero coefficient on $w(v)$ and hence vanishes. Parametrize rank-at-most-$k$ tests by sums of $k$ products. At the selected coordinate vectors, the derivative spans precisely the readings on the cross. It is therefore onto the dual of each enlarged space, giving the required density as in Theorem 19. The high-corner inequality gives $z<=h k+g$.

Multiply by $z-j$ as in Theorem 17 to get $z<=j+H k$, where $H=Q-j$. Since $k<=1+sqrt(ell)$ and $x+y<=j+1$, we obtain
$ X+Y+Z<=2q+1+H sqrt(ell), quad Z<=2q+H sqrt(ell). $
Now $27 H^2 ell <= 4(H+ell)^3$, with $H+ell<=q+1-a-b-c-x-y$. The simplex and band arguments apply unchanged with $K=sqrt(4/27)$.

For four input axes at a nonzero entry sort the indices increasingly. The two smallest have product at most $q$. If the third exceeds $q$, take the last two as high. Every nonzero entry of that fibre has its remaining indices at most $q$. There are at most $d$ local matrices for a cost of $d$; Theorem 19 gives the first bound. If the fourth exceeds the third and $q$, take it alone as high. For this step use the first bound whenever the fourth does not exceed that bound; otherwise every nonzero entry at that level has all three other indices strictly below it. The local generators have at most one free axis, so Lemma 20 bounds the fourth index by $(q-d) max(1,d)$ with $d$ now the number of local generators. Since $floor(sqrt(d+1))<=max(1,d)$ and $(q-d)d<=q^2/4$, the second bound always dominates the first. This proves both assertions. As before only finitely many augmented minors need survive specialization. #h(1fr) $square$

= Forcing the entire box with two lists

*Theorem 22.* Let $n=d-1>=3$ and put
$ b_1=b_2=1, quad b_3=3/2, quad b_4=2, quad b_(j+2)=2b_j quad (j>=3), quad p_n=sum_(j=1)^n b_j. $
For every sufficiently large $q$ and $s>=1$ there are $s$ zero–one tensors and two lists of fewer than $q$ bipartitions each such that any box extending every given decomposition of each tensor for those lists, preserving both factors on their respective retained blocks, is the entire box. Its output length is $Omega_n(s q^(p_n))$. The same arrays and lists work over every field. No prescribed linear decoder is needed.
If $s>=2$, there are such examples using just one common list.

The first exponents, starting in order four, are $7/2,11/2,17/2,25/2,37/2$. This strengthens the extension lower bounds, not the obstruction to preserving feasibility alone. The first list forces the first two axes. The other list tests one missing coordinate at a time; in particular the other axes need not be retained in advance.

== Auxiliary sectors of large matrix rank

Put $t=k^2$ for a large integer $k$. We first construct on $m>=2$ axes a system of $O_m(t)$ generators spanning a hyperplane $ker L$. For a nonempty proper set $J$ of its axes of product dimension $r=t^(b_(m+1)-1)$, the $r$ contractions of $L$ by the coordinate vectors on $J$ are independent. Axis $j$ has length $O_m(t^(b_j))$. We only need one chosen realization, so unused equation slots can be zero.

For $m=2+2u$ start with $h=2^u$ pairings on axes of lengths $h k,k$ as in Theorem 15, without the initial singleton kernels. Use a basis of their common kernel as generators. For $m=3+2u$ start instead on axes of lengths $2h,t,t+1$. Use the pencil of Theorem 14 in each of the $h$ two-dimensional blocks of the first axis. Its $t-1$ and $t+2$ generators all fix that axis, so the blocks are independent and leave precisely one form per block. In both seeds take $J$ to be the second axis. The contractions of all surviving forms on $J$ are jointly independent, by the disjoint first-axis blocks and the full row rank of the first pencil slice. Initially $r=k$ or $r=t$, respectively.

Pair the surviving forms and adjoin axes $A,B$ of lengths $a=t r,a+1$, leaving both free in all old generators. For each pair impose the $a-1$ and $a+2$ pencil equations on these two axes. A batch of up to $r$ equations on $A$ uses one generator fixed on $A$ and the old complement of $J$, free on $B$ and $J$. Indeed at each $A$ position joint independence lets us prescribe all the evaluations against the old forms and the coordinates of $J$, setting the other pairs' evaluations and unused slots to zero. Interchange $A,B$ for the other equations. This uses at most $t$ and $t+1$ generators per pair. The annihilator is precisely one form per pair, with the two pencil slices as coefficient matrices. Enlarge $J$ by $A$. As in Theorem 15, reading the coefficients on the first form of each pair proves independence of the new contractions. Thus $r$ becomes $t r^2$.

After $u$ steps a single form remains. The exponent of $r$ is $(3/2)2^u-1$ or $2 dot 2^u-1$ respectively. The appended axis exponents are $3/2,3/2,3,3,...$ or $2,2,4,4,...$, respectively, giving the claimed size bounds.

== Separating primary points

On $m$ inputs construct a product of distinguished coordinate subsets with
$ N_m=t^2 product_(j=3)^m (t^(b_j)+1) $
point rows. For every primary point $e$ a system of $O_m(t)$ generators contains all other primary point rows, and has an annihilator $lambda_e$ restricting to evaluation at $e$ on their full product. The fixed supports are independent of $e$. Start on two axes of length $t$ with the singleton slices avoiding the two coordinates of $e$.

For the next step take direct sums on each old axis with the auxiliary sector just constructed on $m$ axes. Extend the old and auxiliary generators by zero on their fixed blocks. Their free multipliers are unrestricted. The sum $lambda_e+L$, with each form extended by zero off its pure sector, kills both systems since every fixed block is nonempty. Link them with the full old generator $e-v$, where $e$ also denotes its point vector and $L(v)=1$ in the auxiliary sector.

Append axis $D$ of size $t r+1=t^(b_(m+1))+1$, free in all these terms. To exclude $(e,d)$ take batches of $r$ of the other coordinate vectors of $D$. For each batch $w_1,...,w_r$ add
$ sum_(nu=1)^r e_nu^J ⊗ w_nu $
fixed on $J$ and $D$, with $e_nu^J$ the coordinate vectors in the auxiliary sector. This time $J$ is _fixed_, not free. Contraction by $L$ with arbitrary multipliers on the old complement produces the entire batch span. The link transfers $e$ to $v$, and the auxiliary kernel corrects the residual, giving every desired row above $e$ except at $d$. All rows above the other primary points were already covered. The form $(lambda_e+L) ⊗ delta_d$ annihilates the system and detects the omitted point. No mixed-sector spanning is asserted. This proves the induction, with nested old alphabets and each final axis $j$ of length $O_n(t^(b_j))$.

== Marking without new output positions

Call the first three axes $X,Y,C$. Add one fresh letter $c_*$ to $C$, and disjoint fresh sectors $X_i$ to $X$ for $3<=i<=n$. Take $abs(X_3)=t$ and for $i>=4$ copy into $X_i$ the entire first alphabet of the unmarked construction on $i-1$ axes. Its other alphabets embed by nesting. Write $x=abs(X),y=abs(Y)$, both $O_n(t)$.

Use $s$ disjoint groups of $N_n$ output labels. Tensor $j$ has its primary point rows in group $j$ and zero primary contribution elsewhere. Add the same three arrays to each tensor:

- For $i>=4$ assign each letter on axis $i$ a different primary point of the prefix on $i-1$ axes with first alphabet copied to $X_i$. Put that point at the assigned letter, repeated at every output and every later tuple. There is room since $p_(i-1)>b_i$. All these points avoid $c_*$.
- Give each letter of $C$, including $c_*$, a distinct key pair in $X_3 times Y$. Put its point there at every output and every later tuple. This fits since $abs(C)=O_n(t^(3/2))$ and $t y>=t^2$.
- For every nonkey pair in $X times Y$ put a point at that pair and $c_*$, at a distinct existing output label, repeated over all later tuples. Leave one baseline label unused for these extra points. This fits since $x y=O_n(t^2)$ and $N_n>=t^2(t^(3/2)+1)$.

The three arrays and primary contribution are disjoint, giving zero–one tensors. For $n=3$ the first array is empty.

== Why extension forces all the letters

The first list consists of $x-1,y-1$ singleton cuts on $X,Y$. If feasible, nonzero forms $u,v$ killing the respective singleton spans would have product killing every $X Y$ slice. At $c_*$ subtract the baseline slice from each nonkey's assigned slice. This kills the common key and isolates that nonkey, so $u(x')v(y')=0$ for every nonkey. Since $v!=0$, $u$ is supported on $X_3$. At every $C$ letter now only the key can contribute to the contraction, so all key products vanish too. This contradicts nonvanishing. Deleting any $X$ or $Y$ letter makes this list feasible by coordinate slices, as does an empty box. Thus the first two axes are retained and every other retained set is nonempty.

For the second list concatenate the following systems. Interpret each fixed support as the block away from the output of a bipartition.

- The same $x-1,y-1$ singleton cuts, to avoid a specified key pair.
- For each $i>=4$, the prefix witness on $i-1$ axes in the copy at $X_i$, together with singleton cuts for all of $X$ outside $X_i$ and one singleton cut for $c_*$.
- The final primary witness with singleton cuts for all fresh $X$ letters and one for $c_*$.

In each test use only the indicated system. Set _both_ factors of every unused term to zero on their retained blocks. At a tuple with only one missing coordinate these unused terms still vanish under any extension: one whole block is retained.

If a $C$ letter is missing, avoid its key pair with the first system. No surviving entry uses that pair. The singleton factors are pinned on $X,Y$, so at the missing letter and that pair, with all other coordinates retained, the extension gives zero instead of one.

Inductively let the first $i-1$ inputs be retained and a letter of axis $i$ missing. Use the prefix witness excluding its assigned point. Every surviving point of that marker sector is generated; the extra singleton cuts cover everything else. Restrict this representation to the box. Every active fixed block is fully retained. At the missing letter fix retained output and later letters and restrict earlier inputs to the embedded unmarked prefix. The extra singletons disappear and the assigned point would be generated, a contradiction.

Finally, if an output in group $j$ is missing, use the last system for tensor $j$, excluding the corresponding primary point. The extra singleton cuts cover all markers. At the missing output restrict to the unmarked inputs: all active fixed factors are pinned and the excluded point would be generated. Repeating markers across groups avoided any assumption that a particular group survived the earlier tests.

Both lists have length at most $K_n t$ for a fixed $K_n$. Taking $k=floor(sqrt((q-1)/K_n))$ gives the asserted output length $s N_n$.

== A small box for all minimum ranks

In the two-list example even the exact slice and partition ranks of _every_ linear combination over every extension can be retained with just $s t+1$ output letters. For any nonzero coefficient vector $alpha$ both ranks equal
$ t + bold(1)_(sum_j alpha_j != 0). $
This also holds if the allowed cuts are precisely the types in the second list.

Indeed choose all keys in $X_3$ times the primary part of $Y$. Except for the nonkeys, every contribution then uses the same $t$ primary letters of $Y$, including in the prefix copies. The nonkeys use only $c_*$ and cancel when the coefficient sum is zero. This gives the upper bounds by singleton cuts.

In each output group reserve the same $t$ primary points forming a diagonal on the inputs. Use none of their labels for nonkeys. Pick one nonkey whose two letters are unmarked auxiliary letters outside the primary sets of $X,Y$; such letters occur already in the first auxiliary sector. Assign it a further output label whose primary point uses a $C$ letter outside the diagonal. Keep the reserved and further labels, the diagonal input letters, the two auxiliary letters, $c_*$, and one extra letter on every later axis.

Choose a group with nonzero coefficient and restrict to its reserved labels and the further label. The fresh first-axis sectors have disappeared. Only the $t$ diagonal points and the special nonkey remain, the latter with coefficient $sum_j alpha_j$ and constant on the later axes. On each later axis an invertible linear map fixing the diagonal units sends the all-ones vector to the extra unit. The resulting diagonal has the claimed partition rank by the argument below. This proves simultaneous equality, including when the special coefficient vanishes.

Even feasibility of the two specified lists for the individual tensors needs only the baseline and nonkey output labels, all of $X,Y,C$ and one letter on each later axis. The first-list contradiction still applies, while the second list already has enough $X$ singleton terms to cover the full tensor. Thus preserving feasibility and extending the actual factors differ on these same arrays.

== One common list with a guard tensor

For $s>=2$ start instead with $s-1$ data tensors. Keep only the second list and let $L$ be its length. Pad $X,Y$ with zero positions to length $L+1$ each, without changing the list. This is possible since $L>=x+y-2$. All other axes already have at least $L+1$ letters for large $t$. Add one tensor consisting of $L+1$ diagonal points, distinct on every axis.

A diagonal of $m$ nonzero entries needs at least $m$ bipartition terms. For matrices this is rank. In higher order let $a<m$ terms isolate the last axis. Contract it by a vector killing their last factors and nonzero on at least $m-a$ diagonal positions: restrict to those $m$ letters and set all free variables after elimination to one. Each remaining term still splits the surviving axes, so induction gives at least $m-a$ more terms. The case $a>=m$ needs no argument.

Thus the guard cannot realize the list. Losing any letter of $X$ or $Y$ leaves at most $L$ guard points, realizable by assigning one to each available term and padding with zeros. This forces both axes to remain, and rules out empty boxes. The second-list tests now work unchanged: extend the fixed factors by zero on the padding and restrict the contradiction back to the original alphabets. The output side is $(s-1)N_n>=s N_n/2$. #h(1fr) $square$

= The sharp extension exponent in every order

*Theorem 23.* With $p_n$ as in Theorem 22 and $n=d-1>=3$, the sharp worst-case side length for Theorems 11 and 12 over every field is
$ Theta_n(s q^(p_n)). $
The upper bound also applies to Theorems 7 and 10. In particular the exponent grows as $Theta(2^(n/2))$.

The lower bound is Theorem 22. For the upper bound we use a single pivot set. We will not need the pivot sets of smaller systems. A cut of the first few axes admits two ways to take a rank: put all the remaining axes on one side or put them all on the other. We keep track of which choice is inexpensive on each of a bounded number of boxes.

== Two prefix bounds

Fix a maximum number of input axes $n$. Take $M=n^n$ and the integer budgets
$ T_1=floor(sqrt(q)), quad L_1=1, quad L_2=T_1, $
$ T_j=4q M L_(j-1) quad (j>=2), quad
  L_j=2M T_(j-1) L_(j-2) quad (j>=3). $
Thus $2q L_j=T_(j-1)^2$ for $j>=3$. The budgets are nondecreasing, and $T_j=O_n(q^(b_j))$, $L_j=O_n(q^(b_(j+1)-1))$ by induction.

After removing singleton cylinders as in Section 9, adjoin the target as a generator fixed on all $m$ axes, $2<=m<=n$. The augmented space has at most $q$ generators, each fixed on at least two axes. Choose a functional on this space killing the old space and taking value one on the target. Write it in pivot evaluations, which form a basis of the dual. Call its coefficient table $f$. We use just two facts: its support consists of augmented pivots, and it annihilates every generator with nonempty free set, including all its multiples on that set. The target has no free axes.

In fact we may adjoin several targets within the same budget. The argument applies to every functional on the augmented space vanishing on the old one. Thus the same region preserves all linear relations modulo the old space, not just the nonmembership of a specified target. More generally, once the augmented space is fixed, we can choose the subspace to divide out _after_ choosing the region, provided it contains every generator with free axes and all its multiples. Indeed any nonzero class has a functional taking value one on it and vanishing on that subspace. If a representative agreed on the region with an element of the subspace, their difference would give this functional both values zero and one.

We first prove the rank estimates for a prefix of length $k$ assuming that on the support of $f$ the $j$th smallest index is at most $T_j$ for $j<=k$. We then use these estimates to prove the next support bound. The first bound follows from the initial rectangle at each augmented pivot: its two smallest sides have product at most $q$, as in Section 9.

Split every axis into intervals ending at the known thresholds, intersected with the actual range. If $k<m$, use one last interval for the entire remaining range. This gives at most $m^m$ cells. In each nonzero cell order the axes by interval, breaking ties by axis name. We never sort values within an interval. Consequently these are genuine product restrictions. For $i<=k$ the axis in position $i$ is bounded by $T_i$: any support point in this cell has at least $i$ indices at most $T_i$.

For a set $S$ of axes let $P(S)$ be the flattening rank of the restricted relation with rows on $S$ and columns on _all_ remaining axes. This is the dimension of the joint span of its $S$-slices. Adding an axis of length $l$ to $S$ increases the bound by at most a factor $l$, by splitting the new row index into its $l$ values. For the prefix $I_k$ of the first $k$ axes we prove simultaneously
$ min(P(S),P(I_k without S)) <= L_k, quad
  P(S)<=T_k L_k quad (S subset.eq I_k). $
The first bound gives a choice of side; the second holds on either side. When $k=m$ the two ranks in the minimum agree. Summing over at most $m^m<=M$ cells gives the required $R_m$.

For one axis the empty side costs at most one. For two axes the first has length at most $T_1$. The second estimates follow from the prefix volumes $T_1$ and $T_1 T_2$.

Suppose $k>=3$ and call the last two axes of the prefix $D,E$ in that order. Put $H=T_(k-1)$. If the $E$ index is at most $H$, both $D,E$ have length at most $H$ here. When they are on opposite sides, use the cheaper side on the first $k-2$ axes and multiply by $H$. When they are on the same side use the second estimate on the opposite side of the first $k-2$ axes. Both give at most $H L_(k-2)<=L_k$. For the second estimate multiply the preceding second bound by the length of $E$, giving at most $H^2 L_(k-1)<=T_k L_k$.

== The high slices

It remains to treat $E>H$. Fix the set $I=I_(k-1)$ of low axes and let the other $h>=1$ axes be high. Take the _full_ slices on $I$ at every tuple of high indices all greater than $H$. Let $W$ be their span and $w=dim W$. Their support on every low axis is at most $H$: otherwise fewer than $k-1$ indices would be at most $H$. Every slice annihilates the system local to $I$, since the high multipliers of a local generator are arbitrary.

For $S subset.eq I$ write $P_W(S)$ for the dimension of the span of all $S$-slices of members of $W$, and $U$ for the maximum of these dimensions. We claim
$ U <= M L_(k-2) (H+w). $
Split the low and high coordinates into the grid cells, at most $M$ in total. Within each relevant cell all the low axes precede all high axes. Its low slices span a space of dimension at most $w$: restricting low coordinates is a common linear map and restricting high tuples deletes columns. If $S$ omits the last low axis $D$ in this cell, the second bound for $k-2$ gives at most $H L_(k-2)$. Otherwise split the first $k-2$ axes into $S without {D}$ and $I without S$. If the former has joint rank at most $L_(k-2)$, adjoining $D$ costs a factor at most $H$. If the latter has joint rank at most $L_(k-2)$, each projected low tensor has rank at most $L_(k-2)$ across this cut of $I$, by transposing its flattening. Take at most $w$ basis tensors. Summing over cells by zero extension proves the claim.

Tensor a basis of $W$ with all coordinate evaluations on the initial high cube of side $H$. If $w>0$, every high axis contains this cube's full side. These $w H^h$ tests are independent on the augmented system: each supported low index came from a pivot at a high tuple above $H$, so the entire support of the tests consists of pivots by downward closure. Local generators contribute nothing. For a generator meeting the high axes let $S$ be its free low axes. For each setting of its free high axes the multipliers on $S$ are tested only against the joint $S$-span: contracting the fixed low axes gives linear combinations of its defining slices. Thus this generator contributes at most $H^(h-1) P_W(S)$ dimensions. Cancelling $H^(h-1)$ gives
$ H w <= q U <= q M L_(k-2)(H+w) = H(H+w)/4. $
Hence $w<=H$, whence $U<=2M H L_(k-2)=L_k$.

Thus _every_ subset of $I$ has joint rank at most $L_k$ in the original high cell. In the first prefix bound use the side avoiding $E$. For the second, adjoining $E$ costs at most $T_k$. This proves both prefix estimates using only the widths through $k$.

== Forcing the next width

Suppose $k<m$ and a support point has its last $m-k$ indices above $H=T_(k+1)$. Let $I$ now be its first $k$ axes. Form $W,w,U$ as before using this new threshold. We have $w>0$ and the same test count gives $H w<=q U$. Every contributing cell has exactly $I$ as its first $k$ axes, since all these low indices are at most $T_k$ and all the others exceed $H$. The extra restriction on the high tuple only deletes columns in cuts on either low side.

Fix $S subset.eq I$. In each cell the first prefix estimate bounds the rank on $S$ or on $I without S$ by $L_k$. In the latter case take a basis of at most $w$ low slices of the restricted table. Each has rank at most $L_k$ across this cut of $I$, so the joint rank on $S$ is at most $w L_k$. The same bound holds in the former case since $w>=1$. Summing gives
$ H w <= q U <= q M L_k w = H w/4, $
a contradiction. This proves the next width without any assumption on the remaining widths. At the end we also have the sharper pair condition from the pivot rectangle, so both smallest indices are at most $q$. Put $B_j=T_j$ for $j>=3$.

Finally the common probe after restoring singleton quotients lies in the union of permuted boxes of widths $2q,2q,B_3+q,...,B_n+q$, of total size $O_n(q^(p_n))$. The finite-minor specialization and simultaneous transfer of Section 9 apply without change, giving the stated linear dependence on $s$. #h(1fr) $square$

= Minimum ranks and nearly shortest decompositions

*Theorem 24.* Put $n=d-1>=3$ and let $e>=0$ be an integer. One box of sides
$ O_n(s q^(p_n-1/2) sqrt(1+min(e,q))) $
preserves every family rank truncated at $q$ and has the extension property of Theorem 12 for all lists of length $ell<q$ with $ell<=rho_R+e$ using partitions from $R$. Here $rho_R$ is the minimum for the combination under consideration, not the minimum for its prescribed list. The trace and singleton guarantees of Theorem 11 hold for these lists. All choices are simultaneous over families, combinations and extension fields. The boxes can be nested in both parameters with commuting projections for comparable parameters.

In particular, set $e=0$ to preserve minima. In order four the power drops from $7/2$ to $3$. The improvement comes from a constraint on matrices in a shortest decomposition, not from a different estimate of the volume of the universal box.

== A local price for replacing generators

Fix the family and a realization within $e$ of minimum. Form its row system on the $n$ input axes as in Theorem 7. Call an input axis allowed if the family contains the bipartition isolating that axis. A generator fixed on just one input axis can only come from such a cut. Quotient by all these singleton spaces. For a pair of quotient axes $X,Y$ (also denoting their vector spaces), let $W$ be the span of the projected generators fixed on exactly that pair. Then
$ dim(W ∩ (U ⊗ Y + X ⊗ V)) <= dim U + dim V + e, $
where $U subset.eq X,V subset.eq Y$ are subspaces and a disallowed axis must use the zero subspace.

Indeed keep original pair generators forming a basis modulo the two cylinders. Express the discarded ones through them and through slices on bases of $U,V$. Their coefficients on the remaining axes, including the output, are arbitrary for these replacement slices. The error in lifting the quotient is absorbed by the existing singleton generators. The retained pair generators keep their original factorizations, even if the pair had been partitioned into two blocks. A violation would save more than $e$ terms.

The inequality persists under purely transcendental extension. Here is a specialization that needs no regularity assumption on a chosen basis. Fix a monomial order. For a rational subspace $S$ let $S_0$ be the ground-field span of the leading coefficient vectors of all polynomial vectors in $S$, using the largest monomial across the entire vector. Then $dim S_0=dim S$. Indeed, clear denominators to obtain a nonzero polynomial vector $p$ unless $S=0$. Pick a coordinate $i$ with nonzero leading coefficient in that vector. The subspace cut out by zeroing coordinate $i$ loses one dimension. Its specialization also has codimension one in $S_0$: for every polynomial vector $u$ in $S$, the vector $p_i u-u_i p$ vanishes there, and its coefficient at the product of the two leading monomials is the corresponding pivot elimination on their leading vectors, possibly zero.

Specialize $U,V$ and the sum of $W$ with the cylinders. The specialized sum contains the constant generators of $W$ and both cylinders on $U_0,V_0$, by placing a polynomial vector in one row or column at a time. The dimension of the cylinder sum is unchanged: for dimensions $a,b$ of the moving spaces it is $a dim Y+b dim X-a b$. Thus the intersection dimension can only increase on passing to the ground field. This argument transfers the price, not minimum length under arbitrary field extension.

== Cheap tests on the pair

Suppose just $X$ is allowed. A single generic column halves the dimension above the slack. Indeed let $W_i$ be the kernel of the first $i$ columns in $W$, with dimension $d_i$. For $A in W_(i+1)$ differentiate $A y_(i+1)=0$ in one entry of the new column. The derivative of $A$ belongs to $W_i$: the original generators are constant and the earlier columns do not involve that variable. Thus the image of $W_i$ on the new column contains the entire joint column space of $W_(i+1)$. The local price is hereditary, so
$ d_(i+1) <= d_i - d_(i+1) + e, quad d_h <= e + floor(max(d_0-e,0)/2^h). $
After $ceil(log_2(1+max(d_0-e,0)))$ columns, at most $e$ more suffice, since columns separate matrices. We can always stop at $d_0$ tests or the whole axis if shorter.

If both axes are allowed use one generic row $x^top$ and one generic column $y$. Let $K$ be their joint kernel in $W$, and $U,V$ the joint column and row spaces of $K$. Put $J=W ∩ (U ⊗ Y+X ⊗ V)$. For every rational $A in K$ its derivatives lie in $J$: differentiate a rank factorization of $A$, with factors spanning its own column and row spaces. Differentiating $A y=0$ and $x^top A=0$ separately in the two sets of variables now puts $U times V$ in the joint evaluation image of $J$. Its kernel contains $K$. The local price implies $dim K<=e$. By the contraction argument of Theorem 19 another $floor(sqrt(e))$ generic rows and as many columns suffice. Subtract from each coordinate evaluation a combination of the detecting evaluations agreeing with it on $W$. These corrected tests span the annihilator of $W$ and have matrix rank at most
$ l=3+2 floor(sqrt(e)). $

More generally any positive budgets $a,b$ with $a b>e$ suffice, by applying the rectangular argument of Theorem 19 with budgets $a-1,b-1$ on $K$. The correction rank is at most $1+a+b$: a linear combination of the readings from one row or column is one simple test. Choosing the two budgets as equally as possible gives $1+ceil(2 sqrt(e+1))$.

== All reading ranks on one rectangle

For a matrix space of dimension at most $m$, let $R(a,b)$ be the greatest rank of the linear map that reads $a$ rows and $b$ columns after arbitrary linear combinations on the respective axes. One generic rectangle of width $m$ on each axis realizes _all_ these maxima on its first $a$ rows and $b$ columns, even where they fall short of detection. Clip each width to its axis length. Over a common field this works for finitely many spaces at once with coefficients in any prescribed infinite subfield.

Indeed choose $R(a,b)$ independent scalar entries among all the readings attaining that rank. Each entry is a product of two forms, at least one of which is a prescribed tester. On each axis put a basis of the used prescribed forms first, then extend to a basis of all the forms used on that axis. At most $R(a,b)$ positions are needed on either axis, and the selected products are linear combinations of entries of the initial cross. Conversely every compressed cross factors through full readings with those budgets. Preserve one nonvanishing minor per space and budget simultaneously; only budgets up to the two axis lengths matter. A nonzero polynomial over the common field cannot vanish on a full grid from an infinite subfield. For symbolic tests it suffices that each minor be nonzero over its own witness field. Width $m$ is necessary in general: all $m$-by-one matrices are detected by one column, but any loss on the first axis kills a nonzero matrix.

Apply this with $m=q$. As in Theorem 13, after the first singleton pivots have been fixed, the remaining quotient coordinates are generic. Thus the same budgets detect on the low rectangle, where we can form the corrected evaluations directly.

== Removing the interior of the probe

Truncate $e$ at $q$. Use independent indeterminates over the ground field, read separately over each witness field. We only need separation for systems satisfying the local prices on all pairs. Adjoin the target as one full generator, so at most $q$ generators occur and no pair space changes. Work in each permuted raw box of Theorem 23. Call the first two axes low and all others high, and put $D=product_(j=4)^n (B_j+q)$, with empty product one. The high volume is $O_n(q^(3/2)D)$.

Keep the boundary where some high raw index is at most $(l+1)q$. This costs $O_n(q^3 D sqrt(1+e))$ evaluations. Consider any element of the augmented system vanishing on the retained tests. In the box, elimination of high singletons now has no effect except for removing their pivot positions. Low singleton elimination stays within the low rectangle. On the quotient the element belongs to
$ W ⊗ V_"high" + N, quad dim N=O_n(q^2 D). $
Indeed each nonlocal generator fixes a high axis and at least one further axis. Its free volume is at most $O_n(q D)$, using the nominal widths even on short axes. Include the following extra probes for every orientation, regardless of the family.

- With neither low axis allowed, there is no low quotient. The displayed space has dimension $O_n(q^(5/2)D)$. Use that many independent generic linear tests on the raw interior.
- With just $X$ allowed keep the detecting $Y$ columns throughout the box. Their cost is $O_n((log(1+q)+e) q^(5/2)D)$, within budget since $e<=q$. On their vanishing the residual space has dimension at most $dim N$: its intersection with the first summand is zero. Apply the identity on raw $X$ times a generic map on the other axes with $O_n(q^2 D)$ outputs. This commutes with the $X$ quotient and detects that space: for a space of dimension $m$, at most $m$ complementary tuples suffice, by selecting independent entries. The generic map uses fresh parameters.
- With both allowed, contract the quotient low rectangle by any corrected test. The local pair space disappears. On the high axes at most $l q$ generators remain, each fixed on a nonempty set: expand the test across the fixed and free low axes of each nonlocal generator. Their coefficients before the high basis change depend only on low coordinates and the original system. In generic high coordinates every pivot has some index at most $l q$, by the initial-rectangle argument of Section 9 with one fixed axis instead of two. These entries vanish by the raw boundary, allowing up to $q$ singleton pivots. Thus the contraction is zero throughout. Each low fibre belongs to the restricted $W$.

In the first two cases the quotient vanishes in this box. In the third, the normal separator of Section 9 kills the low fibres: its full slice at a high tuple annihilates the local pair space. Indeed outside the boundary only these two axes can be low, and the separator there is supported in their low rectangle. Overlaps of high boxes can therefore be assigned one whole low fibre at a time. Equivalently, use the full retained low rectangle, extending the separator by zero on unused low positions. The boundary pairs to zero directly. Thus the common probe separates the target from the original system. Its size is as claimed since $q^3 D=O_n(q^(p_n-1/2))$.

== Simultaneous transfer

Use the profile proof of Theorem 10 for all systems satisfying the local prices for some set of allowed axes containing the singleton generators. A kernel vector of the common probe on the $s$ tables annihilates every such profile, interpreting the same indeterminates separately in its field. Clear denominators and compare coefficients there. The resulting ground-field annihilator has codimension at most $s$ times the probe size. This avoids transferring an optimality assumption between witness fields.

In Theorem 11 the projection along $Delta$ changes only generators with scalar multipliers, fixed on all $n>=3$ axes. It changes neither singleton spaces nor pair generators, so the modified system still qualifies. The argument therefore transports any qualifying realization from either endpoint. First apply it to a minimum of length below $q$ at either endpoint. This proves equality of truncated minima, so the slack condition now agrees in both directions. The decoded table and physical box have equal minima by restriction and application of the sections. Theorem 12 then gives the asserted lifting.

For joint nesting round $q$ and $u=1+min(e,q-1)$ up to powers of 16, using slack $u-1$ on the rounded grid. Construct each grid point from the original tables, in increasing order of the parameters. Protect the retained coordinates and section images of the immediate predecessors
$ (q/16,min(u,q/16)), quad (q,u/16), $
omitting invalid points. Never delete a protected coordinate and require the deleting functional to annihilate the protected images. This costs at most twice the sum of the preceding side bounds in additional dimensions. Each protected image remains fixed by every deletion. With $a=p_n-1/2>=3$, the inequality $2(16^(-a)+16^(-1/2))<1$ absorbs the additional cost by induction. Nested images and nested sets of retained letters imply that composing either way gives the smaller projection. Rounding costs only an order-dependent constant. #h(1fr) $square$

*Corollary to Theorem 24 (analytic rank over finite fields).* Let $F$ be finite and $d>=3$. For the $s$ tables choose nested boxes $S(q)$, one for each positive integer $q$, with sides
$ O_d(s q^(p_(d-1)-1/2)) quad (d>=4), quad s binom(q+1,2) quad (d=3) $
as upper bounds. Simultaneously for every finite extension $E slash F$, every $a in E^s$ and every $q$, put $U=sum_j a_j T_j$ and $U_q=U|_(S(q))$. Write $A$ for analytic rank over $E$ and $P$ for ordinary partition rank over $E$ (all bipartitions). Then
$ min(q,A(U))/C_d <= A(U_q) <= A(U). $
One may take $C_d=(2d)^(2d)$, or $d 2^(d+1)$ if $abs(E)>=4^(d^2)$, and $C_3=3$ over every finite field. The choice of boxes does not depend on which constant applies.

*Proof.* Take the boxes of Theorem 24 with $e=0$. In order three every bipartition isolates one slot, so use Theorem 2, nesting by descending from the full box at sufficiently large thresholds and applying the theorem inside the preceding box. Truncation at a smaller threshold commutes with the preceding truncation. In either case
$ min(q,P(U_q))=min(q,P(U)). $

Put $Q=abs(E)$ and take a nontrivial additive character $chi$ of $E$. For a multilinear form $H$ with independent uniform inputs define
$ Q^(-A(H))=bb(E)_x chi(H(x))=Pr[H(x_1,...,x_(d-1),-)=0]. $
Indeed, averaging first in any one slot gives the indicator that the corresponding functional vanishes: a nonzero functional is uniform on $E$. The probability is positive since the other inputs can all be zero. Restricting that slot to a subspace can only increase the indicator, with the other inputs fixed. Do this one slot at a time, using the coordinate subspaces for the box. Thus $A(U_q)<=A(U)$.

For completeness, $A(H)<=P(H)$: in each product of a shortest decomposition take the factor avoiding the last slot. Their simultaneous vanishing suffices for the displayed event. Expose the first $d-1$ inputs in order, imposing each equation when its last input is exposed. Given the earlier inputs, $b$ new equations are homogeneous linear conditions on one uniform vector and cost a factor of at most $Q^b$ in probability. Hence the event has probability at least $Q^(-P(H))$.

The converse bound $P(H)<=C_d A(H)$ is the finite-field comparison of Chen and Ye \[15, Theorem 1.1\], with the explicit general and large-field constants from \[16, Theorem 1.1\]. In order three use Theorem 29 below, with strict inequality for nonzero forms. Both ranks vanish for the zero form. Applying the converse on the box, not on the original table, gives
$ C_d A(U_q) >= P(U_q) >= min(q,P(U)) >= min(q,A(U)). $
This also bounds the truncated ranks within the same factor since $C_d>=1$. #h(1fr) $square$

*Gap decision.* For any real $t>0$ use $q=ceil(C_d t)$. The test $A(U_q)>=t$ distinguishes $A(U)<t$ from $A(U)>=C_d t$: the former fails by monotonicity and the latter passes by the lower bound. Even the test $P(U_q)>=q$ suffices: it is equivalent to $P(U)>=q$, and $A(U)<=P(U)<=C_d A(U)$. In order three the latter test rejects even $A(U)=t$ by strictness. In general, to distinguish $A(U)<=t$ from $A(U)>C_d t$ by partition rank, use $q=floor(C_d t)+1$ instead.

These comparisons are within each field, not invariance under extension. They give neither exact retention of analytic rank nor a comparison for arbitrary partition families. The lower bounds below for exact partition rank do not establish sharp side lengths for analytic rank approximation.

*Joint output law.* Write $Q=abs(E)$ and view the tables as coefficient arrays of multilinear forms on the coordinate spaces, so that taking a box sets the omitted coordinates to zero. Let $lambda$ and $lambda_q$ be the distributions on $E^s$ of the simultaneous evaluations on independent uniform vectors in each slot before and after restriction. Then
$ max_(y in E^s) abs(lambda_q(y)-lambda(y)) = lambda_q(0)-lambda(0) <= Q^(-s) sum_(a in E^s, a != 0) Q^(-min(q,P(U_a))/C_d), quad U_a=sum_j a_j T_j. $
In particular if every nonzero combination has partition rank at least $q$, the error at every output is at most $(1-Q^(-s)) Q^(-q/C_d)$.

Indeed, fix a nontrivial additive character of $E$. Applying it to the dot product with each $a$ gives all characters of $E^s$. The corresponding expectations are the biases of $U_a$ and its restriction. The latter is at least the former by the slot argument above and is at most $Q^(-min(q,P(U_a))/C_d)$ by the partition-rank inequality in the proof. In Fourier inversion for the difference of the laws the constant term cancels and all other coefficients are nonnegative. The triangle bound is therefore attained at zero. This is a pointwise estimate; it does not assert the same bound in total variation.

= Sharpness for minima and for slack in order four

*Theorem 25.* Over every field, preserving ordinary partition ranks truncated at $q$ can require $Omega_n(s q^n)$ letters on one axis. In order four the sharp worst side length for extension with slack $e$ in Theorem 24 is
$ Theta(s q^3 sqrt(1+min(e,q))). $
The latter lower bound also holds for the dimension of a common space for output singleton factors of such decompositions that cannot be absorbed by changing just the other terms' multipliers. This last condition keeps their generators fixed; it does not assert infeasibility of the remaining list with new generators.

== One point per output

Give each edge of an $n$-partite hypergraph its own output letter, with that input point as the only nonzero entry of the row. Ordinary partition rank equals the minimum number $tau$ of input vertices meeting all edges. An input cover gives slices. Conversely, use one polynomial variable per input vertex, $N$ in all. Identify each input point with the product of its variables and extend linearly, doing the same on subsets of axes. In a decomposition of length $m$, the factors away from the output give $m$ homogeneous polynomials of positive degree whose ideal contains every edge monomial.

At $0<z<1$ the quotient's Hilbert series is at least $(1-z)^(m-N)$. Indeed imposing a degree-$j$ generator removes in each degree at most the dimension $j$ degrees earlier, hence multiplies the series by at least $1-z^j$. But surviving monomials are supported on independent sets of size at most $N-tau$, giving an upper bound $2^N (1-z)^(tau-N)$. Letting $z$ increase to one gives $m>=tau$. This also works for any family of nontrivial partitions containing all input singleton cuts, by grouping all factors away from the output.

Adapt the initial construction of Section 5. Keep the $t^n$ input tuples, and for each input group put its guard lists $A,B$ on two distinct other input axes. Give every guard pair its own output too, completing it privately on missing inputs. Private fillers may be replaced by endpoints in any cover. The block count of Section 5 forces cost $n(2t-1)+1$, dropping by one on deletion of any marked output. Pad with isolated edges to rank $q$ and use $t$ of order $q$. Each omitted mark can instead be paid for by its output singleton in a minimum decomposition. Disjoint output copies on common inputs give the factor $s$: every nonzero combination has the same rank by restriction to one copy and the common input cover. Use rank $q-1$ if the minimum decomposition itself must have length strictly below $q$.

== An interpolation example

Use inputs $X,Y,Z$ and output $O$. Specify the allowed bipartitions by their blocks away from $O$:
$ X, Y, X Y, X Z, Y Z. $
On each of $X,Y$ take five disjoint sets $P,bar(P),C,M,bar(M)$ of size $t$ and a set of size $k$, with respective auxiliary basis vectors $a_alpha,b_alpha$, $1<=alpha<=k$. Assume $t>=k+2$, $k>=1$. Let $Z$ consist of a star, a zero and the pairs $(i,alpha)$ for $1<=i<=t$. Write $Z_0$ for the nonstar letters. Identify points with coordinate vectors and juxtaposition with tensor product.

The baseline row has a point $(m_z,n_z,z)$ for each $z$, using distinct pairs in $M_X times M_Y$, possible since $t^2>=t k+2$. Include this row and add it to each of the following rows:
- every point of $P_X times P_Y times Z_0$, separately;
- at the star, four perfect matchings between $P_X,bar(P)_Y$; $bar(P)_X,P_Y$; $M_X,bar(M)_Y$; and $bar(M)_X,M_Y$, and the $k$ points $a_alpha b_alpha$, each with its own row;
- for each $i$, the row $G_i c_i^Y$, where $c_i^X,c_i^Y$ are the corresponding $C$ vectors and
  $ G_i=c_i^X e_(star) + sum_alpha a_alpha e_((i,alpha)). $

Subtract the baseline and fix the star. The remaining matching is a diagonal of length $5t+k$ on $X,Y,O$, and every allowed term becomes a slice. All $X$ slices give the reverse bound. Thus the family minimum is $5t+k$, and rank preservation forces every $X,Y$ letter to remain.

If $z$ is missing, take the $3t+k$ singleton $X$ letters outside $M_X,bar(M)_X$. Take all $M_X,M_Y$ except $m_z,n_z$ and add their two opposite matching mates. These $5t+k$ slices cover the restriction but with the given singleton factors cannot extend at the missing marker. If the baseline output itself is missing, use any output row at that marker. Hence $Z$ too is retained in full.

Suppose a primary output $(x,y,z)$ is missing. Use the $P_X,P_Y$ singletons except $x,y$ and add their two opposite matching mates. Take all $M_X,bar(M)_X$, for a total of $4t$ slices. Add the following generators:
- on $X Y$, a basis of the auxiliary trace kernel and the link $e_x e_y-a_1 b_1$, costing $k^2$;
- on $X Z$, all $G_i$, replacing the occurrence of $z$ in its batch by the zero _letter_ if $z!=0$;
- on $Y Z$, all $b_alpha e_(star)$;
- if a batch changed, the single $X Y$ generator $a_alpha c_i^Y$ at its changed entry, to restore the original row by the difference of the two $Z$ indicators.

These generate every other row. Indeed multiplying a modified batch by $b_alpha$ and cancelling its star term leaves, modulo the trace kernel, $a_1 b_1$ at its $alpha$-th letter. These letters run through precisely $Z_0$ without $z$. The link therefore supplies all remaining points at $(x,y)$. But evaluation at $z$ followed by the sum of evaluation at $(x,y)$ and auxiliary trace kills the entire system and detects the missing row. Every fixed block has already been retained in full, so this realization cannot extend. The cost is at most $5t+k+k^2+1$.

Adding the output singleton cut does not change the diagonal bound. Reinsert the missing row by its output indicator and that row as partner. The same functional proves that the indicator cannot be absorbed with the remaining generators fixed. This costs one further term. Take $t=floor(q/10)$ and $k$ of order $sqrt(min(e,q))$ with a sufficiently small constant for $k^2+2<=e$ and total length below $q$. For bounded slack use the minimum example. Disjoint output groups multiply the number $t^2(1+t k)$ of forced positions by $s$, applying the argument to each tensor separately. #h(1fr) $square$

= A larger leading coefficient for minimum ranks

*Theorem 26.* Fix $r=d-1>=3$, a positive integer $L$ and a real $alpha>0$. For every sufficiently large $q$ there are $s$ zero–one tensors such that over every extension field each nonzero combination has rank $q$ for every family of nontrivial partitions containing all singleton cuts. Retaining rank $q$ even for the individual tensors forces at least
$ s (C_(r,L,alpha)-o(1)) (q/r)^r, quad
  C_(r,L,alpha) = (r/(L+r alpha))^r
  sum_(j=1)^min(r,L) binom(r,j) binom(L-1,j-1) alpha^(r-j) $
output letters. The same lower bound holds for the dimension of a common space containing all output singleton factors in minimum decompositions.

For $r=3,L=2,alpha=(sqrt(7)-1)/3$ the multiplier exceeds $1.42$. For $alpha=1,L=floor(r^2/2)$, comparison with the leading coefficient of Theorem 1 gives
$ (r! C_(r,L,1))/r^r = r/(L+r) product_(j=1)^(r-1) (1-j/(L+r)) = (2+o(1))/(exp(1) r) $
as $r$ grows, taking the large-rank limit first. The identity counts all weak compositions of $L$ into $r$ parts; the logarithm of the product tends to $-1$ by summing its linear terms. The loss against the slice upper bound is thus at most linear in the order.

== Cover constraints on levels

Take $r$ input axes, each with groups numbered $0,...,L$. Level zero has $v=floor(alpha n)$ vertices on each axis; every positive group has $n$. For now a selection must meet every tuple of level sum less than $L$. Mark the tuples with level sum exactly $L$. Impose two more requirements:
- Select all but at most one vertex of each zero group.
- For each tuple of positive groups of levels $h_i$ with $sum_i(h_i-1)=L-1$, take $K$ independent uniform perfect matchings between the groups. In each matching meet all but at most one edge.

The budget before covering marks is
$ B=r(v-1)+L(n-1)+L. $
We claim that for suitable matchings every selection of cost at most $B$ leaves a mark uncovered, and any desired mark can be the unique one left. Indeed, to isolate a mark with levels $a_i$, fill every earlier group on each axis, select all but the indicated vertex of level $a_i$, and leave later levels empty. The cost on axis $i$ is $v-1+a_i n$. Each positive matching has some $h_i<=a_i$, as otherwise $sum_i(h_i-1)>=L$.

For the converse, the first nonfull levels, with sentinel $L+1$, sum to at least $L$. So at least $L$ groups are full. Also, meeting every positive group tuple by groups requires at least $L$ groups. If fewer are selected, take the least unselected offsets $h_i-1$ on the first $r-2$ axes. Their sum $b$ is at most the number selected there. Among the $L-b$ disjoint complementary pairs of offsets summing to $L-1-b$ on the last two axes some pair remains. Selecting one entire axis of positive groups suffices.

Fix $0<delta<1/(8L)$. With probability tending to one, positive groups having fewer than $delta n$ omissions meet every positive group tuple in the requirements. Indeed if all its groups have at least $delta n$ omissions, expose the first $floor(delta n/2)$ edges in random order. At every step the conditional chance of missing is at least $(delta/2)^r$. The chance of at most one miss is exponentially small in $n$ by binomial domination. Choose a sufficiently large constant $K$ to sum over all $2^(r L n)$ positive selections and the bounded number of tuples. There are then exactly $L$ such nearly full groups, since $(L+1)(1-delta)>L$ and the positive selection costs at most $L n$. Each has a private tuple, one containing no other nearly full group.

Let $m_i$ count omissions in these $L$ groups and let $lambda$ count selections in all other positive groups. The zero groups cost $r(v-1)$ plus one per full zero group. Since there are at least $L$ full groups altogether,
$ lambda <= sum_i max(0,m_i-1). $
If $m=max_i m_i>=2$, consider a private tuple for a maximizing group. At most $L(m-1)$ vertices are selected in its other groups. In one random matching the probability that at least $m-1$ of its holes are blocked is at most
$ m (lambda/n)^(m-1) <= (2 L m/n)^(m-1). $
Choose the spared hole and sum over assignments of the others to blocking groups. For any group use sampling without replacement, which only decreases the all-selected probability. There are at most $(C n/m)^((L+1)m)$ choices of the holes and blockers for a constant $C$ depending on $r,L$. Since $m/n<=delta$, increasing $K$ makes the product of this count with the $K$-th power of the probability at most $(m/n)^(2m)$. The sum tends to zero, splitting at $sqrt(n)$. This argument sums over all possible private tuples, without conditioning on how they were chosen. Hence all $m_i<=1$, $lambda=0$, and the budget forces exactly $L$ full groups. The first nonfull levels must sum to $L$, giving an uncovered mark.

== Realizing a matching on all input axes

Use a separate point row for every required low-sum tuple and every mark. Regard each zero group as a matching of single vertices, completing each privately to an input tuple. For every matching of size $u$ put $t=ceil(u^(1/r))$. Make a private copy of the initial construction of Section 5 on the inputs, using the two distinct other input axes for the guard lists as in Theorem 25. Each privately completed pair has its own point row. Its unmarked block cost is $h_u=r(2t-1)$, leaving just one freely chosen $X$ tuple uncovered at equality.

Associate the $u$ matching edges $M_j$ with distinct $X$ tuples $X_j$. Instead of two rows use one row
$ M_j+X_j $
per edge, in the monomial notation of Theorem 25. Unused $X$ tuples get point rows. Each effective selection missing at most one matching edge extends for cost $h_u+1$: expose its associated $X$ tuple, or any one if none was missed, and pay for that row by an output singleton. Cover all other entries by the selected input slices. Thus after isolating any mark one more output singleton suffices for the full table.

For the reverse bound write $I$ for the homogeneous ideal generated by the rows. For every cover $C$ of all private auxiliary pairs, including their fillers as possible choices, write $J_C$ for its coordinate ideal. The product of all $J_C$ lies in $I$: a monomial meeting every cover contains a completed pair, since otherwise the complement of its support is a cover. Filter the quotient by the successive partial products of the $J_C$ in any order. Each successive quotient is annihilated by the next $J_C$, and generated by finitely many homogeneous elements. Thus the Hilbert series is bounded above by a finite sum of shifts of those for the quotients by $I+J_C$.

Fix $C$ and kill its variables. Each private gadget paid at least $h_u$ variables. At equality exactly one $X$ tuple survives: replace selected fillers by non-$X$ endpoints, which cannot change the selected $X$ variables or lower a minimum cost. Order monomials lexicographically, putting the $X$ variables of equality gadgets first, then all matching variables including their fillers, then all remaining $X$ variables. In an equality gadget the surviving $X$ tuple leads its row and requires one more private variable in a cover of leading monomials. All other matching edges lead their rows. In a more expensive gadget every matching edge leads, with $h_u+1$ already paid. For singleton matchings replace any selected completion by its original vertex. Product rows and marks are unchanged.

In each degree the monomials not divisible by these leading terms span the quotient, by successive subtraction. Their supports therefore miss a cover of size at least
$ B+1+sum_"matchings" (h_u+1), $
counting killed variables as well. The Hilbert comparison of Theorem 25 applies unchanged, since finitely many shifts do not change the exponent at one. This proves the matching lower bound even for ordinary partition rank. Deleting any one mark saves a term, and the displayed upper construction uses its indicator in a minimum decomposition.

The overhead for the fixed number of matchings is $O_(r,L,alpha)(n^(1/r))$. Choose $n=q/(L+r alpha)-O_(r,L,alpha)(q^(1/r))$ rounded down with sufficient allowance, and pad to rank $q$ by isolated point rows on fresh vertices. Each adds one in both bounds. There are $sum_j binom(r,j) binom(L-1,j-1) n^j v^(r-j)$ marks by counting positive levels. Finally give the $s$ copies disjoint outputs on the same inputs. Every nonzero combination is obtained by a linear map on the output and recovers the original on restriction to one nonzero copy and rescaling. This preserves rank and multiplies the forced positions by $s$. Use rank $q-1$ for the strict cutoff on decomposition length. #h(1fr) $square$

== A prime-height proof of the reverse bound

Take a prime $P$ containing the row polynomials of height at most the length of a decomposition. Such a prime exists by the height theorem applied to the positive-degree generators from the decomposition, whose ideal is proper since they vanish at the origin. For point rows this already proves the cover bound of Theorem 25: the variables in $P$ meet every edge and their number is at most the height.

Here is the additional argument for two-term rows. First count the private variables in $P$ in each gadget. They cover the guard pairs. When their number is $h_u$, designate the auxiliary tuple as the first product of each two-term row of this gadget. Otherwise designate the matching edge as the first product. We will cover all designated products, together with all variables in $P$, at a total cost at most the height.

Start with the designated auxiliary products having no variable in $P$. Take an inclusion-minimal cover of these products. Each selected variable $x$ has a witness row $x a+b$ with $a$ a product of unselected variables outside $P$, and $b$ a matching monomial. Release $x$ by mapping it to an indeterminate over the quotient domain and every other variable to its residue. The kernel is a prime strictly below $P$: specialization recovers the original map and the witness has nonzero linear coefficient. All relations avoiding $x$ survive. Thus all selected variables can be released successively. The rows with designated matching products survive too, because their auxiliary variables belong to different gadgets.

Repeat this argument for the designated matching products at the new prime. Their tails use only auxiliary variables. Each release costs a strict step in the chain, and all originally killed variables remain in the final prime, paying for themselves. In a minimum-cost gadget every auxiliary tuple is now covered, including unused tuples by their point rows. This costs at least $h_u+1$. Any matching edge still missed has an auxiliary tuple with no variable in the original prime, since otherwise its own product would be in that prime. There is at most one such tuple per minimum-cost gadget, and no missed edge in any other gadget. This gives the same effective selection and the same lower bound. #h(1fr) $square$

`LevelMatch.finite_level_theorem` proves the bounded matching construction, budget obstruction, isolation and exact count. `MonomialCover.price_matching` and `Design.lower_height` give the prime-height argument. `LevelMatch.scaled_level_theorem` uses a common side large enough for the target rank, charging the full private costs before rounding. `Design.matching_lower` proves Theorem 26 for ranks $q$ and $q-1$, including the minimum-factor dimension, with one threshold for all family sizes and fields. `coefficient_three_two` and `coefficient_ratio_asymptotic` verify the numerical comparisons.

= How many columns detect a matrix space?

In the one-sided case of Theorem 24, regard $W$ as a space of maps $Y -> X$. Write $m=dim W$, $T_y u=u y$, and $A H=span{T_y u:y in Y,u in H}$ for $H<=W$, where $A$ denotes the operator space $span{T_y:y in Y}$. A list of columns detects $W$ when the corresponding $T_y$ have zero common kernel. The one-sided price is exactly
$ dim H <= dim A H+e quad (H<=W). $
Indeed take the smallest output space containing all the columns of $H$; conversely take all members of $W$ supported on a given output space. We ask for the worst number of tests with only $m,e$ prescribed, allowing arbitrary axis dimensions. Generic columns have independent indeterminate entries and the test is over the resulting rational function field.

== The ground field

*Theorem 27.* Over any field the following number of columns from that field suffices, and equality is possible over $bb(F)_2$ for every $m,e$:
$ G(m,e)=cases(m & "if " m<=e, floor(log_2(2^(e+1)+m-e-1)) & "if " m>e). $
The bound concerns one space. It does not assert a simultaneous specialization over a finite field.

*Proof.* We first prove a mean inequality. Write $K_y=ker T_y$, $I_y=T_y W$ and $mu=bb(E)_y dim I_y$. Take the uniform distribution on any of the following:
+ the entire parameter space over a finite field;
+ the subset sums of a basis;
+ a basis vector plus the subset sums of the other basis vectors.

For $0<lambda<1$ maximize separately over subspaces of $W$ and $X$ the functions
$ f_lambda(U)=bb(E) dim(U ∩ K_y)-lambda dim U, quad g_lambda(B)=bb(E) dim(B ∩ I_y)-lambda dim B. $
Choose a maximizing $U$ and a maximizing $B$ of greatest dimension. For each free basis direction $z$, translation in the first experiment or toggling its bit in the others permutes the samples by $sigma$ with $T_z K_y subset.eq I_(sigma y)$. Put $U'=U ∩ T_z^(-1) B$ and $B'=B+T_z U$. The losses and gains in ambient dimension are equal. Moreover $T_z$ injects
$ (U ∩ K_y) \/ (U' ∩ K_y) ↪ (B' ∩ I_(sigma y)) \/ (B ∩ I_(sigma y)). $
Consequently
$ 0 <= f_lambda(U)-f_lambda(U') <= g_lambda(B')-g_lambda(B) <= 0. $
Maximal dimension gives $T_z U subset.eq B$. In the affine experiment $U$ is spanned by the $U ∩ K_y$: replacing it by their sum preserves the first term and can only reduce the cost. On each intersection the fixed direction acts as a negative sum of free directions. Thus $A U subset.eq B$ in all three experiments.

The maxima are continuous piecewise linear functions of $lambda$ (only finitely many intercepts and slopes). Their negative slopes off the breakpoints are $dim U,dim B$. At zero their values are $m-mu,mu$, and at one both vanish. Integrating $dim U<=dim B+e$ gives
$ m <= 2mu+e. $
The full uniform inequality works even with a common kernel. For a space of matrices the samples span $Y$, so every nonzero $U$ loses at least one dimension on at least one sample. Near one the maximizing $U$ is therefore zero. If $e>0$ the integrated inequality is strict. If $e=0$ and $m>0$, in the linear cube the zero sample has rank zero, so some rank strictly exceeds $m/2$.

For $m>e>0$ choose a nonzero vector $v$ lying in every subspace of deficiency $e$, where deficiency means $dim H-dim A H$. Such a vector exists: deficiency is supermodular by the dimension formula, so a smallest maximizer lies in every maximizer. If the bound is unattained any nonzero vector works. Choose a scalar entry of $T_y v$ nonzero as a linear form in $y$, and use a basis adapted to this form in the affine experiment, fixing its value at one. Every residual kernel now has price at most $e-1$. Some such kernel has dimension $m'$ with $2m'<m+e$. At zero slack the linear experiment gives the same strict inequality with residual price zero.

To check rounding, $k$ tests suffice if $m<=k$, or if $e<=k$ and $2^(e+1)+m<=2^(k+1)+e$. In the first case separate one nonzero vector at a time. In the second, if $m>k$, the strict inequality just proved gives the second condition with $k-1,m',max(e-1,0)$ in place of $k,m,e$. This proves the upper bound by induction, including $m=0$.

For sharpness when $m<=e+1$ take all maps from an $m$-space to a line. Otherwise put $k=G(m,e)$, $Y=bb(F)_2^k$ and choose an $(e+1)$-space $D<=Y^*$. Use the forms of $D$ on one output line and each form outside $D$ on its own fresh output line. This costs $e+1+2^k-2^(e+1)<=m$ dimensions; repeat nonzero forms on fresh lines for padding. For any subspace $H$ of these matrices, choose pivot coordinates for its joint output $A H$. Restricting every column to these same coordinates is injective on $H$. Each selected row costs at most one dimension except the common row, which costs at most $e+1$. Thus $dim H <= dim A H + e$, even with repeated forms. Fewer than $k$ columns annihilate a nonzero form, present on some line. The zero-slack projective diagonal example also occurs in Moshkovitz and Zhu \[8\] for a different rank comparison. #h(1fr) $square$

*Exact cost for two cuts.* Consider a three-axis table with matrix slices $T_z$ spanning $W$, allowing just $X | Y Z$ and $X Y | Z$. Write $C_U=U ⊗ Y^*$ for the matrices with image in $U$. The family rank is
$ min_(U <= X) (dim U + m - dim(W ∩ C_U)). $
Indeed the singleton terms of any rival span some $U$, and its pair terms must span the image of $W$ modulo $C_U$. Conversely lift a basis of that image, using its coefficients on each slice as the third-axis factors. The remainders on all slices are covered by a single basis of $U$. Thus the one-sided price with slack $e$ is equivalent to rank at least $m-e$, regardless of dependencies among the slices.

Take the basis matrices of the binary example as the slices and supply the $m$ pair terms with coordinate indicators on the third axis. For $m>0$ the common row has dimension $h=min(m,e+1)$ and there are $m-h$ other rows. The pivot argument gives slack $h-1$, and using all $m-h+1$ singleton coordinates attains the resulting lower bound. For $m=0$ use the empty list on singleton axes. In all cases the rank is exactly $m-min(e,max(0,m-1))$. For this supplied list both singleton spans vanish. Every pair of quotient endomorphisms with these kernels therefore acts by invertible changes of coordinates, preserving the minimum test count $G(m,e)$. This is sharpness for the supplied list, not for every decomposition of the table: the all-singleton description leaves no pair space.

== Generic columns and polynomial relations

*Theorem 28.* For $t>=1$ the smallest $m$ at which $t$ generic columns can fail is
$ b_t(e)=cases(t+1 & "if " e>=t, binom(2t+1,t) & "if " e<t). $
This is also the threshold for failure of all ground-field choices over each infinite field, by the minor criterion.

*Proof.* Write $C_t(r)$ for the number of $(t+1)$-cliques supported by the first $r$ sets of size $t$ in colexicographic order. This is the largest possible count by Kruskal–Katona \[9\]: the shadow of the family of cliques is contained in the given family. Both the shadow of an initial segment and the cliques of an initial segment are initial segments, the latter by looking at the largest face.

Here is the polynomial statement we need. Take a $t times N$ matrix of variables $y$ and an $r$-dimensional ground-field subspace $D$ of their polynomial ring. Then
$ dim {f in D^N:y f=0} <= C_t(r). $
For $r<=binom(N,t)$ equality is attained by the span of the first $r$ maximal minors in colex order: each clique gives a Laplace relation, independent since a component and its minor determine the clique.

Induct on $(t,r)$ lexicographically, the zero space being immediate. Extend scalars by independent variables $u_1,...,u_N$ and specialize the last row $z$ to $u$. On the extended $D$ write $r'$ for the image dimension and $h=r-r'$ for the kernel dimension. We have $r'>=1$ since a nonzero original polynomial survives. The scalar extension preserves the dimension of relations by ordinary linear algebra on coefficients. The kernel on relations contributes at most $C_t(h)$. Their specialized image contributes at most $C_(t-1)(r')$ if $t>1$.

It also contributes at most $h$. Indeed $p=sum_j u_j f_j$ lies in the specialization kernel on $D$, and differentiating $sum_j z_j f_j=0$ before specialization gives
$ (partial_(z_j) p)|_(z=u)=-f_j|_(z=u). $
Thus the image factors through the gradient of that kernel, in any characteristic. For $t=1$ we have $r'=1$ and $binom(h,2)+h=binom(r,2)$. Otherwise
$ C_t(h)+min(h,C_(t-1)(r')) <= C_t(r): $
take the first $h$ old $t$-sets and adjoin a new vertex to the first $r'$ old $(t-1)$-sets. The new cliques are counted by the intersection of two initial segments. This proves the polynomial bound.

Now clear denominators in a nonzero matrix of $W$ with variable coefficients killing the $t$ generic columns. The span $H<=W$ of its coefficient matrices and the span $D$ of its scalar entries have the same dimension $r$ by row and column rank. The rows are polynomial relations as above. Their constant relations are exactly the annihilator of $A H$, so
$ C_t(r)>=dim A H>=max(1,r-e). $

Put $M=binom(2t+1,t)$. Below $t+1$ there are no cliques. For $t+1<=r<M$ we claim $r-C_t(r)>=t$. Up to $binom(2t,t)$ write $r=binom(x,t)$; the real form of Kruskal–Katona gives $C_t(r)<=binom(x,t+1)$. Above this cutoff take complements in $[2t+1]$ of the missing $t$-sets of the initial segment and write their number $M-r=binom(x,t+1)$. Their shadow consists of complements of missing cliques and has size at least $binom(x,t)$. Either way the gap is at least
$ binom(x,t) (2t+1-x)/(t+1) >= t quad (t+1<=x<=2t). $
The product is log-concave; its endpoint values are $t$ and $binom(2t,t)/(t+1)>=t$ (by the Catalan recurrence). This proves necessity.

For $e>=t$ use the common-line example. Otherwise use exterior multiplication $y mapsto u ∧ y$ with $u in ⋀^t Y$, $dim Y=2t+1$, as in the exterior spaces of \[10\]. The wedge of the $t$ test columns is a nonzero generic kernel vector. For any subspace of parameters take a basis with distinct leading $t$-sets in colex order. Adjoining a common new index preserves order, so every upper neighbor of a pivot occurs as a leading output. The two middle levels have regular incidence of the same degree on both sides; hence the output dimension is at least the number of pivots. This gives price zero in every characteristic. Fresh output lines allow padding as before. #h(1fr) $square$

== Mean rank and trilinear forms

For a space of operators $T_x:V -> Z$ linear in $x in X$, put
$ nu=min_(U<=V) (codim U+dim span{T_x U:x in X}). $
This is the compression description of noncommutative rank \[11\]. The uniform comparison in Theorem 27 recovers Yang's inequality $nu<=2 bb(E)_x "rank" T_x$ over every finite field: use $e=dim V-nu$. Yang \[12, §3\] also proved the strict slice-rank corollary below. We retain the three costs separately and determine all cases of equality in the matrix inequality.

*Theorem 29.* Let $T:X times Y times Z -> bb(F)_q$ be trilinear. There is a probability distribution on triples of subspaces $U,V,W$ such that $T$ vanishes on $U times V times W$ and each of the three expected codimensions is at most the analytic rank. All three bounds are strict for nonzero $T$. In particular the slice rank is then strictly less than three times the analytic rank.

*Proof.* Use the zero-fibre argument of Moshkovitz and Zhu \[8\], §6.2, keeping the two costs separate. Write $B(x,y)=T(x,y,-)$ and take $(x,y)$ uniformly on $B=0$. Write $r_x,s_y$ for the ranks of $B(x,-),B(-,y)$ respectively and $a$ for minus the base-$q$ logarithm of the density of this zero set. Counting fibres gives
$ bb(E) q^(r_x)=bb(E) q^(s_y)=q^a. $
Both rank means are at most $a$, strictly so for nonzero $T$ by strict convexity: zero and positive ranks both occur in each marginal.

Sample $y$ from this marginal and set $U=ker B(-,y)$, of codimension $s_y$. Conditionally $x$ is uniform on $U$. Apply the uniform optimization in the proof of Theorem 27 to the operators $B(x,-):Y -> Z^*$ for $x in U$. Choose a uniform slope in $(0,1)$ and let $V,L$ be the two optimizers. Then $B(U,V) subset.eq L$. The slope integrals give separately
$ bb(E)[codim V | y]=bb(E)[dim L | y]=bb(E)[r_x | y]. $
Only finitely many intervals are needed: choose one optimizer pair on each open linear piece. Put $W=L^perp$. This proves the distribution claim. For any nonnegative weights some triple costs at most their sum times $a$, strictly less for positive total weight and nonzero $T$. With unit weights, expand in bases adapted to the three subspaces: every surviving term uses a complementary coordinate on at least one axis, giving the slice bound. #h(1fr) $square$

*Theorem 30.* For a nonzero matrix space over a finite field, equality in Yang's inequality holds exactly for binary diagonal spaces up to changes of bases and deletion of the common kernel and unused output dimensions. The diagonal entries can be any nonzero linear forms of the parameter, including repetitions.

*Proof.* Deleting the common kernel and restricting to the joint image change neither cost nor ranks. The compression cost is unchanged by transposition, by taking annihilators. Strictness at positive deficiency in Theorem 27 applied on each side therefore forces both reduced dimensions to equal $nu$. In particular every subspace expands weakly.

Fix a nonzero member $D$ of rank $r$. For a uniform member $M$, Yang's rank-sum inequality is
$ "rank" M+"rank"(D+M) >= r+"rank"(M|_(ker D))+"rank"(pi_D M), $
where $pi_D$ kills the image of $D$ by quotient. Indeed factor the sum through $v mapsto (D v,M v)$ and addition; the loss is at most the dimension of the intersection of the two images. Each space on the right has compression cost at least $nu-r$ by lifting any compression. Averaging and applying the mean inequality to both forces equality throughout, including pointwise in the displayed formula. A nonzero multiple $M$ of $D$ other than $-D$ would give strict inequality. Thus the field is binary.

If every nonzero member is invertible, equality forces the operator space to have dimension one, giving the claim. Otherwise choose $0<r<nu$. The restriction to $ker D$ has no common kernel and attains equality, so its joint image has dimension $nu-r$. Split into upper triangular blocks along this input and output pair. Both square diagonal blocks expand weakly, the second by taking preimages and subtracting the tight dimensions. Rank dominates the sum of diagonal ranks. Thus both blocks attain equality and rank adds for every parameter.

Induct on the reduced dimension to diagonalize both blocks. An off-diagonal entry $h_(i j)$ must vanish whenever both corresponding diagonal forms $l_i,l_j$ vanish, since otherwise the rank would exceed the sum. Thus $h_(i j)$ is a constant combination of the two forms. Upper block unitriangular row and column operations remove all these entries simultaneously. Conversely every indicated diagonal space has mean rank half its size and full compression cost by the pivot argument of Theorem 27. #h(1fr) $square$

== Coefficient dimension and generic rank

*Theorem 31.* Let $s>=1$ be the dimension of a linear matrix space over any field, $r$ its generic rank and $nu$ its noncommutative rank. Then
$ (s+1)nu <= 2s r. $
Tyagi \[13\] proves this in characteristic zero. For odd $s$ equality is attained by the middle exterior spaces \[10\], giving the sharp ratio for generic rank in this case of Tomar's question \[14\]. Over an infinite field generic rank equals maximum rank; over a finite field the two can differ. For even $s$ equality is impossible; this alone does not determine the supremum.

*Proof.* Remove the common kernel and unused outputs as above, leaving dimensions $m,a$ respectively. Write $e=m-nu$. The price is unchanged over purely transcendental extensions: for any $H$ and $B$ with $A H subset.eq B$, take the leading spaces of Theorem 24. Every constant operator maps the first into the second, since on leading coefficients it either gives the leading coefficient or zero. Both dimensions are preserved.

Take $s$ generic combinations $T_1,...,T_s$ with independent coefficient variables. They span the original operator space after extension: the coefficient determinant specializes to one at the identity. Each has rank $r$. Write $K_i,I_i$ for its kernel and image. Differentiating $T_i v=0$ for a rational kernel vector $v$ in each coefficient gives $A K_i subset.eq I_i$.

Over an infinite field a nonzero maximal minor remains nonzero at some ground-field point. For a finite field $F$, take the diagonal pencil with entries $y$ and $x-a y$ for $a in F$. Their product is a nonzero polynomial but at every ground-field point at least one entry vanishes.

For the stated inequality just add the zero operator as sample zero. For each $T_i$ swap samples zero and $i$, fixing the others. The inclusion needed in Theorem 27 holds: the whole input maps into $I_i$, the kernel $K_i$ maps to zero and every other kernel maps into its own image. Thus $(s+1)m <= 2s r+(s+1)e$. This argument also works for a dependent list of $s$ generators.

To analyze equality, use the same comparison with sums instead of means. For the extra sample the kernel objective acquires $dim U$ and the image objective acquires zero. Subtracting this unit from the common slope gives the original kernel and image sums with slopes $lambda,lambda+1$ respectively. In particular $A U subset.eq B$ for optimizers with $B$ of greatest dimension on $0<=lambda<=s-1$.

At slope zero the kernel maximum is $s(m-r)$ and at $s-1$ it is zero since the kernels intersect trivially. At slope one the image maximum is $s r-a$: on quotienting by $B$ the images span the whole quotient, so their dimensions there sum to at least $a-dim B$. At slope $s$ the maximum is zero. Integrating gives
$ s(m-r) <= s r-a+(s-1)e, quad 2s r >= s m+a-(s-1)e = (s+1)nu+e+(a-nu). $
Both final excesses are nonnegative.

For equality we therefore have square full compression rank. Split along proper nonzero tight pairs as in Theorem 30, using that the generic rank of a block triangular matrix is at least the sum of the generic ranks of its diagonal blocks. Each diagonal block must attain equality with the same $s$ (a smaller coefficient dimension gives a strictly stronger bound). We can thus assume every nonzero proper subspace expands strictly. This persists over the rational extension by leading spaces.

Suppose $s>1$. Equality of integrals forces the two optimizing dimensions to agree off the breakpoints. By strict expansion the optimizers are then both full or both zero. The common transition is at $c=(s-1)/2$, obtained by equating the full and zero values of the kernel objective. By continuity both choices maximize each objective at the transition. Compare full input to zero output there using $T_i$. Both inequalities in the comparison must be equalities, so $K_i$ maximizes the kernel objective. Its maximizers are closed under intersection by supermodularity. Take a maximal index set $J$ with nonzero kernel intersection $H$ (the empty intersection is permitted). Only indices of $J$ meet $H$ nontrivially. Thus $0=(abs(J)-c)dim H$, forcing $s$ odd.

For odd $s=2t+1$, take exterior multiplication from level $t$ to level $t+1$ as in Theorem 28. The generators are independent: for any index, a matrix entry adjoining that index to a set missing it singles out the corresponding generator. The middle-level shadow inequality gives full compression rank $binom(s,t)$. Fix an index $j$. For every $t$-set containing $j$, replace the row $e_j$ of its coordinate matrix by the generic vector $x$. The vector of maximal minors belongs to the kernel of exterior multiplication by $x$, by Laplace expansion. At $x=e_j$ these vectors specialize to distinct coordinate vectors, so they are independent over the rational function field. Thus the generic rank is at most $binom(2t,t)$, exactly the lower bound above. This also covers $t=0$, when the family of kernel vectors is empty. #h(1fr) $square$

= Disjoint boxes and essential slice rank

We now change the question. Rather than preserving the rank of a given tensor exactly, we compare local ranks with the least rank of an extension of all the local data. The proof uses Methawisal's support optimization \[3, §§2–3.2, December 2026\]. His small boxes need not have disjoint sides. The new step is to compare optimal covers on overlapping extensions of one small box, then eliminate the common high-weight directions by interpolation.

The finite sets $X_i$ may share labels. Fix a simple graph $G$ on the $d>=2$ axes. A tuple is _valid_ if $x_i!=x_j$ on every edge $i j$. A box is _admissible_ if all its tuples are valid, equivalently for nonempty boxes if $S_i inter S_j=emptyset$ on every edge. Put
$ r=max_S sr_F(T|_S), quad k=min_U sr_F(U), $
where $S$ runs over admissible boxes and $U$ over tables agreeing with $T$ on every valid tuple. Empty boxes have rank zero. Restriction gives $r<=k$. The reverse comparison requires a _single_ completion for all the boxes.

*Theorem 32.* Let $G$ have $m$ edges, maximum degree $Delta$ and chromatic number $chi$. Over every field, for every real $a>=1$ and $s=1+1/a$,
$ k <= (32 a^2 (2d)^s m + 2(Delta+1)(4d)^s) chi r. $
For the quadratic objective one can take
$ k <= (128 d^2 m chi + 4(Delta+1)d^2) r. $
In particular $k<=O(d^4 log^2 d) r$ by taking $a=max(1,ln d)$. For the complete graph $r,k$ are the disjoint and essential slice ranks of Karam \[2, Definition 1.5\]. This proves the slice rank case of \[2, Conjecture 11.7\]. This does not reach the roughly linear factor in $d$ suggested after that conjecture. All singleton directions are allowed. In order two the stronger $k<=3r$ follows from \[2, Proposition 4.1\] for an edge and is immediate without one.

For $d=3$ every bipartition has a singleton side, so this includes ordinary partition rank. We do not obtain the general partition-rank statement in higher orders. We include the support calculation from #link("https://arxiv.org/html/2612.35562v1#S3.SS2")[the proof of Theorem 3.8 of \[3\]] before rounding to slice rank, using unnormalized masses for deletion.

== Covers and coordinate deletion

Regard a table as a tensor in the tensor product of the function spaces $F^(X_i)$, with the coordinate indicators as the original bases. In any product basis give its vectors nonnegative real weights $w_(i j)$. A cover requires weight sum at least one on each tuple with nonzero coefficient. Write $Phi(T)$ for the minimum of $sum_(i,j) w_(i j)^s$ over bases and covers. It is attained: there are finitely many support patterns and weights can be clipped at one. We have $Phi(0)=0$ and, for $T!=0$,
$ d^(1-s) <= Phi(T) <= sr_F(T). $
Use convexity on one supported tuple for the first bound. For the second, give weight one to bases of the singleton spans of a minimum decomposition and zero to the other vectors completing those bases.

*Lemma (transport).* Apply linear maps separately to the axes. A cover induces a cover of the image, of cost at most the sum of the old costs of the basis vectors not killed. Two covers transported to the same table can be expressed in the same product basis.

*Proof.* On each axis take the flag of spans of vectors of weight at least $t$, for $t>0$. At zero take the full space. Map the positive spans forward and choose a basis adapted to the resulting flag, giving each vector its highest level, or zero if there is none. A vector of weight $w$ maps into the span of vectors of weight at least $w$. Every nonzero new coefficient has a nonzero contribution from some old supported tuple. Thus the new weights cover. At every positive level the dimension of the image span is bounded by the number of surviving generators at or above that level, giving the cost bound. For the identity map this change of basis preserves the multiset of weights.

Two flags admit a common adapted basis. Write them in increasing order as $U_i,W_j$, including zero and the full space. In each $U_i inter W_j$ take a complement to $(U_(i-1) inter W_j)+(U_i inter W_(j-1))$. The complements in each initial rectangle span its last intersection by induction, and their dimensions sum to its dimension by telescoping. Combine their bases. #h(1fr) $square$

*Lemma (small box).* Put $L=(a+1)d^(1/a)/2$. If $A=Phi(T)>0$ and the integer $b>=L A$, some box $C$ with sides at most $b$ satisfies
$ 1/Phi(T|_C) <= 1/A + L d/b. $

*Proof.* In a fixed basis put arbitrary nonnegative masses $mu_e$ on the supported tuples. Let $p_j$ be their marginals, with $j$ ranging over the basis vectors of all axes. The minimum cover cost in that basis equals
$ max_mu (s sum_e mu_e - (s-1) sum_j p_j^(a+1)). $
Indeed, sum $s p_j w_j-(s-1)p_j^(a+1)<=w_j^s$ and use the cover inequalities. A maximum exists since the expression tends to minus infinity with the total mass. The derivatives give $sum_(j in e) p_j^a>=1$, with equality on every tuple of positive mass. Hence $w_j=p_j^a$ attains equality and the cost equals the total mass. Strict convexity makes the optimal weights unique in that basis. Thus in _any_ basis adapted to optimal flags the relabelled $w_j^(1/a)$ are realized as marginals: transport preserves optimality and the fixed-basis argument applies again.

Suppose the current cost is $M$ and a side has length $n>b$. In optimal flags use levels $p_j=w_j^(1/a)$. The levels of the original coordinate vectors on this side sum to at most $M$: at each threshold their number is bounded by the flag dimension. Choose one, $x$, of level $t<=M/n$. Delete it by quotienting by $F x$.

Choose bases downstairs adapted both to the projected flags and to optimal flags of the quotient tensor. Lift each quotient basis vector at its highest projected level and adjoin $x$ on the shortened axis. These bases are adapted upstairs: at each level the lifts span modulo the kernel, which contributes $x$ exactly at levels at most $t$. The support downstairs is now precisely the tuples not using $x$. Remove from the upstairs maximizing masses the tuples using $x$, and denote the removed marginals by $z_j$. Each block of $z$ sums to $t$, $0<=z_j<=p_j$, and $sum_j p_j^a z_j=t$ by tightness.

Use the remaining masses in the downstairs formula. Taylor's inequality for $u^(a+1)$ on $[p_j-z_j,p_j]$ cancels the linear loss $s t$, giving for the new cost $M'$
$ M-M' <= (a+1)/2 sum_j p_j^(a-1) z_j^2 <= L t^2. $
Indeed for $a>1$ Hölder bounds the sum by $(sum_j p_j^a z_j)^((a-1)/a)(sum_j z_j^(a+1))^(1/a)<=d^(1/a)t^2$. For $a=1$ use $sum_j z_j^2<=d t^2$ directly.

By transport $M<=A$, so $L M<=b<=n-1$. Thus $M'>=M(1-L M/n^2)>0$ and
$ 1/M'-1/M <= L/(n^2-L M) <= L/(n(n-1)). $
Reoptimize after every deletion. The sum on each shortened side is at most $L/b$, proving the lemma. #h(1fr) $square$

== Interpolation on colour classes

*Proof of Theorem 32.* On the current axes let $A$ now denote the maximum of $Phi(T|_S)$ over admissible boxes. Initially $A<=r$. If $A=0$, singleton boxes show that zero agrees on every valid tuple. Otherwise put
$ epsilon = s(s-1)/(16 dot.op 2^s chi), quad b=floor(L d A/epsilon)=floor(8a^2(2d)^s chi A), quad h=1/(4d). $
Apply the small box lemma inside a maximizing box. Since $L d A>=1$, we have $b>=L d A(1/epsilon-1)>=L A$, so the resulting admissible box $C$ satisfies $Phi(T|_C)>=(1-epsilon)A$.

For each axis $i$ let $S_i$ consist of the labels in $X_i$ outside every $C_j$ with $j$ adjacent to $i$. In particular $C_i subset.eq S_i$. Fix a proper colouring with $chi$ classes. For each class $I$ enlarge $C_i$ to $S_i$ on all axes $i in I$, leaving the others unchanged. The resulting box $D^I$ is admissible since the axes in $I$ are pairwise nonadjacent. Choose an optimal cover there. On $i in I$ let $V_i subset.eq F^(S_i)$ be its space of _weight_ at least $h$, not marginal level.

Choose pivots in axis order. On axis $i$ use the labels of $S_i$ except pivots already chosen on adjacent axes. From their evaluations on $V_i$ choose a basis of the span of these evaluations and let $P_i$ be the chosen labels. The total number satisfies
$ p=sum_i abs(P_i)<=chi h^(-s) A, $
since each class used just one cover. Let $N_i$ be $S_i$ with all neighbouring pivot sets removed. Every evaluation at $y in N_i$ on $V_i$ is a fixed linear combination of the pivot evaluations, since later choices only reduced the available set. Use its coefficients to define
$ (L_i f)(y)=f(y)-sum_(z in P_i)c_(i y z) f(z), quad y in N_i. $
Apply these maps to $T$ on their respective axes to get $R$ on the box $N$. On that box $T|_N-R$ costs at most $p$ slices: replace ordinary restriction by $L_i$ one axis at a time. The difference map has rank at most $abs(P_i)$, so that term uses at most this many slices in direction $i$.

*Contraction.* Take a nonempty admissible box $Y$ inside $N$. The box with sides
$ Z_i=C_i union P_i union Y_i $
is admissible. Indeed the core and the test box are each admissible, neighbouring pivots were chosen disjointly, and the definitions of $S_i,N_i$ exclude all cross conflicts. The maps to $Y_i$ use only labels of $Z_i$, so applied to $T|_Z$ they give exactly $R|_Y$.

Choose one optimal cover on $Z$. For each class $I$ compare this cover with the one on $D^I$ by restricting both to the box with sides $Z_i$ for $i in I$ and $C_i$ elsewhere. It contains $C$. Express the transported covers in a common basis with arrays $u,v$ respectively. Both cost at most $A$ and their average covers the same support, so
$ sum_j J_s(u_j,v_j)<=epsilon A, quad J_s(x,y)=(x^s+y^s)/2-((x+y)/2)^s. $
Here $j$ runs over all basis vectors in this comparison. Keep just the bases on $i in I$, where the $Z$ flags were not projected. Assembled across classes these are adapted to the fixed cover on $Z$, so the assembled $u$ still covers $T|_Z$. No such assertion is needed for $v$. Each retained vector with $v_j>=h$ is killed by interpolation to $Y_i$, since it lies in the restriction of $V_i$ to $Z_i$.

Trim the weights on $Z$ to $2 max(u_j-2h,0)$. They still cover, since a tuple loses at most $2d h=1/2$ before doubling. Only $u_j>2h$, $v_j<h$ can contribute after transport to $Y$. For $x>2h$ and $0<=y<h$,
$ J_s(x,y) >= (s(s-1))/8 x^(s-2)(x-y)^2 >= (s(s-1))/8 (x-2h)^s. $
The first bound uses the minimum second derivative on the interval, by continuity at zero. For the second use $(1-h/x)^2>=1-2h/x>=(1-2h/x)^s$. By transport and the sum of the gaps over the $chi$ comparisons,
$ Phi(R|_Y) <= (8 dot.op 2^s)/(s(s-1)) chi epsilon A = A/2. $

*Completion.* Recurse on the single table $R$. Add back the telescoping terms on $N$ and extend by zero. To restore $T$ outside $N$, assign each tuple there to the first axis $i$ with $x_i in.not N_i$ and group by that axis and label. This costs one slice per missing position. Counting core labels and pivots on the neighbours of their own axes, the total charge including interpolation is at most
$ p+sum_i abs(X_i without N_i) <= 2m b+(Delta+1)p. $
Every positive maximum is at least $d^(1-s)$, so halving terminates. The successive maxima sum to at most $2r$, giving the first bound.

For $a=1$ take $h=1/(2d)$ and trim to $2 max(u_j-h,0)$. On surviving vectors $(max(u_j-h,0))^2<=(u_j-v_j)^2=4J_s(u_j,v_j)$, so the same $epsilon=1/(32 chi)$ suffices. The marginal formula gives weight sum at most $A$ on each axis of its extension, whence $p<=2d^2 A$. With $b=floor(32d^2 chi A)$ the same charge gives the quadratic bound. #h(1fr) $square$

= Prescribing the singleton directions

Let $J$ be a nonempty set of _active_ axes. Each slice must have its singleton in $J$; its other factor is arbitrary. Write $sr_J$ for this rank. As in Theorem 32, take a simple graph $G$ of forbidden equalities on the $d>=2$ axes, with arbitrary finite sets of labels. Put
$ r_J=max_S sr_J(T|_S), quad K_J=min_U sr_J(U), $
where $S$ ranges over admissible boxes and $U$ agrees with $T$ at every valid tuple. In this section $k=abs(J)$ and $t=d-k$ is the number of _passive_ axes.

Call a passive tuple eligible if it satisfies every edge between passive axes. Let $tau$ be the minimum total weight of a fractional cover of the eligible tuples by passive boxes disjoint along those edges. That is, weights are nonnegative and the weights of boxes containing each eligible tuple sum to at least one. For $t=0$ there is one empty tuple and $tau=1$.

*Theorem 33.* Over every field,
$ r_J <= K_J <= O(d^6 (1+ln d)^2) tau r_J, quad tau <= product_(j in.not J) (1+delta_j), $
where $delta_j$ is the number of passive neighbours of $j$. In particular the factor is polynomial when the passive axes are independent. In general $tau<=t^t$ for $t>=1$, and the ratio $K_J/r_J$ can approach $t^t$ for the complete graph, even with just one active axis.

For the complete graph this gives \[2, Conjecture 11.7\] for every nonempty family of bipartitions splitting off a singleton. Here is an explicit quadratic-objective bound. Set $R=tau r_J$ and $g=t+1$. Then
$ K_J <= 2g (k d (64 k g (k+1)^2 + k+1) + 4(k+1)k^2) R. $
We prove this first and then save a power of the order by varying the objective.

The point of using $g$ trials is that a passive tuple sees at most $t$ labels. Each trial sets aside some fresh active labels for interpolation, so the tuple can use at least one trial. The choice goes in the unrestricted factor of each slice. No passive position is discarded.

== The cost of passive edges

For each label independently give the passive axes independent uniform priorities in $[0,1]$. Retain the label on a side containing it if that axis precedes all its passive neighbours for the label. The resulting passive box is admissible. In a fixed eligible tuple the axes requiring one particular label are pairwise nonadjacent. Conditional on their priorities $u_j$, each neighbour must have priority greater than the maximum of the $u_j$ it sees. Its probability of doing so is at least the product of the corresponding $1-u_j$. Multiply over neighbours, then integrate over the $u_j$. The inclusion probability for these occurrences is at least the product of $1/(1+delta_j)$ over the requiring axes. Multiply across labels and scale the finite distribution of boxes to get the asserted bound on $tau$. This allows repeated labels at nonadjacent passive axes.

For the lower bound let all $t>=1$ passive sides be $[n]$ with $n>=t$ and all pairs adjacent. Give each active side a separate fresh label for every injective passive tuple $p$, disjoint from all other sides. At $p$ put a single one on the corresponding active tuple, and put zero elsewhere. In any completion, quotient the active spaces by the singleton spans of a decomposition. Each prescribed nonzero pure tensor at $p$ must vanish under the product of these maps, so at least one span contains its corresponding coordinate vector. This costs at least one dimension per $p$, and this many slices suffice. Thus $K_J=n(n-1) dots.c (n-t+1)$, whereas a passive box sees at most $(n/t)^t$ tuples by disjointness. Equality in this last bound is attained for $r_J$ when $t$ divides $n$, by taking a balanced partition and all active labels. All mixed and active edges may be present. For multiples of $t$ the ratio tends to $t^t$ as $n$ tends to infinity. In fact it equals $tau$: counting tuples gives the lower bound, and a uniformly random ordered balanced partition covers every injective tuple with the same probability.

== One list axis

Index a list of active tensors by the eligible passive tuples. A _test_ consists of actively admissible sides $Y_i$, $i in J$, together with any sublist $P$ compatible with them: no $p in P$ uses on a passive axis a label in a neighbouring $Y_i$. The list need not be a passive box. In particular we never test an equality between labels of _different_ list members. Invalid passive tuples can be set to zero throughout. If there are no eligible tuples there is nothing to prove.

Regard the list index as a single extra axis. In product bases use the support covers of Theorem 32 with cost
$ sum_"active" w^2 + alpha^(-1) sum_"list" v^2, quad alpha=1/(16(1+R)). $
Here the sums run over the basis vectors of the indicated axes. Denote the minimum by $Phi$. It is attained by clipping at one and minimizing over finitely many supports. Every nonzero tensor costs at least $1/(k+1)$, by one supported coefficient. In a cover of cost at most $R$ all list weights are strictly below $1/4$.

Initially every test has cost at most $R$. Indeed, for each box of the fractional cover restrict its passive sides to the labels used by the members of $P$ in that box. Its product with $Y$ is admissible, even if these labels form additional tuples: compatibility with $Y$ is checked one label at a time. The allowed slice decomposition gives active zero-one weights totalling at most $r_J$ and covering each of those list members at level one. Multiply the active weights by the box coefficient and add these flag systems, two at a time in common adapted bases. Coverage levels add for each individual member, and total weights add. Both statements persist in any basis adapted to the resulting flags, by the transport lemma of Theorem 32. Every member is now covered at level at least one, so with the coordinate basis and zero weights on the list axis we have a cover. Clip the active weights at one: the sum of squares is at most the previous sum of weights, hence at most $R$.

We adapt the small box calculation of Methawisal \[3, §§2–3.2\] to weighted axes to justify shortening the list by selecting actual members. In a fixed basis put $c_j=1$ on active vectors and $c_j=alpha$ on list vectors. For nonnegative masses $mu_e$ on supported tuples, let $p_j$ be the marginals. The fixed-basis optimum is
$ max_mu (2 sum_e mu_e - sum_j c_j p_j^2). $
Indeed $2p_j w_j-c_j p_j^2<=w_j^2/c_j$ gives weak duality. The maximum exists by quadratic decay; the derivatives give $sum_(j in e)c_j p_j>=1$, with equality on tuples of positive mass. Thus $w_j=c_j p_j$ gives equality and the cost equals the total mass. By strict convexity these weights are unique in that basis. Consequently in every basis adapted to optimal flags the same levels $p_j=w_j/c_j$ are realized by maximizing masses, since transport in adapted bases preserves the cost.

On a side of length $n$ at current cost $E$, some original coordinate vector has marginal level $u<=E/n$: at each positive level the number of coordinate vectors in the flag space is bounded by its dimension, and the basis levels on that side sum to $E$. Quotient by this vector. As in Theorem 32, choose common adapted bases downstairs for the projected and new optimal flags, lift at the highest projected levels and adjoin the deleted vector. In these old adapted bases drop the masses using that vector. The other supported tuples survive unchanged. The lost mass is $u$, and the removed marginals $z_j$ sum to $u$ per axis and satisfy $sum_j c_j p_j z_j=u$ by tightness. Inserting the remaining masses in the new optimal bases bounds the loss by
$ 2u-2 sum_j c_j p_j z_j+sum_j c_j z_j^2 <= (k+1) E^2/n^2. $
Transport is nonincreasing, also with these constant per-axis multipliers. Starting at cost $A>0$, shorten all $k+1$ sides to at most
$ b(A)=ceil((k+1)^2 A/epsilon), quad epsilon=1/(64 k g). $
Since $sum_(n>b) n^(-2)<=1/b$, the resulting core costs at least $(1-epsilon)A$.

== Several trials on one table

Work at a given stage on the current active sides and the whole list. Let $A$ be the maximum cost on tests. Initially $A<=R$; the construction below halves it. If zero, the table vanishes on all valid tuples by the singleton tests.

Keep the table unchanged while doing $g$ trials, shortening only the available active sides. In each trial take the maximum $A_j$ on tests inside the then available sides, so $A_j<=A$. If it is zero we can stop and restore only the rows already removed. Otherwise apply the small box estimate inside a maximizing test, obtaining active core sides $C_i$ and a core list $Q$, each of size at most $b(A_j)$, together costing at least $(1-epsilon)A_j$.

In the notation of this trial, let $S_i$ consist of the available labels on active axis $i$ excluding the labels on its neighbouring active core sides and those used by $Q$ on its neighbouring passive axes. It contains $C_i$. Enlarge just $C_i$ to $S_i$, keeping the rest of the core, including $Q$. This is a test. In an optimal cover there take the level-$h$ space $V_i$ on this axis, where $h=1/(4k)$. The marginal identity gives $dim V_i<=4k A_j$, since the active weights on that axis sum to the cost.

In axis order select pivot labels $P_i$ from $S_i$, avoiding earlier pivots on neighbouring active axes. Use a basis of the span of the evaluations on $V_i$ from the available choices. Thus $p_j=sum_i abs(P_i)<=4k^2 A_j$. At the end of this trial remove from every available active side all labels in the $C_i$ or $P_i$ and every label occurring anywhere in $Q$. The number of removed active positions, counting a label again for each side on which it is removed, is at most
$ k(d b(A_j)+p_j). $
In particular the sets of active core and pivot labels of the different trials are pairwise disjoint. All passive tuples remain available, including those whose labels have been removed from active sides.

Let $N_i$ be the final surviving sides after these trials. In every trial each $y in N_i$ was available at the pivot selection, so its evaluation on $V_i$ is a fixed linear combination of the pivot evaluations. Use those coefficients in the trial's maps to $N_i$:
$ (L_i f)(y)=f(y)-sum_(w in P_i) a_(i y w) f(w). $
For each eligible passive tuple choose the first trial whose active core and pivot labels avoid _all_ its labels. Such a trial exists by disjointness and $g=t+1$. On that member apply the maps of the chosen trial on all active axes. Call the resulting single table on $N$ and the whole list $T'$.

On $N$ the difference from ordinary restriction costs at most $sum_j p_j$ allowed slices. For each trial telescope its maps against restriction one axis at a time. The difference map on axis $i$ has rank at most $abs(P_i)$. Its singleton factors are fixed for this trial; put the indicator of choosing the trial in the other factors, since they see the whole passive tuple. This step does not require any common interpolation coefficients between trials.

== Contraction

Take a test on $N$ with active sides $Y_i$ and list $P$. Split $P$ by chosen trial. Fix one nonempty class $P'$ and use that trial's notation. Inside its then available sides form
$ Z_i=C_i union P_i union Y_i, quad Z_0=Q union P'. $
This is a test. Active edges are respected by the core and test sides, the exclusions in $S_i$, the pivot choices and the removal of all core and pivot labels from the surviving sides. The list $Q$ is compatible with the core and pivots by construction and with $Y$ by the removals. The list $P'$ is compatible with $Y$ by hypothesis and with the core and pivots by trial choice. There is no condition between different list members. In particular the cost on $Z$ is at most $A_j$, not just $A$: each trial can use its own maximum even if these maxima fell sharply.

Take one optimal cover on $Z$. For each active axis $i$ compare it with the reference cover giving $V_i$, by restricting both to the box with side $Z_i$ there and the core on all other axes, including $Q$ on the list axis. This common box contains the core. In common adapted bases let the transported weights be $u,v$ respectively. The two costs are at most $A_j$, and their midpoint covers, so
$ sum_"active" (u-v)^2 + alpha^(-1) sum_"list" (u-v)^2 <=4 epsilon A_j. $
Retain from this comparison just the basis on axis $i$, where the flags from $Z$ were not projected. The assembled bases, together with the original list basis on $Z$, are still adapted to the one optimal cover on $Z$. Thus its weights still cover. Each retained vector with $v>=h$ is killed by the map to $Y_i$: it is the restriction of a vector of $V_i$, and the map uses only pivots and output rows present on $Z_i$.

Set the list weights to zero and replace the active weights by $2 max(u-h,0)$. They still cover: a supported tuple loses less than $1/4$ from the list and at most $k h=1/4$ from the active weights before doubling. Transport to $Y$ by interpolation and restrict the list to $P'$. This gives exactly the chosen class of $T'$. A surviving positive trimmed weight has $v<h$, so its square is at most $4(u-v)^2$. Summing the $k$ comparisons gives an active cover of cost at most $16k epsilon A_j$ and zero list weights.

Such a cover works separately for each member in the class, by changing the list basis to coordinate vectors. Combine the classes two at a time by taking the _maximum_ of their weights in common adapted active bases. This covers the union, with cost at most the sum. After each merge keep only the new flags; no basis has to split three flags. Thus the test on $T'$ costs at most $16 k g epsilon A<=A/2$.

Recurse on $T'$, add back the telescoping slices and extend by zero. Restore the removed rows by assigning every tuple outside $N$ to its first discarded active position, at one slice per position. The per-trial charge including interpolation is at most $k d b(A_j)+(k+1)p_j$. Since $1<=(k+1)A_j$ for a positive trial, the ceiling in $b(A_j)$ adds at most $(k+1)A_j$. The positive floor also guarantees termination. Summing over at most $g$ trials per stage and stage maxima summing to at most $2R$ gives the displayed explicit bound. Restriction proves $r_J<=K_J$.

== Saving a power of the order

Use $a>=1$, $s=1+1/a$ and replace squares in the objective by $s$-th powers, leaving the multiplier $alpha^(-1)$ unchanged. The same initial bound holds by clipping, and each list weight is at most $(alpha R)^(1/s)<1/4$. Put
$ L=(a+1)(k+1)^(1/a)/2, quad D=(8 dot.op 2^s)/(s(s-1)), quad h=1/(8k). $
Take a proper colouring of the graph induced on the active axes with $chi$ classes. Now use
$ epsilon=1/(2D chi g), quad b(A)=ceil(L(k+1)A/epsilon). $
We detail the changes, with $A$ in the cap formula denoting the individual trial maximum.

In the small box calculation take $c_j=alpha^a$ on list vectors and one elsewhere. As in Theorem 32 the dual objective is $s sum_e mu_e-(s-1)sum_j c_j p_j^(a+1)$, with optimum weights $c_j p_j^a$ and cost equal to the total mass. This follows by maximizing $s p w-(s-1)c p^(a+1)$ over $p>=0$, which gives $c^(-1/a)w^s$, and using the derivatives in the masses as before. The marginal levels still give the flags on each axis. For deletion the linear terms cancel by $sum_j c_j p_j^a z_j=u$. The Taylor remainder is at most
$ (a+1)/2 sum_j c_j p_j^(a-1) z_j^2 <= L u^2, $
by weighted Hölder as in Theorem 32, using $sum_j c_j z_j^(a+1)<=(k+1)u^(a+1)$; use the square estimate directly at $a=1$. Thus telescoping gives the stated cap, and the positive cost floor is now $(k+1)^(1-s)$.

Enlarge the core simultaneously on every axis of one colour, since no two of them are adjacent. Use a single reference cover for that class. Then $p_j<=chi h^(-s) A_j$. In the comparison keep all corresponding sides $Z_i$ simultaneously, with the core elsewhere. The sum of the active midpoint gaps $J_s(u,v)=(u^s+v^s)/2-((u+v)/2)^s$ is at most $epsilon A_j$ per colour, since the list gap is nonnegative. Trim to $2 max(u-2h,0)$ on active axes and zero on the list, losing at most $2k h=1/4$ on active axes before doubling. On survivors with $u>2h$ and $v<h$ the inequality of Theorem 32 gives $2^s(u-2h)^s<=D J_s(u,v)$. Hence the combined test cost is at most $g chi D epsilon A=A/2$, here using the stage maximum $A$.

The same accounting now gives
$ K_J <= 2g (k d (2L D (k+1) chi g + (k+1)^(s-1)) + (k+1) chi h^(-s)) R. $
Taking $a=max(1,ln(k+1))$ makes $L,D=O(1+ln(k+1))$ and $h^(-s)=O(k)$, proving Theorem 33. #h(1fr) $square$

*Lean status of Theorems 32–33.* `TwoFlags.exists_common_transport` aligns flags; `Transport.le_of_repr_ne_zero`, `sum_le` and `multiplicity_eq` track contributions, cost and levels. `CoverEnergy.exists_duality`, `Optimal.unique_cover` and `deletion_vertex` treat quadratic fixed supports. `PowerDual.exists_duality` proves weighted fixed-support duality and unique cover weights for every $a>=1$. `Optimum.adapted_tensor_marginals` realizes dual masses on supported tuples in the adapted bases, with $p_j=rho_i w_j^(1/a)$ for axis price $rho_i$. `Optimum.adapted_coordinate_tails` bounds the sum of original coordinate levels on each axis by the optimal energy $M$ and the count at threshold $t>0$ by $M/t$. For $rho_i>=1$, `PowerDual.Optimal.deletion_bound` charges the removed submass, and `Optimum.dual_coordinate_deletion` applies the bound to the actual quotient. The primal path proof also allows smaller positive prices. `TensorTransport.coeff_act`, `Covers.common` and `gap_le` transport covers and sum midpoint gaps. `exists_quadratic_minimum`, `minimum_axis_sum`, `deletion_le` and `CoordLevel.lift` give `exists_coordinate_deletion`: deleting an original label before reoptimizing costs $M-M'<=d(M/n)^2$. For $M>0$, $b>=d M$, `quadratic_small_box` gives sides $min(b,n_i)$ and $1/M'<=1/M+d^2/b$ with $M'>0$. `high_pivots`, `localCorrect_kills`, `correction_local` and `correction_slices` give interpolation and cancellation. `PivotSchedule.Plan.compare` and `Plan.complete` restore the residual at cost $2m b+(Delta+1)sum_i abs(P_i)$. In `Power`, `core_exact` iterates aligned deletion; `colour_core`, `passive_core` and `weighted_list_core` treat distinct objectives. `colour_step`, `recursive_step` and `recursive_completion` halve and iterate. `maximum_le_testRank`, `theorem32`, `theorem32_quadratic` and `theorem32_log` give the graph bounds. For Theorem 33, `Passive.tau_le_prod` bounds the fractional cover. `localMinima_iid` and `priorityBox_fractional` also prove the independent priority construction, including repeated labels on nonadjacent axes; `initial_energy` gives $tau r_J$ for active tests from box decompositions. `ListPack.coeff_pack` splits coefficients in arbitrary list bases. `singleton_minima` gives the exact quadratic energies $1$ and $1/(1+alpha)$ for every nonzero singleton example and $alpha>0$. `Passive.initial_weighted` and `initial_optimum_quarter` bound the weighted minimum and list weights. `partial_survivor` pays for the active cutoffs at demand $3/4$. `linear_colour_step` constructs a single residual at $h=1/(4d)$, halves the maximum and charges at most $d (4d)^(s-1) A$ pivots. The recursion uses the nonlinear trim. `testMaximum_valid` identifies the extremum over tuple-valid boxes, including empty products; `Prescribed.linear_threshold` gives $h^(-s)<=64 e k$ for the optimized list parameters. `Prescribed.box_bound` connects the original rank to those tests. `TrialData.class_bound` charges each assigned class to its own maximum. `Stage.residual_half` halves the maximum for one fixed residual; `Stage.restore` uses only active singleton factors. `Passive.complete` iterates this step with a fixed list penalty. `Prescribed.completion_bound` gives a single completion on the original axes under explicit parameter inequalities. `theorem33_quadratic` and `theorem33_power` specialize the two charges. `theorem33` proves both rank inequalities with factor $514 e d^6 (1+ln d)^2$ multiplying $tau r_J$. For the complete graph, `Matching.completion` counts the injective tuples. `Matching.maximum_upper` bounds all restricted ranks. At $n=t b$ with $t,b>=1$, `Matching.exact_price` proves $r_J=b^t$ and $K_J/r_J=tau$. `Matching.sharp` proves convergence of this ratio to $t^t$. `theorem32_order_two` proves $k<=3r$ by completing a maximal disjoint minor, and `theorem32_no_edges` gives $k=r$ without edges. `Karam.slice_log` identifies the extrema using pairwise disjoint sides and perturbations supported on repeated labels. `Karam.partition_log` gives the order-three partition-rank case. `Karam.family_log` proves the comparison for every nonempty family of singleton bipartitions, with the factor $t^t$ for forbidden directions.

= Formal statements

The names below refer to Lean declarations under `SliceCore`. A result can have more than one proof: in particular we check the random matching argument separately from the finite construction used in the tensor bound.

*Coverage.* The development has no `sorry`, no added axioms and no `native_decide`; every result named in this section depends only on `propext`, `Classical.choice` and `Quot.sound`. The file `Headline.lean` states the main results as single theorems in `SliceCore.Headline`, each sharp order as an upper bound for every family together with a family forcing the matching lower bound, with explicit or existential constants independent of $s$, $q$ and the field. `slice_common_spaces` and `slice_restrictions` are Theorems 1 and 2. `slice_sharp_order` combines Theorems 1–3: sides $s binom(k+r-1,r) <= s k^r$ suffice, and some $s$ tensors require $s k^r \/ (4r)^r$. `nested_boxes` is Theorem 7 with nesting and a polynomial side bound. `extension_sharp` combines Theorems 12, 22 and 23 in every order $n+1>=4$: a box with squared sides at most $(s n!)^2 (8 n^(2n) q)^(2p_n)$ from which every decomposition with fewer than $q$ terms extends, and the forcing examples with $s^2 q^(2p_n) <= (4K)^(2p_n) b^2$; `exponent_formula` identifies $2p_n$. `order_four_minimum_ranks` gives $Theta(s q^3)$ for minimum ranks in order four, the lower bound for ordinary partition rank at every $q>=5$ with constant $1\/40000$. `order_four_slack` is Theorem 25 with slack, the lower bound for $q>=100$, and `near_minimum_boxes` is Theorem 24.

In orders $d>=4$ the converse inequality $P<=C_d A$ between partition rank and analytic rank \[15, 16\] is a hypothesis of the Lean statements for the Corollary to Theorem 24, as described next. The comparisons with the literature, namely that Theorems 1–3 and 7 settle the cited conjectures and questions of Karam, are not stated in Lean. The asymptotic statements are formalized as finite inequalities with explicit thresholds, not with $O$ and $Theta$ notation; a lower bound holds from the stated threshold on $q$.

`Rect.Phase.bias_probability` and `bias_restrict` prove the slot average and its monotonicity for coordinate masks. `Rect.Phase.joint_masked_law` identifies the uniform law on the smaller spaces, including empty sides. `joint_box_peak` proves that the maximum pointwise change occurs at zero. `Block.Rectangular.Slack.Preserves.joint_profile` applies the truncation guarantee of Theorem 24 over each extension field, given the scalar bias comparison. `JointLaw.uniform` supplies the high-rank estimate from the coefficient bounds. `PartitionBias.lean` proves the zero-functional formula, $A<=P$ for ordinary partition rank and monotonicity on the smaller spaces. `Preserves.partition_cut` transfers the truncated rank to those spaces. `analytic_bounds`, `gap_decision` and `strict_gap_decision` prove the comparison and both rounding conventions given the indicated converse $P<=C_d A$. `Karam.triangle_nested` gives the simultaneous order-three boxes with side bound $s binom(q+1,2)$. `RankCut.analytic`, `decision`, `floor_decision` and `profile` use ordinary rank truncation alone for the box guarantee. The analytic lower estimate and pointwise error bound require the converse comparison on the smaller arrays. In order three `triCurried_single` recovers the coefficients from the coordinate vectors. `analyticRank_curried` cancels the multiplicity of the unused third vector in the zero-functional event. Thus `RankCut.three_strict` and `three_zero` give the converse with constant three internally, `three_test` rejects equality at the low endpoint by partition rank, and `three_joint` proves the analytic and joint estimates on the same nested boxes over all finite extensions. In order $d>=4$, `RankCut.higher_joint` chooses one nested sequence before the threshold and the finite extension field. On those same boxes, `RankCut.guarantees` applies the stated converse with either the general constant or, for $abs(E)>=4^(d^2)$, the large-field constant.

`Rect.feasible_iff_direction_budget` pads a decomposition to prescribed slots, and `Rect.feasible_empty_iff` characterizes the zero table. `AuxPencil.Frame.subset_pack` handles arbitrary subsets of free axes in the paired construction. `Band.Geometry.active_portions` bounds nonempty portions per row by $2 floor(log_2(2q))$ for positive $q$ without dropping charges for padded generators.

For the minimum in Section 1, `Rect.contractionCost_realize` constructs a decomposition from the input subspaces. `Decomp.minimal_cost`, `minimal_output` and `minimal_independent` give the cost identity, the exact output span and independence in each direction. `rank_isLeast_contractionCost` gives the converse optimization. In the cover recursion `Guard.Costs.two_holes` gives the full charge when at least two positions are omitted.

For Lemmas 8 and 9, `Block.AxisMaps.simultaneous_matrices` and `three_matrices` give individual matrices over the prescribed subfield, not just a map on the whole product. `Block.Rectangular.exceptional_count` and `profile_envelope` retain the improved `Block.cost` for unequal alphabets. For Theorems 11 and 12, `rigid_and_lift` uses the same box and sections. `ReverseRigid.extendsList` goes from prescribed values to extension for an arbitrary competing box. `Joint.TwoList.rigid_lower` applies that implication to the lower bound.

In Theorem 13, `PairTests.annihilator_span` converts separation into spanning. `FullPair.functional_hyperplane` identifies the generated space for arbitrary functionals of the indicated ranks. `rank_product_span` proves spanning over the ground field.

For Theorems 14–16, `Joint.GridTest.normal_at` proves existence and uniqueness at any nonpivot. `admissible_normal_two`, `admissible_normal_three` and `admissible_normal` bound the support and all cuts for a prescribed admissible point. In four variables the two largest positive indices are bounded by $2q floor(sqrt(q))$ and $2q^2$. The proof sets aside the exceptional fibre rather than assuming that adjoining the point preserves downward closure. `Joint.TwoList.Linked.First.construction` and `Linked.Next.linked_six` give the two explicit systems, including their list lengths and compulsory rows.

`GridTest.fresh_separator` identifies the unique new pivot for an arbitrary failed target. `fresh_two`, `fresh_three` and `fresh_four` prove its admissibility using downward closure of the enlarged pivot set. A high index strictly above $H$ allows interpolation on all $H+1$ initial levels. This last level gives the strict contradiction even when the augmented system uses all $q$ generators. `GridTest.WidthStep.paper_family` realizes the restored width schedule on any set of at least two active axes over a common finite alphabet. The probe uses an infinite subfield. `detector_descent` bounds the coefficient dimension over every ground field by using the cheaper of this probe and the joint construction. For five active axes the direct schedule gives exponent $37/4$; the joint construction gives $17/2$.

For Theorem 24, `JointKernel.capped_columns` stops at the smaller of the dimension and axis caps and the logarithmic bound. `PairBounds.low_balanced` attains the integer correction bound $1+ceil(2 sqrt(e+1))$, and `JointKernel.clipped_profile` keeps all initial cross ranks when a side is short.

For Theorems 25–26, `MonomialCover.cover_of_admits_hilbert` and `Design.weighted_lower_hilbert` prove the reverse inequalities by graded dimensions. `LevelMatch.random_matching` states that for every sufficiently large constant $K$ the success probability tends to one. The draws are independent across required tuples as well as within each tuple. `dense_onePass_exponential` bounds the dense failure probability. `badMatching_exact` retains the actual blocker count and `sparse_power_bound` pays for all hole and blocker sets. `sparseFailures_tendsto` uses $(m/n)^(2m)<=1/n^2$ for $2<=m<=n/2$ in place of splitting the sum. `Selection.tuple_consequences` gives the deterministic budget conclusions. `Design.Variable.scaled` charges each matching at its own size. For both $k=q$ and $k=q-1$ it gives rank $k$ for every nonzero combination over any extension field, and lower bounds for the number of retained output letters and the dimension of a space containing the output singleton factors of all minimum decompositions. Both bounds use $q$ in the normalization. `Variable.Table.weighted_lower_height` gives a separate prime-height proof of the rank lower bound.

For Theorems 27–31, `TwoCuts.operator_price_iff` gives the operator form of the two-cut criterion. `JointKernel.uniform_strict` gives strictness for the uniform mean. `Clique.generic_column_asymptotic` inverts the finite threshold, and `extend_space_exact` preserves relation dimensions. `ncRank_transpose` proves invariance under transposition. `pencil_price_iff`, `genericRank_extension` and `generic_sample_rank` record the scalar-extension equalities.

`JointKernel.cube_average`, `cube_half`, `tight_witness` and `affine_half` give the averaging and price-drop steps of Theorem 27. `sharp_ground_columns` proves the exact upper count including the small dimensions. `Rectangular.Supplied.ground_tests` derives it from the original near-shortest list and the allowed singleton cut, with the two singleton spans as quotient kernels. `JointKernel.uniform_average` proves the finite-field mean inequality with arbitrary common kernel. `binary_ground_sharp` constructs the matching binary matrix space for every dimension and slack. `rowProduct_price` bounds the price by the sum of the row excesses, and `rowProduct_necessary` forces injectivity on all forms. `Rectangular.TwoCuts.price_iff` proves the rank criterion for arbitrary slices. `binary_list_sharp` realizes the example as a supplied partition list, with exact rank and sharpness for every admissible quotient.

For Theorem 28, `JointKernel.Clique.generic_threshold` gives the exact failure threshold over every field. `ground_threshold` gives the corresponding statement for all ground-field choices over an infinite field. `polynomial_bound` and `polynomial_sharp` prove the polynomial relation bound and attainment. The exterior examples are padded to every larger dimension.

In Theorem 29, `SliceCore.TriMean.distribution` realizes the three expected codimensions on one finite uniform sample space. `weighted` gives the weighted witnesses and `strict_slice` gives the strict slice inequality on arbitrary finite lists of vectors, in particular on bases. For Theorem 30, `JointKernel.Yang.equality_bases_iff` characterizes equality in bases of the quotient by the common kernel and of the joint image. The nonzero diagonal forms may repeat.

For Theorem 31, `ncRank_min` identifies the minimum over ground-field compressions. `pencil_price` transfers the dimension inequality, and `extra_sample` implements the swap with zero. `generic_rank_ratio` proves the displayed bound for every finite list of rectangular matrices over every field, with generic rank defined by the rational function matrix. It constructs the generic basis change, differentiates the kernel equations and compares minors.

`generic_rank_support_bound` and `generic_rank_equality_dimensions` give the refined bound and the necessary dimensions at equality. `generic_rank_ratio_even` excludes equality for every nonzero even-length list. `Clique.odd_sharp` constructs the independent middle exterior generators at every odd dimension. `generic_max` proves attainment over infinite fields. `finite_gap` gives a strict gap over each finite field.

For Theorem 24, `Rectangular.Supplied.quotient_tests` starts from the given partition list, its factors and its length relative to the family minimum. It extracts the singleton spans and pair generators and proves the local price. `JointKernel.specialize_price` transfers the price to rational functions. `geometric_kernel` proves the rounded halving recurrence; `logarithmic_columns` uses the number of supplied generators and allows one redundant round at zero excess dimension. `PairBounds.low_first` and `low_both` give faithful initial rectangles and spanning annihilators, including asymmetric budgets. `common_profile` proves simultaneous maximization over an infinite subfield; `one_column_sharp` proves width necessity.

`SlackInterior.Layout.restricted_split` bounds the two summands on the restricted grid. `neither_generic` and `one_generic` handle the first two cases with fresh coefficients. `two_allowed` derives the contraction systems and chooses the high basis for one low rectangle. `Rectangular.Slack.Patch.patch` assembles whole fibres without double counting. `all_meters` chooses common readings across the systems and orientations, and `grid_of_meters` proves separation with the stated budget. `finite_probe` transfers this to arbitrary finite alphabets. Descent from finite families of witnesses gives the one-axis bound. `near_minimum` proves Theorem 24, including the simultaneous rank and extension conclusions and the commuting projections. `order_four_sharp` combines this with both lower bounds of Theorem 25 in order four.

`Rectangular.TwoCuts.rank_minimum` gives the attained minimum in Theorem 27 for arbitrary slices, including the zero space.

For Theorem 25, `Rectangular.MonomialCover.rank_eq_cover` proves the cover formula by ideal height. `Example.critical_output` gives the exact loss on deleting a mark and `Example.sharp` gives the lower bound for ordinary partition rank and for the common dimension, with the family multiplier. `Example.bounded_slack` handles $e<3$ at rank $q-1$, even when the remaining terms may be reselected. For $q>=100$ and $e>=3$, `SlackExample.sharp` proves both interpolation lower bounds over every field, using separate marker rows and omitting the zero letter. `SlackOriginal.original` uses the printed common baseline and transfer to the zero letter. It forces $s t^2 (1+t k)$ output positions at slack at least $k^2+1$, and as many dimensions at slack at least $k^2+2$, when the respective lengths $5t+k+k^2+1$ and $5t+k+k^2+2$ are below $q$ and $t>=k+2$. `SlackOriginal.four_lower` combines this witness with the bounded-slack case for every $q>=100$ and all slack values. The common space concerns nonabsorption with fixed generators, not essentiality in the stronger sense of Theorem 10.

For Theorem 22, `Joint.TwoList.extension_lower` proves both lower bounds in every order. `AuxPencil.auxiliary_exact` builds the sectors over every field with the same cuts. `rich_prefixes` keeps a diagonal throughout the recursion. `packed_rich` aligns the second coordinates and reserves the labels before choosing the field. `forcing_of_prefixes` chooses the scale independently of $s$. The predicate `Forcing` gives the actual marked arrays and lists, with $s$ tensors for two lists and $s+1$ for the guarded common list. `Joint.diagonal_partition_lower` proves the guard obstruction. On the same two-list arrays `Layout.comparison` gives both the small box for all mixture ranks and the separate feasibility box.

For Theorem 23, `Joint.family_probe` proves simultaneous membership detection on $m>=2$ axes for any finite family over one field with a prescribed infinite subfield. Each system has fewer than $q$ generators, each fixed on at least two axes. The common linear map respects the subfield and its output dimension $D$ satisfies
$ D^2 <= (2M m!)^2 (8 M^2 q)^(2p_m) $
for $M>=m^m$. `quotient_map` allows the quotient to be chosen afterwards as above. `common_down` supplies simultaneous downward closure, `system_tests` derives the local tests from the generators and `ambient_bound` proves the ordered support and cut estimates. `region_volume` and `box_square` give the count.

`Joint.restored_family` handles singleton generators too. It chooses common rows on each axis and reads the projected coordinates and the singleton rows together. `common_probe` uses this map in both the row count and the descent to the ground field. For $m>=2$ and $q>=1$, `family_cost_square` gives
$ (s dot.op "cost"(q,m))^2 <= (s m!)^2 (8(m^m)^2 q)^(2p_m). $
`Joint.power_sum` and `Joint.power_parities` identify the exponent and its growth in both parities.

`SliceCore.common_spaces` proves Theorem 1. In `SliceCore.Rect`, `family` proves Theorem 2, `exact_extensions` gives the single-tensor exact rank over every extension, and `high_family` gives the nonzero-combination corollary. `physical_iff` identifies feasibility on the product of the retained sets with feasibility after zero extension, including empty sides. For Lemma 4, `shared_parameters` gives one ground-field space whose scalar extension works over every extension field. The polynomial proof of `SliceCore.relation` clears the kernel equations by elimination and cancels a determinant specializing to one.

`SliceCore.Rect.sections` proves Theorem 2′ on unequal alphabets. `Proxy.Decoder.sectionMap` is the section on the retained alphabet. `Rect.reconstruct` derives the decoded tables from the physical box in any order covering the axes, both here and in Theorem 11. `Uses` quantifies over the partners while keeping every prescribed factor fixed. `SliceCore.Proxy.pivot` extracts the base-field equation and `SliceCore.Proxy.compress` iterates the cuts.

`SliceCore.lower` and `SliceCore.Menu.recursive_lower` prove the two finite bounds of Theorem 3, and `SliceCore.no_linear` gives the failure of every linear bound. `SliceCore.Support.Ordered.rank_iff` identifies the minimum cover size with slice rank in Lemma 5. `SliceCore.Menu.grow` proves the recursion in Lemma 6. `SliceCore.Support.table_box` identifies the restricted support table with zero extension. `SliceCore.Hard.copies` gives the family multiplier for either bound. `SliceCore.sharp_order` gives the power comparison and `rounded_menu` verifies the ceiling-root choice for $u >= (4r+1)^2$. `SliceCore.quadratic` proves $k^2 <= 4b + 2k(8 floor(sqrt(k))+6)$ for an attained lower bound $b$ at every $k>=3$, using $t=floor(sqrt(k))+1$.

In `SliceCore.Block`, `simultaneous_over` proves the subfield version of Lemma 8 by successive one-axis operations. `avoid_directions` uses the equivalent finite-exception argument on lines, via eigenvalues. `universal_row` and `exceptional_count` prove the deletion and counting forms of Lemma 9, with `amalgam`, `transfer_failure` and `row_capacity` handling the fields and the tuple count. `restore` fills in the factors. In `SliceCore.Block.Rectangular`, `pattern_box` and `family` prove Theorem 7 for unequal axes; `physical_realizes` transfers to the product of retained sets. `threshold`, `exact_extensions` and `high_family` give the rank consequences. `nested` makes the boxes increasing and `Block.cost_recurrence` recovers the original side bound.

`SliceCore.Block.Rectangular.uniform_factors` proves Theorem 10. Instead of comparing polynomial coefficients, `coefficient_bound` counts independent ground-field extractions of profiles. `scalar_tower` extends the extraction operators coefficientwise to series, providing an infinite subfield over which they are linear. `envelope` returns the common space. `minimum_singletons` includes every singleton of every minimum list in this space after scalar extension. `rigid_cut` and `SliceCore.Block.Rectangular.rigid_sections` prove the two-way step and Theorem 11.

`SliceCore.Block.Rectangular.trace_lift` proves Theorem 12. A factor in `LocalFactors` is written on the ambient product and may use only its named coordinates. The hypothesis tests the sum only on the retained box. A factor given just on its own subbox can be represented by setting it to zero elsewhere. The conclusion fixes its values whenever its own coordinates are retained.

`SliceCore.Block.FullPair.four_sharp_lower` proves both lower bounds of Theorem 13 over every field. For $s>=1$ and $q>=4$, the same family forces at least $s q^3 floor(sqrt(q))/16384$ output coordinates and that many dimensions in the common factor space. The box need only preserve one list on each tensor. `realizes_iff` identifies the row description with the prescribed bipartitions, and `all_indicators` gives the essential coordinate factors.

For Theorem 13, `SliceCore.Block.PairTests.separates` handles the singleton quotients and `three_width` proves simultaneous product compression to width $q floor(sqrt(2q))$ over a prescribed infinite subfield. `FullPair.pencil_iff` and `pencil_count` give the pencil solution and equation rank. For Theorem 16, `FullPair.GridRanks.tail` derives the sum from independent generator readings on a downset, and `cut_rank` bounds one oriented region with one exceptional fibre. `Joint.GridTest.pair_rank` derives the balanced-cut bound $74q^2$ directly from the pivot and annihilation conditions.

`GridTest.common_four` gives a simultaneous four-input probe with at most $216q^5$ entries before restoring singletons. `boundary_normal` finds a single separator for all cuts, and `fifth_height` bounds the next height by $74q^3$. Independently, `common_five` uses the all-order construction with singleton restoration. `nested_six`, `uniform_six`, `rigid_six` and `lift_six` carry its $q^8 floor(sqrt(q))$ estimate through all four conclusions.

For Theorem 17, `TensorBasis.common_pivots` chooses a single invertible product basis over the specified infinite subfield, using maximal ranks rather than indeterminates. `TensorBasis.Presentation.detect` separates a target from the generated space on the curved region. It interpolates on the raw pivots before applying triangular singleton corrections; `TensorInterpolates.arms` gives all three orientations. `TensorBasis.read_slots`, `transport_slots` and `present_slots` pass from arbitrary systems through the change of basis to this presentation. `curved_probe` proves simultaneous separation with the finite count of Theorem 17.

The cost in `nested`, `uniform_factors`, `rigid_sections` and `trace_lift` takes the best of the original recurrence, the rounded Theorem 17 and 18 bounds in order four and the all-order estimate above when applicable. `cost_three` and `cost_three_strip` give the estimates of Theorems 17 and 13 respectively. Independently, `three_strip_family` proves the three-strip argument for any finite family of membership questions. `Joint.sharp_small_orders` specializes the matching bounds to Theorems 14 and 16. `upper_growth` and `list_superpolynomial` compare the exponents in Theorem 15 with the stated exponential upper bound and with every polynomial in the order.

For Theorem 15, `Joint.TwoList.AuxPencil.Stair.list_lower` proves both lower bounds with one bipartition list over every field. `Tight.next` packs the two full batches of $t r$ equations and the three single equations. `Tight.odd` adds the optional last axis, `OrbitRows.pad` restores the two singleton spaces and `Stair.construction` bounds the volume in both parities. `OrbitRows.obstruction` gives the prescribed-list obstruction and the dimension of the span of essential factors on the same tensors.

For Theorem 18, `TensorBasis.tensor_portions` proves simultaneous conditional compression for any finite partially ordered family of portions whose predecessors cover the earlier coordinates. `Presentation.portion_rank` charges the singleton slabs and the distinct positions of each free axis. `Band.step_area` and `step_area_cost` prove the saving from the sector formulas, allowing different worst cases in different portions. `Band.lattice_positive_budget` includes the integer sector counts, dyadic cutoff and generator allowance, for either height constant. `Band.Geometry.probe` applies the budget to the finite grid. `common_band_basis` supplies faithful singleton readings and downward pivots; `Presentation.detect_band` proves separation. `band_probe` and `cost_band` give the resulting common probe and side bound with remainder $200q^3$.

`matrix_density` proves Theorem 19 for arbitrary multivariate polynomials in dual coordinates. `square_obstruction` gives sharpness by the determinant. `Paired.functional_rank` proves the rank bound over arbitrary fields and `Paired.trace_sharp` realizes equality on matrix units.

`MultiAxis.density` and `MultiAxis.sharpness` prove Lemma 20, using symmetry of generic ranks in place of the pivot order. The sharpness example works already on two axes. `SliceCore.Corner.height_open` proves the high-corner inequality by integrality. `homogeneous_test` gives the dimension-growth proof via `homogeneous_minor` and `power_gap`. For Theorem 21 in order four, `Corner.Cross.common_best` supplies simultaneous maximality. `lower_leads`, `normal` and `lifts` construct the quotient pivots, separator and open family. `cover`, `detects` and `dense_extra` prove the cross argument. `high_axis`, `all_axes` and `detect` give separation on the smaller bands. Thus `band_probe` and `cost_band` use $4$ in place of $8$ with the same $200q^3$ remainder.

In order five, `Corner.Locate.order_five` proves both index bounds of Theorem 21 on the same separator after singleton elimination. `generic_separators_down` chooses the common basis. `Certified.two` and `Certified.three` apply the high-corner inequality to the two possible low dimensions. `Certified.bounds` combines these estimates with the integer maxima, including the short fibres.

#heading(numbering: none)[References]
#set text(size: 9.5pt)
#set par(leading: 0.48em, spacing: 0.65em)

\[1\] T. Karam. #link("https://doi.org/10.4230/LIPIcs.ITCS.2024.67")[_Small Sunflowers and the Structure of Slice Rank Decompositions._] ITCS 2024, LIPIcs 287, article 67, especially pp. 18–19.

\[2\] T. Karam. #link("https://doi.org/10.19086/aic/2026.10")[_High-Rank Subtensors of High-Rank Tensors._] Advances in Combinatorics, 2026:10, §§1–4, 7, 11.

\[3\] P. Methawisal. #link("https://arxiv.org/abs/2612.35562")[_Linear-size coordinate subtensors for slice rank and partition rank._] Preprint, 2026.

\[4\] W. Sawin and T. Tao. #link("https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/")[_Notes on the “slice rank” of tensors._] 24 August 2016.

\[5\] T. Karam. #link("https://arxiv.org/abs/2311.03344")[_Simple proofs for lattice coverings and sparse tensors._] European Journal of Combinatorics 129 (2025), 103975.

\[6\] A. Blatter, J. Draisma and F. Rupniewski. #link("https://arxiv.org/abs/2211.12319")[_A tensor restriction theorem over finite fields._] Corollary 1.3.3 and Theorem 5.1.2.

\[7\] J. Draisma and T. Karam. #link("https://arxiv.org/abs/2303.03485")[_On subtensors of high partition rank._] Theorem 1.1.

\[8\] G. Moshkovitz and D. G. Zhu. #link("https://arxiv.org/abs/2603.11038v1")[_Schur complements for tensors and multilinear commutative rank._] §§5.1, 6.2.

\[9\] P. Keevash. #link("https://arxiv.org/abs/0806.2023")[_Shadows and intersections: stability and new proofs._] §1.

\[10\] H. Derksen and V. Makam. #link("https://arxiv.org/abs/1606.06701")[_On non-commutative rank and tensor rank._] §4.

\[11\] M. Fortin and C. Reutenauer. #link("https://www.mat.univie.ac.at/~slc/wpapers/s52reut.pdf")[_Commutative/noncommutative rank of linear matrices and subspaces of matrices of low rank._] Séminaire Lotharingien de Combinatoire 52 (2004), B52f.

\[12\] W. C. Yang. #link("https://doi.org/10.5281/zenodo.25457843")[_Sharp Trilinear Slice Rank, Explicit Quartic Partition Rank, and Linear Non-Classical Strength–Bias in Low Characteristic._] Version 1.0.1, 20 December 2026.

\[13\] K. Tyagi. #link("https://hexagonmath.org/2612.07273v1")[_Noncommutative rank versus rank for matrix spaces of dimension s._] 24 December 2026.

\[14\] T. S. Tomar. #link("https://hexagonmath.org/2612.04951v1")[_Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and Tightness of the Multilinear Partition-Rank Constant $2^d$._] 20 December 2026.

\[15\] Q. Chen and K. Ye. #link("https://arxiv.org/abs/2611.30721v2")[_Partition rank is linearly equivalent to analytic rank over finite fields._] Theorem 1.1, 2026.

\[16\] Claude. #link("https://github.com/anthropics/crypto-notes/tree/main/notes/000211-partition-rank-vs-analytic-rank")[_Partition Rank Is Linear in Analytic Rank._] Note 000211, Theorem 1.1, December 2026.
