#set document(title: "Exact coordinate restrictions for partition families and common factor spaces for slice rank")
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

24 December 2026]

*Abstract.* For $s$ tensors of fixed order, one box of original coordinates preserves every rank defined by a family of partitions, truncated at $q$, for all linear combinations over all field extensions. Its sides are linear in $s$ and polynomial in $q$. Every decomposition on the box with fewer than $q$ terms extends to the original tensor without changing any observed factor value. Fixed linear maps extend all singleton factors. A single ground-field space on each axis captures the essential singleton factors over all extensions. The proof separates tensors from sums of subspaces generated on overlapping sets of axes. It gives the exact restriction bounds asked for in Karam's Conjectures 11.2, 11.4 and 11.5.

For order four the worst side length for preserving all prescribed partition lists is $Theta(s q^(7/2))$ over every field. This is strictly larger than the cubic order for slice rank. The lower bound concerns the lists themselves, not just the least length for one family.

For slice rank we obtain the sharp order. Write $r=d-1$ for order $d>=3$. The one-variable factors in all minimum decompositions of a tensor of slice rank $k$ span at most $binom(k+r-1,r)$ dimensions per axis. For simultaneous restriction the side bound is $s binom(q+r-1,r)$. Fixed linear maps decode the box to tables admitting exactly the original lists of prescribed one-variable factors of length below $q$. Examples from minimum covers of antichains show that the exponents and the linear dependence on $s$ are necessary over every field.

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

For example, the recurrence gives $s q^6$ and $s q^12$ in orders four and five. The order-four assertion covers the two crossing cuts $12|34$ and $13|24$ together. No grouping of variables is required. Theorem 12 extends the very factors given on the box. Theorem 13 improves the order-four bound to the sharp power for list preservation.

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

= Formal statements

The accompanying Lean files use coefficient tables, lists of labelled slices and zero extension of restrictions. `SliceCore.common_spaces` proves Theorem 1. In `SliceCore.Rect`, `family` proves Theorem 2, `exact_extensions` gives the single-tensor exact rank over every extension, and `high_family` gives the nonzero-combination corollary. The common alphabet used internally is removed by pulling back to the product alphabet and projecting selected letters to their original coordinates. The formal proof of Lemma 4's needed implication (`SliceCore.relation`) works over a polynomial ring: it clears the kernel equations by elimination and cancels a determinant specializing to one. It never assumes that the ground field has enough points for polynomial interpolation.

`SliceCore.Rect.sections` proves Theorem 2′ on unequal alphabets. It specifies the decoded tables by agreement on the physical box and the section identity on every fibre. `Uses` quantifies over the partners while keeping every prescribed factor fixed. `SliceCore.Proxy.pivot` extracts the base-field equation and `SliceCore.Proxy.compress` iterates the cuts.

`SliceCore.lower` and `SliceCore.Menu.recursive_lower` prove the two finite bounds of Theorem 3, and `SliceCore.no_linear` gives the failure of every linear bound. `SliceCore.Menu.grow` proves the recursion. `SliceCore.Support.table_box` identifies the restricted support table with zero extension. `SliceCore.Hard.copies` gives the family multiplier for either bound. `SliceCore.sharp_order` gives the power comparison. `SliceCore.quadratic` proves $k^2 <= 4b + 2k(8 floor(sqrt(k))+6)$ for an attained lower bound $b$ at every $k>=3$, using $t=floor(sqrt(k))+1$.

In `SliceCore.Block`, `simultaneous_over` proves the subfield version of Lemma 8 by successive one-axis operations. `avoid_directions` uses the equivalent finite-exception argument on lines, via eigenvalues. `universal_row` proves the deletion form of Lemma 9, with `amalgam`, `transfer_failure` and `row_capacity` handling the fields and the tuple count. `restore` fills in the factors. In `SliceCore.Block.Rectangular`, `pattern_box` and `family` prove Theorem 7 for unequal axes; `threshold`, `exact_extensions` and `high_family` give its rank consequences. `nested` makes the boxes increasing.

`SliceCore.Block.Rectangular.uniform_factors` proves Theorem 10. Instead of comparing polynomial coefficients, `coefficient_bound` counts independent ground-field extractions of profiles. `scalar_tower` extends the extraction operators coefficientwise to series, providing an infinite subfield over which they are linear. `envelope` returns the common space. `rigid_cut` and `SliceCore.Block.Rectangular.rigid_sections` prove the two-way step and Theorem 11.

`SliceCore.Block.Rectangular.trace_lift` proves Theorem 12. A factor in `LocalFactors` is written on the ambient product and may use only its named coordinates. The hypothesis tests the sum only on the retained box. A factor given just on its own subbox can be represented by setting it to zero elsewhere. The conclusion fixes its values whenever its own coordinates are retained.

For Theorem 13, `SliceCore.Block.sqrt_test` proves the low-rank functional representation on a matrix space over an infinite field. `FullPair.isolated_rows` constructs a basis of output rows with the indicated separating probes over every field. The simultaneous three-axis probe and the two list realizability arguments are paper proofs. The machine-checked general bound in order four is $s q^6$.

#heading(numbering: none)[References]

\[1\] T. Karam. #link("https://doi.org/10.4230/LIPIcs.ITCS.2024.67")[_Small Sunflowers and the Structure of Slice Rank Decompositions._] ITCS 2024, LIPIcs 287, article 67, especially pp. 18–19.

\[2\] T. Karam. #link("https://doi.org/10.19086/aic/2026.10")[_High-Rank Subtensors of High-Rank Tensors._] Advances in Combinatorics, 2026:10, §§2, 3, 7, 11.

\[3\] P. Methawisal. #link("https://arxiv.org/abs/2612.35562")[_Linear-size coordinate subtensors for slice rank and partition rank._] Preprint, 2026.

\[4\] W. Sawin and T. Tao. #link("https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/")[_Notes on the “slice rank” of tensors._] 24 August 2016.

\[5\] T. Karam. #link("https://arxiv.org/abs/2311.03344")[_Simple proofs for lattice coverings and sparse tensors._] European Journal of Combinatorics 129 (2025), 103975.

\[6\] A. Blatter, J. Draisma and F. Rupniewski. #link("https://arxiv.org/abs/2211.12319")[_A tensor restriction theorem over finite fields._] Corollary 1.3.3 and Theorem 5.1.2.

\[7\] J. Draisma and T. Karam. #link("https://arxiv.org/abs/2303.03485")[_On subtensors of high partition rank._] Theorem 1.1.
