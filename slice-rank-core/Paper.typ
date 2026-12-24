#set document(title: "Common factor spaces and exact coordinate restrictions for slice rank")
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

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Common factor spaces and exact coordinate \
restrictions for slice rank]

24 December 2026]

*Abstract.* Fix an order $d >= 3$ and write $r=d-1$. In any one coordinate, the one-variable factors from all minimum decompositions of a tensor of slice rank $k$ span a space of dimension at most $binom(k+r-1,r)$. The same bound on each side suffices to retain the exact slice rank on a box of original coordinates. For $s$ tensors one box of side at most $s binom(k+r-1,r)$ preserves the slice ranks truncated at $k$ of all linear combinations over all extension fields. Fixed linear maps decode this box to tables admitting exactly the original lists of prescribed one-variable factors of length below $k$. Both the exponent in $k$ and the linear dependence on $s$ are necessary over every field. This proves Karam's common-space conjecture, rules out a linear common-space bound, and proves the slice-rank cases of his single- and multiple-tensor conjectures on exact restrictions. The upper bound uses one shared parameter vector in a formal polynomial. The lower bound uses minimum covers of an antichain, with one such antichain serving as a component of another of the same order.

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

*Consequences.* Theorems 1 and 3 prove Conjecture 17 and answer Question 18 negatively in \[1\]. Theorem 2 proves the slice-rank cases of Conjectures 11.2 and 11.4 (also numbered 3.8 for the family version) of \[2\]. In Conjecture 11.5 one may take $G(q)=q$ and $F_(d,"slice")(q)=N_r(q)$: apply Theorem 2 over the base field to the nonzero combinations. We do not address arbitrary families of partitions.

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

= Formal statements

The accompanying Lean files use coefficient tables, lists of labelled slices and zero extension of restrictions. `SliceCore.common_spaces` proves Theorem 1. In `SliceCore.Rect`, `family` proves Theorem 2, `exact_extensions` gives the single-tensor exact rank over every extension, and `high_family` gives the nonzero-combination corollary. The common alphabet used internally is removed by pulling back to the product alphabet and projecting selected letters to their original coordinates. The formal proof of Lemma 4's needed implication (`SliceCore.relation`) works over a polynomial ring: it clears the kernel equations by elimination and cancels a determinant specializing to one. It never assumes that the ground field has enough points for polynomial interpolation.

`SliceCore.Rect.sections` proves Theorem 2′ on unequal alphabets. It specifies the decoded tables by agreement on the physical box and the section identity on every fibre. `Uses` quantifies over the partners while keeping every prescribed factor fixed. `SliceCore.Proxy.pivot` extracts the base-field equation and `SliceCore.Proxy.compress` iterates the cuts.

`SliceCore.lower` and `SliceCore.Menu.recursive_lower` prove the two finite bounds of Theorem 3, and `SliceCore.no_linear` gives the failure of every linear bound. `SliceCore.Menu.grow` proves the recursion. `SliceCore.Support.table_box` identifies the restricted support table with zero extension. `SliceCore.Hard.copies` gives the family multiplier for either bound. `SliceCore.sharp_order` gives the power comparison. `SliceCore.quadratic` proves $k^2 <= 4b + 2k(8 floor(sqrt(k))+6)$ for an attained lower bound $b$ at every $k>=3$, using $t=floor(sqrt(k))+1$.

#heading(numbering: none)[References]

\[1\] T. Karam. #link("https://doi.org/10.4230/LIPIcs.ITCS.2024.67")[_Small Sunflowers and the Structure of Slice Rank Decompositions._] ITCS 2024, LIPIcs 287, article 67, especially pp. 18–19.

\[2\] T. Karam. #link("https://doi.org/10.19086/aic/2026.10")[_High-Rank Subtensors of High-Rank Tensors._] Advances in Combinatorics, 2026:10, §2.

\[3\] P. Methawisal. #link("https://arxiv.org/abs/2612.35562")[_Linear-size coordinate subtensors for slice rank and partition rank._] Preprint, 2026.

\[4\] W. Sawin and T. Tao. #link("https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/")[_Notes on the “slice rank” of tensors._] 24 August 2016.

\[5\] T. Karam. #link("https://arxiv.org/abs/2311.03344")[_Simple proofs for lattice coverings and sparse tensors._] European Journal of Combinatorics 129 (2025), 103975.
