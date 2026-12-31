#set document(title: "Simultaneous cyclic restrictions of finite monoid programs", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let rk = math.op("rk")
#let im = math.op("im")
#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Simultaneous cyclic restrictions \
of finite monoid programs]

Daniel Berlin#footnote[Theorem 1 and the power-law implication are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/monoid-restrictions")[github.com/dberlin/random-agent-research/tree/main/monoid-restrictions].] \
24 December 2026]

*Abstract.* A tuple of words over a finite monoid reads each of $m$ bits at most $t$ times in total. We find a subcube on which the entire tuple factors through few cyclic sums of subsets of the free bits. For a fixed monoid and any fixed positive integer $L$, the cube has dimension at least $m exp(-O(t^2))$ and needs at most one sum per $L$ free bits, provided $m$ exceeds the number of words by an appropriate $exp(O(t^2))$ factor. The moduli divide a common exponent of the local groups. We deduce a read bound for nonconstant predicates of products in finite simple groups with a missing prime. In particular, deterministic next-layer programs of width four need $Omega(n sqrt(ln n))$ levels for every nonconstant bit of the ordered $A_5$ product, even with a different address at each vertex.

= A common restriction

A word over a finite monoid $M$ is a list of constants and instructions $(i,u)$, each contributing $u(x_i) in M$ for an arbitrary unary table $u$. Multiply in written order. Each designated occurrence counts once, even for a constant table. The lengths, tables and addresses are fixed before seeing the input. There is no charge for constants. A decoder sees the tuple of products, not the intermediate states.

Write $Q=abs(M)$ and suppose $z^(a+e)=z^a$ for all $z in M$, for fixed integers $a>=0$ and $e>=1$. One can take for $e$ any common multiple of the exponents of the subgroups, including groups whose identity is not the ambient identity. Indeed, the powers of $z$ repeat with some period $d>=1$ from index $Q$ on, by pigeonholing indices $0,...,Q$. The tail is a group: a multiple of $d$ in the tail gives an identity exponent, and opposite residues give inverses. Consequently $z^(Q+e)=z^Q$.

*Theorem 1.* Let $b>=1$ words read each of $m$ Boolean sites at most $t>=1$ times across all words. For integers $L>=1$ and $R$ put
$ J=64 Q t, quad R>=max(32t,144 L Q t^2 Q^t). $
If $m>=b R^J$, there are an integer $0<=j<J$, a baseline $x$, and a set $U$ of $v$ sites with the same baseline bit, such that
$ v >= m/(48 t R^j Q^t), quad L H <= v, quad H R^(j+1) <= 2 t m Q. $
Here $H$ is the number of measurements needed to determine the entire tuple when precisely the sites of $B subset.eq U$ are flipped. Each measurement has the form
$ abs(B inter W) mod d, quad W subset.eq U, quad d>0, quad d ∣ e. $
The same sets and moduli work for *all* $B$. The decoder can be nonlinear. No assumption on solvability or on the order of repeated reads is made.

The distinction between one common restriction and a collection of collisions matters. A collision may be confined to inputs where a desired predicate is constant. Here we can choose two arbitrary points of the cube and compare all the outputs by comparing just their measurements.

*Related bounds.* Barrington and Straubing \[1\] proved $Omega(n log log n)$ instruction bounds for modular counting at a missing prime, and for nonsolvable group identity over monoids with only solvable subgroups. Their variables may already be repeated. Our comparison is with the missing-prime case, not with every pair of a nonsolvable group and a solvable monoid. The cyclic obstruction needed after restriction also follows qualitatively from the linear-fibre uniformity result of Chattopadhyay, Goyal, Pudlák and Thérien \[2, Corollary 9\]. We include a finite argument with explicit constants. The point of Theorem 1 is to obtain the linear measurements simultaneously from words whose factors need not be invertible, with the number of words allowed to grow.

For comparison, Ren \[3\] obtains a stronger length bound for conjunction over groups. Normalizing an entire word by suffixes works in that reversible setting; here we use suffixes only after extracting groups from a sequence of possibly irreversible maps. Separately, a subsequent argument in this project using bounded-height restrictions and ordered repeated occurrences gives $Omega(n log n / log log n)$ for the width-four application. That argument concerns restoration of products rather than the simultaneous measurements in Theorem 1. We prove and formalize the latter route here; the stronger level bound is not a conclusion of this paper.

= Choosing a scale

Absorb fixed factors following a read into its table, keeping a leading constant separately. A word with no reads is already fixed. Pad each remaining list on the right with inactive identities to a multiple of $R^J$ and concatenate. The padded length $N$ is at most $t m+b R^J <= 2t m$. If there are no reads take all sites free at zero and no measurements. Give every padded position an arbitrary owner for averaging, retaining the actual owner at every read. Only real reads count towards $t$.

For an interval product $z$ put $im(z)=M z$ and $rk(z)=abs(M z)$. Multiplying on the left takes a subset of the image; multiplying on the right maps the image to another set. Neither operation increases rank. At level $j$ use aligned blocks of size $D=R^j$. A parent consists of $R$ children and has size $R D$. For a position $u$ let $Delta_j(u,x)$ be the rank of its child minus that of its parent on assignment $x$. For each fixed $u,x$,
$ sum_(j=0)^(J-1) Delta_j(u,x) <= Q. $

At every position test the two neighbouring children in its parent, both at $x$ and after flipping the original position's owner everywhere. Temporarily use cyclic neighbours. Charge a test its rank drop. For each direction, moving to the corresponding position of the neighbouring child permutes positions at that level. For each original position the change of assignment permutes the Boolean cube. Thus summing first over assignments, then over positions, and finally over levels, the four tests together cost at most $4 N Q$ in expectation over a uniform assignment. This uses the owner before the move, not the owner at the destination.

Discard a site at level $j$ if consecutive reads of it have a distance in $(D,R D]$. The bands are disjoint, so these exclusions cost at most $t m$ over all levels. Some $j,x$ have total test charge plus gap exclusions at most $(4 N Q+t m)/J$. Discard the owners of positive tests, the gap exclusions, and the owners in first and last children. The last charge is at most $2N/R$. The sum is at most $m/2$, since $N<=2t m$, $J=64 Q t$ and $R>=32t$. Every surviving read has genuine left and right neighbours whose ranks equal the parent rank on both tested inputs.

*Separating the sites.* In each parent where a surviving site occurs, surround its span of occupied children by one extra child at either end. Every position in this enlarged interval is within $2D$ of an actual read of that site: consecutive reads inside the parent are at distance at most $D$, by the excluded band. Keep a site and remove from further consideration every site with a read within distance $4D$ of one of its reads, including itself. This spends at most $t(8D+1)<=9 t D$ sites per choice; an unread site costs just itself. The resulting $s$ sites satisfy
$ m <= 18 t D s. $
Their enlarged intervals in each parent are pairwise disjoint. Freeze all other sites at $x$.

= From intervals to group products

Consider one parent. Each enlarged interval now has two fixed flanking children and an interior depending on just one bit. It contains *all* reads of that site in this parent. In particular, a flank contains no read of its own site, and disjointness rules out any other selected site. Read the flanks as separators from left to right. Between successive separators there is either a fixed gap or a single-site gap. Prefix and suffix outside the separators are fixed; a parent without separators is constant.

Write $a,c$ for consecutive separator products and $w$ for the gap product. Right multiplication by $w c$ maps $M a$ bijectively onto $M c$ for either allowed value of the gap. Indeed, on the corresponding tested assignment the full parent product is $u a w c v$ and has the rank of both separators. Its rank is at most $rk(a w c)$, which is at most both separator ranks, and $M a w c subset.eq M c$. For fixed gaps the baseline test suffices. A single flip may change other parents, but within this parent all reads of its owner lie in the gap. The bijection depends only on the separators and gap, so these maps compose on every simultaneous setting, not just the tested settings.

For an image $A=M a$ let $cal(F)(A)={A y:y in M}$. Along the chain these families can only shrink. There are at most $Q$ members initially, and each family contains its starting image. Cut the chain at each strict decrease. This leaves at most $Q$ runs and fewer than $Q$ crossing maps. Pin the owner of each variable crossing to its baseline, globally across the tuple. We never invert a crossing.

Within one run let $O$ be the initial image. Each separator image $A$ admits a bijection from $O$ induced by right multiplication, using the baseline path. It also admits a return map by equality of the future families and of the ranks. The inverse of the forward map is realized too: compose the return with an inverse power of the resulting permutation of $O$. Choose these identifications once. Transporting each allowed transition to $O$ gives a permutation induced by an element of $M$. Such permutations form a group of size at most $Q$ and exponent dividing $e$: powers realize inverses and the eventual power law cancels in a group. Use multiplication in traversal order (equivalently store inverse permutations with ordinary composition).

A run is now a word in this group with fixed factors and switches. Each selected site occurs in at most one switch per parent. Run products determine the action on *every* entering point. Starting with the fixed prefix through the first separator, apply the run actions and fixed crossings in order and append the fixed suffix. This recovers the actual parent product, without cancelling a singular factor. The parents recover the original ordered lists.

= Paying for the cyclic sums

In a group word let $g_i$ be the baseline factors, $h_i$ their replacements and $S_i$ the product of baseline factors strictly after $i$. In traversal order,
$ product_i h_i = (product_i g_i) product_i (S_i^(-1) g_i^(-1) h_i S_i). $
The identity follows by cancelling adjacent suffixes. In each run choose a uniform group element independently. Keep a still unpinned site if every nonidentity normalized increment it causes equals the pick of its run. The chance of retention is at least $Q^(-t)$: a site has at most $t$ incident runs, with at most one request per run. Repetitions in the same parent were combined *before* making a request.

Let $P=N/(R D)$ count parents. There were at most $P Q$ pins. By averaging and then keeping the larger baseline-bit class, we obtain $v$ sites with
$ s <= P Q + 2 Q^t v. $
Freeze the rest. In each run the varying part is a power of its pick, with exponent the number of flips on its nonidentity switches. Reduce that count modulo the pick's order. Thus $H<=P Q$, including runs that could instead be ignored. Finally
$ 72 t D Q^t L P Q <= m $
by $P R D<=2t m$ and the choice of $R$. Combining with $m<=18 t D s$ gives $m<=m/4+36 t D Q^t v$, hence $m<=48 t D Q^t v$ and $L P Q<=v$. This proves Theorem 1.

= A finite obstruction for periodic answers

*Lemma 2.* Suppose $p,e$ are positive and coprime. If $H$ measurements as above determine a nonconstant $p$-periodic Boolean table of the flip count on $v$ bits, then
$ v < e(e H+1)+p-1. $
The table is defined on all residues, even if not all are attained.

*Proof.* Regard the table $f$ as complex valued. Each measurement can first be taken modulo $e$ and then reduced to its requested modulus. Extend the decoder arbitrarily outside the attainable tuples. Expanding it in characters of $(ZZ/e ZZ)^H$ expresses $f(abs(B))$ as a sum of at most $e^H$ terms
$ c_j product_(i in B) w_(j i), quad w_(j i)^e=1. $
This follows directly by expanding equality to each tuple using the geometric sum for a residue indicator and collecting equal frequencies.

Suppose $e h+p-1<=v$. Write $E$ for the forward shift on $p$-periodic tables. The table $(E^e-1)^h f$ is nonzero for $h>=1$: on the nonconstant Fourier modes the eigenvalues of $E^e-1$ are nonzero. Choose a starting weight between $0$ and $p-1$ witnessing this. Place $h$ copies of each $e$th root of unity at distinct sites, in any labelled order. Use the remaining sites to supply this starting weight. For each placed root $z$ apply the difference “bit set to one minus $z$ times bit set to zero”. On the symmetric table the combined operation is exactly $(E^e-1)^h$. Thus for every placement some term avoids its assigned root at every placed site, since equality kills that term.

Designate the $h$ places labelled one as special and arrange the others in $h$ rows, one column per other root. For each placement choose an avoiding term. For any subset of rows, swap the first as many special entries, in order, into the selected rows in increasing order, using the column matching the term's phase at the incoming site. The phase cannot be one. Given the term and the new placement, exactly the swapped board cells match their labels. They recover the rows and undo all swaps. Counting this injection and cancelling the number of placements gives $2^h<=e^H$. For $e=1$ avoidance itself is impossible. Taking $h=e H+1$ contradicts $e<=2^e$ and proves the lemma. #h(1fr) $square$

*Corollary 3.* Set $L=e^2+e+p$ in Theorem 1. If the products determine a nonconstant $p$-periodic table of the input weight with $p$ coprime to $e$, then $m<b R^J$.

Indeed, otherwise the retained dimension is at least $L$ since $j<J$ and $R>=48 L t Q^t$. The weight on the cube is its baseline value plus or minus the flip count, preserving nonconstancy modulo $p$. If $H=0$, use $v>=L$ in Lemma 2; otherwise use $v>=L H$. Both are impossible.

= Products of independent letters

*Theorem 4.* Let $G$ be a finite simple group, $p$ a prime dividing its order and coprime to $e$. Take a product in any fixed order of distinct positions carrying elements of $G$. Keep a set of $m$ positions free and prescribe the other letters arbitrarily. Suppose $b>=1$ words over $M$, now with unary tables on letters, determine a nonconstant Boolean predicate $f$ of the product on every completion. If each free position has at most $t>=1$ reads across the tuple, then
$ m < b (144(e^2+e+p)Q t^2 Q^t)^(64 Q t). $
The order of the target product does not constrain the order of the instructions.

*Proof.* By Cauchy's theorem the elements of order $p$ form a nonempty conjugacy-invariant set. They generate $G$ by simplicity, so some $g$ and some element $z$ of order $p$ have $f(g) != f(g z)$. If there is a free position, adjust one letter to make the baseline product $g$; the empty case is immediate. At each free position with baseline letter $u$ and actual baseline suffix $S$, including all prescribed letters, offer the alternative $u S z S^(-1)$. The suffix identity gives product $g z^k$ for any $k$ alternatives selected. Composing each unary table with the two choices converts the words to Boolean words with the same free read counts; prescribed reads become constants. Corollary 3 applied to $k ↦ f(g z^k)$ proves the claim. #h(1fr) $square$

= Width four

A deterministic level has four active vertices. Each vertex chooses its own input position and an arbitrary function from that letter to a vertex of the next level or to one of two absorbing outcomes. The outcomes persist and are outside the width. A fixed initial state and an arbitrary final Boolean map complete the program. Separate bit encodings of the individual letters are allowed, since each such bit is a unary function. We require correctness on all independent valid letters. There is no claim for arbitrary level skipping or randomization.

*Theorem 5.* There are absolute $c>0$ and $n_0$ such that for every $n>=n_0$, every nonconstant Boolean predicate of the ordered product on $A_5^n$ needs at least $c n sqrt(ln n)$ levels in this model.

*Proof.* Use four scratch registers holding states and one active state, which may also be an outcome. In one operation each register is unchanged or set to a constant; the state undergoes an arbitrary transformation depending on the old scratch and fixing both outcomes. These operations form a fixed finite monoid under execution in order. For a fixed operation the scratch stabilizes after one application. Thereafter the state follows a single map on four active points and two fixed outcomes. After four more applications it is on a cycle of length at most four. Thus every operation satisfies $z^17=z^5$.

Simulate a level by four unary reads. Overwrite the four registers successively by the next states specified by the four respective vertices. The last operation also routes the old state according to the first three registers and the fourth value supplied by that read; it fixes outcomes. Thus the simulated state is correct independently of the initial scratch. This is a single word, not one word per input path.

Use Theorem 4 with $e=12$, $p=5$ and $G=A_5$. Freeze the sites with more than $t$ designated reads. For a constant $C$ independent of the predicate, the number of remaining sites is at most $exp(C t^2)$, by taking logarithms in Theorem 4. If there are $w$ levels then
$ n <= (4w)/(t+1) + exp(C t^2). $
Take $t=floor(sqrt((ln n)/(2 C)))$. For sufficiently large $n$ this is positive and the last term is at most $sqrt(n)$. Rearrangement proves the result. #h(1fr) $square$

#pagebreak()
= Formal statements

In `MonoidRestrictions`, `Physical.lists` proves Theorem 1. The power-law bridge is `SubgroupExponent.power`. The finite obstruction is `SymmetricPeriods.chart_size` in the companion development `symmetric-periods`; `Physical.periodic` proves Corollary 3. The formal obstruction uses the corresponding polynomial shift identity and a switching injection. `Physical.product_bound` and `simple_bound` prove the light-site conclusion with the exterior fixed. `Cascade.power_law`, `Width.simulation` and `Width.lower` give the power identity, execution theorem and asymptotic level bound. `Audit.lean` prints the statements and their axiom dependencies.

#heading(numbering: none)[References]

\[1\] D. A. Mix Barrington and H. Straubing. #link("https://doi.org/10.1006/jcss.1995.1029")[Superlinear lower bounds for bounded-width branching programs]. Journal of Computer and System Sciences 50 (1995), 374–381.

\[2\] A. Chattopadhyay, N. Goyal, P. Pudlák and D. Thérien. #link("https://doi.org/10.1109/FOCS.2006.46")[Lower bounds for circuits with $"MOD"_m$ gates]. FOCS 2006.

\[3\] J. Ren. #link("https://doi.org/10.5281/zenodo.25365076")[The length of group programs for AND]. Preprint, 2026.
