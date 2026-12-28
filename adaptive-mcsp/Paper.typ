#let author = "Daniel Berlin"
#let title = "Sharp read-once and decomposable size bounds for circuit minimization"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Sharp read-once and decomposable size bounds \ for circuit minimization]

#author \ 25 December 2026]

*Abstract.* Put $N=2^n$ and $E=s log_2 s$, with $n<=s$ and $E=o(N)$. Distinguishing truth tables of circuit size at most $s$ from those of size greater than $lambda s$ takes $2^((1+o(1))E)$ states in syntactic read-once nondeterministic branching programs, for every fixed $lambda>=1$. The same estimate holds for decomposable negation normal forms. In contrast, covers by balanced two-part rectangles have logarithmic cost $(max(0,2-lambda)+o(1))E$, even when each rectangle can choose its own partition. The proof constructs almost $2^E$ easy truth tables with small pairwise correlations. After cutting proofs into fragments and deleting sparse conflicts, we recover the source tables from the assembled truth table and a short auxiliary record. For every fixed $epsilon>0$ the full exponent persists at polynomially bounded gaps satisfying $E lambda^(2+epsilon)=o(N)$. Both theorems are formalized in Lean.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/adaptive-mcsp")]

= Models and results

Write $A_s$ for the set of $N$-bit truth tables of Boolean functions on $n$ bits computed with at most $s$ gates. Use binary AND and OR and unary NOT, count every gate including NOT, allow free constants and unrestricted fan-out. The results also hold for arbitrary binary gates with free signs. A solver accepts some set $T$ with
$ A_s subset.eq T subset.eq A_(floor(lambda s)). $
Thus $lambda=1$ is the exact minimum circuit size problem at threshold $s$. Logarithms are binary unless marked otherwise. All limits are as $n$ tends to infinity.

*Theorem 1.* Suppose $n<=s$, $1<=lambda<=s^C$ and $E lambda^(2+epsilon)=o(N)$ for some fixed $C,epsilon>0$. For each of the following models the minimum size $W$ of a solver satisfies
$ log W = (1+o(1)) E. $
The leading constant is one even when the promise gap grows. For example, at $s=floor(N^mu)$ with fixed $0<mu<1$ this covers $lambda=N^nu$ for every fixed $0<=nu<(1-mu)/2$.

- A syntactic read-once nondeterministic branching program, a directed acyclic graph counted in states. Paths from source to accepting sink test each variable at most once, irrespective of consistency. Edges are free or test a specified literal. No order is prescribed.
- A decomposable negation normal form (DNNF), counted in gates or wires. Literals and constants feed ANDs and ORs. The children of each AND involve disjoint sets of variables. No common tree, determinism or fan-in bound is required.

A $p$-box is a Cartesian product of sets of partial tables on a partition of the $N$ positions into $p$ parts, each of size at least $N/(2p)$. A cover is a union of boxes equal to some permissible $T$. Overlaps and different partitions are allowed.

*Theorem 2.* For fixed $p>=2$, fixed $lambda>=1$, $n<=s$ and $E=o(N)$ the minimum number $W_p$ of boxes satisfies
$ log W_p = (max(0,(p-lambda)/(p-1))+o(1)) E. $
The upper bound already uses one partition. In particular the two-part bound drops to $o(E)$ at gap two, whereas Theorem 1 still charges the full exponent.

*Background.* Glinskih and Riazanov #link("https://doi.org/10.1007/978-3-031-20624-5_38")[proved a superpolynomial lower bound] for read-once nondeterministic MCSP. For $s=floor(N^mu)$, $0<mu<1$, Li's #link("https://rstation.ai/problems/computer_science/papers/2/v3")[ordered-width theorem] gives the full exponent for every fixed order, also in algebraic models. The witnesses there depend on the order. Li's #link("https://rstation.ai/problems/p_vs_np/papers/2/v4")[adaptive result] gives a lower bound with exponent of order $min(s/(n log n log log n),N^(1-mu)/n)$ in the syntactic nondeterministic model. The connection between DNNF and varying-partition rectangles is due to #link("https://www.ac.tuwien.ac.at/files/tr/ac-tr-16-002.pdf")[Bova, Capelli, Mengel and Slivovsky]. Here one witness family works against all cuts, and a tree of cuts gives more than a single cover. We require syntactic disjointness. Consistency of the original paths alone does not ensure consistency after exchanging fragments. We obtain no lower bound for unrestricted decision circuits.

= Counting and upper bounds

For $a>=n$ we have
$ log |A_a| <= (a+1) log(n+a+2)+O(a). $
Indeed traverse the circuit from its output, ignoring unreachable gates. At $j>=1$ visited gates, $j-1$ pins discover a gate; at most $j+1$ name a known gate, input or constant. Record gate types, signs, and discovery flags in $O(j)$ bits. The ordered traversal reconstructs the table. The case of a bare input or constant and summing over $j<=a$ fit the estimate. Thus $log |T|=O(lambda E)$ in Theorem 1 and at most $lambda E+O_lambda(s)$ for fixed gap. The trie and the disjunction of complete assignments of $A_s$ give size $O(N |A_s|+1)$ in the two models. Here $log N=n=o(E)$.

For boxes, partition by the first $ceil(log p)$ address bits, distributing their patterns as evenly as possible. The output of $p$ circuits can be selected by these bits in $c_p=O(p)$ gates. At gap one use singleton boxes. Otherwise take
$ j=max(0,ceil((p s+c_p-floor(lambda s))/(p-1))). $
Eventually $j<=s$. Choose a topological listing of a circuit for each easy table, eliminating duplicate gates with identical operation and ordered predecessors. Group listings by their first $j$ gates up to renaming these gates, fixing the inputs. Shorter listings each get a singleton. For each group take the product of the projections of its tables. A mixed table can share the prefix and use $p$ tails and the selector: $j+p(s-j)+c_p<=floor(lambda s)$.

The number of prefix types is at most $(C(n+j+2)^2)^j/j!$ for an absolute $C$. In the labelled count allow arbitrary references, even cyclic ones. Among valid duplicate-free prefixes no nonidentity gate permutation preserves the circuit: induct on gate height. Division by $j!$ is therefore valid. Using $j! >= (j/e)^j$ and $j log(s/j)=O(s)$ when $0<j<=s$ gives at most $j log s+O(s)$ bits. The empty prefix needs none. The same upper bound holds for shorter circuits by the traversal count, using $n+j+2=O(s)$. This proves the upper bound in Theorem 2.

= Many almost orthogonal easy tables

Correlation is the real inner product of the sign tables $(-1)^b$ divided by $N$. In contrast, brackets in exponents of $(-1)$ denote binary dot products. We first give the parameters separately so that a single construction handles fixed and growing gaps.

*Lemma 3.* Let $q>=1$ be integral, $(log q)/(log s) -> beta < 1/4$, and $E q^3=o(N)$. There is a family in $A_s$ with absolute pairwise inner products at most $2/q$ between distinct members and logarithmic size at least $(1-3beta-o(1)) E$.

*Proof.* Put $k=floor(log s)$ and choose
$ G=k^2 q, quad L=k^3 q^2, quad h=k-ceil(8 log k+3 log q), quad R=G floor(((1-1/k)s)/(G L)). $
Eventually $h>=k/5$ and $G L=o(s/k)$. The payload comprises $R$ rows of $L$ blocks of $h$ bits each. Split the rows equally into $G$ groups. Its bit length $P=R L h$ is $(1-3beta+o(1))E$. Round $2q^2(R+1)$ and $16 L h q$ upwards to powers of two $X,Y$. Then $X Y=O(E q^3)<=N$ eventually. Split the address into uniform independent $x<X$, $y<Y$ and unused bits. All random choices below are fixed at circuit design time.

*Row masks.* Choose a binary string $b$ of length $X+R$ and take the consecutive window $u_i (x)=b_(x+i)$, $0<=i<R$. We can ensure
$ abs(sum_(x<X) (-1)^(⟨ u(x),v ⟩)) <= X/q quad (0!=v in bb(F)_2^R). $
For uniform $b$ the $X$ parities for each fixed nonzero $v$ are independent fair bits: the rightmost nonzero entry supplies a distinct new pivot at each shift. The probability of either tail is in total at most $2 exp(-X/(2q^2))$, by the exponential moment bound $cosh z <= exp(z^2/2)$ applied with $z=1/q$. A union bound over fewer than $2^R$ vectors suffices.

*Column choices.* Call a group and a block position a cell. For each $g,y$ independently choose a uniform position $J_g (y)<L$ and a uniform $h$-bit mask $w_g (y)$. For each row $i$ in group $g$ the bit $v_i (y)$ is the parity of its selected block against this mask. We need one choice that separates many pairs of payloads at once.

Mark $d=k L q$ distinct cells, specifying one nonzero $h$-bit vector in each. A seed hits a mark if the group selects that position and the vector has odd parity against its mask. If group $g$ contains $d_g$ marks, the chance a seed misses everything is
$ product_g (1-d_g/(2L)) <= exp(-d/(2L)). $
The probability that any marking misses at least $Y/q$ seeds is bounded by
$ 2^(G L+h d+Y) exp(-Y d/(2q L)) < 1. $
Indeed one may specify the cells, their vectors and the missed seed set in the indicated number of bits, using independence across seeds. The negative exponent has magnitude at least $8h d$, while $G L/(h d)=k/h<=5$ and $Y/(h d)<32/k$. Fix a successful choice.

*Payload packing.* The alphabet at a cell has size $B=2^(h R/G)$. Greedily keep payloads at distance at least $d$ in cells. Each choice rules out at most $2^(G L) B^d$ payloads, by specifying a change set and its new symbols. Thus the log population is at least $P-G L-P/k$. For two different retained payloads choose a differing row in each of $d$ differing cells. Mark that cell by the XOR of the two blocks in the chosen row. Except on fewer than $Y/q$ seeds, the two row-output vectors differ. Output
$ ⟨ u(x),v(y) ⟩ mod 2. $
On the differing seeds the row-mask estimate applies to the difference, so absolute correlation is at most $2/q$. For $q<=2$ one may use the construction with $max(q,3)$ to ensure that distinct payloads always yield distinct tables.

*Gate budget.* A binary shift network extracts the row window. At step $j$ select the current entry or the one $2^j$ positions later according to bit $j$ of $x$, padding by zeros. This costs $O((X+R) log X)=O(s/k^2)$ gates. The tables of all $J_g,w_g$ use $O(G Y (log Y+1)(h+log L+1))$ gates by direct lookup. This is $q^4 k^(O(1))=o(s/k)$ as $beta<1/4$.

For each group, position and possible block $a$, precompute
$ [J_g (y)=j] and (⟨ a,w_g (y) ⟩ mod 2). $
Generate all subset parities by deleting one element and using one XOR per nonempty subset. Decoding positions and forming all signals takes $O(G L (2^h+log L))=O(s/k^3)+o(s/k)$ gates. Each row ORs its $L$ selected signals: exactly one position is enabled. The final inner product costs $O(R)$. Here each XOR costs a bounded number of ordinary gates. The only leading term is $R(L-1)<=(1-1/k)s$, so the construction fits. #h(1fr) $square$

== Saving address bits at growing gaps

*Lemma 3a.* For $q -> infinity$, $q<=s^C$ with fixed $C$, there are $(1-o(1)) E$ bits of population at correlation at most $1/q$ using at most
$ E q^2 2^(O(u^(2/3) log u)), quad u=log(2q), $
addresses and at most $s$ gates. The address count is a power of two; additional address bits may be ignored.

*Proof.* We amplify the bias of a sparse query by a wide replacement walk, following the method of #link("https://doi.org/10.1145/3055399.3055408")[Ta-Shma]. The difficulty is that repeating the full table circuit would multiply its leading cost. Instead query different groups at different times and pay for each group only once. Dropping repeats changes the signs, so we analyze the exact pattern of collisions, not just their probability.

Put $k=floor(log s)$ and
$ a=ceil(u^(1/3)), quad delta=2^(-a), quad r=a, quad
 w=r ceil(u/(r(a-1000 log u))). $
Work throughout with sufficiently large $u$. Thus $w=O(u^(2/3))$ and $a=o(k)$. Use the payload, grouping, row count $R$ and greedy packing of Lemma 3 with
$ G=2^(16a), quad L=2^(4a+ceil(4 log k)), quad
 h=k-24a-ceil(8 log k), quad d=ceil(G L/a). $
Since $G L=s^(o(1))$, $h/k -> 1$ and $d/(G L)=o(1)$, the packing retains $(1-o(1))E$ bits. Use the window of Lemma 3 at bias $delta$, rounding $2(R+1)delta^(-2)$ up to a power of two $X_0$.

*Schedules.* An outer vertex consists of three independent uniform indices $x<X_0$, $z<M_0=2^(24a)$ and $y<M_1=2^ceil(5 log k)$. At each time and $z$ independently draw $b=1024a^3$ uniform group names with replacement. At each time, slot and pair $(z,y)$ independently draw a column and an $h$-bit mask as in Lemma 3. We fix schedules with two properties:

+ For every time and every marking of $d$ cells by nonzero vectors, more than $a$ slots hit marks except on a fraction at most $delta$ of the pairs $(z,y)$.
+ For every sequence of $w$ indices $z$, fewer than $2w$ of the $n_0=w b$ slots repeat an earlier group in chronological order, including within a time.

Indeed at least $G/(2a)$ groups have at least $L/(2a)$ marks each, by counting cells. For any such set of groups the chance of fewer than $b/(4a)$ slots in it is at most $exp(-b/(16a))$ by the binomial lower tail. The chance this happens on at least $delta M_0/2$ indices is at most
$ ((2 e)/delta exp(-b/(16a)))^(delta M_0/2), $
by choosing the failing indices. This survives a union bound over $w 2^G$ choices. For a fixed sequence of indices all $n_0$ group draws are independent, since the tables are separate by time. Specifying $2w$ repeated positions and earlier matches gives total failure probability at most
$ M_0^w (n_0^2/G)^(2w)=(2^(-8a)n_0^4)^w=o(1). $
Fix successful group tables. At a good $z$ each of at least $b/(4a)$ slots independently hits with probability at least $1/(4a)$. The mean is at least $64a$; the probability of at most $a$ hits is at most $exp(-30a)$. The probability of another $delta M_0 M_1/2$ failures among good pairs is at most
$ ((2 e)/delta exp(-30a))^(delta M_0 M_1/2). $
This survives a union bound over $w 2^(G L+h d)$ markings and times since $delta M_0 M_1>=2^(23a) k^5$ and $G L h=O(2^(20a) k^5)$.

*Walk.* We describe the random address, including the auxiliary state. Round the outer space up to a square power of two by appending at most one unused bit. Use a uniform choice of $D$ permutations of this space whose average $A$ differs from the uniform projection $J$ by operator norm at most $delta^2$, with $log D=O(a)$. For this one can use the #link("https://www.ams.org/journals/bull/2006-43-04/S0273-0979-06-01126-8/S0273-0979-06-01126-8.pdf")[Margulis–Gabber–Galil expander] on a square torus. Add an equal number of identity moves to its eight affine moves and take a sufficiently large constant times $a$ steps. Laziness and the constant spectral gap give the claimed bound, $D$ is a power of two, and the modular additions cost $O(a log(X_0 M_0 M_1))$ gates.

The auxiliary space is $r$ independent permutation indices, viewed as a binary vector. Choose a multiset of $D'$ shifts on it whose averaging operator $B$ differs from uniform averaging $P$ by norm at most $delta$, with $log D'=2a+O(log u)$. Indeed the binary characters diagonalize translations. The exponential tail of Lemma 3 and a union bound over $D^r-1$ characters suffice with a power of two $D'=O(delta^(-2) r log D)$. Here and below use the Euclidean operator norm with uniform probability weights.

Start both states uniformly. At each time use the outer vertex for the query and then move by the permutation indexed by the next auxiliary coordinate, cycling through the $r$ coordinates in order. Between times add one fresh random shift from the multiset to the auxiliary state. Do not reset either state between blocks.

For arbitrary outer signs $f_i$ with absolute mean at most $2delta$ except at $v$ times, the expected product of all signs has magnitude at most
$ 8^w delta^(w-3w/r-v). $
Write $pi_j$ for permutation $j$. On functions of the outer vertex $x$ and auxiliary state $h$, define
$ (T_i g)(x,h) = f_i (x) g(pi_(h_i)(x),h), $
reading the coordinate index of $h$ cyclically modulo $r$. These are isometries. In a block of $r$ times with $v'$ exceptions expand
$ T_1 B T_2 dots B T_r, quad B=P+F. $
Between any two $P$'s a term with an intervening $F$ vanishes. Indeed fix all intervening shifts. Starting with a uniform auxiliary state, each coordinate is used just once or not at all, and its translated value is still independent uniform. The projected operator is independent of those shifts; summing against even one signed shift measure of mass zero kills it. Hence the $P$'s form one consecutive run. With $p>=1$ projections its interior has $p-1$ outer signed averages. Expand $A=J+K$: each $K$ costs $delta^2$ and destroys at most two factors $J f_i J$ of norm at most $2delta$ at nonexceptional times. Consecutive such compressions multiply since $J^2=J$. Thus the interior costs at most $4^r delta^(p-2-v')$. The $r-1-p$ outside errors each cost $delta$; the term without projections costs at most $delta^(r-1)$. Summing gives $8^r delta^(r-3-v')$. Multiply block norms, using norm at most one for the intervening steps.

*Removing repeated queries.* Keep only the first slot naming each group over all times. A retained slot takes its selected masked column parity on each row of that group and forms the binary inner product with its own slice of the current window. Within each time the $b$ slices of length $R/G$ are disjoint, possible since $b<=G$. XOR the results. For two payloads mark $d$ differing cells as before. Fix a partition of the slots into classes of equal group names and provisionally retain the first member of each class. This fixed deletion rule defines the product of difference signs even away from that partition.

The rank of a partition is the number of slots minus the number of classes. For rank below $2w$ at most $2w/a$ times lose more than $a$ slots. At every other time, outside a fraction $delta$ of selector pairs, some surviving mark is hit. The corresponding row-vector difference is nonzero *even if other groups coincide*, by the disjoint slot slices. Averaging over $x$ therefore gives absolute mean at most $2delta$ overall, also after multiplying by any sign of the selector indices.

To impose the exact partition, invert the indicators of agreement within classes on the partition lattice. Only coarsenings of rank below $2w$ need be kept: all others are impossible on every walk. Each within-class equality is an average of products of two binary characters of the group names. Expanding these averages costs total absolute coefficient one and only multiplies each time's sign by a sign of its selectors. Thus the walk estimate applies without conditioning. There are at most $(1+n_0^2)^(2w)$ partitions of the relevant ranks, by specifying successive mergers. For a fixed finer and coarser partition the absolute inversion coefficient is at most $(2w)!$: it is the product of $(j-1)!$ over coarser classes joining $j$ finer classes. Indeed, giving each such class a cyclic ordering counts permutations with those cycles, and the signed coefficients sum to zero on any nontrivial interval by cancellation of even and odd permutations. Since $n_0<=u^4$ eventually, summing over both partitions bounds the absolute correlation by
$ 2^(60w log u) 8^w delta^(w-3w/r-2w/a) <= 2^(-u) < 1/q. $

*Costs.* The address length is at most
$ log E + O(a) + O(a r) + w (2a+O(log u))
  <= log E + 2 log q + O(u^(2/3) log u), $
using $X_0 M_0 M_1=O(E 2^(22a))$. All schedule lookups, first-occurrence tests, shift tables and walk updates together cost $2^(O(a)) k^(O(1))=s^(o(1))$ gates. Route the single selected column and mask, if any, to each group; route its window slice to the rows, or zeros if unselected. Window extraction costs $O(w X_0 k)=o(s/k)$; routing slices costs $O(R w b)=o(s/k)$ since $w b=O(k^(5/3))$ and $L>=k^4$. As in Lemma 3 the shared signals cost $O(G L(2^h+log L))=o(s/k)$ and the last inner product costs $O(R)$. Only one bank of $R(L-1)$ OR gates is needed. This proves the claim. #h(1fr) $square$

= Counting splices

Suppose $Z$ is a set of witness tables whose distinct sign vectors have absolute inner product at most $1/(2Q^2)$ for an integer $Q>=1$. Give each witness $a$ a mask $M_j (a)$ of positions for each of $m>=2$ roles. These need not be the same for different witnesses.

*Lemma 4 (conflict removal).* A subset $U$ of size at least $(|Z|)/(4m Q^2+1)$ satisfies
$ abs(⟨ a 1_(M_j (a)), b ⟩) <= 1/Q quad (a,b in U, a!=b, 1<=j<=m). $
Here the product by an indicator zeros the other positions without changing the normalization.

*Proof.* For any vector of normalized norm at most one, at most $2Q^2$ witnesses have absolute inner product greater than $1/Q$ with it. Sign those witnesses towards the vector. If there are $r>0$, Cauchy--Schwarz gives $r^2/Q^2 < r+r(r-1)/(2Q^2)$. Draw a directed conflict from a mask owner to each other witness violating the estimate. Outdegree is at most $2m Q^2$. In every induced subgraph choose a vertex of indegree at most this bound, keep it and delete it and all its neighbors. #h(1fr) $square$

*Lemma 5 (recovery).* Take an ordered tuple of $m$ donors from $U$, allowing repetitions. Suppose their respective masks are disjoint, each occupies more than $(2m+2)/Q$ of the positions, and they omit at most $1/Q$ in total. Any table agreeing with the donors on their masks determines their unordered set. In particular one table can arise from at most $m^m$ tuples.

*Proof.* An absent witness in $U$ has correlation at most $(m+1)/Q$ with this table. For a present witness even one of its own masks contributes more than $(2m+2)/Q$, the other masks together contribute at worst $-(m-1)/Q$, and omissions cost at most $1/Q$. Its correlation is strictly above the cutoff. #h(1fr) $square$

*Lemma 6 (tree splicing).* Fix a rooted tree with $m$ vertices, one for each role. On each edge each witness records one label from an alphabet of size $W$. Call a tuple compatible if on every edge the two incident donors agree on that edge's label. Suppose every compatible tuple from $Z$ gives a table in $T$ as in Lemma 5, with the stated mask sizes, disjointness and omission bound. Then, for any integer $l>=1$,
$ |Z| l^(m-1) <= (4m Q^2+1) (|T| m^m + (m-1) W l^m). $

*Proof.* Start with $U$ from Lemma 4. Whenever fewer than $l$ remaining witnesses carry a particular label on an edge, delete those witnesses. Each edge-label pair costs at most $l$ deletions, once only. With $u$ survivors we have $|U|<=u+(m-1) W l$. Choose any root donor and then at least $l$ choices per child, in parent-before-child order. By Lemma 5, $u l^(m-1)<=|T|m^m$. Combining gives the claim. #h(1fr) $square$

In particular, writing $D=4m Q^2+1$ and assuming $1<=|Z|<=|T|$,
$ log W >= (m log |Z| - log |T|)/(m-1) - O(log(m Q)). $
Indeed, if $|Z|<4D m W$ this follows directly. Otherwise take $l=floor((|Z|)/(2D m W))>=(|Z|)/(4D m W)$, so the final term absorbs at most half the left side.

= From fragments to decision lower bounds

*Proof of Theorem 2.* Take $Q=16p^2$ and $q=4Q^2$ in Lemma 3. Assign each witness once to a covering box. Its $p$ parts are the masks. Use any tree on $p$ vertices with the box identifier on every edge. Compatible donors are all assigned to one box, so their crossing is allowed. The preceding estimate with $log |Z|>=(1-o(1))E$ gives the lower bound, with zero as the trivial lower bound on the logarithm. Together with the shared-prefix construction this proves Theorem 2. #h(1fr) $square$

*Proof of Theorem 1.* Let $H$ be an integer tending to infinity sufficiently slowly, $H<=log s$, and put
$ t=ceil(lambda H), quad B=floor(N/(3t)), quad Q=16t H, quad q=2048t H^2. $
We can take $E q^(2+epsilon/2)=o(N)$ since $q=O(lambda H^3)$ and $E lambda^(2+epsilon)=o(N)$. Lemma 3a gives witnesses with $(1-o(1))E$ bits of population. Each accepting path or proof certifies a subcube: its untested positions are arbitrary. Thus at most $log |T|=O(lambda E)=o(N/t)$ positions are omitted, also for proofs assembled below.

*Paths.* Choose one accepting path for each witness. Cut after successive groups of $B$ tests and merge the last short remainder into the preceding group. Put each intervening string of free edges on one side of its cut, recording the cut state. The contracted shape is a path. Matching cut states suffice for concatenation. Syntactic read-once ensures that the assembled path tests disjoint sets of variables in its fragments, so all its requirements can be met simultaneously.

*Proof trees.* First remove constant inputs by simplification. Each remaining AND has at most $N$ children since their nonempty variable sets are disjoint. Binarize just the ANDs, using at most $O(N W)$ gates for an original gate count $W$. ORs need not be binarized. Unfold a witness's accepting proof, taking a single child at each OR and both children at each AND. Literal leaves use distinct positions by decomposability.

Traverse this tree from leaves upwards. Cut off a fragment as soon as the number of residual literal leaves reaches $B$, passing zero leaves upwards from the cut. Each cut fragment has between $B$ and $2B$ original leaves. Merge the final root remainder of fewer than $B$ leaves, if any, with an adjacent fragment. Record on each cut the child's original gate identifier in the binarized circuit. Keep the ordered tree of fragments, with children ordered by their holes in the parent. Thus each parent fragment specifies exactly which gate must fill each hole. Matching labels suffice by substitution of proofs for the same gate. The assembled proof itself is decomposable; in particular no literal position is tested twice. Its leaf assignments therefore extend to an accepted table.

*Complete masks.* On a path give a cut state the union of positions tested on any prefix reaching it, using the empty set at the source and the universe at the sink. Use the difference of the end and start sets for a fragment. The sets are nested and syntactic read-once puts every actual test in the difference. For a proof tree the support of a gate is the set of variables occurring syntactically below it, regardless of semantic dependence. Give each fragment the support of its root gate minus the union of the supports of its holes, taking the universe at the overall root. The holes have disjoint supports and are disjoint from the fragment's own literal leaves. These conventions partition all positions in every assembly, and copying the donor's bits on the enlarged mask still satisfies all tests. Each mask has relative size between $1/(4t)$ and $2/t$ eventually: the extra positions are among the omissions.

*Variable shapes.* The original fragment count $m$ lies between $t$ and $4t$ eventually, since each fragment has between $B$ and $3B$ tests and omissions are $o(N/t)$. Retain a most frequent count, losing $O(log t)$ bits, but do not fix the tree. Number each witness's occurrences from 1 to $m$. Apply conflict removal to these $m$ masks per witness with cutoff $1/Q$. In the proof of Lemma 4 the norm squared is now at most $2/t$, so the list size $j>0$ satisfies
$ j^2/Q^2 < (2/t)(j+j(j-1)/q). $
Thus $j<=4Q^2/t$. The resulting cleaned population $z$ still has $log z=(1-o(1)) E$.

Decorate each incoming label with the number of fragments in its original subtree. The decorated alphabet has size $K$ with $log K<=log W+O(n+log m)$, also for the wire measure since every reachable gate except the root has an incoming use. Delete all carriers of any present incoming label with fewer than $l$ remaining distinct carriers, repeating to stability. This costs at most $K l$ witnesses. Fix one occurrence per surviving carrier and label. Given a root donor, independently fill each requested hole with any surviving carrier of its decorated label, using that occurrence. Subtree counts decrease strictly and ensure exactly $m$ fragments in every assembly. Thus for $l=floor(z/(2K))$ and $z>=4K$ there are at least $(z/2)l^(m-1)$ histories. If $z<4K$ the desired bound already follows.

*Decoding small components.* Record the assembled ordered tree (at most $4^m$ choices by balanced parentheses). From leaves upwards mark a vertex whenever its residual subtree reaches at least $H$ vertices, passing zero to its parent when marked. The charged sets are disjoint, so at most $m/H$ vertices are marked. Removing them leaves components of size at most $H$. Record the donor and occurrence at each mark.

For two histories with the same table and record, any one unmarked component may be exchanged: every boundary edge ends at the same marked occurrence, and the internal labels already match. Thus the union of its masks is identical in the two histories, being the complement of the unchanged exterior in the exchanged assembly. On this domain a donor present in the component has correlation with the table greater than $H/Q$, using normalization by $N$: one own mask contributes at least $1/(4t)>2H/Q$, repeats only help, and other masks cost at most $H/Q$. An absent donor has absolute correlation at most $H/Q$. Hence the unordered donor set in each component is determined. There are at most $H$ donor choices and $m$ occurrence choices per remaining vertex. This gives
$ (z/2) l^(m-1) <= |T| 4^m (z m)^(m/H) (H m)^m. $
Since $l>=z/(4K)$, taking logarithms gives
$ log W >= log z - O(E/H + lambda E/t + n + log(m H)) = (1-o(1))E. $
This proves Theorem 1. #h(1fr) $square$

= Formal scope

The Lean development is *complete end to end* across 48 modules (warnings-fatal build, standard axioms only) for both *Theorem 1* (full growing gaps $1 <= lambda <= s^C$ with $E lambda^(2 + epsilon) = o(N)$ and matching upper bounds on both read-once NBPs and arbitrary-fan-in DNNFs) and *Theorem 2* (lower and matching upper bounds for $p$-box covers). In the namespace `AdaptiveMCSP`, `tree_splice_bound` proves the finite inequality in Lemma 6, including the list estimate, conflict removal, recovery with repeated donors, pruning and counting. Its parameter `m` counts edges, not vertices. The hypothesis `glue` requires a table in the allowed set for each compatible tuple, with the stated masks.

For the wire measure, `DNNF.wireCount` counts every child occurrence. `theorem1_dnnf_gate_wire_upper` bounds both measures for the same circuit, with exactly $(N+1)|A_s|$ wires. `WireBound` keeps the root and all gates named by wires, preserving the computed function and decomposability with at most one more gate than wires. `theorem1_dnnf_wire_lower` gives the full growing-gap lower bound without a reachability assumption.

For variable shapes, `FragmentRules.history_bound` combines pruning of decorated labels with the tree separator and component decoding. It charges at most $(m+1)^m$ parent vectors for $m$ edges instead of using balanced parentheses. This adds only $O(log(m+1))$ to the loss after division by the number of edges. The theorem requires a placement of every donor history and an allowed assembly for every locally legal labeling. The exchange of components follows from the local rules.

`exists_witness` checks the finite population and correlation argument for the window construction under its numerical hypotheses. `charged_witness` combines this with `windowShift_cost`, `selectorLookup_cost` and `payloadTable_cost` to charge the full Lemma 3 circuit from the actual binary address bits, and `box_lower_charged_balanced` joins this with `box_bound` to prove the finite $p$-box lower bound end to end. `CircuitCount` proves the circuit-counting upper bound (`circuit_count_addressBank_le`) via duplicate-free DAG symmetry and the shared-prefix $p$-box cover upper bound (`shared_prefix_box_cover`). `BoxAsymptotic` proves *Theorem 2 end to end* (`theorem2_box_lower` and `theorem2_box_upper`), including the explicit asymptotic Lemma 3 parameter choice (`exists_lemma3_params`). `SolverModels` formalizes syntactic `ReadOnceNBP` and `DNNF` DAGs and proves canonical full-support mask partitioning and splicing soundness (`path_splice_accepts`, `treeFragMask_accepts`). `PathCut`, `TreeCut` and `DNNFBound` prove accepting-path cutting (`nbp_lower_charged`), proof-tree unfolding, binary-AND cutting, AND-gate binarization and the finite arbitrary-fan-in DNNF lower bound (`dnnf_general_lower_charged`). `Theorem1FixedGap` proves *Theorem 1 end to end for every fixed gap* $lambda>=1$ and $E=o(N)$ on both models, including matching upper bounds (`theorem1_nbp_fixed_gap_lower`, `theorem1_dnnf_fixed_gap_lower`, `theorem1_nbp_upper`, `theorem1_dnnf_upper`). For growing gaps (Lemma 3a), `WalkBound`, `PartitionInversion`, `ScheduleExistence`, `ExpanderWalk`, `MargulisExpander`, `Lemma3aCorrelation` and `Lemma3aGates` prove the wide replacement walk cancellation and operator/expectation bounds (`walk_expectation_bound`), exact partition-lattice Möbius inversion and binary-character expansion (`kerPartition_indicator_expansion`), probabilistic group/slot schedule existence (`exists_good_group_schedule`, `exists_good_slot_schedule`), shift-multiset and expander-power amplification (`exists_amplified_walk_bound`), the explicit lazy 16-move Margulis–Gabber–Galil expander spectral gap and modular-addition gate cost (`opNormLe_mggMoves`, `mggWalkBits_cost`), the combined finite pairwise correlation bound (`lemma3a_correlation_bound`), and the single-OR-bank first-occurrence walk payload gate budget (`lemma3a_walk_payload_cost`). `Theorem1GrowingGap` assembles these modules with `nbp_lower_charged` and `dnnf_general_lower_charged` to prove *Theorem 1 end to end for all growing gaps* (`lemma3a_charged_witness`, `exists_lemma3a_witness`, `theorem1_nbp_growing_gap_lower`, `theorem1_dnnf_growing_gap_lower`).
