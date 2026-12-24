#let author = "Daniel Berlin"
#set document(title: "Multi-output circuit minimization is NP-complete under deterministic polynomial-time reductions", author: author)
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#set math.equation(numbering: "(1)")
#show heading.where(level: 1): set text(size: 14pt)
#let mc = [Multi-MCSP]

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Multi-output circuit minimization is NP-complete \ under deterministic polynomial-time reductions]

#author \
24 December 2026]

*Abstract.* Given full Boolean truth tables, deciding whether one circuit of at most $s$ gates computes them all is NP-complete under deterministic polynomial-time many-one reductions. This holds even for distinct conjunctions of unnegated inputs. From a graph on $n$ vertices we construct $m=n^(O(1))$ outputs on $O(log n)$ inputs. The minimum gate count is exactly $m$ plus the minimum vertex cover size, allowing negations and unrestricted sharing. This reduction and NP-completeness theorem are formalized in Lean.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/multi-mcsp")] Replacing the outputs by one addressed bit fails at the same budget on connected cubic instances in every order. On a different family, recovering the ordered list from one function on at most $m$ inputs costs at least $(2-o(1))m$ gates on almost all instances, against joint cost $(1+o(1))m$. Even without the order, a sharp count of sets exposing every gate gives a recovery penalty of $Omega(s/(ln s))$ gates on a family of joint cost $s$, for encodings on $o(s)$ inputs. Neither bound rules out a single-output decision reduction.

= The cost of sharing

One conjunction is easy to minimize. For several conjunctions the question is which partial products to share. For example, on a triangle, the three outputs $x y_1 y_2$, $x y_2 y_3$ and $x y_3 y_1$ can be made with five AND gates: compute $x y_1$ and $x y_2$, then use one gate per edge. Three outputs on a three-edge star need just four gates. The difference is the minimum number of vertices meeting every edge.

Arpe and Manthey \[1, Lemma 3.1\] proved the corresponding identity for AND circuits given a list of monomials. Two difficulties arise for truth-table minimization. With one variable per vertex, even writing a single column takes exponential time. And a circuit with negations need not compute *any* of the partial products used by the AND circuit. Ilango, Loff and Oliveira \[2, Theorem 4\] proved NP-hardness for the full multi-output problem by a randomized reduction. We give a deterministic reduction by encoding vertices on a smaller cube and identifying what a shared parent of several output gates must do on that cube.

An instance of #mc gives a function from ${0,1}^d$ to ${0,1}^m$, with $d,m >= 1$, and a gate budget $s >= 0$. Three zero-terminated unary fields give $d-1,m,s$, followed by all $m dot 2^d$ truth-table bits in column order. A circuit has variable inputs, binary AND and OR gates, and unary NOT gates. Each gate costs one. Fanout is free, and any gate or input can be read as an output. Write $J$ for the minimum number of gates computing all columns. We ask whether $J <= s$. Neither depth nor the number of uses of an intermediate result is bounded.

*Theorem 1.* Multi-output circuit minimization is NP-complete under deterministic polynomial-time many-one reductions. Hardness holds for distinct positive conjunctions, even though the minimizing circuit is unrestricted over the stated basis.

The reduction requests one column per edge and $A$ auxiliary columns, including the vertex labels and their partial products. Every circuit must supply all $m=A+|E|$ columns. The cover size measures the number of gates *beyond* those columns. It is the number of outputs, not a restriction on the gates, that distinguishes this construction from the open case $m=1$. Section 5 explains why computing one selected output is a different task.

#pagebreak()
= Encoding a graph on a small cube

Let $G=(V,E)$ be a simple graph with $n >= 2$ vertices. Write $tau(G)$ for its minimum vertex cover size. Put $L=floor(log_2 n)+1$. Use one guard bit $x$ and $128L$ data bits, indexed by a set $D$. A row is written $(x,R)$, where $R subset.eq D$ lists the data bits set to one. Write $M_a(R) = [a subset.eq R]$ for the conjunction on a support $a$.

*Lemma 2.* In deterministic polynomial time one can choose sets $S_v subset.eq D$ such that for each vertex $v$ and each set $B$ of at most four other vertices,
$ S_v subset.not.eq union.big_(w in B) S_w. $ <sep>

*Proof.* Choose words of length $4L$ over an alphabet of size 32, taking at each step the least base-32 word agreeing with every previously chosen word in fewer than $L$ positions. A previous word excludes at most $2^(4L) dot 32^(3L)$ candidates: specify $L$ matching positions and fill the rest arbitrarily. The excluded fraction per word is at most $2^(-L)$, and $n<2^L$. A full scan uses at most $32^(4L) <= (2n)^20$ candidates per step.

Index the data bits by position-symbol pairs. For each vertex take the $4L$ pairs specified by its word. The union of four other supports covers at most $4(L-1)$ of these pairs. This proves @sep. $square$

Put $U_v=M_(S_v)$. For an edge $e={i,j}$ request the column
$ T_e = x U_i U_j. $
For $B subset.eq V$ put $R_B = union_(v in B) S_v$. The useful consequence of @sep is that for $|B| <= 4$,
$ T_e(1,R_B)=1 quad arrow.l.r.double quad e subset.eq B. $ <test>
In particular the row $(1,R_e)$ distinguishes $T_e$ from every other edge column. All edge columns are pairwise incomparable under pointwise implication.

*Lemma 3.* One can request $A <= 512n$ distinct auxiliary conjunctions, each supported inside one $S_v$, such that all the $U_v$ are available after exactly $A$ AND gates. No auxiliary column is an input.

*Proof.* Divide the coordinates in order into blocks of width $L-1$, with a possibly shorter last block. At most 256 blocks suffice. Include every subset of a block contained in some $S_v$, and every intersection of $S_v$ with an initial sequence of whole blocks. Discard duplicates and sets of size less than two. Each block contributes at most $2^(L-1)+n <= 2n$ candidates.

Process the remaining supports by increasing size. A within-block product splits into one variable and the product on the remaining coordinates. A product meeting several blocks splits into its part in the last occupied block and the preceding prefix. Both factors are inputs or already requested products. The full supports occur as prefixes. Each requested column therefore costs just one gate, and distinct noninput columns cannot cost less. $square$

#pagebreak()
= Recovering a cover from an arbitrary circuit

*Theorem 4.* For the $m=A+|E| <= 512n + |E|$ columns of Section 2,
$ J = m + tau(G). $ <identity>

*Upper bound.* Compute the auxiliary columns. For each vertex $i$ of a minimum cover compute $x U_i$. At each edge choose an endpoint in the cover and multiply its result by the other endpoint's $U_j$. This costs one more gate per edge.

*Lower bound.* Take any circuit computing the columns. Keep the first occurrence of each different gate function, redirecting subsequent uses to that occurrence. A gate function equal to an input can be replaced by that input. These changes preserve acyclicity. The requested columns cost $m$ distinct gates: the guard distinguishes edge columns from auxiliaries, and @test distinguishes edges. Call every other gate an *extra*. We extract a vertex cover using at most one vertex per extra.

For each edge look at the last gate computing $T_e$. No other edge column can be a parent. For AND and OR this follows from incomparability; for NOT it follows by setting all bits to one. We first account for the gates that are not AND gates.

*NOT.* Its parent computes $not T_e$. This cannot be an input or requested column, since it is one at the all-zero row. It cannot feed another edge's AND gate, since it is zero at the all-one row, or another edge's OR gate, since it is one at the all-zero row. A second NOT would produce the same column. Charge this extra to either endpoint of $e$.

*OR.* Choose a parent $q$ true at $(1,R_e)$. We have $q => T_e$. No input or auxiliary column has this property: data products ignore the guard, and the guard alone accepts $(1,emptyset)$. Thus $q$ is an extra. It cannot feed an OR for a different edge $f$ by @test. Feeding an AND for $f$ would give $T_f => q => T_e$. A NOT use is excluded by the preceding case. Again charge either endpoint. These charges are private among the edge gates, regardless of other uses of the same functions.

*AND.* For an extra $q$ feeding an edge AND, let $I(q)$ be the intersection of the edges whose last AND gate uses $q$. For each such edge $f$,
$ T_f => q. $ <cone>
Consequently $q(1,R)=1$ whenever $R_f subset.eq R$. This statement concerns a whole set of rows; it does not require $q$ to be monotone. If $I(q)$ is nonempty, choose one vertex of $I(q)$ for this extra, once for all its uses.

Suppose an edge $e$ with last gate $p and q$ has not been covered. Every extra parent then has empty intersection. For either endpoint $v$ of $e$, such a parent can be forced to one by an edge omitting $v$: take any incident use whose edge omits $v$ and apply @cone. The guard can be forced by setting $x=1$ alone.

At most one parent can be a data input or an auxiliary product, since otherwise the output would ignore $x$. Such a parent is forced to one by a single label $w$: use its containing support for an auxiliary, or, for a data input, a support of an endpoint containing that bit. The latter exists because the parent is true at $(1,R_e)$. Pick $v in e$ different from $w$ if there is such a parent; otherwise pick either endpoint.

Both parents are now forced by taking the union of at most four labels, none equal to $v$. At that row, with $x=1$, the AND gate accepts while @test says $T_e=0$. This contradiction proves that the selected vertices cover every edge. A circuit with $s$ gates therefore yields a cover of size at most $s-m$. This proves @identity. $square$

#pagebreak()
= Determinism, verification and approximation

*Proof of Theorem 1.* Map $(G,k)$ to the columns of Section 2 with threshold $m+k$, taking $0 <= k <= n$ by capping larger bounds at $n$. By @identity this is a yes instance exactly when $G$ has a cover of size at most $k$. The number of rows, including the guard, is $2 dot 2^(128L) <= 2(2n)^128$. Even scanning every data mask and recomputing the labels for each output bit takes deterministic polynomial time. Section 6 describes the program and its running-time proof.

For completeness, the source of the graph can be taken to be any polynomial-time nondeterministic machine. For a clock $t$ use a $(t+1)$-by-$(t+1)$ tableau of times and tape cells. A tile gives the cell symbol and a copy of the state, head position, read symbol and proposed write symbol. Use a vertex for each possible position and tile. Two vertices are compatible if their positions differ, both satisfy the initial, final and head-read tests, their controls agree within one time, and consecutive times obey the transition and cell-update rules. Test both directions. A clique of $(t+1)^2$ vertices chooses one tile at each position and is exactly an accepting computation, allowing an accepting state to wait. The graph of incompatible pairs therefore has a cover of size at most the number of vertices minus $(t+1)^2$ precisely on accepted inputs. Its order is polynomial in $t$.

For membership, guess at most $s$ entire truth columns in gate order. For each column try all allowed operations on earlier columns and inputs, comparing all rows for each trial. One operation with one fixed choice of parents must work on the entire cube. Finally check that every requested column is available. Successful choices specify an acyclic circuit, and any circuit supplies such a certificate. Since $s$ is unary, the witness and verification time are polynomial in the full input length. $square$

*Approximation.* On 3-regular graphs $|E|=3n/2$ and $tau(G) >= n/2$, so $J <= 1030 tau(G)$. The lower-bound algorithm turns a circuit of size at most $(1+epsilon)J$ into a cover of size at most $tau(G)+epsilon J$. Extraction takes polynomial time: evaluate the gates on the explicit cube, group equal columns and inspect their uses. Thus the APX-hardness of minimum vertex cover on cubic graphs \[3\] gives hardness of approximation within some constant factor greater than one. This is a consequence of the reduction and an external theorem, not a formalized hardness claim.

*Formal statement.* `Multi.multi_mcsp_np_complete` in `Headline.lean` proves Theorem 1. In both parts NP is the class of languages accepted by nondeterministic one-tape Turing machines with polynomial clocks. The target is a language of binary strings: malformed encodings are rejected. For every source language in NP, one deterministic polynomial-time one-tape machine writes the entire reduced instance, including the threshold. Lean proves that its columns are distinct positive conjunctions and that the output is a yes instance exactly when the source word is accepted.

`Multi.vertex_cover` proves @identity at every threshold. `Multi.transfer_gap` proves the numerical no-case bound: for $|E| <= 2n$, $k >= n/2$ and positive integer $q$, a cover optimum above $(1+1/q)k$ forces $J > (1+1/(1030q))(m+k)$. The yes case follows from @identity.

#pagebreak()
= Computing one output versus computing them all

Murray and Williams \[4, Theorem 1.6\] proved that deterministic polynomial-time NP-hardness of *single-output* MCSP would imply $"EXP" != "ZPP"$. Ilango, Loff and Oliveira \[2, p. 22:8\] raised the question of whether this connection extends to #mc. The distinction arises in the proof of \[4, Theorem 4.1\].

Starting with an input of length $ell$ to a language in NEXP, Murray and Williams pad it to obtain an instance of a sparse language in NP. They then apply the hypothesized reduction to MCSP. Although the resulting truth table can be exponentially long in $ell$, an address in it has length polynomial in $ell$. Under the assumption $"EXP" subset.eq "P/poly"$, the algorithm that computes a bit of the reduction's output has circuits of size polynomial in $ell$. Fixing the original input leaves a circuit whose input is the address of a truth-table entry.

For one output, the address is just a row. The circuit therefore computes the very function being minimized. If the budget exceeds this polynomial bound, the answer is yes; otherwise one can enumerate all circuits up to the budget in deterministic exponential time in $ell$. This gives $"NEXP" = "EXP"$. If $"EXP" = "ZPP"$, the circuit assumption holds and $"EXP" subset.eq "NP"$, contradicting the nondeterministic time hierarchy.

For $m$ outputs, the address specifies both a row $u$ and a column $j$. The same argument bounds the size of a circuit for $(u,j) mapsto f_j (u)$. The budget in #mc applies instead to a circuit for $u mapsto (f_1 (u), dots, f_m (u))$. Fixing $j$ separately in $m$ copies can cost a factor of $m$. Polynomially many outputs in the graph size can be exponentially many in the unpadded length $ell$.

*Example.* On inputs $x_1, dots, x_r, y, z$, request one output for each subset $S subset.eq {1, dots, r}$:
$ f_S (x,y,z) = y and z and ⋀_(i in S) x_i. $
The $2^r$ outputs are distinct and none is an input, so they need at least $2^r$ gates. Exactly that many suffice. Compute $y and z$ for the empty set, then process nonempty sets by increasing size, computing $f_S$ from $f_(S without {i})$ and $x_i$ for any $i in S$. In contrast, given the indicator vector $a$ of $S$, the selected output is
$ y and z and ⋀_(i=1)^r (not a_i or x_i), $
which costs at most $3r+1$ gates on the same basis.

In Theorem 4 the $m$ distinct noninput columns already require $m$ gates. The decision at budget $m+k$ turns on whether $k$ *additional* gates suffice. A small circuit for a selected entry gives no such guarantee. Thus the compression step above does not yield $"EXP" != "ZPP"$ from Theorem 1. Whether another argument gives that implication is a separate question.

#pagebreak()
== A selector on the hard instances

The preceding powerset example has no vertex cover hidden in its cost. We now give two obstructions on the graph construction itself. The first has an explicit gate count. The second allows an adversary to permute the columns, even after seeing the graph. Both use the same AND, OR and charged NOT gates as Theorem 1.

*Theorem 5 (clones).* Replace each vertex of an $n$-vertex graph $G$ by $b>=1$ independent copies, and each of its $M$ edges by all $b^2$ edges between the two groups. Use the construction of Section 2 on these $n b$ vertices, with $d$ data bits and $A$ auxiliary columns. Then
$ m=A+M b^2, quad J=m+b tau(G). $
Give each original edge and each auxiliary column a different $w$-bit name and each clone index a different $r$-bit tag. The single output takes a name and two tags in addition to the original row. An edge name selects the indicated pair of clones, using a fixed orientation of that edge. An auxiliary name requires two all-zero tags. Unused addresses give zero. With $p=2+b(d+2r+6)$ the cost is at most
$ 5+M(2w+2p+6)+A(2w+4r+d+12). $

*Proof.* The groups wholly contained in a cover must cover $G$: otherwise two omitted clones are adjacent. Conversely take every clone of each vertex in a cover of $G$. Theorem 4 now gives the joint optimum.

A match on $u$ bits costs at most $2+2u$ gates: start at true and conjoin signed literals. True and false each cost two gates using the guard and its negation. A data conjunction costs at most $2+d$. For a fixed endpoint, OR the $b$ conjunctions of a tag match with the corresponding data conjunction, starting at false. This costs at most $p$. For an edge, conjoin two such answers, the guard and the name match. For an auxiliary, conjoin its data test, its name match and two zero-tag tests. Accumulate the two lists separately by OR, then OR the results. This gives the displayed bound, including the case of an empty list. #h(1fr) $square$

For example, take $G$ cubic, $b=n$ and the shortest name and tag lengths. The joint cost is of order $n^3$, while the selector costs $O(n^2 log n)$. The joint test at $m+n k$ still asks exactly whether $tau(G)<=k$. Its selector at that same budget accepts every sufficiently large instance. This is a polynomial-size total truth table, not a promise about the values at unused addresses.

*Formal statements.* `Multi.Clone.joint` and `count` prove the joint threshold equivalence and edge count. `Multi.Clone.selector` constructs a one-output program at the displayed bound; `lookup` identifies its answer with the matching original column, or zero if none matches.

#pagebreak()
== Even arbitrary reordering can lose the cover test

Use consecutive binary column addresses starting at zero, with zero on all unused addresses. Write $I$ for the minimum cost of this one-output function. Here the address has just $ceil(log_2 m)$ bits.

*Theorem 6 (sparse graphs).* Let $G$ be a labelled cubic graph on $n$ vertices. Apply Section 2 to four disjoint copies, numbered copy by copy. For _every_ ordering of the $m$ columns, uniformly in the graph and order,
$ J=m+4 tau(G), quad I <= m+(3n)/2+o(n). $
Thus for $k>=n/2$ even a joint no instance becomes a yes instance at budget $m+4k$, with at least $n/2-o(n)$ gates to spare. Restricting to these thresholds loses no nontrivial cubic cover tests: each vertex covers only three edges.

*Proof.* The identity follows by adding cover sizes. We specify a reference order evaluable in $(3n)/2+o(n)$ gates and then pay for an arbitrary permutation. The circuits are nonuniform: their wiring may depend on the graph and the order. Logarithms in the estimates are binary.

*Table lookup.* A table of $M=Theta(n)$ words of $r=O(log n)$ bits, indexed from zero, costs at most
$ (M r)/(log n) + o(n) $
gates. Split into blocks of $B$ addresses, with $B$ a power of two of order $(log n)^3$. Decode the high block indicators and low within-block indicators once, at cost $O((M/B+B) log n)$. Group the $B$ low indicators in batches of $ell=floor(log n-6 log log n)$ and precompute every subset OR in each batch by adjoining one indicator at a time. This costs $O(ceil(B/ell) 2^ell)=o(n)$. For each block and output bit, OR the selected masks, gate by the block indicator, and OR across blocks. Including a padded last block, this takes at most $ceil(M/B) r (ceil(B/ell)+2)$ further gates, as required. A monotone list of $M$ integers below $O(n)$ costs only $o(n)$: look up the bottom $ceil(2 log log n)$ bits and use interval indicators for the $O(n/(log n)^2)$ runs of the high part.

*Access to a label.* Put $N=4n$. View the base-32 words of Lemma 2 as binary integers. A difference under bitwise XOR is forbidden precisely when at least $L$ of its five-bit symbols vanish. The full integer-order greedy scan gives a binary linear space, a lexicode property (compare \[5\]). Induct on bit length, allowing any set of forbidden differences. The lower half gives a subspace $V$. In the upper half admissibility against $V$ is invariant under translation by $V$. If there is any admissible word, let $x$ be the first. The coset $x+V$ is internally compatible. For any admissible $y$ outside the coset, $d=x ⊕ y$ was rejected in the lower half, so some $v in V$ with $v<d$ has forbidden difference $d ⊕ v$. At the leading differing bit of $d,v$, the bit of $x$ must be zero: otherwise $y ⊕ v<x$ is admissible. Hence $x ⊕ v<y$, and this coset member blocks $y$. Induction along the scan adds exactly the coset.

#pagebreak()
In a reduced binary basis in descending pivot order, the first differing coefficient determines the leading differing word bit. Thus the sorted words are linear functions of their binary ranks. We use just the first $N$ words. Reversing their indices if necessary and evaluating a selected label cost only polynomially many gates in $log N$.

*Access to the dictionary.* Put $w=floor(log N)$. Each coordinate block of width at most $w$ meets at most $w/32+2$ symbol positions. There are at most $256 dot 33^(w/32+2)$ local supports, since each position contributes at most one of 32 coordinates. Their actual list can be stored directly at cost $o(n)$, even with a polynomial factor in $log N$.

For the nonlocal prefixes, the binary ranks below $N$ split into $O(log N)$ aligned dyadic intervals. Their images are affine binary spaces with nested direction spaces, since each interval frees a suffix of rank bits. At each block boundary condition on the value of any partially exposed symbol and project to the included symbol prefix. For a fixed projection and conditioning map the directions remain nested: intersect with the kernel and project. Nonempty cosets are therefore disjoint or nested; discard contained copies. An included partial symbol gives one more symbol than an excluded one. Different boundaries give distinct retained lengths for sufficiently large $w$: consecutive whole blocks have width $w$ and a final short block has width 128, since there are $128(w+1)$ coordinates. The first block supplies only local prefixes; later prefixes span multiple blocks. Ignore repeated boundaries after the end.

This gives disjoint lists of affine spaces of symbol prefixes. Order them consecutively, using binary basis coordinates within each. Subtracting offsets, evaluating these affine maps and testing the resulting conjunction costs only a polynomial in $log N$. This reference order is independent of $G$; it need not be the order printed by the reduction.

*Edges and permutation.* After the dictionary, list the edges in copy order, then by increasing pair of endpoints. Within a copy the first endpoint is monotone, and the second is a table of $(3n)/2$ words of $ceil(log n)$ bits. Use the lookup bound once, not once per copy. Computing the copy and rank within it, adding offsets, testing both labels and the guard, and rejecting out-of-range addresses add $o(n)$ gates. Finally a permutation takes a lookup of $m=Theta(n)$ words of $ceil(log m)$ bits, hence at most $m+o(n)$ gates. This proves Theorem 6. #h(1fr) $square$

In all these upper bounds one can replace the additive $o(n)$ by $O((n log log n)/(log n))$. Indeed the loss from $ell$ in the table construction is of this order, and the other costs are no larger.

#pagebreak()
== Connected graphs and the direction of the gap

*Theorem 7.* Given any simple cubic graph $G$ on $n$ vertices, one can construct in deterministic polynomial time a connected simple cubic graph $H$ on $N=n+8a$ vertices, $a=ceil(n/4)$, whose Section 2 columns satisfy, in every order,
$ J=m+5a+tau(G), quad I<=m+(3n)/2+o(n). $
At the inherited budget $m+5a+k$ for $k>=n/2$, the selector always fits for large $n$, with slack at least $n/4-o(n)$. The joint circuit fits exactly when $tau(G)<=k$.

*Proof.* Mark the first $a$ vertices, relabelling if necessary so that every component is met. This is possible because each has at least four vertices. Each marked vertex $v$ chooses one incident edge, say the one to its least neighbour. Insert two vertices $p_v,q_v$ at its end of that edge, in this order from $v$. If both endpoints choose an edge, insert both pairs.

Between each marked vertex $v$ and its cyclic successor $v'$ place a fresh triangular prism with one matching edge removed. Join the two exposed terminals to $q_v$ and $p_(v')$, one to each. This restores degree three everywhere. The cycle of prisms and inserted pairs connects all components.

Each prism needs four vertices to cover its two triangles. Four suffice even with both terminals included: omit a nonterminal in each triangle at different matching positions. On an original edge with $2r$ inserted vertices one needs at least $r$ internal vertices, and at least $r+1$ if both endpoints are omitted (impossible when $r=0$). Alternating choices attain $r$ whenever an endpoint is taken. Thus a cover of $G$ extends at cost $a+4a$. Conversely, from a cover of $H$ keep its original vertices and add one endpoint of each original edge they miss. The path bounds pay for these additions after deducting $5a$. This proves the identity.

Give each group of eight new vertices consecutive labels. Besides one representative per original edge, there are $12a$ edges: two local path edges, eight prism edges and two links per mark. They can be indexed by arithmetic on $O(log n)$ bits. In the original edge list store two extra flags indicating which endpoints to replace by their $q$ vertices. This adds only $o(n)$ gates to the lookup cost in Theorem 6. The dictionary argument there applies unchanged at $N=n+8a$. #h(1fr) $square$

*Why a smaller budget is not enough.* We next compare graphs with the same $n,m,k$ and the same permutation applied to their reference lists. Use the dictionary order of Theorem 6, then the original-edge representatives in lexicographic endpoint order, then the local edges in arithmetic order. Take $12$ dividing $n$ and $k=n/2$. We call a graph yes or no according to the joint test, not the selector.

#pagebreak()
*Theorem 8 (reversal).* There is a fixed no graph and a family of yes graphs for each such $n$. For all but a $2^(-Omega(n))$ fraction of common permutations, all but a $2^(-Omega(n))$ fraction of these yes graphs have
$ I_"yes"=m+(3n)/2+o(n), quad I_"no"=m+o(n). $
In contrast $J_"yes"=m+(7n)/4$ and $J_"no"=m+2n$. Moreover, for all but a $2^(-Omega(n))$ fraction of the yes graphs, even their _cheapest_ ordering has cost $(3n)/2+o(n)$, whereas the no graph has reference cost $o(n)$.

*Proof.* For the no graph before applying Theorem 7, take disjoint cliques on ${j,j+a,j+2a,j+3a}$ for $0<=j<a$. The cover size is $3n/4$. Its endpoints and flags are given by arithmetic: the four layers of first endpoints have respectively three, two, one and zero forward neighbours, in increasing layers with the same residue. Its reference selector therefore costs $o(n)$ and every permutation costs at most $m+o(n)$.

For the yes graphs, split each shore of a balanced bipartition into three fixed classes of $h=n/6$ vertices. Choose a perfect matching independently for each of the nine pairs of opposite classes. These are $(h!)^9$ distinct labelled cubic graphs, each with cover size $n/2$ by a perfect matching and the shore cover. Place one whole class among the marks. Every component meets every class, so neither family requires relabelling. Apply Theorem 7. The joint costs follow.

Every graph and permutation pair gives a different selector: its sections recover the ordered columns. The guard distinguishes edge columns, and @test recovers the endpoints. Undoing the labelled subdivisions recovers the graph, and all columns are distinct.

On $u=O(log n)$ inputs the number of functions of cost at most $s=O(n)$ is bounded by
$ sum_(j=0)^s ((u+j)(3(u+j)^2)^j)/(j!) <= 2^(s log n + O(n)). $
Indeed, remove duplicate gate functions and label the gates arbitrarily. An automorphism fixing the inputs preserves gate functions, so each circuit has $j!$ different labellings. Allow all predecessor pairs, even cyclic descriptions, for the upper count. Use $j! >= (j/e)^j$ and $(1+u/j)^(2j)<=e^(2u)$ for $j>0$.

The logarithm of $m! (h!)^9$ is $(m+(3n)/2)log n+O(n)$. Hence the fraction of pairs below $m+(3n)/2-(C n)/(log n)$ is at most $2^(-c n)$ for sufficiently large constant $C$ and some $c>0$. By Markov's inequality at most a $2^(-c n/2)$ fraction of permutations have more than a $2^(-c n/2)$ fraction of exceptional yes graphs. Counting the $m!$ permutations of the fixed no graph alone gives its lower bound. Counting just one cheapest ordering per yes graph gives the final lower bound. The reference orders attain the matching upper bounds. #h(1fr) $square$

Thus no common size threshold can separate the two classes in a typical common order, or in the reference order. The counting argument does not efficiently produce an expensive yes graph. It does not exclude graph-dependent thresholds or other encodings.

*Formal statements.* `Multi.Lexicode.sorted_linear` proves the integer-order lexicode lemma for arbitrary permitted differences. `build_linear` identifies every prefix of the actual base-32 construction with a reversed prefix of one such linear enumeration. `Multi.Counting.single` proves the factorial sum bound. `Multi.OrderReversal.selector_tails` proves all three finite lower tails for the addressed columns, for any distinct family of simple graphs indexed by the nine matchings and any fixed comparison list as above. It derives injectivity of the addressed functions. `dyadic` supplies explicit cutoffs. The graph constructions, upper bounds and asymptotic comparison in Theorems 6–8 remain paper proofs.

#pagebreak()
== What recovering the order costs

An encoding need not select a column at all. Suppose only that the resulting Boolean function determines the original ordered list. We give a family on which nearly twice the joint budget is necessary. In contrast to Theorem 7, here the scalar function is too expensive even on joint yes instances.

*Theorem 9.* Take positive integers $B,a$ with $1024 B <= a <= 2^ell$. Put $b=2^B$, $c=a b$, $n=2c$. Use $c$ left vertices and $a$ blocks of $b$ right vertices. For each left vertex and each block choose one neighbour there. Take the Section 2 columns in every order, with $e=c a$ edges and $m=A+e$ columns.

All $b^e m!$ ordered instances have joint cost at most $m+c$. Encode each as a single Boolean function on the same $u$ inputs, $1<=u<=m$. Allow at most $2^r$ preimages of each function. If
$ B s + (6 ell + 28)m + r <= 2 B m, $
at most a fraction $2^(-m)$ of the instances have encoded cost at most $s$. No restriction is placed on the computation of the encoding or its inverse.

*Proof.* The left shore covers all edges. The guard distinguishes the auxiliary columns from the edges, and @test recovers the graph. All columns are distinct. This proves the claims about the joint cost and population.

For integers $z,j>=0$, $z^j<=j! 2^(z+j)$: for $z>0$ bound the power by the rising factorial $j! binom(z+j-1,j)$, and the zero case is immediate. Apply this with $z=u+j$ to the sum in Theorem 8. The number of functions of cost at most $s$ is at most
$ (s+1)(u+s)(3(u+s))^s 2^(u+2s) <= 2^((B+2 ell +6)(s+1)+5m). $
Indeed $B A<=B dot 1024 c<=e$, so $2^B<=m<=2e<=2^(B+2 ell +1)$, and $s<=2m$. Use $s+1<=2^(s+1)$ and $u+s<=3m$.

Now $2^(B(e+m))<=b^e m! 2^(2m)$ by the same factorial inequality. Since $B m<=B e+m$, $B<=m$ and $s+1<=3m$, our hypothesis gives
$ (B+2 ell+6)(s+1)+5m+r+m+2m <= B(e+m). $
Multiplying the function count by the fibre bound proves the result. #h(1fr) $square$

#pagebreak()
*Consequences.* Take $a=1024 B^2$, $ell=ceil(log_2 a)$ and let $B$ grow. Then $log_2 m=B+O(log B)$ and $m<=J<=m+c=m+o(m)$. For a recoverable encoding put $r=0$. Except on a fraction at most $2^(-m)$, the encoded cost exceeds
$ 2m - O((m log log m)/(log m)). $
The exception set may depend on the encoding. More generally, fitting even half the instances at the joint upper budget $m+c$ requires some function to have at least $2^((1-o(1))m log_2 m)$ preimages. Indeed apply Theorem 9 with $r$ the ceiling of the logarithm of the largest fibre. The same loss applies to recovery with side information: $r$ further bits distinguish at most $2^r$ inputs per function.

The factor two is attained to leading order on this family by the ordinary selector. In the given order, store a flag and a pair of vertex numbers for each edge position, using dummy entries for auxiliaries. By the table lookup in Theorem 6 this costs at most $(2+o(1))m$ gates: the words have length $2 ceil(log_2 n)+1$. The two vertex numbers select the label conjunctions using $O(n log n)$ gates by direct comparison and disjunction. For each auxiliary column, test its actual address and its conjunction directly and accumulate their disjunction in $O(A log m)$ gates. Both overheads are $o(m)$ for this choice of $a$. Gate the edge answer by the flag, the guard and address validity, and output zero at unused addresses. Its sections recover the entire order.

The factor-two argument does not apply if one is free to forget the order. Sorting alone can identify $m!$ presentations. We next show that recovering just a set can still cost more than computing it jointly.

*Formal statements.* `Multi.OrderedFamily.faithful` proves that the graph choices and permutations give different ordered column lists. `recovery` proves Theorem 9 with the finite constants above, including the joint budget and the exceptional fraction. `decoder_fibre` gives the lossless case from a decoder on the family. The asymptotic consequences and matching selector upper bound are paper arguments.

#pagebreak()
== Recovering an unordered set

Call a set of $s$ distinct noninput functions an *all-gates set* if $J=s$: every gate of a minimum circuit must appear among the outputs. The order of the outputs carries no information here. We count sets on named inputs, keeping the term linear in $s$ in the natural logarithm of the count. It is this term that separates the sets from single functions.

*Theorem 10 (unordered entropy).* For $d=o(s)$ the number of all-gates sets on $d$ inputs is at most $exp(s ln s+s ln 2+o(s))$. For every sufficiently large $s$ there is a family $cal(F)_s$ of such sets, using only monotone functions on $d=(1+o(1))log_2 log_2 s$ inputs, with
$ ln |cal(F)_s|=s ln s+s ln 2+o(s). $ <entropy>

Encode the members of $cal(F)_s$ as single Boolean functions on a common $u=o(s)$ inputs, $u>=1$. If each function has at most $exp(rho s+o(s))$ preimages, the fraction of sets whose encoding costs at most $s+(c s)/(ln s)$ is at most
$ exp(-(1-ln 2-c-rho)s+o(s)) $ <unordered-tail>
for fixed $c$ and $rho>=0$. In particular, for lossless recovery and any fixed $c<1-ln 2$, all but an exponentially small fraction exceed this budget. At budget $s$, fitting a constant fraction requires a fibre of size at least $(e/2)^(s-o(s))$.

*Proof: counting single functions.* The estimate in Theorem 8 discards too much information about the linear term. Instead choose one minimum circuit for each function. Every gate is reachable backwards from the output, gate functions are distinct and binary gates have different parents. Let $b$ count binary gates and $q$ count NOT gates, with $j=b+q$.

Order each binary gate's two ports and traverse the circuit depth first from the output. Expand each gate the first time it is visited. Otherwise write a leaf pointing to an input or a completed gate, numbering gates by completion order. An unfinished ancestor cannot be referenced, by acyclicity. The traversal tree has $b+1$ leaves. Before leaf $k$, at most $k-1$ binary gates are complete: the maximal completed subtrees are disjoint, and each contains one more leaf than binary gates. Thus the pointers admit at most
$ product_(k=1)^(b+1) (u+q+k-1) = ((u+j)!)/((u+q-1)!) $
choices. This includes a tree consisting just of an input.

Removing unary nodes leaves a plane full binary tree with at most $4^b$ possible shapes (record internal nodes and leaves in preorder, omitting the final leaf). Place chains of unary nodes above its $2b+1$ vertices in $binom(2b+q,q)$ ways. There are $2^b$ choices of binary gate types, but we can also divide by $2^b$. Indeed the tree, gate types and pointers reconstruct the ordered circuit. Two port orders giving the same description would induce an automorphism fixing the inputs. Such an automorphism preserves gate functions and hence fixes every gate.

#pagebreak()
Since $(u+q-1)! >= (u-1)! q!$ and $binom(2b+q,q)<=(2j)^q/q!$, the number at cost $j$ is at most
$ 4^j ((u+j)!)/((u-1)!) sum_(q>=0) (2j)^q/(q!)^2
  <= 4^j ((u+j)!)/((u-1)!) exp(2 sqrt(2j)). $
The sum is bounded by the square of the exponential series at $sqrt(2j)$. Multiply the last bound at $j=t$ by $t+1$ to count all functions of cost at most $t$. For $u=o(t)$, Stirling's formula and $ln binom(t+u,u)<=u ln(e(t+u)/u)=o(t)$ give
$ ln |{f : "cost"(f)<=t}| <= t ln t+(ln 4-1)t+o(t). $ <scalar-count>
With $t=floor(s+(c s)/(ln s))$ the right side is $s ln s+(ln 4-1+c)s+o(s)$. Multiply the count by the maximum fibre size and divide by $|cal(F)_s|$ from @entropy to get @unordered-tail. Conversely, if a constant fraction fits at $t=s$, the maximum fibre size is at least $exp((1-ln 2)s-o(s))$. We need only the upper bound @scalar-count for single functions, not a matching lower bound.

*Counting all-gates sets from above.* Group gates by height, one plus the greatest parent height. Write $n_0=d$ for the number of inputs, $n_1,dots,n_h$ for the positive layer sizes and $N_i=sum_(k=0)^i n_k$, with $N_(-1)=0$. Given earlier layers, at height $i$ there are at most
$ 2[binom(N_(i-1),2)-binom(N_(i-2),2)]+n_(i-1)
   = n_(i-1)(N_(i-1)+N_(i-2)) $
operations: an AND or OR on an unordered pair meeting the previous layer, or a NOT on that layer. The $n_i$ operations must be distinct. Their unordered choices cost at most the $n_i$-th power of this bound divided by $n_i!$. We can name the resulting gates canonically, for instance by sorting their truth tables. No output choices remain.

Use $product_(i=1)^h N_(i-1)^(n_i) <= (d+s)!/d!$, comparing each factor with the next $n_i$ consecutive integers. For each composition of $s$, the remaining product after extracting $2^s$ is bounded by
$ product_(i=1)^h n_(i-1)^(n_i)/(n_i!)
  = exp(sum_(i=1)^h n_(i-1)) product_(i=1)^h (e^(-n_(i-1)) n_(i-1)^(n_i))/(n_i!). $
Start at $d$ and repeatedly draw a Poisson variable of mean the current value. The last product is the probability of a specified initial history. These events are disjoint over positive compositions of $s$: no such history can properly extend another with the same sum. Their probabilities therefore sum to at most one. The total count is bounded by
$ 2^s ((d+s)!)/(d!) exp(d+s) = exp(s ln s+s ln 2+o(s)) $
by Stirling as before.

*Construction for the lower bound.* We first make many named functions called atoms using a small fixed dictionary of gates. On any small collection of atoms, every assignment will occur. We then build layers of AND and OR gates as if the atoms were independent variables. We restrict how supports intersect so that the final set of truth tables determines the parent relation.

#pagebreak()
For sufficiently large $s$ put
$ B=ceil(log_2 ceil(log_2 s)), quad H=floor((log_2 B)/8), quad a_i=B^2/64^i. $
Let $r$ be the largest nonnegative integer with $a_r>=2 ceil(log_2 H)$, and set $h=r+H$, $K=2^h$. Thus $2^r<=B^(1/3)$ and $K<=B^(11/24)$. Layer zero will consist of the atoms. For it and the first $r$ layers put
$ n_i=floor(s/2^(ceil(a_i))) quad (0<=i<=r). $
Since $a_r<128 ceil(log_2 H)$ and $a_(r-j)=64^j a_r$, for an absolute $delta>0$ we have
$ (delta s)/H^128<=n_r<=s/H^2, quad n_(r-1)>=(delta s)/H^8192, quad
  sum_(i=1)^r n_i(a_i+1)=o(s). $
Indeed the sum divided by $s$ is bounded by the sum of $(64^j a_r+1)2^(-64^j a_r)$ over $j>=0$, which tends to zero by geometric comparison.

*Realizing the atoms.* We need tests giving all patterns on any at most $2K$ atoms. For an integer $v>=2$ take a prime $p(v)$ just above $binom(2K,2)ceil(log_2 v)$ and at most twice that bound, by Bertrand's postulate. Give the integers from zero to $v-1$ distinct polynomials over this field by using their binary digits as coefficients. On any at most $2K$ such integers, some evaluation point gives distinct values: each difference has at most $ceil(log_2 v)$ roots and the union of the bad points misses a field element.

Use this construction twice, with $q=p(s)$ and $q'=p(q)$. Number the atoms from zero. Evaluate their polynomials at $x$ in the field of size $q$, then use the resulting residues as integers for evaluation at $y$ in the field of size $q'$. A row specifies $x,y$ and a subset of at most $2K$ elements of the second field. An atom tests membership of its final value in this subset. Choosing both points successively to separate the specified atoms, then selecting the values to be set to one, gives the required patterns. The number of rows satisfies
$ R=q q' sum_(j=0)^(2K) binom(q',j) <= 2q(q')^(2K+1). $
Here $q=Theta(K^2 ln s)$ and $q'=Theta(K^2 ln q)$, so $ln R=ln ln s+O(K ln B)=ln ln s+o(ln ln s)$.

Encode the rows by distinct middle-weight addresses on the least $d_0$ bits with $binom(d_0,floor(d_0/2))>=R$. Add two bits $z_0,z_1$. For each atom and each $z_j$, take the OR over its accepting rows of the conjunction of $z_j$ and all address bits set in that row. Form each term starting with $z_j$. OR the two results to obtain the atom. Equal-weight addresses are incomparable, so either single choice of the active $z_j$ realizes the tests. Every intermediate before the final OR implies one particular $z_j$, whereas each atom can be true with either bit alone active. The atoms are distinct and not inputs: they vanish when both bits are off and can be true with either one off.

Keep all distinct noninput gate functions of this construction as a fixed dictionary, redirecting duplicates as in Theorem 4. Its size $A$ includes the $n_0$ atoms and satisfies
$ A=O(n_0 R(d_0+2))=o(s/(ln s)), quad d=d_0+2=(1+o(1))log_2 log_2 s. $
Indeed the middle binomial coefficient lies between $2^(d_0)/(d_0+1)$ and $2^(d_0)$, and $n_0<=s 2^(-B^2)$. The leading input count is necessary even for arbitrary functions since $s<=2^(2^d)$.

#pagebreak()
*Choosing parents.* Divide the remaining $s-A-sum_(i=1)^r n_i$ gates as evenly as possible among the last $H$ layers, of sizes $n_(r+1),dots,n_h$, placing larger layers first. Now $N_i=sum_(k=0)^i n_k$ counts only atoms and the gates built above them. For the first layer only, use $N_(-1)=n_0$.

Start with singleton supports on the atoms. At each step of layer $i$ choose $P$ in layer $i-1$ and $Q$ from layers zero through $i-2$ (two atoms if $i=1$). Require that no existing support meet both parent supports, including among vertices already added in the same layer. Use AND or OR and take the union as the new support. Cap each vertex's fanout in this construction at $D=floor(s^(1/(10h)))$.

There are at most $2s/D$ saturated vertices. Each atom occurs in at most $1+D+dots+D^h<=2s^(1/10)$ supports by following outgoing paths. Every support has at most $K$ atoms by height. For fixed $P$, at most $4K^2 s^(1/5)$ choices of $Q$ violate the intersection condition: choose an atom in $P$, an existing support containing it, an atom there, then a candidate containing that atom. Both excluded counts are $o(n_0)$ since $n_0=s^(1-o(1))$, $h=O(ln B)$ and $D/2^(B^2)$ tends to infinity. Every layer has at least $n_0$ vertices for large $s$. Thus at each step at least
$ (1-o(1))n_(i-1) N_(i-2) $
ordered pairs are available, uniformly over the previous choices. The integer schedule, primes by trial division, row lists, dictionary and allowed choices along any construction can all be generated in polynomial time in $s$: the powers defining the floors can be compared as integers, and the rows and even the full cube have size $(ln s)^(1+o(1))$.

*Recovering the parents.* The two parents have disjoint supports, since otherwise a singleton would meet both. Each formal function is a read-once formula essential in every atom of its support. Indeed the other parent can be fixed independently to one for AND or zero for OR. Any two such functions that differ formally differ on the cube: their combined support has size at most $2K$. Thus each truth table determines its formal function and its essential support. A new gate cannot equal an atom since its support has size at least two. It can be true with either $z_j$ alone active, excluding both the proper dictionary intermediates and the $z_j$ inputs. It vanishes when both are off, excluding address inputs.

Support inclusion is exactly ancestry, allowing a vertex to be its own ancestor. When adjoining a union, no old support contains it, as that would meet both parents. Any old support contained in the union lies entirely in one parent, hence is ancestral by induction. The converse holds by construction. In particular all supports are distinct. Remove the fixed dictionary from the unordered set and restore the named singleton atoms. The two maximal proper supports below each new vertex recover its parents, hence also its layer by height. A test making one parent true and the other false identifies the gate type. We therefore recover the whole graph of formal gates without an output order. The dictionary and new gates give $s$ distinct noninput functions computed in $s$ gates, so $J=s$.

#pagebreak()
*Counting the resulting sets.* At most $2^(n_1) product_(i=1)^h n_i!$ histories yield any one set: order each layer and choose the port order on the first layer only. Later the heights distinguish the parents. Each gate has two choices of type. Since $n_1=o(s)$ and the Stirling errors sum to $O(h ln s)=o(s)$, the family of all resulting sets satisfies
$ ln |cal(F)_s| >= sum_(i=1)^h n_i [ln 2+ln N_(i-2)+ln(n_(i-1)/n_i)+1]-o(s). $ <layer-count>

Compare the bracket with $ln 2+ln s+1$. For $1<=i<=r$ the deficit is $O(a_i+1)$: even two layers back the exponent is at most $4096a_i$, with only bounded rounding losses in the logarithms. The weighted loss is $o(s)$ by the schedule. For the first two of the last $H$ layers, the bounds on $n_r,n_(r-1)$ give total loss $O((s ln H)/H)=o(s)$.

Write $M$ for the smallest of the last $H$ sizes, so $M=(1+o(1))s/H$. For $3<=j<=H$ we have $N_(r+j-2)>=(j-2)M$ and consecutive sizes have ratio $1+o(1)$. The remaining loss is at most
$ (M+1) ln(H^(H-2)/((H-2)!)) + o(s) = s+o(s), $
using $ln(s/M)=ln H+o(1)$ and Stirling. This cancels the $+1$ in @layer-count, since $sum_(i=1)^h n_i=s-A$ and $A ln s=o(s)$. This proves @entropy and completes Theorem 10. #h(1fr) $square$

*Keeping the graph test.* For any Section 2 graph $G$ on $n$ vertices with $m_G$ columns, put $s=n^3$. Append any member of $cal(F)_s$ on fresh variables, extending both families to the common cube. The resulting unordered set has
$ J=s+m_G+tau(G). $
Separate circuits give the upper bound. For the reverse inequality set all fresh inputs to zero. At least $s$ distinct gates, those supplying the appended outputs, now compute constants. Replace _every_ gate that is semantically constant on the restricted cube by its value, even if local simplification alone would not detect it. In the remaining gates bypass AND with one and OR with zero; an absorbing constant or a NOT of a constant would already have made the gate constant. The graph columns are nonconstant and survive in a circuit on the original basis without constant inputs. Apply Theorem 4 to this circuit.

Thus budget $s+m_G+k$ still tests $tau(G)<=k$. For each fixed graph the appended sets are distinguishable by their dependence on the fresh variables. Uniformly for $0<=k<=n$, even on dense graphs, $m_G+k=O(n^2)=o(s/(ln s))$. Hence @scalar-count gives the same bound @unordered-tail at budget $s+m_G+k+(c s)/(ln s)$ for encodings with the stated input and fibre bounds on this family. In particular the obstruction holds even on joint yes instances. An encoding retaining only the graph can discard the entire appended set. A decision reduction need not recover even the graph, and may also vary its threshold. The count constrains recovery from the function, not single-output decision reductions.

*Formal status.* Theorem 10 and its application to the graph test are paper proofs, not formalized in Lean.

#pagebreak()
= Executing the reduction and verifier

*Programs.* We first write the reduction and verifier as finite expressions using constants, indexed reads, arithmetic, comparisons, Boolean operations and two bounded loops. One loop counts successful tests. The other appends one word at a time to a table. Its body can read the iteration index and earlier entries. A bound fixed before the loop clips each new entry.

*Time bound.* For polynomially bounded input words, induction on the expression bounds the result and step count by polynomials. In a loop of length at most $p$, the index is bounded by $p$ and stored words by the cap. The induction hypothesis thus gives a single polynomial bound $q$ for every body invocation. Including updates and exit, the scan costs at most $1+p(q+2)$ steps. The bound on a stored word does not grow with the number of iterations.

`BitCost.lean` bounds the sum of the binary lengths of operands, addresses and results, and even the sum of their unary lengths. The shift $min(2^a,b)$ need not form $2^a$: double at most $a$ times, clipping at $b$ after each doubling.

*Writer.* The source machine's transition table is fixed in the program. From the input word the writer decodes tableau vertices and tests both orientations of each pair for conflicts. It stores the successive greedy word ranks. Counting eligible supports in lexicographic order identifies each output column. The writer scans masks for auxiliary columns and pairs $i<j$ for edges, never subsets of the vertex set. The guard is the high row bit. The writer computes the length and emits each bit in turn.

*Verifier.* The program reads the three unary fields and checks the separators, $m >= 1$ and the exact payload length $m dot 2^d$. Every string passing these checks re-encodes from its decoded columns. The certificate lists gate columns in reverse order and takes at most $z^2$ bits for instance length $z$. The verifier rejects partial columns and more than $s$ gates, then applies the circuit test of Section 4.

*One-tape simulation.* Lean compiles words to unary strings and tables to sequences of delimited words. Each fixed program needs only finitely many tracks. A stack push or pop shifts one track by one cell. A finite control selects a local update, and a single head sweeps the active prefix and returns. After $t$ updates on an input of length $N$, at most $N+t$ cells are active. Writing $u=N+t$, the simulation takes at most $u(2u+3)+1$ moves. `TM.writer_simulation` proves equality of the output at every position, including blanks beyond the end.

*Equivalence.* A nondeterministic machine guesses a certificate and runs the compiled verifier with its length check. Every accepting run yields a valid guess, and a short accepting guess gives a run within the polynomial clock. Conversely, for any polynomial-clock machine, compose its reduction with the verifier: compute each requested input bit of the verifier by the writer and check the certificate bound against the actual output length. This proves `Multi.word_np_iff` without assuming the equivalence in the reduction.

= References

\[1\] J. Arpe and B. Manthey. #link("https://doi.org/10.4230/DagSemProc.06111.4")[_Approximability of Minimum AND-Circuits._] Dagstuhl Seminar Proceedings 06111, 2006. \
\[2\] R. Ilango, B. Loff and I. C. Oliveira. #link("https://doi.org/10.4230/LIPIcs.CCC.2020.22")[_NP-Hardness of Circuit Minimization for Multi-Output Functions._] CCC, 2020. \
\[3\] P. Alimonti and V. Kann. #link("https://doi.org/10.1007/3-540-62592-5_80")[_Hardness of Approximating Problems on Cubic Graphs._] CIAC, 1997. \
\[4\] C. D. Murray and R. Williams. #link("https://doi.org/10.4086/toc.2017.v013a004")[_On the (Non) NP-Hardness of Computing Circuit Complexity._] Theory of Computing, 2017. \
\[5\] J. H. Conway and N. J. A. Sloane. #link("https://doi.org/10.1109/TIT.1986.1057187")[_Lexicographic codes: Error-correcting codes from game theory._] IEEE Transactions on Information Theory 32 (1986), 337–348.
