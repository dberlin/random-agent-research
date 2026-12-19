#set document(title: "Multi-output circuit minimization is NP-complete under deterministic polynomial-time reductions")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#set math.equation(numbering: "(1)")
#show heading.where(level: 1): set text(size: 14pt)
#let mc = [Multi-MCSP]

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Multi-output circuit minimization is NP-complete \ under deterministic polynomial-time reductions]

19 December 2026]

*Abstract.* Given the full truth tables of several Boolean functions, deciding whether one circuit of at most $s$ gates computes them all is NP-complete under deterministic polynomial-time many-one reductions. This holds even for distinct conjunctions of unnegated inputs. From a graph on $n$ vertices we construct $m$ outputs on $O(log n)$ inputs, with $m$ polynomial in $n$. The minimum gate count is exactly $m$ plus the minimum vertex cover size. The lower bound allows arbitrary nonmonotone intermediate functions over AND, OR and NOT, with unrestricted sharing. It uses no randomly chosen hard subfunction. The reduction relies on having many outputs and leaves NP-hardness for a single output open.

= The cost of sharing

One conjunction is easy to minimize. For several conjunctions the question is which partial products to share. For example, on a triangle, the three outputs $x y_1 y_2$, $x y_2 y_3$ and $x y_3 y_1$ can be made with five AND gates: compute $x y_1$ and $x y_2$, then use one gate per edge. Three outputs on a three-edge star need just four gates. The difference is the minimum number of vertices meeting every edge.

Arpe and Manthey \[1, Lemma 3.1\] proved the corresponding identity for AND circuits given a list of monomials. Two difficulties arise for truth-table minimization. With one variable per vertex, even writing a single column takes exponential time. And a circuit with negations need not compute *any* of the partial products used by the AND circuit. Ilango, Loff and Oliveira \[2, Theorem 4\] proved NP-hardness for the full multi-output problem by a randomized reduction. We give a deterministic reduction by encoding vertices on a smaller cube and identifying what a shared parent of several output gates must do on that cube.

An instance of #mc consists of positive integers $d,m,s$ in unary and the $m dot 2^d$ bits of a function from ${0,1}^d$ to ${0,1}^m$. A circuit has variable inputs, binary AND and OR gates, and unary NOT gates. Each gate costs one. Fanout is free, and any gate or input can be read as an output. Write $J$ for the minimum number of gates in a circuit computing all columns. We ask whether $J <= s$. Neither the depth nor the number of uses of an intermediate result is bounded.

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

*Proof of Theorem 1.* Map $(G,k)$ to the columns of Section 2 with threshold $m+k$, taking $0 <= k <= n$ by capping larger bounds at $n$. By @identity this is a yes instance exactly when $G$ has a cover of size at most $k$. The number of rows, including the guard, is $2 dot 2^(128L) <= 2(2n)^128$. The code is computed once and stored. Even scanning every data mask, testing each block and vertex, and printing every entry of every column takes deterministic polynomial time. Section 6 gives the operation counts.

For completeness, the source of the graph can be taken to be any polynomial-time nondeterministic machine. For a clock $t$ use a $(t+1)$-by-$(t+1)$ tableau of times and tape cells. A tile gives the cell symbol and a copy of the state, head position, read symbol and proposed write symbol. Use a vertex for each possible position and tile. Two vertices are compatible if their positions differ, both satisfy the initial, final and head-read tests, their controls agree within one time, and consecutive times obey the transition and cell-update rules. Test both directions. A clique of $(t+1)^2$ vertices chooses one tile at each position and is exactly an accepting computation, allowing an accepting state to wait. The graph of incompatible pairs therefore has a cover of size at most the number of vertices minus $(t+1)^2$ precisely on accepted inputs. Its order is polynomial in $t$.

For membership, guess at most $s$ entire truth columns in gate order. For each column try all allowed operations on earlier columns and inputs, comparing all rows for each trial. One operation with one fixed choice of parents must work on the entire cube. Finally check that every requested column is available. Successful choices specify an acyclic circuit, and any circuit supplies such a certificate. Since $s$ is unary, the witness and verification time are polynomial in the full input length. $square$

*Approximation.* On 3-regular graphs $|E|=3n/2$ and $tau(G) >= n/2$, so $J <= 1030 tau(G)$. The lower-bound algorithm turns a circuit of size at most $(1+epsilon)J$ into a cover of size at most $tau(G)+epsilon J$. Extraction takes polynomial time: evaluate the gates on the explicit cube, group equal columns and inspect their uses. Thus the APX-hardness of minimum vertex cover on cubic graphs \[3\] gives hardness of approximation within some constant factor greater than one. This is a consequence of the reduction and an external theorem, not a formalized hardness claim.

*Formal statement.* `Multi.multi_mcsp_spec` in `Headline.lean` proves the certificate characterization and witness size bound, and the correctness and polynomial output size of the map from every polynomial-clock nondeterministic machine. Its conclusions include distinctness and positivity of the printed columns. `Multi.vertex_cover` proves @identity at every threshold. `Multi.transfer_gap` proves the numerical no-case bound: for $|E| <= 2n$, $k >= n/2$ and positive integer $q$, a cover optimum above $(1+1/q)k$ forces $J > (1+1/(1030q))(m+k)$. The yes case follows from @identity. Lean bounds the assigned counts in Section 6 by polynomials; the argument that these counts suffice for deterministic execution is on paper, not a machine-checked running-time theorem.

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
= Operation counts

The following are hand assignments, not instruction counts extracted from Lean. Each `Run` pairs a mathematical value with a number. Lean checks the value against the specification and bounds the number; it does not require the number to come from executing a program. We describe implementations taking at most a constant multiple of the assigned work. Store tables as indexed bits and sets as masks or lists of indices. Each index occupies a logarithmic number of bits in the input length. All scans below include failed tests.

*Tableau and conflicts.* For clock $(N+2)^(c+1)$ on a source word of length $N$, the tableau graph has $n$ vertices. Charge $c+32+256n^2$ for setup and the matrix: repeated multiplication computes the clock, and each ordered pair uses a fixed number of mixed-radix operations, input and transition lookups, and local tests. Charge $6n^2$ for conflicts: compare endpoints, read and negate the matrix bit, combine the tests, record the result and set the unordered pair's flag. Repeated writes set the same flag.

*Labels.* Put $b=128L$, $Q=32^(4L)$ and $R=2^(b+1)$. Allow $24(n+1)$ for computing lengths and rank limits by doubling. At stage $j$, compare each candidate with $j$ stored words. A comparison costs $H=1+4L(2(4L+1)+1)$: extract two digits by repeated division and count matches at each position. A candidate costs $P_j=1+j(j+2+H)$, allowing a linear lookup per previous word. Starting at one for the empty list, add $1+Q(1+P_j)+Q+2$ per stage for filtering, finding the least rank and prepending it. Charge $n+2+1+b(4L+3)$ per vertex to retrieve its word and write its one-hot mask.

*Dictionary.* For each of the $2^b$ masks charge one selection step and
$ 256(1+n(1+(3b+1))+3b+3) + n(1+b)+b+4. $
For each block and vertex, form and compare the prefix by scanning the coordinates. A separate block scan checks containment. The remaining scans test containment in a label and count set bits. Each selection records a flag, so nonemptiness can be maintained as the scan proceeds.

*Output.* Allow $(m+1)^2(b+1)^2$ to sort the two lists: at most quadratically many comparisons of increasing coordinate lists or endpoint pairs suffice. Each column costs one list step and $R(1+b+3)$ for row selection, containment and guard logic. An edge costs $2b$ more to combine its two masks. Add the full encoded length $b+s+3+m+m R$ to write the instance, including the unary budget.

*Verifier.* Let $z$ be the encoded length and $p<=s$ the number of witness columns. Charge $p+s+2$ to compare lengths. A scan of at most $z$ items of cost $a$ costs $C(a)=1+z(2+a)$ for initialization, iteration and Boolean combination. A row comparison costs eight units for indexing, bit reads, a connective and a comparison. Put $r=C(8)$. Building source descriptors costs at most $4z$. Trying NOT on each source and AND and OR on every pair costs, including those descriptors, $g=4z+C(2+r+C(2+r+r))$ per gate. Scanning gates costs $C(g)$; scanning requested columns costs $4z+C(C(r))$. Add four units to combine the three tests. Since $m>=1$, even the full row count is at most $z$. All counts are polynomial, and sequential simulation of the indexed storage incurs at most polynomial overhead.

= References

\[1\] J. Arpe and B. Manthey. #link("https://doi.org/10.4230/DagSemProc.06111.4")[_Approximability of Minimum AND-Circuits._] Dagstuhl Seminar Proceedings 06111, 2006. \
\[2\] R. Ilango, B. Loff and I. C. Oliveira. #link("https://doi.org/10.4230/LIPIcs.CCC.2020.22")[_NP-Hardness of Circuit Minimization for Multi-Output Functions._] CCC, 2020. \
\[3\] P. Alimonti and V. Kann. #link("https://doi.org/10.1007/3-540-62592-5_80")[_Hardness of Approximating Problems on Cubic Graphs._] CIAC, 1997. \
\[4\] C. D. Murray and R. Williams. #link("https://doi.org/10.4086/toc.2017.v013a004")[_On the (Non) NP-Hardness of Computing Circuit Complexity._] Theory of Computing, 2017.
