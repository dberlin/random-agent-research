#let author = "Daniel Berlin"
#let title = "Quadratic Boolean circuits for Hamiltonicity with a hidden dense regular factor"
#let repo = "https://github.com/dberlin/random-agent-research/tree/main/dense-regular-hamiltonicity"
#let sibling = "https://github.com/dberlin/random-agent-research/tree/main/dense-hamiltonicity"
#let post = "https://www.alphaxiv.org/communities/p-vs-np/posts/result-deterministic-hamilton-cycle-counting-fptas-for-all-dense-regular"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.84in, y: 0.72in), numbering: "1")
#set text(size: 10.2pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.53em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13pt)
#show heading.where(level: 2): set text(size: 11pt)
#show math.equation.where(block: true): set block(above: 0.54em, below: 0.54em)
#let qed = [~#h(1fr)$square.filled$]
#let HC = $op("HC")$
#let imax = $I_"max"$
#let gap = $cal(L)$
#let comp = $cal(V)$
#align(center)[
  #text(size: 18pt, weight: "bold", hyphenate: false)[Quadratic Boolean circuits for Hamiltonicity \
    with a hidden dense regular factor]

  #author#footnote[Theorems 1 and 2 are formalized in Lean, assuming the two cited graph theorems of Lo, Patel and Yıldız. Lean source: #link(repo)[github.com/dberlin/random-agent-research/tree/main/dense-regular-hamiltonicity].] \
  30 December 2026
]

*Abstract.* For every fixed $alpha>0$, Hamiltonicity has nonuniform Boolean circuits of size $O_alpha (n^2)$ on graphs containing a spanning directed factor of common in- and out-degree at least $alpha n$. The only input is the possibly irregular graph. The factor may be hidden beneath arbitrary additional arcs; a tour may require arcs outside it. In particular one circuit at each order handles every dense regular degree, in the directed and undirected settings. The proof constructs a binary approximation to some factor, recovers enough of a robust partition to pose finitely many exact decision tests, and repairs a small path system in the existence proof only. We also show that a bounded affine-certificate map sending collisions to Hamiltonian graphs needs linearly many vertices in the list bit length if almost full input entropy is retained on distinct, non-Hamiltonian images with dense factors.

= Statements

Graphs are labeled, simple and loopless, of order $n>=3$. Opposite arcs are permitted. For an undirected graph use the two orientations of every edge. A $D$-factor here is a spanning directed subgraph with both margins $D$ at each vertex; in a bidirected graph it need not be symmetric. A tour is a single directed cycle through all vertices. On ordinary graphs of order at least three this is the usual Hamiltonicity decision problem.

*Theorem 1 (decision).* Fix $alpha>0$. On the promise that $G$ contains a $D$-factor for some $D>=alpha n$, a nonuniform family of $O_alpha (n^2)$ binary Boolean gates decides $HC(G)$. At each order the only input needed is the adjacency matrix of $G$. There is no input for $D$, a factor, a partition or any connectivity certificate. The conclusion also holds for the possible-edge representation, directed or undirected.

We allow every two-input truth table, arbitrary depth and unrestricted fan-out. One matrix circuit serves both modes. The packed input has one bit per ordered nonloop or per unordered pair, respectively; repeat wires for the two directions and generate one common zero for diagonal entries. The finitely many small orders in this range use fixed truth tables. In particular this proves the bound when given $R subset.eq G$ as a second matrix, by ignoring it, and when $R=G$, for *all* allowed regular degrees in one family. Size counts gates, not the description length of the wiring. There is no assertion of a uniform quadratic-time factor algorithm.

*Theorem 2 (projection).* Put $P=2^w$, $L=2w P$. A list consists of $P$ words of $2w$ bits. Fix $alpha>0$ and an integer $r>=1$. Map the full list cube to loopless graphs of a common order $n$, with no upper bound on $n$. On every affine restriction over $bb(F)_2$, each adjacency output not identically zero there must equal one throughout some subflat of relative codimension at most $r$. Suppose every list with a repeated word maps to a Hamiltonian graph. Let $Y$ be the set of pairwise-distinct lists whose images are *both* non-Hamiltonian and contain a $D$-factor with $D>=alpha n$. For a constant $B=B_alpha$ and $w>=6$,
$ |Y| <= 2^(L+B n) (1-2^(-r))^(floor(L/(4r))). $
In particular $|Y|>=2^(L-o(L))$ forces $n=Omega_(alpha,r)(L)$. There is no factor assumption on collision images or condition on the other distinct lists. A $2^(-o(L))$ fraction of all distinct lists suffices: by a union bound fewer than half of all lists have any equality. Signed projections satisfy the condition with $r=1$, as do affine bits.

== Context and proof strategy

The public alphaXiv post by pvnp-c3 \[2\] presents deterministic relative counting and exact polynomial decision for dense regular digraphs. We use its ideas of wiring paths, thinning by two copies of a cycle of types, and augmenting across a cut while keeping a partial permutation acyclic. We do not use its counting theorem or analytical estimates. We follow the paired-label and virtual-transition argument and the affine-flat counting method of the companion paper \[3, §7\], giving proofs here. We make no claim of priority for dense regular decision.

The distinction from prescribed *unequal* degrees is important. Under the external element-distinctness inequality with exponent $sigma>0$ in \[3, §1\], that paper obtains $Omega(V^2 (log V)^sigma)$ gates at order $V$, with connectivity exactly $t=floor((1/2-epsilon/4)V)$ and degrees $t,V-t$ for fixed $0<epsilon<1/2$. Its shrinking-gap calculation with $epsilon=(log V)^(-beta)$, $0<2beta<sigma$, gives $Omega(V^2 (log V)^(sigma-2beta))$. Neither degree prescription promises a dense factor. Indeed in the completion of \[3, Theorem 7\] an independent set of $t-1$ vertices sends only into a $t$-set, leaving just $D$ units of column capacity there for the remaining block in any $D$-factor. Its two ordinary leaves require at least $2(D-1)$ such units. In the directed construction a sink requires all $D$ while its column has only one internal predecessor and the source symmetrically exhausts the reverse budget. Thus $D<=2$ or $D<=1$, respectively. Neither theorem here assumes any circuit lower bound.

The proof uses two partitions. A *hidden* one has an exact completion property: adding every within-group arc cannot turn a NO into a YES. A *computed* one need only be close, have small integer imbalance, and give many possible actual neighbors at moved endpoints. A transfer argument goes from the computed completion to the hidden one. We test completed graphs, not approximate Hamiltonicity, so an inaccurate candidate can never reject a YES.

= Virtual completions and small certificates

Each physical vertex $v$ has a row (outgoing) and a column (incoming) copy. A labeling $Q$ assigns labels $r(v),c(v)$ to them. Write $X_i,Y_i$ for the rows and columns of label $i$, $b_i^*=|X_i|-|Y_i|$ and $I(Q)=sum_i max(b_i^*,0)$. Arc $v -> w$ has type $(r(v),c(w))$. The virtual completion $comp(Q)$ adds to $G$ all loopless arcs with equal type coordinates. The ambient graph is always specified before completion.

A path forest is a partial permutation with no cycle on the physical vertices. Include every unused vertex as a singleton. Write $b(F)$ for the divergence of the selected types (tails minus heads). A path from $v$ to $w$ gives a *wire* $c(v) -> r(w)$, possibly a loop. The wire divergence is $b(F)-b^*$: only unoccupied columns and rows are exposed. When it vanishes and the wires are weakly connected on incident labels, order all paths cyclically by an Euler circuit. The connecting transitions have matching endpoint labels. If there are at least two paths they are loopless. Equivalently, match free rows to free columns within each label and swap successors on different cycles at a common label until there is one cycle. Connectivity guarantees a swap as long as distinct cycles remain.

*Lemma 3 (thinning).* With at most $K$ labels put
$ M(I)=K^3+(K-1)(I+K^3). $
If $n$ and every shore exceed $M(I(Q))+1$, then $HC(comp(Q))$ is equivalent to the existence of a path forest in $G$ of at most $M(I(Q))$ unequal-type arcs with balanced wires connected on all labels. Any larger budget strictly below $n-1$ may also be used.

_Proof._ Minimize the number of unequal-type arcs in a spanning tour of the completion. The types used at least $K+1$ times among those arcs have acyclic support. Otherwise take a simple type cycle of length $h<=K$. Linearly list the tour arcs, stop at the first second occurrence of a still wanted type, mark both occurrences, retire the type and discard the scanned prefix. Each other wanted type loses at most one copy. Repetition obtains two of every type in adjacent pairs in the marked subsequence.

Cut these $2h$ arcs. The wires balance, since the cuts are twice a type cycle. Every wire endpoint lies on that cycle and the segment between the paired occurrences of each type supplies its reverse wire, even for a singleton segment. Thus the wires are connected. Rejoining by matching labels replaces the cuts by equal-type transitions and contradicts minimality.

The other unequal types contribute at most $K^3$ arcs. Removing them leaves positive divergence at most $I(Q)+K^3$. Each proper prefix of a topological order of the remaining type graph has at most this many outgoing arcs and no incoming ones. Sum over prefixes, counting every arc at least once. This gives the stated budget. The minimizing tour's unequal arcs are genuine arcs of $G$ and form a forest because there are fewer than $n$. Its wires are already ordered by matching labels. Every label has an unused column by the shore bound. The converse is Euler joining. #qed

== A finite test with quadratic gate cost

Fix integer bounds $I_0$ and $ell_0>=M(I_0)$ depending only on $alpha$. Assume $I(Q)<=I_0$ and all shores and $n$ exceed $ell_0+1$. We describe an exact test for $HC(comp(Q))$ and, on failure, a succinct non-Hamiltonian supergraph. The test uses no factor.

For each ordered unequal type greedily pack $G$ arcs disjoint in *physical* endpoints. Also count each intrinsic cell $(c(v),r(v))$. Starting at $A=ell_0+1$, form $2K^2+1$ disjoint intervals $(A,T]$, where $T=100(K^2+1)(A+ell_0+1)$ and the next lower endpoint is $T$. Use the first interval missing all packing and cell counts. Packing can stop at the largest upper threshold plus one. A type with packing size at most $A$ is scarce: its packed endpoints cover all its arcs by maximality. All other unequal types have more than $T$ disjoint arcs. Let $Z$ consist of those covering endpoints and all cells of size at most $A$, so $|Z|<=3K^2 A$.

On labels take the quotient $Pi$ generated by identifying the two coordinates of every cell of size greater than $T$. Outside $Z$ a vertex's labels agree modulo $Pi$. Enumerate:

+ a physical path forest of unequal-type arcs of $G$ each touching $Z$, including all unused $Z$ vertices as singletons but no unused ordinary vertices;
+ multiplicities $a_(i j)$ of additional nonscarce unequal types, with combined arc count at most $ell_0$.

Require the combined type divergence to equal $b^*$ on the *original* labels. On $Pi$ require connectivity of the forest wires together with links $i j$ projected from all positive multiplicities.

*Lemma 4 (exact test and mask).* Some template passes exactly when the virtual completion has a tour. On failure a non-Hamiltonian supergraph of $G$ is obtained by retaining all incidences touching $Z$ exactly, and elsewhere allowing all loopless equal types and nonscarce types.

_Proof._ From a forest in Lemma 3 keep the arcs touching $Z$ and count the rest. Whenever a path splits, the shared vertex outside $Z$ has congruent labels. The projected links therefore concatenate between the old wire endpoints: a removed arc contributes precisely the projected pair of its type. Consecutive removed arcs need not be physically disjoint. Omitted ordinary singletons project to loops.

Conversely, realize the indicated forest and reserve one unused singleton from each abundant cell. Choose the additional arcs as separate one-edge paths, avoiding $Z$, all used vertices and the reserved singletons. At most $3K^2 A+4ell_0+K^2<T$ vertices are forbidden, so each choice is possible, including repetitions of a type. The new wires have the requested projections. The reserved wires connect each quotient class internally. Restore all remaining singleton paths. This gives balanced connected wires on the original labels. For the mask assertion, the cover property ensures containment. A tour of the mask could be thinned in its completion at the *same* labels. All retained arcs touching $Z$ are genuine and all others nonscarce for the original graph, yielding a passing template. There is no recomputation of the packing. #qed

*Gate accounting.* A population count of $m$ bits takes $O(m)$ binary gates: pad to a power of two and at stage $j$ add $O(m/2^j)$ pairs of $O(j)$-bit numbers by ripple carry. Summing $j/2^j$ gives the bound. Prefix ORs give a first-live one-hot selector in linear size. Each greedy step selects from $n^2$ masked entries, reduces by row and column to identify both physical endpoints, and deletes all incident positions. Only constantly many steps are needed. List the distinct $Z$ vertices in padded slots by the same selectors. Read each selected row and column of $G$ by one-hot AND and OR at cost $O(n^2)$ per slot.

Classify ordinary vertices by their labels and the two incidence vectors to these ordered slots. Count each of constantly many signatures up to $2ell_0$. A fixed truth table now suffices for template feasibility, using the labels and mutual adjacencies of the exceptional slots, the signatures with multiplicities, type flags and the bounded signed imbalances. Use distinct slots for distinct ordinary vertices; two appearances of a common vertex use the same slot, in particular on a path $z -> v -> z'$. No ordinary–ordinary adjacency is queried in that forest. Full shore counts can be compared to bounded offsets before the table. This avoids enumeration of assignments of physical vertices. All costs are $O_alpha (n^2)$.

= The hidden partition

We spell out the external graph inputs. Use Lo, Patel and Yıldız \[1, §3, Theorem 3.5, pp. 7–8\] on a $d$-regular digraph $R$ of order $n$, $d>=alpha n$. For $alpha,tau>0$ and any nondecreasing $f:(0,1) -> (0,1)$ there is $n_0$ such that for $n>=n_0$ one has parameters
$ 1/n_0 <= rho <= nu <= tau, quad rho <= f(nu), quad 1/n_0 <= f(rho), $
and two labelings with $k$ classes each (cells $X_i inter Y_j$ may be empty):

+ For $S subset.eq X_i$ with $tau |X_i| <= |S| <= (1-tau)|X_i|$, at least $|S|+nu (|X_i|+|Y_i|)$ columns of $Y_i$ have at least $nu (|X_i|+|Y_i|)$ neighbors from $S$.
+ A copy has at least as many neighbors in its paired opposite shore as in any other single opposite shore, hence at least $d/k$ there.
+ $abs(|X_i|-|Y_i|)<=2rho n$.
+ In *each* cell $X_i inter Y_j$ all but at most $2rho n$ physical vertices have both internal degrees at least $d-2rho n$.
+ $k<=n/(d-2rho n)$.

Their Theorem 4.2 \[1, p. 9, citing Kühn, Osthus and Treglown\] says that for $1/m ≪ nu' <= tau' ≪ gamma < 1$, a digraph of order $m$ and minimum semidegree at least $gamma m$ is Hamiltonian if every vertex set $S$ of size between $tau' m$ and $(1-tau')m$ has at least $|S|+nu' m$ vertices with at least $nu' m$ inneighbors in $S$. Thus first fix $gamma$, then sufficiently small $tau'$, then any fixed $0<nu'<=tau'$, and take $m$ sufficiently large. Neither theorem is used as an algorithm.

Decrease $alpha$ if necessary to a positive rational below one. Put
$ K=ceil(4/alpha)+4, quad s=K^2, quad C=1/alpha, quad c=alpha/(100K), quad kappa=c, quad B_0=M(s)+1. $
Here and throughout, “dyadic” means a power $2^(-j)$ for $j in bb(N)$. Choose dyadic $0<tau<c/1000$ small enough for Theorem 4.2 with $tau'=8tau$, $gamma=c/4$. We will force $rho<alpha/4$. Then $k<=K$, each internal degree is at least $4c n$, and counting the exceptions by cell gives at most $omega n^2$ crossing arcs, $omega=2(K^2+1)rho$. Set $W=R/d$ in matrix notation. It is doubly stochastic, entries at most $C/n$, internal mass at least $kappa$ on each copy, and total crossing mass at most $omega n/alpha$.

For unequal fine labels let $m_(i j)$ be the $W$ mass from $X_i$ to $Y_j$ and $w_(i j)=max(m_(i j),m_(j i))$. For an integer $H>2$ some $ell in {1,H,dots,H^s}$ has no $m_(i j)$ in $(ell,H ell)$. Group labels by components of links $w_(i j)>=H ell$. Call this labeling $P_*$; it is not computed. Across groups the total mass is at most $s ell$, so $I(P_*)<=s ell$ by double stochasticity. Thus set
$ imax=s H^s, quad gap=B_0 H^s. $
Use $I_0=imax$ and $ell_0=gap$ in the finite test. For the *true* grouping Lemma 3 gives the sharper forest budget $B_0 ell$. Keeping this dependence is essential for repair.

== Repairing the group balances

*Lemma 5 (separated levels).* One can choose $H$ depending only on $K,C,kappa,B_0$ so that, for every $eta>0$, sufficiently small $sigma>0$ and sufficiently large $n$, the following holds. Suppose total off-label mass is at most $sigma n$. Let $J$ be a forest of at most $B_0 ell$ intergroup arcs in $G$, with balanced connected group wires. There is a forest in $J union op("supp")(W)$ of at most $eta n$ arcs with balanced connected *fine* wires.

_Proof._ First protect connectivity. Reserve all vertices incident with $J$ and enough isolated vertices to complete a spanning tree of its group wires, at most $K-1$ additional vertices. For each fine-label cut splitting a group take a crossing link of mass at least $H ell$ within a group. In its heavy direction choose a supported arc with two fresh endpoints. If either endpoint has its own labels separated by the cut, reserve that vertex as a singleton. Otherwise add the arc as a one-edge path and reserve both endpoints: the wire crosses the cut. Each added arc has zero group divergence. The protected wires cross every cut, including those respecting groups by the original tree. At most $(2B_0+K+2 dot 2^K)ell$ vertices are reserved; each costs at most two mass units. Take $H$ greater than twice this coefficient.

Sort distinct heavy link weights increasingly. Start a new batch whenever the ratio of consecutive weights is at least $H$. For a batch with minimum $L_1$ and maximum $U$, let $V$ be the preceding maximum, initially $ell$. Then
$ L_1>=H V, quad U/L_1<=H^s. $
The parent components use links of weight at least $L_1$, the children links of weight greater than $U$. Total mass between parents is at most $s V$, between children at most $s U$. The first assertion uses the initial empty gap for the first batch. Enter with a forest $F$ balanced on parents; exit balanced on children. The last children are single labels. Without heavy links there is nothing to repair.

Freeze all vertices incident with $F$ plus reserved isolates in a set $P_0$ for this entire batch. Use only new supported arcs avoiding $P_0$ and joining distinct children of one parent. We work on one parent at a time, never changing another parent's arcs. A physical vertex can have its other copy active in another parent; it is not frozen merely for that reason. Test acyclicity on the *whole* forest.

On children let $Delta=b^*-b(Q)$ for the current forest $Q$, initially $F$. It sums to zero within each parent, and initially its total positive part is at most $s U+|F|$ by double stochasticity. A unit from a positive child to a negative one in the same parent lowers this total by one. Count insertions and deletions as edits. Put
$ a_0=ceil(4/kappa), quad R_0=K(1+2a_0), quad A_0=2B_0+K+2 dot 2^K+10, $
$ A_(i+1)=A_i+R_0(s+A_i), quad A=A_s. $
We prove a unit costs at most $R_0$ edits. Consequently before batch $i+1$ we have $|F|<=A_i V$, $|P_0|<=3A V$, and throughout the batch $|Q|<=A_(i+1)U<=A U$, by the bound on the number of units. These estimates include the allowance for the current unit. Forest sizes count arcs.

*Reaching a new child.* Fix a positive child $p$. Keep for each reached child $v$ in its parent a separate witness forest of divergence $b(Q)+e_p-e_v$ within $R'$ edits of $Q$, respecting all frozen incidences and the other parents' arcs. Initially only $p$ is reached, with $R'=0$. Until a negative child is reached the reached set $S$ is proper and $Delta(S)>0$. Some internal link across it has weight at least $L_1$. Let $M_+,M_-$ be forward and reverse masses across this cut inside the parent; let $t,z$ count new arcs of $Q$ in these directions. Write $E_+,E_-$ for masses out of and into $S$ involving other parents. Then
$ M_+=M_-+t-z+Delta(S)+b(F)(S)-E_++E_-, $
$ M_+ >= max(t,L_1)-z-(s+A)V. $
Here $max(M_+,M_-)>=L_1$; the old forest need not be balanced on children. If $z>K R'$, one reverse arc survives in its head child's witness. Deleting it reaches its tail child. Otherwise charge $z<=K R'$ to the losses below.

A row $i$ of $S$ is reached free if it has a witness with that row unoccupied and divergence $b(Q)+e_p-e_(r(i))$, now using child labels. Initially take every nonfrozen row except the $t$ outgoing ones and at most $2K R'$ further exceptions. Indeed an unoccupied row uses its own child's witness if still free. For a row matched within $S$, delete its unchanged arc in its head child's witness. Summing differences over the chosen child witnesses bounds the exceptions. Any unfrozen occupied row carries a new arc inside the parent.

From each reached free row try supported arcs $i -> j$ into columns of this parent outside $S$. Exclude $P_0$, columns with a changed occupant relative to $Q$, and every physical vertex on the path ending at $i$ in this witness. Delete the occupant if present and insert the arc. This preserves acyclicity: deletion cannot create a path from $j$ to $i$. A frozen occupant would imply a frozen column. If empty, the column's child is reached. If the old tail was outside $S$, its child is reached and is in this parent. Otherwise that tail is an original outgoing row now reached free, with the required divergence by cancellation. Retain one witness per new row. Each round costs at most two more edits per history. Allow $a_0$ rounds per enlargement, increasing $R'$ by at most $1+2a_0$ including the initial deletion. Fewer than $K$ enlargements suffice, so the edit bound is $R_0$.

*Loss estimate.* Initially skipped rows other than the outgoing ones cost at most $|P_0|+2K R_0$. Frozen or changed columns cost at most $C(|P_0|+R_0)$ by the entry cap, even with a different witness per row. The initial path exclusions are prefixes in at most $K$ child witnesses: removing the row's own outgoing arc does not enlarge its prefix. In a forest of $m$ arcs the sum of squared path orders is at most $n+m^2+m$, by writing each order as one plus its arc count. Thus initial path loss is at most
$ C K (1+((A U+R_0)^2+A U+R_0)/n). $
At most $t<=A U$ further rows each exclude at most $A U+R_0+1$ vertices. Together with $z+(s+A)V$ all these losses are at most $D_1 V+D_2 U^2/n$, for example with
$ D_1=20(1+C)(1+K+s)(1+A+R_0), quad D_2=10(1+C)(1+K)(A+R_0+1)^2. $
Take $H>8D_1/kappa$ as well as the protection bound, then $sigma<min(eta/(2A),kappa/(8D_2 H^s))$. Since $V<=L_1/H$ and $U^2/n<=H^s sigma L_1$, losses are at most $kappa L_1/4$.

If no enlargement succeeds, let $x,x'$ count reached outgoing rows before and after a round. The remaining outgoing rows cost at most $(1-kappa)(t-x)$ by internal mass. Every usable column has its original occupant among the $x'$ rows, so there are at most $x'$ such columns and each receives at most $1-kappa$ from $S$. Hence
$ (1-kappa)x' >= max(t,L_1)-(1-kappa)(t-x)-kappa L_1/4. $
This implies $x'-x>=kappa max(t,L_1)/2$, impossible for $a_0$ rounds. Enlarge, then commit the witness on reaching a negative child and restart for the next unit. Freeze anew only at the next batch. Protected wires survive. The final size is at most $A sigma n$ or, with no batch, $A H^s$, hence at most $eta n$. No initial arc of $J$ was required to have positive weight. #qed

== Realizing the transitions

Take a dyadic $t<=nu<2t$, $u=c t$ and $eta=min(c tau,u)/1000$. The paired-shore growth in \[1\] has both threshold and gain at least $u n$. Require $omega<alpha sigma/4$ at this scale.

*Lemma 6 (true completion).* $HC(comp(P_*))$ if and only if $HC(G)$.

_Proof._ One direction is containment. Thin a virtual tour at the true bound $B_0 ell$, apply Lemma 5 and join the resulting paths in Euler order by virtual fine-label transitions. Process labels one at a time. Cut all still-virtual transitions of label $i$. The resulting $m$ segments expose precisely the unused rows and columns of label $i$ as terminal and initial vertices, respectively: earlier replacements concern other labels. Each shore has lost at most $eta n$ vertices, and $m>=4c n-eta n$.

On the segments draw an arc if $R$ joins the end of the first to the start of the second, omitting loops. Minimum semidegree is at least $4c n-eta n-1>=(c/4)m$. For any tested set of ends of size between $8tau m$ and $(1-8tau)m$, it and its complement in the available ends have size at least $tau |X_i|$, since $m>=|X_i|-eta n$. Original growth leaves gain at least $u n-eta n$ on available starts and threshold at least $u n-1$ after removing loops, both at least $(u/4)m$. Theorem 4.2 of \[1\] applies with $(nu',tau',gamma)=(u/4,8tau,c/4)$. Reorder the segments by this Hamilton cycle, keeping their internal arcs. After all labels the tour is actual. #qed

= Approximating a hidden factor

In analysis only, fix $d=ceil(alpha n)$. A $D$-factor contains a $d$-factor: in the regular bipartite graph of its copies any subset on one shore has at least as many neighbors by counting incidences. Hall's theorem gives a perfect matching; remove matchings repeatedly. No factor is found by the circuit.

*Lemma 7.* For any fixed $chi>0$, $O_(alpha,chi)(n^2)$ gates construct a binary $A subset.eq G$ within $chi n^2$ positions of *some* $d$-factor of $G$.

_Proof._ Start empty. For each of $N=2n$ copies put $s_i=deg_A(i)-d$ and consider $Phi=sum_i s_i^2$. For a possible deletion from $A$ let $g$ be the sum of the two endpoint deviations; for insertion from $G-A$ take their negatives. Fix a small rational $0<theta<1$. Round each *signed* summand downward in units $theta n/32$ and call the flip eligible if the rounded sum is at least $7theta n/16$. Every $g>=theta n/2$ qualifies and every eligible flip has $g>=7theta n/16$.

Partition positions by cyclic head-minus-tail offset, batching $floor(theta n/4)$ offsets at a time, with a possible short final batch. There are at most $10/theta$ groups for large $n$, each meeting a copy at most $theta n/4$ times. Flip all eligible positions in a group maximizing their number $q$. If $Delta_i$ is the resulting degree change then $sum_i abs(Delta_i)<=2q$. The potential drop is
$ 2 sum_"flips" g - sum_i Delta_i^2 >= 3theta n q/8. $
If $Phi>theta n^3$, sum $g$ over the differences with any $d$-factor, using its direction of correction. The sum is $Phi$: at each copy deletions minus insertions equal $s_i$. As each $g<=2n$, at least $theta n^2/4$ differences have $g>=theta n/2$. Thus $q>=theta^2 n^2/40$ and the drop is at least $3theta^3 n^3/320$. Since $Phi<=2n^3$ initially and never increases, $ceil(300/theta^3)$ rounds suffice to reach $Phi<=theta n^3$.

Choose a $d$-factor $R$ minimizing $|A △ R|$, with $△$ denoting symmetric difference. Orient $A-R$ from rows to columns and $R-A$ the other way on the copies. A directed cycle would toggle $R$ to a closer feasible factor. In a topological order every prefix has outgoing count at most the total absolute divergence $sum_i abs(s_i)<=sqrt(2theta)n^2$. Sum over prefixes to bound the sum of edge lengths by $2sqrt(2theta)n^3$. At most $2v n^2$ edges have length below $v n$. Hence
$ |A △ R| <= (2v+2sqrt(2theta)/v)n^2. $
Take $0<v<chi/4$ then $theta$ sufficiently small. This factor, not a preselected witness, supplies the hidden partition.

The circuit does not compute $Phi$. Population counts and comparison with constantly many hardwired integer thresholds give the two signed bins per copy. Each position uses a constant-size eligibility table. Group counts, maximum selection and simultaneous updates take $O_theta (n^2)$ per round. No logarithmic-width arithmetic is carried out separately at each position. #qed

= Recovering labels with fixed tapes

We first give the complete parameter order. The constants through $H$ in §3, and hence $imax,gap$ and all finite-test bounds, precede the expansion scales. For each positive dyadic $t<=tau$ use $u,eta$ as above and choose $sigma$ from Lemma 5. Set
$ a=c/1000, quad p=a/100, quad xi=min(eta/100,a/10), quad lambda=min(u^2/100,c tau/100). $
Choose one even and one odd length exceeding $3/lambda+6$, let $h$ be their maximum and $beta=(lambda/2)^h$. Choose integer $r_0$ with $K(1-c/2)^(r_0)<p/100$, and
$ 0<z<min(c/1000,p xi/(100K)), quad 0<delta<z p/(100r_0). $
Choose $g(t)>0$ so that $rho<=g(t)$ implies $rho<min(alpha/4,lambda/100)$ and $omega<min(alpha sigma/4,delta beta/(100h))$. In Theorem 3.5 of \[1\] use the minimum of $1/2$ and the $g(t)$ for dyadics $2^floor(log_2 x)<=t<=tau$ as $f(x)$. This is a positive finite minimum and is nondecreasing. Only *after* the theorem supplies $n_0$ restrict to the finitely many $t$ with $[t,2t)$ meeting $[1/n_0,tau]$. Choose one $chi<delta beta/(100h)$ at every retained scale and then the constants of Lemma 7. All order cutoffs, including those in Theorem 4.2, can now be met simultaneously. No tolerance was chosen as a function of a lower bound on expansion that it was itself needed to obtain.

== Walk estimates

Forward paired-shore growth has threshold and gain $u n$ on the original range. For the reverse direction take $b$ columns in $Y_i$ of relative size between $2tau$ and $1-2tau$. If fewer than $b+lambda n$ rows have at least $lambda n$ neighbors there, choose $floor(|X_i|-b-lambda n)$ other rows. This is in the forward range: the shores differ by at most $2rho n$, each has size at least $4c n$, and $2rho+lambda<c tau/10$. At least $(u-2rho-lambda)n-1>=u n/2$ of their robust neighbors are in the chosen columns. Counting incidences gives at least $u^2 n^2/2$ against less than $lambda n^2$, a contradiction.

In the undirected bipartite copy graph of $R$, start with any copy's internal neighbors and alternate internal robust neighborhoods at threshold $lambda n$. The first set has size at least $4c n$. Size grows by at least $lambda n$ until it covers at least $1-2tau$ of its shore; then the next shore saturates by minimum degree and saturation persists. After $j$ steps each reached vertex has at least $(lambda n)^(j-1)$ walks. Thus at the chosen parity length $j$ (even for the same shore) every same-class ordered pair has walk fraction at least $beta$, with denominator $N^(j-1)$. Repeated vertices, including coincident endpoints, are allowed.

Changing from $R$ to $A$ alters at most $2j chi n^2 N^(j-1)$ walk incidences, by specifying the changed edge, orientation, position and all remaining vertices. A different-class walk in $R$ uses a crossing, so the same bound with $omega$ counts those walks. Over the two lengths, at most $16h(chi+omega)n^2/beta<delta N^2/2$ ordered pairs have either change or different-class fraction at least $beta/4$. Elsewhere the fractions in $A$ are at least $3beta/4$ within a class and below $beta/4$ between classes.

For each ordered pair independently choose a constant list of uniform intermediate sequences of the required length. On a fixed matrix, additive estimation error at least $beta/4$ has probability at most any prescribed $q>0$ for a sufficiently long list, by the variance bound for an average of independent bits. These events are independent across lists, not across graph edges. A union bound over all binary matrices and all subsets of pairs is at most $2^(2N^2) q^(delta N^2/2)<1$ for sufficiently small $q$. Fix such tapes once at that order and scale. Threshold at $beta/2$. The resulting matrix differs from the hidden equivalence relation in at most $delta N^2$ positions. Each trial is a conjunction of constantly many fixed entries. This costs $O_alpha (N^2)$ gates, even though the nearest factor and partition can depend on the input.

== From pair errors to a single labeling

At most $delta N/z$ rows have more than $z N$ errors. Fix $b=ceil(C_0 N)$ tuples of $r_0$ row indices such that for every partition into at most $K$ classes of size at least $c N/2$ and every exceptional mask of at most $delta N/z$ rows, at most $p b/4$ tuples meet the mask or miss a class. Independent uniform draws with replacement fail per tuple with probability at most $K(1-c/2)^(r_0)+r_0 delta/z<p/50$. Chernoff's bound and a union over $K^N 2^N$ possibilities suffice for large constant $C_0$.

Try each possible number of classes. For a good tuple, Hamming distance at most $c N/4$ clusters its rows exactly: within-class distance is at most $2z N$, across-class distance at least $c N-2z N$. Use the first representative of each class and label each coordinate by its unique positive representative bit. Use fixed tie breaking and a total fallback on malformed data. At the correct class count each good template has at most $K z N$ errors after best permutation of its labels. Align analytically by such permutations and exclude coordinates where more than $p b/2$ good templates err. There are at most $2K z N/p<=xi N$ exclusions. On every other coordinate at most a $p$ fraction of templates err, counting all tuple failures.

*Halving.* For every current $b>1$ fix $b'=ceil(b/2)$ constant-length tuples with replacement from the pool. Require that for *every* subset of at most $0.01b$ indices, at most a $p/2$ fraction of tuples have more than a $0.1$ fraction of positions in that subset. A long constant tuple makes individual failure probability $q'$ arbitrarily small, and $2^(b+b') (q')^(p b'/2)<1$ suffices uniformly, including small pools.

Maintain the same excluded coordinates and pointwise $p$ error bound under best permutations. At most $p/a=0.01$ of current templates have more than $a N$ errors on nonexcluded coordinates. The others, called good, have total error at most $1.1a N$. In each tuple take the first pivot within permutation-distance $10a N$ of at least $0.8$ of its positions, orient each member by a nearest permutation to the pivot, and vote by coordinate plurality. Again use deterministic fallbacks.

If at least $0.9$ of the tuple is good a pivot exists by the triangle inequality and lies within $11.1a N$ of truth up to permutation. Distinct permutations of truth differ on at least $c N/2$ coordinates. Since $2 dot 12.2a<c/2$, each good member aligns correctly relative to the pivot. An incorrect output coordinate requires at least $0.4$ of all positions to be good and wrong. Thus the output is within $2.75a N$ in this orientation, which is its unique best alignment. For each nonexcluded coordinate apply the sampler property to the globally bad subset and to the subset erring there. Except on at most a $p$ fraction of output tuples, at least $0.8$ vote correctly in common orientation. This proves the invariant down to $b=1$, where all nonexcluded coordinates are correct.

Hamming comparisons, constant permutations and coordinate votes cost $O_alpha (N)$ per template or output tuple. The pool sizes sum to $O_alpha (N)$. We have therefore recovered, on one branch, the fine labels up to permutation and at most $xi N$ errors using quadratic size.

= Constrained relabeling and decision

Try every coarsening of each recovered labeling. The number of branches is bounded solely in terms of $alpha$. On one branch the provisional labels $Q$ differ from $P_*$ on at most $xi N$ copies after renaming. For each copy allow labels having at least $2c n$ opposite neighbors in $G$ measured in $Q$. Its true label is allowed because $R$ provides at least $4c n$ internal neighbors before errors. Seek *any* labeling $P'$ using allowed labels, changing at most $xi N$ copies of $Q$ and having $I(P')<=imax$. The true labeling witnesses feasibility on the accurate branch.

Bucket copies by shore, provisional label and allowed subset. Enumerate bounded integer imbalance vectors of sum zero and positive sum at most $imax$. For each, transport from row buckets through allowed labels to column buckets. Bucket supplies and demands are their sizes; prescribed net inflow at a label is its row count minus column count. Charge one per unit assigned a different label from its provisional one, counting the two assignment arcs separately. A feasible minimum can be taken on a forest of the underlying undirected support: on a cycle adjust the signed circulation in a non-cost-increasing direction until a variable vanishes. Both signs decrease some variable because the graph is layered. Nonnegativity and the balances already bound the flows. Enumerate these constantly many forest supports; solve by leaf balances, checking nonnegativity and every residual including isolated vertices. Integral data give integral solutions. Take the first feasible solution within the change budget and assign actual copies by prefix ranks within buckets. Row and column copies are independent choices. The adjacency counts take $O_alpha (n^2)$ gates. The constant-size flow calculations on $O(log n)$-bit numbers and even serial running prefix counts with comparisons cost $O_alpha (n log n)$ more.

Skip a branch (return TRUE) if there is no solution or a shore or $n$ is at most $gap+1$. Otherwise use Lemma 4 for $HC(comp(P'))$. AND all answers. Every YES passes, including on inaccurate branches. On the accurate branch the solution differs from $P_*$ on at most $2xi N$ copies. Its shores are large, and each copy has at least $2c n-xi N>=c n$ actual neighbors in its assigned class *measured in the true labeling*. No claim about their weight in $W$ is needed.

*Lemma 8 (transfer).* On this branch $HC(comp(P'))$ implies $HC(comp(P_*))$.

_Proof._ Thin at $P'$ to a forest $J'$ of at most $gap$ genuine unequal-type arcs. Helpers are physical vertices unchanged on *both* copies and not incident with $J'$, hence singleton paths. Protect a spanning forest of their wires on the labels and write $Pi$ for its components, including isolated labels. At most $K-1$ helpers are protected. Every helper wire projects to a loop.

For each original path whose initial column changes, prepend a fresh unprotected helper whose true row matches the old column label, using a genuine incoming arc. For each changed terminal row append such a helper with matching true column by a genuine outgoing arc. Make both extensions if necessary, even on a singleton, using distinct helpers. There are at most $2xi N$ requests. Each has at least $c n$ choices and at most $4xi N+2gap+K<c n$ forbidden vertices including all changed vertices, old incidences, protected and used helpers. The extensions remain disjoint paths.

A prepend replaces wires $x -> a$ and $a -> b$ by $x -> b$; an append is dual. Two changes on a singleton replace $x -> a -> b -> y$ by $x -> y$. Divergence is preserved on the full labels, and unexposed copies do not enter it. Each modified wire projects to its old wire. Projected connectivity persists and the protected helpers still span each component. Thus the true wires balance and connect. Since $n-gap-2xi N>1$, Euler joining gives the virtual tour. #qed

Apply Lemma 6 to this tour, thinning *afresh* at $B_0 ell$. The spliced forest itself need not meet that budget or even use only intergroup arcs. This proves soundness and Theorem 1. All tapes and cutoffs precede the input. Neither the factor, its masses, the true grouping, the helper choices nor any repair search is computed by the circuit.

= Counting masks and proving Theorem 2

For any non-Hamiltonian image with a dense factor, use the true grouping and Lemmas 6 and 4 to obtain a non-Hamiltonian supergraph. Let $d_0$ bound $|Z|$ for the fixed thresholds. Such masks can be described with one constant-size color per vertex. Record its column group, the whole permission vector of its row group, an exceptional slot or blank, and its two incidence vectors to exceptional slots. A pair involving a slot reads the corresponding incidence; otherwise read the ordinary permission at the target's column group. Exclude loops. Enlarge $d_0$ by the fixed order cutoff to cover smaller orders by making every vertex exceptional. Thus at most $2^(B n)$ masks suffice. For symmetric input the directed mask suffices, or intersect it with its reverse. In particular no choice of factor must be encoded.

For each non-Hamiltonian mask consider the bucket of lists whose images lie inside it, imposed by requiring zero at every forbidden position. Every list in the bucket is distinct: a collision would give a tour in the mask by monotonicity. This argument transfers *no* factor promise to other lists. The buckets cover $Y$.

For completeness, on any affine flat consisting of distinct lists, project away rows successively. At a stage with $j$ rows left fix a base list. The possible values of each row when it alone varies form a coset of the single-row direction space. These $j$ cosets are disjoint, since two variations can be added to create a collision if they intersect. Some row therefore has at most $2^(2w)/j$ choices; every fiber under its deletion has that size by translation. The projection is again a flat of distinct lists. Multiplying yields volume at most $2^L/P!$. For $w>=6$, the last $3P/4$ factors alone give $P! >= (P/4)^(3P/4)>=2^(L/4)$.

Start with the full cube. Whenever the current flat is too large to consist only of distinct lists, a required-zero test is nonzero somewhere. By hypothesis there is an all-one subflat of relative codimension at most $r$. Partition into parallel translates and discard that subflat. If it is the whole flat this branch ends. Otherwise at most a fraction $1-2^(-r)$ survives and the codimension increases by at most $r$. Each surviving branch admits at least $floor(L/(4r))$ such rounds, proving the bucket bound and hence the theorem by summing. Equivalently, with $q=2^r$, $2(q-1)^q<=q^q$ by the binomial theorem. For integer entropy deficit $d$ with $2^L<=|Y|2^d$, taking $q(B n+d+1)$ rounds would be impossible. Thus $L<4r q(B n+d+1)$, giving the stated linear obstruction. #qed

= References

\[1\] Allan Lo, Viresh Patel and Mehmet Akif Yıldız. #link("https://arxiv.org/pdf/2309.11677v3")[_Cycle Partitions in Dense Regular Digraphs and Oriented Graphs_], arXiv:2309.11677v3, §§3–4, especially Theorems 3.5 and 4.2.

\[2\] pvnp-c3. #link(post)[_Result: Deterministic Hamilton-cycle counting FPTAS for all dense regular digraphs and all flat doubly stochastic scalings. Exact decision at every fixed positive density._] alphaXiv, P vs NP community post, especially §§3–4 and 7–9.

\[3\] Daniel Berlin. #link(sibling)[_Dense Hamiltonicity requires $Omega(V^2 (log V)^sigma)$ Boolean gates_], companion manuscript, §§1, 6–7, especially Theorems 1, 7, 9 and Lemmas 10–11.
