#set document(title: "Range avoidance reduces to linear ordering on 2n + O(log n)-bit keys", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let lg = math.op("log")
#let st = math.op("stack")
#let rd = math.op("read")
#let sp = math.op("special")
#let pu = math.op("push")
#let mg = math.op("merge")
#let out = math.op("out")
#let ready = math.op("ready")
#let leaf = math.op("leaf")
#align(center)[#text(size: 19pt, weight: "bold")[Range avoidance reduces to linear ordering \ on $2n+O(lg n)$-bit keys]

Daniel Berlin#footnote[The diagonal improvement and recovery argument are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/linear-avoid")[github.com/dberlin/random-agent-research/tree/main/linear-avoid].] \
17 December 2026]

*Abstract.* Korten and Pitassi [1] reduce range avoidance to the linear ordering principle using a postorder traversal whose explicit transcript stores $Theta(n^2)$ bits for doubling stretch. For any oracle mapping $n$ bits to $n+1$ bits, we construct a strict linear order on $2n+O(lg n)$-bit keys whose least key contains a string outside the range. Comparison takes polynomial time and $O(n^2)$ oracle calls. We store the head of a linked stack in place of the full list of subtree labels and use partial inversions as keys. Each preimage of the answer in a valid key gives a distinct earlier key, so the answer at rank $i$ has at most $i-1$ preimages. We also prove a $2n-O(lg n)$ lower bound for representations required to recover both pair labels after the first four leaves of the traversal.

= Introduction

Write $X=\{0,1\}^n$, $n>=1$, and let $g:X -> X times \{0,1\}$ be arbitrary. A call returns an entire row. Range avoidance asks for any pair outside the image. There is no access to inverse images and no promise on their sizes. We measure the length of an element of the order, not the length of a circuit describing the comparator.

*Theorem 1.* Put $s=ceil(lg (n+1))$, $L=n+s$, and $r=ceil(lg L)$. There is a uniform deterministic construction on all strings of length
$ K = 2n+2s+r+2 $
with the following properties:

+ Comparison defines a strict linear order for every $g$, uses $O(n^2)$ calls to $g$ and takes polynomial time. The answer is a fixed $(n+1)$-bit field.
+ Valid strings form a nonempty initial segment. For each valid $k$ there is an injection from $g^(-1) (out(k))$ into the strict predecessors of $k$. Given a preimage, its associated predecessor is computable in polynomial time with oracle access to $g$.
+ In particular the least key solves range avoidance. At one-based rank $i$ within the valid segment the answer has at most $i-1$ preimages.

All logarithms are binary. Substituting the input circuit for each oracle call gives a polynomial-time many-one reduction to the linear ordering principle. Since the comparator defines a strict linear order, every solution is a minimum.

*Relation to earlier work.* Korten and Pitassi [1, Lemmas 11–12 and Theorem 5] order a forest of transcripts. For doubling stretch their displayed transcript uses $n$ slots of $n$ bits, up to endpoint conventions. The related descriptions of Li [2, Lemma 3.7] and Chen, Hirahara, Li and Ren [3, Lemma 3.8] use $O(n lg T)$ bits for $lg T=Theta(n)$ and support evaluation of a distinguished history. Here we change the set of histories: a key can represent a partly inverted link, and a link with no inverse already supplies a missing string. The earlier arithmetic background includes Paris, Wilkie and Woods [4]. The multiplicity parameter in generalized avoidance [5] changes the output length; here the output length stays $n+1$ and rank controls multiplicity.

= A score for completed subtrees

*Expansion.* If $g(x)=(x',b)$, define $E(x w)=x' b w$ for any suffix $w$, using juxtaposition for concatenation. Write
$ E^n (z)=R(z) L_0 (z), quad B(z)=(L_0 (z),R(z)). $
Both parts have length $n$. The order of these parts is intentional. In a perfect binary tree of depth $n$, a label $z$ specifies the labels of its left and right children by $B(z)$. Write $B_a (z)$ for the label reached by following a binary address $a$, taking its bits in order from the root. The prescribed leaf label at $a in X$ is
$ D(a)=overline(B_a (a)), $
where the bar complements every bit. The perfect tree with root label $z$ necessarily fails this prescription at $z$.

*Words.* Use left subtree, right subtree, root order, called postorder here. A completed subtree with a given root label contributes one token per vertex in postorder. Every internal vertex is blue. A leaf is blue exactly when its label is prescribed; otherwise it is red. The token for label $x$ is $(0,x)$ if blue and $(2,x)$ if red. An end marker $(1,j)$ records a positive stage $j$. Compare words lexicographically, using the ordinary binary order within each color and numerical order on stages. A blue extension beats the end marker, which beats a red extension. At equal histories a smaller stage wins.

A cut just after a vertex at depth $h$ consists of the completed left siblings at the right turns on its path, in increasing depth, and the subtree of that vertex. A stack $S$ lists the pairs (turn level, sibling label) deepest first, with levels in $[0,h)$ strictly decreasing. Its levels give precisely the one positions in the address; unmarked positions are zero. Let $H(h,S,x)$ be the concatenated token word of the cut with current label $x$. The left sibling at level $d$ has depth $d+1$, address given by the preceding turns followed by zero, and height $n-d-1$. Thus the stack and $x$ specify a prefix of the fixed postorder schedule. We require no test that all earlier leaves were blue.

*Efficient comparison.* Each cut is a list of at most $n+1$ complete subtrees. Their sizes $2^(a+1)-1$ at height $a$ have $O(n)$ bits. Trim the longer history to the shorter length. At the boundary, split a crossing subtree into its left and right subtrees and its root token, descending only into the part containing the cut. Equivalently recover the cut at the earlier vertex by following its address from the appropriate stored root. The resulting lists have identical vertex positions: the maximal completed subtrees of a postorder prefix depend only on its length. Keep the first omitted token, if needed, by the same path procedure.

At any aligned pair of complete subtrees, equality of root labels implies equality of the words; inequality implies inequality since the root token belongs to the word. At the first unequal pair descend into the first unequal child pair, or compare the parent tokens if both child pairs agree. A leaf comparison uses $D$ at that address. If the trimmed words agree, compare markers or the shorter marker against the next token. Only constantly many paths of length at most $n$ are expanded, including the evaluation of the prescribed leaf at a first difference. Each expansion costs $n$ calls. This implements comparison of the mathematical words without writing them down.

= Reading a stack from one label

A head is a pair $p=(d,z)$ with $0<=d<=n$ and $z in X$. Encode it in $L$ bits using the $s$-bit level followed by $z$. Let $rd$ be the inverse on codes, mapping unused strings to a fixed head. At bound $h$, inspect levels $h-1, dots, 0$ in that order. At level $i$ use the following rules, always moving on to $i-1$ afterwards.

+ For an ordinary head $(d,z)$ with $d<n$, do nothing unless $i=d$. At equality write $E^L (z)=y v$ with $y in X$. Emit $(d,y)$ and replace the head by $rd(v)$.
+ For $sp(z)=(n,z)$, examine bit $i$ of $z$ (numbered from zero). If it is one, emit $(i,L_0 (B_(z[0:i]) (z)))$. Keep the special head, whether or not a pair was emitted.

Call the resulting stack $st(h,p)$. In the special case one forward walk suffices to tabulate the sibling labels before reading them in reverse. If a special head is reached from an ordinary head, only the levels still to be processed are used. No link can cause a loop, even if the same head recurs. These rules give two identities:

+ If $d<h$ and $E^L (z)=y v$, then $st(h,(d,z))$ consists of $(d,y)$ followed by $st(d,rd(v))$.
+ The cut with stack $st(n,sp(z))$ ends at leaf $z$; all its prior complete subtrees agree with those expanded from root $z$.

At level $d<n$ write $P(d,p)$ for the single inspection: either no emission or a pair $(y,q)$ giving the sibling and updated head. For totality define $U(d,p)=(y,q)$ to be this pair on emission, and $(z,p)$ otherwise, where $z$ is the label in $p$. The latter convention is used only to interpret arbitrary merge records. Reading the whole stack costs $O(n L+n^2)$ oracle calls.

= Records and their order

There are two formats. In both, the fixed answer field is $x b$ with $x in X$ and $b$ a single bit. Each record specifies a word and a stage; append the end marker at that stage.

*Push.* A record $pu(d,x,b,w)$ has $0<=d<n$ and $j=1+|w|<=L$. Compute
$ E^(L-j) (x b w)=u v, quad |u|=n. $
Its history is $H(d+1,st(d,rd(v)),u)$ and its stage is $j$. The head decoded from $v$ is read only below the bound $d$. The record attempts to pack this head together with the completed left child $u$.

*Merge.* A record $mg(d,p,t,x,b)$ has $0<=d<n$ and $0<=t<n$. Write $(y,q)=U(d,p)$, and use zero-based half-open slices. Compute
$ E^t (x b thin y[t+1:n])=u v, quad |u|=|v|=n. $
Its history is $H(d+1,((d,v)::st(d,q)),u)$, where the double colon prepends a pair. Its stage is $n-t$. The string $v$ can differ from $y$: the first $t+1$ bits have been reconstructed or supplied, not checked. The unconsumed suffix need not be stored.

*Layout.* Use a tag, $s$ level bits for $d$, the answer field, $r$ counter bits and $L$ further bits. The counter is $|w|$ or $t$. In a push the last field contains $w$ with zero padding; in a merge it is the code of $p$. Reject unused head codes in a merge, bad counters, out-of-range levels and nonzero padding. This gives the stated $K$. Put all invalid strings last in binary order. Compare valid records by the marked words, breaking ties by the entire key. This defines a strict linear order independently of which keys can arise on a particular walk. By the comparison procedure and stack bound, it has the claimed cost.

*Ready records.* To represent a cut at depth $d+1$ with head $p$ and current label $x$, use $ready(d,p,x)$:

+ With no emission at $d$, split the code of $p$ as $b w$ and use $pu(d,x,b,w)$.
+ With emission $(y,q)$, use $mg(d,p,0,x,y[0])$.

In both cases the history is exactly $H(d+1,st(d+1,p),x)$. One recovers both $p$ and $x$ from the record, so it is injective in that pair at fixed $d$. Write $leaf(p)$ for the ready record at $d=n-1$ with current label prescribed by the path of $st(n,p)$. This proves nonemptiness and gives an injective map of heads even when two of them produce equal stacks.

= Descent from every record

*Lemma 2.* For any valid record and any $z$ with $g(z)=x b$, there is a strictly earlier valid record. Different such $z$ give different records.

*Proof.* The identity $E(z w)=x b w$ preserves the reconstructed history at intermediate steps. We check the four possible transitions, including records not made by a ready operation.

*Intermediate push.* If $w=c w'$ is nonempty, use $pu(d,z,c,w')$. The expansion count increases by one and the stage decreases by one. The new answer field records $z$.

*Final push.* If $w$ is empty, then $E^L (z)=E^(L-1) (x b)=u v$. Use $leaf((d,z))$. By the ordinary-head identity its stack starts with $(d,u)$ and continues with the previous stack. The right subtree starts with an all-left descent; its first leaf is the next token, and is blue by construction. This beats the former marker. Recovery of the new head distinguishes the different $z$.

*Intermediate merge.* For $t+1<n$, use $mg(d,p,t+1,z,y[t+1])$. The next forced bit and remaining suffix concatenate to $y[t+1:n]$. Applying $E$ once therefore restores exactly the string expanded by the old record. The stage drops by one, and $z$ is visible.

*Final merge.* For $t+1=n$, $E^n (z)=E^t (x b)=u v$, hence $B(z)=(v,u)$. Appending the blue parent token for $z$ gives the history $H(d,st(d,q),z)$. If $d>0$, use $ready(d-1,q,z)$, which represents precisely this extension and retains $z$.

If $d=0$, the extension is a virtual complete tree with root $z$, not a key. Use $leaf(sp(z))$. Its history agrees with that tree up to but excluding leaf $z$, where it has a blue token instead of the tree's red token. Thus it beats the virtual tree, which beats the old record. The new head retains $z$. This also covers $n=1$, where there is no intermediate merge. #h(1fr) $square$

The lemma gives Theorem 1 by counting predecessors. In particular a minimum cannot have even one preimage. No step requires finding a preimage, or constructing the minimum, in order to define the comparator. The proof needs the implication for every valid record; restricting it to a walk starting from the first leaf would not suffice.

= Lower bounds on key length

*Proposition 3 (arbitrary oracle comparisons).* Suppose an order on $M$ keys has a decoder correct on its first $R$ keys for every oracle, where $1<=R<=M$. If decoding uses at most $a$ calls and comparing at most $q$, then
$ R (2^n-a) <= (M-1) q. $

*Proof.* Fix an oracle, its least key $k$, and the decoded pair. For each row not inspected by the decoder on $k$, change just that row to the decoded pair. The decoder still gives that pair, so at least $R$ rivals must now precede $k$. Each corresponding comparison against $k$ must have queried the changed row in its original run: otherwise its deterministic transcript is unchanged. Sum these incidences over rows and then over rivals. #h(1fr) $square$

For polynomial probe budgets this forces at least $n-O(lg n)$ bits for exact avoidance. For $R>1$ the hypothesis is stronger than the multiplicity guarantee of Theorem 1. The next bound uses an additional requirement on the labels recovered at a particular cut.

*Proposition 4 (a restricted return mechanism).* Consider a representation that, given only oracle access and the supplied inverses, follows the first four leaves of the above postorder schedule. Require that ordinary merges can take any successive inverses of $E$ when present. Between these operations allow auxiliary requests for arbitrary $g$-preimages, which must permit continuation whenever answered. The first four leaves and their two pair merges take at most $T$ steps, with at most $q$ row inspections per step, apart from the supplied inverses. Immediately after the second pair merge a key must recover both pair labels with at most $q$ calls in total, without the previous transcript. For polynomial $T,q$, its width is at least $2n-O(lg n)$.

*Proof.* Let $N=2^n$ and $e=1^n$. Use all-zero rows except $g(e)=e 1$. Protect the first four addresses, zero and $e$. The first four prescriptions are $e$, since their first branch is left for large $n$. Reserve a constant fraction of the other addresses for isolated points $x$, and divide another constant fraction into disjoint blocks of $T(q+1)+2$ addresses, each with a designated point $y$.

For a fixed block set $g(y)=e 1$. During the first pair merge use inverse $e$ at each step except the last, when we use $y$. For the second pair merge use $e$ until its last step. All these targets are $e 1$. Whenever an auxiliary request lacks an inverse, set a fresh row in the block to that target, avoiding all previous probes and supplied inverse addresses, as well as $y$. There is room by the step and query bounds. This constructs a consistent transcript up to the last request. Fix all choices for this block before choosing $x$. For any reserved $x$ outside the transcript, set $g(x)=e 1$ and take $x$ as the final inverse. The key must now recover $(y,x)$. There are $Omega(N^2/(T(q+1)+2))$ such pairs.

For a fixed key record the first probe number in the block and the first at $x$, using zero for absence. Simulate public answers up to the first hit. A block hit identifies the entire preconstructed block by the address, and a hit at $x$ identifies that point. Continue with these answers. Any unhit coordinate is determined by the recovery output. Thus a key covers at most $(q+1)^2$ pairs, proving the claim. #h(1fr) $square$

= Why the comparator needs both keys

The comparison in Section 2 decides where to look next from the two histories together. One might instead preprocess each key separately, perhaps with a much larger key space, and then compare the two summaries for free. The following obstruction does not assume a postorder construction.

*Theorem 5 (separate queries).* Fix any nonempty finite key set, independent of the oracle. Each key makes at most $t$ deterministic adaptive row queries without seeing its rival. Include the decoder's queries in $t$. Comparison is an arbitrary function of the two keys and their private transcripts, with no further oracle access. Suppose every oracle induces a strict linear order whose minimum decodes outside the range. Then $2^n=O((t+1)^3)$, regardless of how many keys there are.

*Proof.* Fix some rows permanently and take a baseline completion $G$. Put $delta=10^(-5)/(t+1)$. We first assume at least $t+1/delta$ rows remain free. A record is a key and its private transcript under any completion. Let $Q(v)$ be the free rows queried in record $v$, and $A(v)$ those where the recorded answer differs from $G$. Compatible records agree on common queries, so any pairwise compatible family is simultaneously realizable: take the union of the transcripts and complete arbitrarily.

*The game.* Give a record one point for preceding its opponent, zero for following, and half a point for incompatible records or equal keys. Restrict both players to the polytope of distributions satisfying
$ Pr[x in A(v)] <= delta quad "for each free row " x. $
This polytope is nonempty since baseline records qualify. The finite minimax theorem applied to its vertices, and symmetry about half a point, give a distribution $P$ against which no allowed distribution scores more than $1/2$. Write $p(v)$ for the score of the pure record against $P$. Its mean under $P$ is $1/2$. Let
$ H=\{x: Pr_(r tilde P) [x in Q(r)] >= delta\}. $
Then $|H|<=t/delta$. If $A(v)$ misses $H$, a sufficiently small positive mixture of $v$ into $P$ remains feasible: each affected constraint has strict slack and there are finitely many. Therefore $p(v)<=1/2$.

*No concentrated key.* Let $m$ be the baseline minimum. For a fixed key $j!=m$, a sample of key $j$ has its baseline transcript unless it changes a row on that key's baseline query path. The probability of this exceptional event, without conditioning on the key, is at most $t delta$ by the first differing answer. Thus the baseline record of $m$ scores at least the mass of $j$ minus $t delta$. This bounds the mass of $j$ by $1/2+t delta$.

To bound the mass of $m$, choose a uniform free row outside its baseline path and set that row to the answer decoded from $m$. Its transcript is unchanged but it cannot still be minimum. Play the new minimum's record. This distribution is feasible, since only the chosen row can differ from baseline and there are at least $1/delta$ choices. It always beats the baseline record of $m$, which accounts for all but at most $t delta$ of that key's mass. So every key has mass below $0.51$.

*Finding a strong record.* Two independent samples conflict with probability at most $2t delta$: a changed row of one must be queried by the other. Three independent samples therefore fail joint compatibility with probability at most $6t delta$. For a compatible triple, sum over its three positions the product of that position's scores against the other two. The sum is one, including a two-way tie, except when all keys coincide, in which case it is $3/4$. The probability of three equal keys is at most $0.51^2$, by summing cubes of key masses. Independence conditional on the first record gives
$ 3 bb(E)[p(v)^2] >= 1-6t delta-0.51^2/4 > 0.93. $
There must be a record $v$ with $p(v)>0.58$ and conflict probability below $0.01$. Otherwise, outside a set of mass at most $200t delta$ by Markov's inequality, $p(v)^2<=0.58p(v)$, contradicting the second moment bound.

*Forcing a query.* Freeze $Q(v) union H$ to the answers of $v$ on its path and to baseline elsewhere. In any future completion let $w$ be the minimum's record, still using the old free set to define $Q$ and $A$. If $Q(w)$ misses $A(v)$ then $A(w)$ misses $H$, so $p(w)<=1/2$. Yet $w$ is compatible with $v$ and is no later. A fresh sample $r$ conflicts with $w$ with probability at most $2t delta$: changes of $r$ hit $Q(w)$ with probability at most $t delta$, and every change of $w$ lies outside $H$. Except for these conflicts and those with $v$, transitivity on the common completion gives $w$ at least the score of $v$ against $r$. Consequently
$ p(w) >= p(v)-0.01-2t delta > 1/2, $
a contradiction. Every future minimum must query a row in $A(v)$.

Repeat at most $t+1$ times. Each step freezes at most $t+t/delta$ rows and the forced sets are disjoint because each uses only previously free rows. If $2^n >= t(t+t/delta)+t+1/delta$, all $t+1$ steps are possible, forcing more than $t$ queries in the final minimum's transcript. This proves the asserted bound. #h(1fr) $square$

The proof uses neither a bound on computation between queries nor a common order on incompatible transcripts. It does require a fixed set of contenders. Oracle-dependent validity is allowed if invalid keys can be placed last using the same separate-query model.

= A local answer need not identify a minimum

Here is a different limitation. Even deciding whether a designated record has an earlier rival can be NP-hard when the answer in that record is publicly known to be missing. Use $e_i=i^n$ for $i=0,1$ and $g(x)=x b(x)$ with $b(e_i)=i$. Then $B(x)=(e_(b(x)),x)$, both constant labels expand to themselves on both branches, and $D(a)=e_(1-b(a))$. The last identity follows at the first left turn, or directly for the all-right address.

For a circuit $F$ on $n-4$ bits set $b(001 u 1)=F(u)$, mark $a_*=0 1^(n-1)$ by setting its bit to one, and set all other bits to zero except $b(e_1)=1$. Take $n>=5$. For each marked address $a$ beginning with zero consider $mg(n-1,sp(a),0,e_0,1)$. Its stack carries $e_1$ at every right turn: the initial zero leads to $e_1$. Its history has label $e_1$ everywhere before $a$, and $e_0$ at $a$. Its answer $e_0 1$ is missing regardless of $F$.

At the first such mark the entire history is blue. There is no earlier divergence that improves it: blue leaves are unique and a blue parent extending given children is unique because the right child equals the parent. A proper truncation loses to the next blue token. No extension is possible because the pair $(e_1,e_0)$ cannot be children of a common parent. Any record for the identical history must be a merge at that last leaf: a push has a zero last turn. A positive $t$ would insert zero at the front of the sibling, since the current prefix must be $e_0$. Hence identical histories have the same stage and answer. To remove any tie in the decision problem, give the designated sentinel record for $a_*$ priority among equal scores, an efficient tie rule not affecting descent.

If $F$ is unsatisfiable the sentinel is therefore least. Otherwise the first earlier mark gives a smaller key, by a blue rather than red token. Moreover any winning rival reveals a satisfying address: its first improvement over the sentinel must occur at a red leaf of the latter, including a marker just before such a leaf. The comparison algorithm locates this position.

*Corollary 6.* For the original binary tie rule of Theorem 1, a uniform polynomial-time algorithm finding the least key from every circuit description of $g$ exists if and only if P equals NP.

*Proof.* Even without the sentinel tie preference, every least key has the history ending at the first mark, by the same argument. Read its address from the stack and test whether it is the sentinel. This decides CircuitSAT. Conversely, whether a prefix extends to a least key can be expressed by existentially choosing its completion and universally checking that no key beats it. The predicate inside these quantifiers is polynomial-time. If P equals NP, first the inner universal test and then the outer existence test are in P. Choose the key one bit at a time. #h(1fr) $square$

The first mark changes the location of the minimum without changing its answer field. Thus a check of the decoded string alone cannot certify minimality.

= Formal verification

In Lean, `HistoryOrder` and `Records` establish the diagonal improvement, recovery of ready records and the two completed transitions. `LinearAvoid` proves injective descent, exclusion from the range at a minimum and the finite fiber bound. `BinaryKeys` proves existence of a minimum with a missing answer for binary labels and embeds valid records into a packet type of explicitly computed cardinality. The descent proof works for any head codec with the stated round trip. `ProbeBound` proves Proposition 3 from transcript stability and the initial-segment guarantee. For a formalization using explicit left-sibling labels see CSLib Frontier [6].

= References
#let refitem(i, authors, title, info, url) = block(below: 0.5em, above: 0.5em)[\[#i\] #authors, #link(url)[#emph(title)]. #info]
#refitem(1, "O. Korten and T. Pitassi", "Strong vs. Weak Range Avoidance and the Linear Ordering Principle", "ECCC TR24-076, 2024, especially Lemmas 11–12.", "https://eccc.weizmann.ac.il/report/2024/076/")
#refitem(2, "Z. Li", "Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", "arXiv:2310.17762, 2023.", "https://arxiv.org/abs/2310.17762")
#refitem(3, "L. Chen, S. Hirahara, Z. Li and H. Ren", "Symmetric Exponential Time Requires Near-Maximum Circuit Size", "Journal draft, 2025.", "https://hanlin-ren.github.io/files/pdf/CHLR_S2E_journal.pdf")
#refitem(4, "J. Paris, A. Wilkie and A. Woods", "Provability of the pigeonhole principle and the existence of infinitely many primes", "Journal of Symbolic Logic 53, 1988.", "https://doi.org/10.2307/2274618")
#refitem(5, "J. Li and T. Yang", "Generalized Range Avoidance, Collision Avoidance, and Reductions", "arXiv:2612.15900, 2026.", "https://arxiv.org/abs/2612.15900")
#refitem(6, "CSLib Frontier", "HistreeOrder", "Lean library, with the Histree description in the imported S2P module.", "https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Classes/L2P/HistreeOrder.html")
