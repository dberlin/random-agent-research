#set document(title: "Exact decision trees from weighted literal covers with leakage")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 1): it => { counter(math.equation).update(0); it }
#set math.equation(supplement: none)
#set math.equation(numbering: n => { let h = counter(heading).get().first(); "(" + str(h) + "." + str(n) + ")" })
#let prob = math.op("Pr")
#let avg = $bb(E)$
#let dnf = math.op("dnf")

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Exact decision trees from weighted literal covers \
with leakage]

24 December 2026]

*Abstract.* Suppose weighted conjunctions of literals give the right answer weight at least one and each wrong answer weight at most one half at every input. From total weight $A$ we obtain an exact bit tree with logarithmic leaf count $O(log^3(2+A))$, independent of the number of variables and answers. The exponent drops to two for monochromatic covers. The key is to find a monochromatic subcube of low surprisal under a product law chosen from the current costs of the two answers to each query. This gives a cubic bound in the logarithm of the expected number of leaves of a randomized tree, including search with a fixed canonical answer. We also obtain randomized parity and public-coin XOR simulations with cost linear in the logarithm of the constructed tree size.

= From a list of votes to one tree

A distribution on decision trees supplies a list of labelled subcubes: each reachable leaf contributes its path conjunction with the probability of its tree. To recover a single exact tree, we will discard the grouping of these conjunctions into partitions. In fact we need neither a fixed total vote at each input nor a bound on the sum of the incorrect votes.

Let $f:{0,1}^n -> Gamma$ be total, $n>=0$, with $Gamma$ finite. A term $T$ prescribes values on a subset of the bits. Identify it with the subcube satisfying these literals. Two terms _conflict_ if they prescribe opposite values on some bit; otherwise they are compatible. A finite list of occurrences carries labels $lambda_T in Gamma$ and weights $w_T>=0$. Write
$ A=sum_T w_T, quad W_d(x)=sum_(T: x in T, lambda_T=d) w_T. $
For $0<=rho<=1/2$ assume at every input that
$ W_(f(x))(x)>=1, quad W_d(x)<=rho quad (d!=f(x)). $ <votes>
Thus $A>=1$. For example, one may add a whole-cube term of weight $rho$ for each of arbitrarily many unused labels to a monochromatic cover. The resulting total incorrect weight can be large. Grouping the labels by an output bit need not preserve the gap in @votes.

All logarithms are binary except $ln$. Put $L=log(2+A)$, $u=log(4A)$ and
$ k=cases(1 & rho=0, ceil(ln(24A)/ln(1/(4rho))) & 0<rho<=1/16, ceil(12 ln(24A)) & 1/16<rho<=1/2). $

*Theorem 1 (exact simulation).* Let $r$ be the number of relevant bits of $f$, and put
$ D=16 k u, quad B=1+floor((log A)/(1/4-log(17/16))). $
There is a deterministic decision tree asking individual bits and computing $f$ exactly, with number of leaves $M$ satisfying
$ M<=A^D [(r+1)(17/16)^D]^B, quad log M<=95 k L^2. $ <size>
In particular $log M=O(L^3)$ always, and more precisely
$ log M=O(L^2+L^3/log(1/rho)), $
where the second summand is zero at $rho=0$.

The construction is nonuniform. Its resource is the number of leaves, not the maximum or average number of queries. A certificate may specify many bits. We charge it for the score lost on its prescribed answers, and test it only up to the first mismatch. The proof needs a choice of certificate adapted to the scores, even though the cover inequalities themselves refer only to the original weights.

= A pure certificate under any product law

At a restriction delete inconsistent terms and erase the fixed literals of every survivor. Keep each occurrence's identity and weight. The hit list at each extension is unchanged, so @votes still holds and the remaining weight is at most $A$. A _pure certificate_ of color $c$ is a consistent term on the free bits forcing $f=c$ on the entire indicated subcube of the restriction.

*Lemma 2 (biased purification).* At any nonconstant restriction, for any product law $mu=product_i mu_i$ on its free bits, there exists a pure certificate $C$ with
$ s_mu(C):=sum_((i=b) in C) -log mu_i(b)=-log mu(C)<=k u. $ <cost>
Here $-log 0=+infinity$. Purity includes points outside the support of $mu$.

*Proof.* Terms with $mu(T)<1/(4A)$ contribute in expectation at most $sum_T w_T/(4A)<=1/4$ hit weight. The remaining terms therefore contribute expected _correct_ hit weight at least $3/4$. Choose a support point $z$ where the latter weight $H$ is at least $3/4$. Set $c=f(z)$ and let $P$ sample these remaining correct hits at $z$ proportionally to their weights. Each draw costs at most $u$. If $rho=0$, any positive-weight draw is pure by @votes.

Now let $rho>0$. The intersection of $k$ independent draws contains $z$ and costs at most $k u$, since repeated literals need be paid for only once. We show that some such intersection excludes every other color.

Write $z^S$ for the point obtained by flipping the bits in $S$. Fix any inclusion-minimal $S$ with $f(z^S)!=c$. Set $y=z^S$, $d=f(y)$, and let $Q$ sample _all_ correct hits at $y$ with probabilities $w_U/W_d(y)$. A draw $T$ from $P$ avoiding $S$ also hits $y$, so its probability of avoiding $S$ is at most $rho/H<=4rho/3$. For each $i in S$, minimality gives $f(z^(S without {i}))=c$. Every $Q$-draw omitting $i$ hits this point with label $d$, so its probability of omitting $i$ is at most $rho/W_d(y)<=rho$. If $T$ touches $S$, choose the first touched bit there. An independent $Q$-draw fixing this bit conflicts with $T$. Thus
$ prob_(P,Q)("conflict") >= (1-4rho/3)(1-rho)>=1/6, quad prob_(P,Q)("compatible")<=7rho/3. $

For _every_ surviving occurrence $U$ of color other than $c$, set $h(U)=prob_(T tilde P)(T " conflicts with " U)$. Mark occurrences by the following rule, which does not depend on $S$.

+ For $0<rho<=1/16$, mark if $1-h(U)<=4rho$. The quantity on the left is compatibility with $U$, not avoidance of $S$. Since $avg_Q [1-h]<=7rho/3$, unmarked $Q$-mass is at most $7/12$.
+ For $1/16<rho<=1/2$, mark if $h(U)>=1/12$. If $q$ is the marked $Q$-mass, then $1/6<=avg_Q h<=q+(1-q)/12$, so $q>=1/11$.

In either case at least $1/12$ original weight of marked correct hits passes through each such $y$. Let $Z$ count the total original weight of marked occurrences compatible with all $k$ draws. Independence gives
$ avg Z=sum_(U " marked") w_U (1-h(U))^k <= cases(A(4rho)^k & rho<=1/16, A(11/12)^k & rho>1/16) <=1/24, $
using $11/12<=exp(-1/12)$ in the second case. Fix draws with $Z<1/12$. If their intersection contained a point $x$ of another color, take a minimal differing-color flip set $S$ inside the coordinates where $x$ and $z$ differ. No draw fixes any of these coordinates. Hence $z^S$ also belongs to the intersection, making all its marked correct hits compatible with all draws, a contradiction. This single weight estimate excludes every minimal change, regardless of its probability. #h(1fr) $square$

Under the uniform law the cost is the number of literals. For a biased law many likely literals may have small total cost. It is the latter guarantee that will pay for the tree.

= Constructing and counting the tree

*Relevant bits.* For each relevant $i$ choose an edge $x,y$ of different colors differing only at $i$. Correct hits at $x$ omitting $i$ hit $y$ with a wrong label, so correct hits fixing $i$ weigh at least $1-rho$. The same holds at $y$. Pair an occurrence from the first set with one from the second. Their labels distinguish the sides, and the pair conflicts exactly at $i$. Thus no unordered pair is charged twice, even across different chosen edges. In any ordering of occurrences,
$ r(1-rho)^2<=sum_(T<U) w_T w_U<=A^2/2, quad r<=2A^2. $
Fix all irrelevant bits arbitrarily at the root. Flipping them one at a time preserves the output, so a tree for this slice computes $f$ on the full cube simply by ignoring these bits. A constant function needs one leaf.

*Scores and operations.* Initially give each surviving term score $w_T$. Along a path a score may double or be deleted, never decrease while live. Its sum with all other live scores is denoted by $V$. Even at a terminal $V>=1$, by considering the correct hits of any extension. Stop at a constant restriction. Otherwise let $p_i(b)$ be the fraction of $V$ prescribing $i=1-b$, the fraction lost on answer $b$ to free bit $i$. Put
$ Z_i=2^(-D p_i(0))+2^(-D p_i(1)). $

*Split.* If some $Z_i<=1$, query this bit, deleting incompatible terms on each branch. The two exit sums satisfy
$ sum_(b=0)^1 V_b^D=V^D sum_(b=0)^1 (1-p_i(b))^D <=V^D Z_i<=V^D $
since $1-p<=exp(-p)<=2^(-p)$ for $0<=p<=1$.

*Certificate test.* Otherwise _all_ $Z_i>1$. Choose independent marginals $mu_i(b)=2^(-D p_i(b))/Z_i$. Then $-log mu_i(b)>=D p_i(b)$. Lemma 2 applied to the original surviving weights gives a pure certificate $C$ of some color $c$ with
$ sum_((i=b) in C) p_i(b)<=s_mu(C)/D<=1/16. $
Before asking any question, double once each live score of a term with label different from $c$ that conflicts with $C$. By the union bound the total increase is at most $V/16$. Test the distinct literals in a fixed order until the first mismatch or a full match, deleting incompatible terms after each actual answer. A full match terminates with color $c$. At a mismatch continue with only the tested prefix fixed. If there are $m$ literals this gives $m+1<=r+1$ exits, each with score sum at most $17V/16$.

Every exit is feasible, and each operation fixes at least one free bit on every exit since a nonconstant restriction admits no empty certificate. Fixing choices at each node therefore gives a finite exact tree. We count operations at their boundaries, treating a certificate chain as one operation whose exits include its matching leaf. No actual leaves are lost in this accounting.

*Bounding the number of tests.* Consider a nonconstant boundary after $j$ certificate tests. Choose two extensions there of different colors. Assign each previous test to an extension whose color differs from its certificate color. Some fixed extension $y$ receives at least $j/2$ tests. Let $d=f(y)$, $H=W_d(y)>=1$, and use the fixed law $w_T/H$ on the correct hits at $y$. These hits have survived the entire path.

For any assigned test overwrite in $y$ every bit of the earlier certificate $C$ with its prescribed value. This preserves the pins just _before_ that test, when all those bits were free. It need not preserve the mismatch or later pins. The resulting point has color $c!=d$. Every correct hit at $y$ compatible with $C$ still hits the overwritten point, so together these hits weigh at most $rho$. At least $1-rho/H>=1/2$ of the fixed law was therefore doubled. A hit conflicting only with an unqueried suffix literal is included because doubling preceded the test.

Let $N_T$ be the total number of doublings of a correct hit at $y$. Linearity gives $avg N_T>=j/4$. Convexity now yields
$ 2^(j/4)<=avg 2^(N_T)=1/H sum_(T: y in T, lambda_T=d) w_T 2^(N_T)<=V/H<=V<=A(17/16)^j. $
Here splits cannot increase the sum, and only tests can increase it. Since $log(17/16)<1/8$ by $ln(1+t)<=t$ and $ln 2>1/2$, taking logs gives $j<=B-1$. A terminal can be one more test beyond a nonconstant boundary; this accounts for the extra one in $B$.

*Counting leaves.* Set $F=(r+1)(17/16)^D$. At every boundary, including terminals, assign potential $V^D F^(-j)$. At a split the sum of exit potentials is at most the incoming potential. At a test it is at most
$ (r+1)(17V/16)^D F^(-(j+1))=V^D F^(-j). $
Summing to the terminals gives at most $A^D$, and each leaf contributes at least $F^(-B)$. This proves the first inequality of @size.

Since $4A<=(A+2)^2$ and $r+1<=2A^2+1<=(A+2)^3$, we have $D<=32k L$, $B<=1+8L<=9L$ and
$ log M<=32k L^2+9L(3L+4k L)<=95k L^2. $
Finally $24A<=(A+2)^4$. For $0<rho<=1/16$ we have $log(1/(4rho))>=log(1/rho)/2$, giving $k<=1+8L/log(1/rho)$. Otherwise for positive leakage $k<=1+48L ln 2$ and $1<=log(1/rho)<4$. Thus $k<=49L$ throughout, and $k<=1+192L/log(1/rho)$ with the stated zero convention. This proves Theorem 1.

= Expected size and canonical search

*Theorem 3.* Let $R subset.eq {0,1}^n times Gamma$ be a total search relation and fix a selector $f$ with $(x,f(x)) in R$ for every $x$. Suppose one input-independent distribution on deterministic bit trees has expected total leaf count at most $s$ and returns $f(x)$ with probability at least $2/3$ for every $x$. Then one exact bit tree for this same $f$ has
$ log M<=4655 log^3(2+3s/2)<=37240 log^3(2+s). $

*Proof.* Each reachable leaf prescribes a consistent path conjunction, with repeated literals erased. Ignore unreachable leaves and outputs outside $Gamma$. For each of at most $|Gamma| 3^n$ labelled subcubes assign weight $3/2$ times its expected multiplicity among retained leaves. This is a finite list even without a finite support bound on the distribution, and $A<=3s/2$. Before filtering outputs, precisely one reachable leaf contains any given $x$. Hence for $d in Gamma$,
$ W_d(x)=3/2 prob["tree"(x)=d]. $
Correct mass is at least one, while each wrong mass is at most $1/2$. Apply Theorem 1 with $k<=49L$ and use $2+3s/2<=(2+s)^2$. #h(1fr) $square$

The expectation is over the size of the _whole_ sampled tree, not the length of the path followed by an input. The Boolean case takes $R$ to be the graph of a Boolean function. If $M_R$ is the least leaf count for any deterministic solver of $R$, then $M_R<=M$. Consequently
$ log M_R>=t>=0 quad ==> quad log(2+s)>=(t/37240)^(1/3). $
In particular a family with deterministic size $2^(Omega(n))$ requires expected canonical size $2^(Omega(n^(1/3)))$. This implication assumes the deterministic lower bound. Success with an arbitrary valid answer does not imply concentration on a selector: a fair choice between two universally valid answers succeeds surely but gives neither probability $2/3$.

= Locating a leaf by randomized parities

*Theorem 4.* Under @votes, randomized parity query depth for $f$ is at most $140 log M<=13300 k L^2$, and public-coin communication for $f(x xor y)$ with both parties learning the answer is at most $280 log M<=26600 k L^2$ bits, for the tree of Theorem 1. Both errors are at most $1/6$ on every input.

*Proof.* The construction queries only free bits. On the full cube, root pins on irrelevant bits are not path literals. Thus reaching any node is equivalent to satisfying its path conjunction, and the leaves partition the cube. For an arbitrary exact bit tree one can first contract any query fixed by its path to its forced child, without increasing size.

For $M=1$ return the label locally. Otherwise fix an input and denote its unknown true leaf by $ell_*$. Give every leaf initial weight one, independently of the cover. At each round let $W$ be total leaf weight and test membership in a subtree chosen as follows, with deterministic tie breaking.

+ If a leaf has weight greater than $W/3$, test that leaf.
+ Otherwise descend from the root while a child weighs more than $2W/3$, taking that child. The final node still weighs more than $2W/3$ and cannot be a leaf. Its heavier child weighs more than $W/3$ and at most $2W/3$. Test that child.

For a path prescribing vector $b$ on bits $I$, compare $v dot x_I$ and $v dot b$ modulo two for five fresh independent uniform binary vectors $v$ on $I$. Accept only if all agree. The zero vector is allowed. Members always pass; for nonmembers, toggling a coefficient at a differing bit pairs equal and unequal outcomes. Thus even conditional on the entire past the error probability $q$ is at most $1/32$.

Halve the weight of every leaf whose predicted membership disagrees with the reply. Let $R$ now denote the ratio of all false leaf weight to true leaf weight, counting even distinct leaves of the same label as false. Let $a$ be the fraction of _false_ weight on the opposite side of the test from $ell_*$. For a balanced test that side weighs at least $W/3$ and is entirely false. Testing a heavy false leaf also gives this bound, and testing the true leaf gives $a=1$. Thus $a>=1/3$.

A correct reply gives $R'=R(1-a/2)$. An error halves the true weight and the same-side false weight, giving $R'=R(1+a)$. Hence
$ avg[R' mid "past"]=R(1-a/2+3a q/2)<=R(1-29a/64)<=163/192 R. $
Starting at $R_0=M-1$, take $T=ceil((192/29) ln(6(M-1)))$ rounds. Then $avg R_T<=(M-1)exp(-29T/192)<=1/6$. Return the label of a maximum-weight leaf. Choosing any false leaf requires $R_T>=1$, of probability at most $1/6$. Since $ln(6(M-1))<=4 log M$ and $log M>=1$, we have $T<=28 log M$, costing at most $5T$ parity queries.

On input $x xor y$, use public coins for the vectors. For each parity both parties send their local parity bit, so both recover the comparison and perform identical updates. They know the final label without sending it. This costs at most $10T$ bits. #h(1fr) $square$

The simulation uses the literal paths, not a rank bound. It gives neither a deterministic parity depth estimate of this order nor a logarithmic ordinary bit depth bound.

= Why the whole cube matters

A tree that sees only the outputs of majority gates can face a very different problem from a tree that sees their inputs. The following example uses the _entire_ image of the gates, not a selected subset.

*Theorem 5.* For every integer $n>=1$ there are $M=16n$ majority gates on a header bit $h$ and $n$ data bits. Each gate takes five copies of $h$ and ten signed data literals, allowing repetitions. On the image of this map, $h$ is a function of the output vector. It has a literal cover of weight $8/3$ with leakage at most $1/3$. Yet with $k=floor(n/2^26)$, every exact tree querying output coordinates asks at least $k+1$ distinct questions on every promised input and reaches at least $2^(k+1)$ different leaves.

*Proof.* First choose the ten data addresses per gate, independently and uniformly with replacement. We want every set of $s<=k$ gates to use at least $8s$ different addresses. For $1<=s<=k$, failure implies that all its addresses lie in some set of size $8s$. The probability of any such failure at size $s$ is at most
$ binom(16n,s) binom(n,8s) (8s/n)^(10s)
  <= (48 dot 3^8 dot 8^2 dot s/n)^s <= 2^(-s). $
Here $binom(a,b)<=(3a/b)^b$ for $b>=1$. The finite sum is strictly less than one. Fix successful addresses.

Give each of any $s<=k$ chosen gates eight copies in a bipartite graph, each adjacent to all the data addresses of that gate. Any collection of copies from $t$ gates has at most $8t$ members and at least $8t$ neighbors. Hall's theorem gives eight distinct addresses per gate, all disjoint across gates. For _any_ signs and either header, prescribe arbitrary outputs on the chosen gates by making the eight matched literals at each gate equal its prescribed bit. Even if all seven remaining votes disagree, the prescription holds.

Now sign every data pin by an independent fair bit. For fixed raw input, even repeated addresses give independent signed votes. An error requires at most two of the ten to agree with the header. Thus its probability is $(1+10+45)/1024$. If $E$ counts erroneous gates, independence across gates gives $avg 2^E=(1080/1024)^(16n)$. Summing over all raw inputs gives
$ 2^(n+1) (1080/1024)^(16n) <= (4(1080/1024)^16)^n < 2^(4n). $
Some single signing therefore has fewer than $4n$ errors on every input. In particular the majority of the outputs recovers the header. For each coordinate and each bit, give the literal asserting that bit weight $4/(3M)$ and have it vote for that bit. Correct weight is at least one and incorrect weight at most one third.

Every prescription on at most $k$ coordinates has both labels, so no reached leaf can stop there. Ignore repeated questions by following their forced answers. Through the first $k$ distinct queries both branches are feasible. At each resulting prefix both labels still occur, requiring at least two reached leaves below it. This counts no unreachable leaf. #h(1fr) $square$

A raw-input tree simply reads the header. The obstruction concerns precisely the promise on the observed outputs: overwriting a coordinate need not stay in that promise.

= Lean formalization

`Assembly.lean` proves Theorems 1 and 3 from the cover and the distribution, respectively. The formal construction uses a shorter certificate operation: charge conflicts with the entire certificate, then query just one of its free literals and recurse on either answer. At a nonconstant node the certificate is nonempty. The two exits each satisfy the same score bound. The overwrite argument uses only the pins before the charge, so it still counts conflicts with unqueried literals. This proves the first bound of @size even with $r+1$ replaced by two for nonconstant functions.

`exactTree` gives both bounds of @size, `exactTreeRates` and `pureTree` give the leakage and pure estimates, and `expectedSearchWithFailures` preserves the designated selector with the two explicit constants. It relabels any invalid outputs before forming the cover; this preserves the leaf count and every correct run.

`Locate.simulate` and `Locate.cover_simulation` in `Simulation.lean` prove Theorem 4, with a common finite random tape for the two simulations. The formal construction keeps even unreachable leaves. A path is a set of literals: if both prescriptions for a bit occur, their parity coefficients are sampled independently, so a mismatch still makes the five-bit syndrome uniform. A round of `Search` asks five parities. A round of `Exchange` sends two five-bit messages computed locally and branches on their public values. `Search.public_run` proves agreement on every tape, not just in distribution.

`Promise.majority_obstruction` in `Expansion.lean` proves Theorem 5. It combines the finite neighborhood count with `MajorityImage.lean` (simultaneous prescriptions), `SignChoice.lean` (one signing for every input) and `Promise.lean` (literal weights, distinct queries and reached leaves). The proof checks that majority decodes the header and constructs an exact tree before bounding all such trees from below.

= The pure limit and comparisons

For $rho=0$ each positive-weight term is monochromatic. In particular, a two-sided monochromatic cover by $N$ terms with unit weights gives $log M<=95 log^2(2+N)$, without requiring a partition. For Boolean $f$ the minimum such $N$ is $dnf(f)+dnf(not f)$, where $dnf$ counts terms in a smallest DNF: each color class of the cover represents precisely its corresponding indicator, and conversely the two DNFs give a cover.

Jukna, Razborov, Savický and Wegener \[1, Theorem 2.4\] give an iterated NAND family with $log N=O(sqrt(n))$ but logarithmic deterministic size $Omega(n)$. Thus the quadratic exponent for integral pure covers is sharp. The Ehrenfeucht–Haussler estimate as reported in \[1, pp. 2–3\] has an additional factor $log n$ in the logarithmic size bound. Under a leaf-count convention, the literal display $"DSize"=O("Cov"^2 log n)$ in \[4, Theorem 22\] cannot apply with $"Cov"$ the monochromatic cover count: on this family it would give logarithmic size $O(sqrt(n)+log log n)$. We do not use that display. The pure example does not establish optimality of the cubic exponent at fixed positive leakage.

For Boolean randomized tree size $s_0$, Chattopadhyay et al. \[2, Theorem 1.1\] bound logarithmic deterministic size by $O(log^4(s_0) log^3 n)$. See also their discussion of minimal sensitive blocks, boosting and balancing trees by conjunction queries. In Lemma 2 we bound the surviving weight of a single marked family rather than counting possible minimal blocks. In Section 3 the product law depends on both deletion fractions at each bit. This allows the split estimate and the first-mismatch count to use the same power $D$.

For canonical search with $m$ possible outputs, Chattopadhyay, Dahiya and Mahajan \[3, Theorem 4.3; journal Theorem 5.3\] give the comparison with logarithmic size bound $O(log^4(s_0) log^3 n min(log m,log s_0))$, where $s_0$ bounds the size of every tree in the support in the conference formulation. Theorem 3 instead uses the third power of the logarithm of expected size with neither dimension factor. The fixed-selector distinction is essential: \[3, conference Theorem 4.6\] separates randomized and pseudodeterministic sizes for approximate Hamming weight. These comparisons concern size, not the separate depth simulations.

#heading(numbering: none)[References]

\[1\] S. Jukna, A. A. Razborov, P. Savický and I. Wegener. #link("https://web.vu.lt/mif/s.jukna/ftp/dt.pdf")[_On P versus NP $inter$ co-NP for decision trees and read-once branching programs._]

\[2\] A. Chattopadhyay, Y. Dahiya, N. S. Mande, J. Radhakrishnan and S. Sanyal. #link("https://doi.org/10.1145/3564246.3585199")[_Randomized versus Deterministic Decision Tree Size._] STOC, 2023.

\[3\] A. Chattopadhyay, Y. Dahiya and M. Mahajan. #link("https://doi.org/10.4230/LIPIcs.MFCS.2023.34")[_Query Complexity of Search Problems._] MFCS, LIPIcs 272, article 34, 2023. #link("https://doi.org/10.1007/s00037-025-00266-7")[Journal version], 2025.

\[4\] Chakraborty and Gál. #link("https://doi.org/10.4230/LIPIcs.MFCS.2026.61")[_Nearly Tight Bounds on the Block Number of Boolean Functions in Terms of Sensitivity._] MFCS, LIPIcs 386, article 61, 2026.
