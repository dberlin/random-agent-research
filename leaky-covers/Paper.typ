#set document(title: "Exact decision trees from weighted literal covers with leakage", author: "Daniel Berlin")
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

Daniel Berlin \ 26 December 2026]

*Abstract.* Suppose weighted conjunctions of literals give the right answer weight at least one and each wrong answer weight at most one half at every input. From total weight $A$ we obtain an exact bit tree with logarithmic leaf count $O(log^3(2+A))$, independent of the number of variables and answers. The exponent drops to two for monochromatic covers. The key is to find a monochromatic subcube of low surprisal under a product law chosen from the current costs of the two answers to each query. This gives a cubic bound in the logarithm of the expected number of leaves of a randomized tree, including search with a fixed canonical answer. We also obtain randomized parity and public-coin XOR simulations with cost linear in the logarithm of the constructed tree size.#footnote[Theorems 1 and 3 are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/leaky-covers")[github.com/dberlin/random-agent-research/tree/main/leaky-covers].]

For intersections of halfspaces we obtain a different conclusion. One common erasure preserves most inputs even when every outer assignment uses a different hidden vote list. We can find a single approximating table without those lists. When the lists are printed we can instead certify intervals. A single sample works for every cut in the menu. Weighting by observed column purity reduces the limiting loss to $8/7$ times mean ambiguity.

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

= A common erasure for halfspace votes

Theorem 1 counts leaves on the entire cube. Here we ask for one set of coordinates to omit, allowing a small error. The sets receiving votes can be much more general than subcubes. We keep the pointwise requirements on the correct and incorrect weights.

Let $N$ be a power of two and $C>=1$ a fixed integer. On $N$ fair bits take an intersection $T$ of at most $K<=N^C$ affine halfspaces, $K>=1$. Write $T^(-D)$ for the inputs whose entire column of completions on $D$ belongs to $T$. Write $I_i(T)$ for the probability that flipping bit $i$ changes membership.

*Theorem 6 (one menu for all intersections).* For fixed rational $0<eta<1/4$ there is a rational $beta>0$ such that for all large $N$ and each integer $1<=q<=N^beta$ we can list, in polynomial time, a nonempty multiset of $q$-subsets $D$ with
$ avg_D prob_x [x in T without T^(-D)] <= b_N = O_(C,eta)(N^(-1/2+eta)). $
The list is independent of the halfspaces. It allows $q=ceil((log_2 N)^2)$.

*Proof.* We use the surface estimate of #link("https://arxiv.org/html/1309.2987v3#S2")[Kane, Proposition 3]. Here is the argument for the constant we use. Add the complemented halfspaces to a union one at a time. Let $J$ mark the points newly added at a step. Orient each coordinate toward acceptance by the new test. On an oriented edge the change in absolute difference of the union indicator is at most $J("high")-J("low")$: if a point is added the new high endpoint is one, and the old signed difference was at most its absolute difference. Thus the influence increment is at most twice the expectation of $J$ times the sum of the oriented fair signs. If $p=avg J>0$, the conditional mean of this sum on $J$ is at most $N t/2+ln(1/p)/t$ for $t>0$, by exponential Markov's moment bound $cosh t<=exp(t^2/2)$ and Jensen. Optimize in $t$, using a limit for $p=1$. By Cauchy and the entropy of the disjoint increments and the leftover,
$ sum_i I_i(T) <= 2 sqrt(2N ln(2K)) =: B. $

Put $a=eta/2$, $H=floor(N^(1-a))$, choose an integer $h>=1$ with $(h+1)a/2>C+2$, and take $beta=a/(2(h+1))$. Evaluate each polynomial of degree at most $h$ over $bb(F)_N$ on the same $q$ distinct sites. Discard collisions within a tuple, forgetting order but keeping one occurrence per surviving coefficient list. Trial division to find an irreducible polynomial of degree $log_2 N$ and enumeration of $N^(h+1)$ lists cost polynomial time. Before filtering, up to $h+1$ evaluations are independent uniform by interpolation. At most $binom(q,2)/N=o(1)$ of the lists are rejected. Translation gives each site marginal $q/N$ after filtering.

Mark the largest $H$ absolute coefficients in each inequality, breaking ties by index. The probability some inequality has more than $h$ marked sites in the cut is at most
$ 2K binom(q,h+1) (H/N)^(h+1) <= 2N^(-2). $
For inequality $i$ let $v_i$ be the largest unmarked absolute weight. Form $T_j$ by increasing each right side by $j v_i$, for $0<=j<=q$, using tests of the form $w dot x>=t$. On $T_j without T_(j+1)$ some inequality has slack less than $v_i$ and $v_i>0$. Except on a set of measure at most $K exp(-H/8)$, every such inequality has at least $H/4$ favorable marked bits, by the fair binomial tail. Flipping any of those bits exits $T_j$. Applying the surface bound to each tightened intersection gives
$ prob[T without T_q] <= q(4B/H+K exp(-H/8)). $

On a remaining cut, suppose some completion violates an inequality. Flip first the subset $R$ of changed marked sites of that inequality. If this exits $T$, an edge on the fixed ordered path for $R$ crosses its boundary. Otherwise the resulting input lies in $T without T_q$, since the unmarked changes cost at most $q v_i$. For fixed $R$ each point on the path is fair. Union over subsets of size at most $h$, not over the choice of failed inequality. With $L_h=sum_(j=0)^h binom(q,j)$ the expected loss is at most
$ 2N^(-2)+L_h (q B/N+q(4B/H+K exp(-H/8))). $ <erosion>
Indeed the average sum of influences on $D$ is at most $q B/N$. Since $q L_h=O_h(N^(a/2))$ and $3a/2<eta$, this proves the result.

= Finding a table without finding the votes

Let $F$ be a polynomial-time Boolean function on $n$ bits. Fix a pool of $N<=n$ of these bits as above; write $z$ for the other bits. For each $z$ suppose there is a finite list of labelled intersections as in Theorem 6 with nonnegative weights of sum $A_z$. On every pool input the correct label has weight at least one and the other at most $1/2$. These lists must be fixed before the cut. Set
$ e = avg_z min(1,2 b_N A_z), $
charging one on outer assignments without a list. Here $b_N$ is any valid common bound on the mean erosion.

*Theorem 7 (hidden votes).* In deterministic time $2^(n-q) "poly"(n)$ one can print one cut and a Boolean table on its exterior whose lift has disagreement at most $2e$ with $F$. Neither the lists nor $e$ are needed. With polynomial-time lists of polynomial-bit rational data one can instead print sound intervals of mean width at most $e$.

*Proof.* On each column count only votes containing the whole column. A label of surviving weight strictly above $1/2$ is correct throughout. At an uncertified point at least half a unit of correct weight was lost. Thus the uncertified probability is at most twice the sum of the weights times the corresponding erosion probabilities. Averaging first on the menu and then over $z$ gives the bound $e$. A printed test is robust exactly when its pinned contribution plus $sum_(i in D) min(0,w_i)$ reaches its threshold. Print the certified singleton or $[0,1]$, then select the first cut minimizing the integer number of flags. A flag need not indicate a nonconstant column.

Without lists take $P_D$ to evaluate $F$ at zero on $D$. Mean lifted disagreement with $F$ is at most $e$. Select a candidate minimizing its mean disagreement with the other candidates, retaining repeated occurrences. The following argument works for any alphabet. Represent each label by its unit basis vector divided by $sqrt(2)$ and use uniform input measure, so squared distance is disagreement. Let $mu$ be the mean candidate and $V$ the mean squared distance to $mu$. The score of $P$ is $V+norm(P-mu)^2$. Every minimizer therefore satisfies
$ norm(P-F)^2 <= 2 V+2 norm(mu-F)^2 <= 2e. $
The factor two is sharp for arbitrary menus and ties: erase either of two disjoint $q$-bit blocks and let $F$ be OR on the first. Both tables minimize the score. The zero table has error $1-2^(-q)$ while the mean fraction of nonconstant columns is $1/2$.

To compare $D,E$, fix the bits outside $D union E$. The defaults now depend on disjoint sets $E without D$ and $D without E$. Compute their one-fractions $p,r$ separately and charge $p+r-2p r$. This takes $2^(n-q+1)$ evaluations per pair including equal cuts. Integer numerators have denominator $2^n$ in the normalized score before averaging over candidates. All scans and comparisons, including reconstruction, fit the claimed time.

*Corollary 7.1 (iterated erasure).* Suppose $N=n^(Omega(1))$ and the lists exist throughout with $ avg_z A_z <= N^a$, for fixed rational $0<=a<1/2$. There is a deterministic algorithm of time $2^(n-Omega(s))$ achieving disagreement $o(1)$, where
$ s=N^(1/2-a) \/ 2^(O_C(sqrt(log N log log N))). $
With printed lists the same time gives certified intervals of mean width $o(1)$.

*Proof.* Put $ell=log_2 N$, $q=ell^2$, $M=N/2$, $u=ceil(log_2 ell)$, $v=ceil(sqrt(ell u))$, $h=ceil(sqrt(ell/u))$. At each step install the polynomial menu on the first $M$ unused sites with
$ j=ceil(log_2 q)+ceil((C+4)ell/(h+1)), quad H=M 2^(-j). $
After any history, each already eroded intersection is still an intersection of at most $K$ halfspaces by the minimum-contribution formula. Freeze the other sites, apply the proof of @erosion on this pool, then average back. This charges the increment under the original fair law, not the law conditioned on earlier survival.

Eventually $j<=(C+5)v$, $log_2(q L_h)<=4v$ and collision loss is below half. The bad-head probability is at most $2N^C(q 2^(-j))^(h+1)<=2N^(-4)$. Since $B=O_C(sqrt(N ell))$ and $H=M 2^(-j)$, the incremental loss is at most $2^(-ell/2+(C+12)v)$ for large $N$. Take
$ s=2^(floor(ell/2)-ceil(a ell)-(C+15)v), quad L=floor(s/q). $
Then $q L tilde s$ and we use fewer than half the sites. Summing the incremental losses and multiplying by twice the mean weight bounds ambiguity by $2^(1-3v)/q$. All prefixes admit the same number of next coefficient lists. Enumerate the ordered sequences with multiplicities and apply Theorem 7 to the resulting cuts of size $q L$. Even charging all pairs and all rejected lists for generation costs time
$ 2^(n-q L+O(L(h+1)ell)) "poly"(n)=2^(n-Omega(s)), $
since $(h+1)ell=o(q)$ and $log n=o(s)$. Small lengths can use exhaustive evaluation.

= A common sample for hidden columns

The factor two in Theorem 7 concerns the choice among default completions. With a different selection rule even a very large menu needs only one set of evaluations. Write $P$ for the fair law and $P[g]$ for expectation. A cut $D$ frees $q$ coordinates; a column fixes its exterior. We count cut occurrences, including repetitions.

*Theorem 8.* Let a nonempty explicit menu of $M$ cuts of size $q$ on $n$ bits be given, with evaluation access to a Boolean $F$. For each cut some columns are certified constant, with mean uncertified fraction at most $e$. Neither flags, labels nor $e$ are given. Put $eta=2^(-s)$ for any integer $s>=4$. Deterministically one can print a cut and a Boolean table on its exterior with lifted error at most
$ 8/7 (1+eta)/(1-eta)^2 e. $
The algorithm uses $2^(n-q) "poly"(n,1/eta)$ evaluations, independently of $M$, and $M 2^(n-q) "poly"(n,1/eta,log(2M))$ additional bit operations. Ordinary sample majorities and unweighted selection give $3 e/(2(1-eta)^2)$ at the same cost. Neither procedure prints certificates.

*The sample.* Set $t=max(0,q-s)$. Construct a binary $t times n$ matrix $H$ such that on at least a $1-eta$ fraction of cuts the submatrix $H_D$ has full row rank. Keep all cuts initially. After $i$ rows a fresh uniform row fails to extend independence on a surviving cut with probability $2^(i-q)$. Fix successive bits to minimize the conditional expected number of new failures. For each cut solve for the $i$ combination coefficients matching the fixed bits on that cut. If $d$ bits remain _on that cut_, divide the solution count by $2^d$: independence makes the corresponding suffixes distinct. Remove failures after each row. The fraction lost is at most $sum_(i=0)^(t-1)2^(i-q)<=eta$. The surviving multiset is nonempty; in particular $H$ has rank $t$.

Take the least power of two $Q>=max(2,t/eta)$. For every ordered pair $a,b$ in the field of order $Q$ form the syndrome whose bits are the first binary coordinates of $a b^j$ for $0<=j<t$. For each nonzero parity the corresponding sum of monomials has at most $t-1$ roots in $b$, and away from them averaging $a$ gives exact cancellation. Thus the syndrome law $Y$ has parity biases at most $eta$. For $t=0$ the syndrome is empty. Let $S$ be the uniform law on sample occurrences: for each pair enumerate the entire fiber $H x=Y(a,b)$. The sample has $Q^2 2^(n-t)$ points counting repetitions, with $2^(q-t)<=1/eta$. For every surviving cut the exterior is uniform even conditional on the syndrome, by surjectivity on the cut.

*Two exteriors.* For any two surviving cuts $D,E$, let $C$ fix all coordinates outside their union. For functions $g,h$ of the respective exteriors we have
$ abs(S[g h]-P[g h]) <= eta avg_C sqrt("Var"_P(g bar.v C) "Var"_P(h bar.v C)). $ <mixpair>
Indeed $C$ has the same law under both measures. The sample density relative to $P$ is
$ 1 + sum_(a != 0) avg[(-1)^(a dot Y)] (-1)^(a dot H x), $
by character orthogonality on the syndrome space. Conditional on $C$, average the bits in $D inter E$. Only indices with $a H_(D inter E)=0$ remain. On this subspace the map to frequencies on $D without E$ is injective, since its kernel vanishes on the full cut $D$. The same holds on $E without D$. Hence nonzero indices pair distinct nonconstant Fourier coefficients on the two sides, with factors of magnitude at most $eta$. Cauchy–Schwarz and Parseval prove @mixpair, including identical cuts. It holds for all tables simultaneously, so they may depend on the sample.

*Transferring mistakes.* Average over surviving occurrences from now on. Let $U(x)$ be the fraction uncertified at $x$, so $P[U]=S[U]<=e'=e/(1-eta)$. For any candidate table $f$ of a surviving cut put $R=1_(f!=F)$. For a comparison cut $E$, call a point bad if its column is uncertified or certifies a value different from $f$. Let $u_C$ be its fair conditional probability. For each bit $i$ the indicators of $f=i$ and of certification of $i$ agree outside this event. They are independent under $P$ given $C$ because they use disjoint remaining coordinates. Their variances therefore sum to at most $u_C$: their squared difference has expectation equal to that sum plus the squared difference of means. Complementing the first indicator preserves variance. Applying @mixpair to both certified mismatch products costs at most $eta avg_C u_C$ in total. The uncertified mass is unchanged. Since the two kinds of bad points are disjoint, averaging over $E$ gives
$ (1-eta) P[R(1-U)] <= S[R(1-U)]+eta e'. $ <mixerror>

For the unweighted rule take sample majority in every column and the cut with minimum sample error. Certified columns pay nothing and others at most half their mass, so $S[R]<=e'/2$. Using $P[R]<=e'+P[R(1-U)]$ in @mixerror proves the unweighted assertion.

*Weighted selection.* Write $m_D$ for the indicator that both labels occur in the sampled column of $D$ and $a$ for its average over surviving cuts. Then $0<=a<=U$ pointwise. Give each sample occurrence weight $1-a(x)$, minimize weighted mistakes in each column by weighted majority, and take the cut of smallest weighted error. In both algorithms break label ties toward zero and cut ties by menu order. A pure column has positive weight at each of its sample points. Averaging the half-cost bound on mixed columns gives
$ S[R(1-U)] <= S[R(1-a)] <= S[a(1-a)]/2. $
Apply @mixpair to each ordered pair of mixed indicators. The geometric mean of conditional variances is bounded by half the sum of the conditional means. Since $S[a]=P[a]<=e'$, we obtain $S[a(1-a)]<=P[a(1-a)]+eta e'$. With $T=P[a(1-a)]/2$ this yields
$ (1-eta) P[R(1-U)] <= T+3 eta e'/2. $
For $c=8/7$ use the pointwise inequality
$ R-c U <= c R(1-U) - c a(1-a)/2. $
At $R=0$ this follows from $a<=U$; at $R=1$ it follows from $a(1-a)<=1/4$ and $c-1=c/8$. Taking expectations and using $T<=e'/2$ gives
$ P[R] <= c e' + c (3 eta e'/2+eta T)/(1-eta) <= c e' (1+eta)/(1-eta), $
as claimed. No lower bound on $e$ was used.

*Cost.* The row choices need polynomially many passes over the menu with binary elimination and sums of dyadics with denominator dividing $2^q$. An irreducible polynomial of degree $log_2 Q$ can be found by enumerating monic candidates and testing monic divisors through half the degree, in time polynomial in $Q$. Elimination parametrizes each fiber by $n-t$ free bits. Store the evaluated sample once with occurrence numbers. For each surviving cut, sort by exterior, mark mixed columns, and restore occurrence order to increment the counters. A second pass by cuts uses integer weights equal to the surviving count minus the counter; one last sort prints the winner in exterior order. Record lengths, counters and the number of merge passes are polynomial in $n,s,log(2M)$. This proves the bit bound by sequential scans. Generating an implicit menu is extra; in Corollary 7.1 the already charged enumeration suffices, including repetitions, with inverse-polynomial $eta$. #h(1fr) $square$

*Proposition 9 (a necessary loss).* No deterministic algorithm with $o(2^n)$ evaluations for each fixed menu size can guarantee a factor below $1/2+1/sqrt(3)$ times the mean ambiguity bound in general, even if supplied that bound. This concerns a single table selected by oracle access, not algorithms inspecting a description of $F$.

*Proof.* Fix a power of two $M$, $0<r<M$ integral, $a=r/M$ and a guard of $b$ bits. Use $M$ disjoint blocks of $q>=1$ bits, a selector of $log_2 M$ bits and the guard. Cut $i$ erases block $i$. Outside the all-zero guard region of mass $lambda=2^(-b)$ the baseline is zero. Inside, at selector $t$, it is the parity of the first bits in the cyclic interval of $r$ blocks starting at $t$. Supply $e=lambda(1-a+a^2)$; the baseline has mean ambiguity $lambda a<=e$.

After running the algorithm on this baseline let its output be cut $j$ and table $f$. Keep every queried value, the inactive region and the regions whose interval contains $j$. At every other point set the target to $1-f$. This preserves the adaptive transcript. All cuts retain the guard and selector. The unchanged active regions have mean ambiguity $a$ and error exactly half by flipping the first bit in block $j$. The other active regions have ambiguity at most one and every unqueried point is wrong. Thus the new target satisfies the same promise and after $B$ queries its error is at least $lambda(1-a/2)-B/2^n$. Let $q$ grow with $M,r,b$ fixed, then take dyadics $a$ tending to $2-sqrt(3)$ in $(1-a/2)/(1-a+a^2)$. This gives the stated limit. Uniform random choice of a cut and a fixed default completion already gives expected error at most $e$; the deterministic guarantee is essential. #h(1fr) $square$

= Lean formalization

`Assembly.lean` proves Theorems 1 and 3 from the cover and the distribution, respectively. The formal construction uses a shorter certificate operation: charge conflicts with the entire certificate, then query just one of its free literals and recurse on either answer. At a nonconstant node the certificate is nonempty. The two exits each satisfy the same score bound. The overwrite argument uses only the pins before the charge, so it still counts conflicts with unqueried literals. This proves the first bound of @size even with $r+1$ replaced by two for nonconstant functions.

`exactTree` gives both bounds of @size, `exactTreeRates` and `pureTree` give the leakage and pure estimates, and `expectedSearchWithFailures` preserves the designated selector with the two explicit constants. It relabels any invalid outputs before forming the cover; this preserves the leaf count and every correct run.

`Locate.simulate` and `Locate.cover_simulation` in `Simulation.lean` prove Theorem 4, with a common finite random tape for the two simulations. The formal construction keeps even unreachable leaves. A path is a set of literals: if both prescriptions for a bit occur, their parity coefficients are sampled independently, so a mismatch still makes the five-bit syndrome uniform. A round of `Search` asks five parities. A round of `Exchange` sends two five-bit messages computed locally and branches on their public values. `Search.public_run` proves agreement on every tape, not just in distribution.

`Promise.majority_obstruction` in `Expansion.lean` proves Theorem 5. It combines the finite neighborhood count with `MajorityImage.lean` (simultaneous prescriptions), `SignChoice.lean` (one signing for every input) and `Promise.lean` (literal weights, distinct queries and reached leaves). The proof checks that majority decodes the header and constructs an exact tree before bounding all such trees from below.

`FacetErosion.menu_erosion`, `FieldMenu.field_menu` and `ErosionRates.common_field_menu` prove the finite field construction and erosion estimate of Theorem 6, including multiplicities. `ErosionRates.rational_rates` proves the uniform asymptotic bound. `HiddenMedoid.field_hidden` in `FieldHidden.lean` and `Guarantee.integer_choice` prove the factor-two conclusion of Theorem 7 for every minimizing integer score. `PairScore.exact_pair` and `PairScore.evaluations` give the exact numerator and evaluation count. `PrintedIntervals.selected` and `aggregate_sound` cover printed intervals. `GrowingErosion.eventual_winner`, `target_scale`, `width_ratio` and `error_zero` prove the iterated query saving, its scale, retained saving fraction and vanishing error in Corollary 7.1. `IteratedIntervals.eventual_intervals` and `actual_width_limit` give the analogous printed guarantee and scan bound. `RawHistories.cut_multiplicity` and `score_eq_total` show that filtering ordered coefficient arrays preserves each cut count and integer score. `eventual_pair_slots` bounds even the slots reserved for rejected pairs by $2^(n-floor(s/4))$.

`HistoryFilter.generate_spec` charges a visit and at most $L$ row tests per candidate; `multiplicity` and `sweepQueries_eq` preserve repeated cuts and ordered-pair queries. `select_spec` proves the disagreement bound for a minimizing entry. `RowComparisons.generate_spec` returns the same list with early collision tests. With the first $q$ binary nodes, `BinaryRow.canonical_spec` searches once for the modulus and charges every visited row, including rejections, at most $q h (d + 2 d (d+1)) + 2d binom(q,2)$ XORs and bit tests (zero for $q<=1$).

For $w=d(h+1)L$, `BinaryRadix.fold_spec` visits $2^w$ leaves in order without a candidate list, pushing $2(2^w-1)$ bits with at most $w$ live cells and $w$ pending branches outside the consumer. `BinaryRadix.canonical_spec` and `BinaryVisitCost.canonical_spec` connect traversal to filtering. For $R$ visited rows and $E<=R q$ evaluations they charge at most $R binom(q,2)$ comparisons, $E h$ additions and as many products, and $E(h+1)$ lookups (at most $w$ cells read and $d$ copied each). `GrowingVisit.eventual_cost` includes the modulus search, traversal, failed rows, lookups and $w$ bits per retained history. Eventually for $d=ell-1$ this charge satisfies $G<=2^(w+6ell)<=2^floor(q L\/8)$ and $G^2 2^(n-q L+1)<=2^(n-floor(s\/4))$. `UnusedMap.prefix_spec` obtains the first $M$ unused sites after $t$ accepted rows in at most $q t+M$ mask probes. `emitted_spec` recovers the cuts in order with multiplicity, charging field operations and indexed accesses as units.

`VisitStorage.eventual_storage` uses eleven $W=w+6ell+1$ bit registers, $55W$ gates per visited row and leaf and $5W$ for the final setup addition, retaining the pair-sweep bound at $2^(w+8ell)$. `IncrementCost.eventual_increments` generates pulses from actual row operations at $5W+1$ gates per selected-word update. `RowRouter.eventual_routing` charges all eleven lanes instead: each compares a four-bit tag in eight gates, adds in $5W$ and folds in its carry in one. With constants and fanout as wires this costs $55W+99$ per pulse, including setup pulses from the modulus search. The combined charge stays within $2^(w+12ell)$ and the pair-sweep bound.

`ErasureSource.source_tree` generates these requests in traversal order from the row operations themselves. Each active site names one of eleven lines. Four chains of eleven AND and eleven OR gates encode the request, including constant inputs. `eventual_source` thus charges $55W+187$ gates per pulse and keeps the combined cost within $2^(w+12ell+1)$ and the pair-sweep bound. `consume` identifies the ordered cuts, integer scores and query multiplicities. This is a semantic check, not a bit cost for replay or scoring.

`ErasureAddress.address_spec` computes the coefficient offset from four $A$-bit words (coefficient size, column count, row and column), rather than receiving the offset. Three binary products and an addition cost $33A^2+5A$ gates. Two countdowns skip the prefix and copy the coefficient. `readBits_spec` preserves the original result and request stream even on a short tape; `coefficient` identifies the reversed slice on a complete tape. For $R$ requests and $C$ cells traversed, including skipped cells, `scheduled_address` preserves the full filter output and counter bank with additional charge $(33A^2+11A)R+3A C$. At $A=ell$, `eventual_address` bounds the combined cost by $2^(w+12ell)$ and retains the pair-sweep bound. `ErasureActivation.eventual_activation` includes parameter and index generation and pays 23 gates per activated request within the same bound. `ErasureTransport.scheduled_transport` uses the prepared modulus and sends each accepted path using the live counter before its increment. The flat tape preserves order and multiplicities. For $u$ accepted $w$-bit paths the transfer adds $u(9W+4w)+3W$ to the previous charge, including materialization. `eventual_transport` bounds the combined charge by $2^(w+12ell+1)$ and retains the squared-cost saving. This does not price all control, modulus-list generation, replay or scoring.

For Theorem 8, `CylinderRank.constructed_selection` combines the rank construction with unweighted empirical selection given a small-bias syndrome family. `CylinderMixing` proves the two-exterior comparison and `CylinderSelection.selected` the unweighted loss. `CylinderSyndrome.words_small`, `renamed_small` and `fiber_cost` supply the finite-field bias and fiber bounds. `CylinderWeighted.constructed_selection` uses the actual syndrome list to prove both the menu-independent query bound and the weighted loss $8 (1+eta) e / (7 (1-eta)^2)$ for every $s>0$. The proof compares ordered pairs of votes on the same sample. `FieldEnumeration.search_spec` finds an irreducible monic binary polynomial of degree $d>0$ using at most $(2^d)^2$ remainder tests. `BinaryRemainder.find_spec` returns the same first polynomial from binary strings. Division, including the zero tests, uses at most $2^d (2^(floor(d/2)+1)-2)(d+1)(1+floor(d/2))$ bit tests and XORs combined. `BinaryProduct.field_spec` implements addition in $d$ XORs and multiplication in at most $2d(d+1)$ XORs and bit tests. `sample_spec` realizes the prescribed syndrome multiset by a bijection of ordered pairs, using at most $2 max(0,t-1)d(d+1)+t$ such operations per pair after setup. List and counter costs, elimination and sorting remain paper arguments. For Proposition 9, `NecessaryLoss.finite_loss` constructs a second promised oracle with the same adaptive transcript. `necessaryLoss` proves failure for every factor below $1/2+1/sqrt(3)$ with fixed menu size and supplied bound, for all sufficiently large block lengths. `uniform_default` gives the randomized comparison.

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
