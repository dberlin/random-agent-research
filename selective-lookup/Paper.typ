#set document(title: "Small advantage for the parity of table lookups at depths four and five")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let EE = $bb(E)$
#let Corr = math.op("Corr")
#let oddset = math.op("odd")
#align(center)[#text(size: 16pt, weight: "bold")[Small advantage for the parity of table lookups\ at depths four and five]]

*Abstract.* Independent addresses read a common random Boolean table. To predict the parity of the answers on $N$ input bits, we prove wire lower bounds of $Omega(N log N / log log N)$ at depth four and $Omega(N log log N)$ at depth five. With sufficiently small constants at these wire counts, correlation is exponentially small in $N^(1-epsilon)$ and $N/2^((log N)^epsilon)$, respectively, for any fixed $0<epsilon<1$. Above conjunctions and disjunctions of literals one may mix real thresholds, unweighted symmetric gates and bounded-order abelian group tests. We prune address bits according to their incident wires. A few high-degree gates then partition the remaining inputs. We count descriptions along a single path, allowing different rules on different branches. Two moment estimates handle repeated addresses without additive error. One gives the optimal correlation exponent for arbitrary independent query laws when the description budget per query tends to infinity and the log of the number of selected paths is sublinear in the query count.

= Model and results

Let $M=2^b$ and $c_0 M/b <= B <= C_0 M/b$ for fixed positive constants $c_0,C_0$. There are $N=M+B b$ independent fair bits: a table $Y$ indexed by the $M$ binary words of length $b$, and addresses $X_1,dots,X_B$ of that length. Write $g_u=(-1)^(Y_u)$. In sign notation the target and absolute correlation are
$ F(Y,X)=product_(i=1)^B g_(X_i), quad Corr(C)=abs(EE [C(Y,X) F(Y,X)]), $
where a circuit output bit $v$ denotes $(-1)^v$. A predictor with agreement $1/2+delta$ has correlation $2 abs(delta)$. The addresses are sampled with replacement. We make no parity assumption on $B$. Logs are binary except for $ln$.

Circuits have $d$ layers, one output in the last layer and arbitrary fan-in, fan-out and sharing. Layer 1 consists of AND and OR gates on literals. Each higher gate may be any of the following:

- a threshold of an affine form with arbitrary real coefficients;
- an arbitrary Boolean function of the number of ones on its input wires;
- a test of $c+sum_j a_j v_j in S$ in a finite abelian group of order at most a fixed $q>=2$, with arbitrary elements $c,a_j$, Boolean inputs $v_j$ and arbitrary subset $S$.

In particular, bounded moduli may vary from gate to gate without a common prime. Constants, complemented wires, parallel occurrences and skips to later layers are allowed. Count a direct literal entering any higher layer as a wire from a unary bottom gate. Let $W_j$ count all outgoing occurrences from layer $j$, including skips, and put $W=sum_(j=1)^(d-2) W_j$. Neither the literal pins entering layer 1 nor the wires from the penultimate layer to the output are included. Let $L=ln(1+F_*)$ if the output uses the symmetric rule with fan-in $F_*$ counted with multiplicity, and $L=0$ for a threshold or group output.

#block(breakable: false)[
*Theorem 1.* Fix $0<epsilon,eta<1$ and suppose $L<=(1-eta) M ln 2$. For some $zeta>0$ and all sufficiently large $b$,
$ d=4: quad W<=zeta M b / log b quad ==> quad Corr(C)<= exp(-Omega(M^(1-epsilon))), $
$ d=5: quad W<=zeta M log b quad ==> quad Corr(C)<= exp(-Omega(M/2^(b^epsilon))). $
In particular agreement at least $1/2+exp(-M^(1-epsilon))$ requires $Omega(N log N / log log N)$ wires at depth four and $Omega(N log log N)$ at depth five. The total-wire bounds need no output proviso. Constants may depend on $epsilon,eta,c_0,C_0,q$.
]

For the advantage consequence apply the correlation estimates with $epsilon/2$. Also $N=Theta(M)$ and $N^(1-epsilon)=o(M^(1-epsilon/2))$, so the same conclusion holds with $N$ in that advantage. If the output violates the proviso, its fan-in suffices for the total-wire result. Both theorems also allow arbitrary Boolean gates of any fixed maximum arity $f$ mixed into layer 1, with constants depending on $f$.
The following refinements distinguish layers. Write $P$ for the penultimate layer and $U$ for layer 2. At depth five write $V$ for layer 3. Define
$ R=sum_(u in U) deg_P(u), quad S_2=sum_(u in U) (deg_V(u)+deg_P(u)), quad S_3=sum_(v in V) deg_P(v), $
using $R$ at depth four and $S_2,S_3$ at depth five. Degrees to a layer count wires, not distinct neighbors. Thus none of these degrees charges a direct wire to the output.

*Theorem 2.* Fix $0<a<c<1$. Suppose $L<=tau M$ for a sufficiently small absolute $tau>0$. If $Corr(C)>=exp(-M^a)$, then at depth four
$ W_1 (b M^(c-1)+ ln(1+R/M)) = Omega(M b), $
and at depth five, putting $s=log b+log(1+S_2/M)$,
$ W_1+S_3=Omega(M (1+log(1+b/s))). $
In fact $W_1=Omega(M)$ at either depth, independently of the upper wires.

Thus $R=O(M)$ forces $W_1=Omega(M b)$, and $W_1=O(M)$ at depth four forces $R>=M^(1+Omega(1))$. At depth five even $S_2<=M 2^(b^sigma)$ for any fixed $0<sigma<1$ still forces $W_1+S_3=Omega(M log b)$. Theorem 2 uses adaptive exposures and a second moment for each path. Theorem 1 uses simultaneous pruning and higher moments to allow larger output descriptions.

*Context.* Counting the functions induced by fixing outside inputs goes back to Nečiporuk's method; see Klauck \[K\] for a communication formulation. The companion paper \[PL\] bounds the number of possible rows on a single free address by exploiting a common prime in the upper gates. It gives stronger bottom-wire bounds in that setting at fixed advantage. Here the upper gates need no such algebraic structure. We retain many addresses and pay for the wires through which their values propagate.

Chen, Santhanam and Srinivasan \[CSS\] use adaptive restrictions for bounded-depth threshold circuits, obtaining power superlinear wire bounds with exponentially small correlation for the Generalized Andreev function. Their gate basis and target differ: even parity is a single symmetric gate here. The grouping of degrees below is related to the superconcentrator arguments of Alon and Pudlák \[AP\]. A graph cut alone does not give our conclusion. A gate fed by the cut can change the rule it applies to all its other inputs. We count these changes separately on each part of the address space.

For communication through sparse circuits see Koucký, Pudlák and Thérien \[KPT\] and Chattopadhyay, Goyal, Pudlák and Thérien \[CGPT\] on modular gates. For random access codes, Ben-Aroya, Regev and de Wolf \[BRW\] study recovery of several bits via hypercontractivity, and Doriguello and Montanaro \[DM\] study Boolean functions of queried bits, including parity and constructions from covering codes. Our coding comparison below concerns average absolute correlation for independent queries with replacement. The upper bound also treats nonidentical laws and table-dependent partitions; we do not identify the circuit problem with an ordinary fixed-message code.

= Table correlation along selected paths

Consider $k>=1$ independent addresses with possibly different laws $p_i(u)$, independent of the uniform table. Put
$ rho=max_u sum_(i=1)^k p_i(u), quad O(x)=oddset(x_1,dots,x_k), $
where $O(x)$ is the set of words occurring an odd number of times. A path specifies a subset $A$ of address tuples and a fixed sign function $f$ on it. Think of $A$ as the intersection of the successive branch conditions. A list of possible paths is fixed before reading the table. With the table in hand one may select any collection of at most $2^h$ paths whose sets partition the address space, predicting with the corresponding $f$ on each set. In particular the choice of the next split or of the final rule can be made independently on different branches. Assume that at least one partition is available.

*Lemma 3.* If the list has size at most $exp(D)$, the expectation over the table of the maximum absolute correlation over these partitions, taking the inner average over the addresses, is at most
$ min(1, 2^(h/2) [2 e rho (3+2D/k)]^(k/2)). $
Here and below $e$ in numerical estimates is the base of natural logarithms.

*Proof.* For a path $j$ with data $A_j,f_j$ let
$ m_(j,T)=Pr[X in A_j, O(X)=T], quad n_j=(sum_T m_(j,T)^2)^(1/2), $
$ Q_j(g)=EE_X [bold(1)[X in A_j] f_j(X) product_(u in O(X)) g_u]. $
Extend $f_j$ arbitrarily outside its set. The squarefree monomials in the table signs are orthonormal: two different supports leave an unpaired mean-zero sign. The coefficient at $T$ has magnitude at most $m_(j,T)$, so $norm(Q_j)_2<=n_j$ and the degree is at most $k$. Omit paths with $n_j=0$ from sums and maxima, since they have zero probability.

For completeness the even-moment form of Bonami's inequality \[B\] gives, for an even integer $p>=2$ and a multilinear polynomial $Q$ of degree at most $k$,
$ norm(Q)_p^2 <= (p-1)^k norm(Q)_2^2. $
Indeed the average of $(x+y)^p$ and $(x-y)^p$ is at most $(x^2+(p-1)y^2)^(p/2)$: the ratio $binom(p,2j)/binom(p/2,j)$ is the product of $(p-2i+1)/(2i-1)$ for $1<=i<=j$. Write $Q=A+g_u B$ in the last sign. Taking the $L^(p/2)$ triangle inequality after averaging this sign gives $norm(Q)_p^2<=norm(A)_p^2+(p-1)norm(B)_p^2$. Induct on the number of signs, using degrees at most $k,k-1$ and $norm(Q)_2^2=norm(A)_2^2+norm(B)_2^2$; constants are immediate.

The maximum of $abs(Q_j)/n_j$ is bounded in $L^p$ by the $p$-sum of the individual norms, hence in expectation by $exp(D/p)(p-1)^(k/2)$. For *any* selected partition $J$, including one depending on $g$,
$ sum_(j in J) n_j <= 2^(h/2) (sum_T sum_(j in J) m_(j,T)^2)^(1/2) <= 2^(h/2) (sum_T Pr[O(X)=T]^2)^(1/2). $
The last inequality sums the masses before squaring, separately for each $T$. This step only sums a partition, not the entire path list.

The last sum of squares is the probability that two independent tuples have the same odd set. Equivalently all multiplicities in the doubled list of $2k$ independent draws are even. This event admits a perfect matching of equal values. For a given matching the probability is the product of the pair collision probabilities $w_(i j)$, by independence. On any remaining sublist, for each index $i$,
$ sum_(j!=i) w_(i j) <= sum_u p_i(u) (2 sum_(ell=1)^k p_ell(u)) <= 2 rho, $
where the laws are repeated in the second copy. Pair the first remaining index in every possible way and recurse on the rest. By induction the total weight of perfect matchings is at most $(2 rho)^k$, which bounds the probability by the union bound.

Multiply the bound for the normalized maximum by the uniform bound for $sum_(j in J)n_j$. Taking $p=2+2 ceil(D/k)$ gives $D/p<=k/2$ and $p-1<=3+2D/k$. Clipping at one proves the lemma. #h(1fr) $square$

In particular, fix an absolute $lambda>0$ small enough that if $rho<=64 k/M$, $h<=k$, $D<=lambda M$ and $k=o(M)$, the lemma gives at most $exp(-k)$ for all sufficiently large $M$. Such a choice exists since the base after absorbing $2^(h/2)$ is at most $256 e (3k/M+2 lambda)$. We take $tau=lambda/4$ in the output proviso. The estimate has no error term for repeated addresses, even when $k$ is much larger than $sqrt(M)$.

= Paying for the bits left free

Simplify repeated literals within a bottom gate, replacing contradictions by constants, and write each OR as a complemented conjunction of opposite literals. An outgoing wire of such a gate is called an occurrence. Give each occurrence $e$ a fixed price $v_e in [0,1]$. It survives until some exposed address literal falsifies the conjunction. Ignore the table literals. At the end of a restriction an occurrence is *live* if it survives and touches at least one unexposed bit. These tests do not involve the table.

*Lemma 4.* Fix $0<alpha<1$. Let $M^alpha<=k<=B/4$. For sufficiently small $gamma>0$ depending only on $alpha$, if $sum_e v_e<=gamma B b$, there is an adaptive restriction of address bits with the following properties except on transcripts of probability $exp(-omega(M^alpha))$:

- The remaining bits belong to $k$ positions. Conditional on the transcript the addresses there are independent, with $rho<=64 k/M$. The table remains uniform and independent.
- No live occurrence has price one. At each remaining bit the total price of live occurrences containing it is less than one. In particular their total price, counting each live occurrence once, is at most $k b$.

Here $exp(-omega(M^alpha))$ means a bound $exp(-t_M M^alpha)$ with $t_M -> infinity$. The restriction reveals actual fair bits and chooses which bits to reveal using only previous answers.

*Proof.* Choose $0<eta<min(alpha,1-alpha)/4$, put $r_0=floor(eta b)$ and $H=2^(r_0)$. While an unexposed address bit lies in surviving occurrences of total price $w>=1$, reveal such a bit, with fixed tie breaking. Its value is still fair. The price killed in that step divided by $w$ is a random variable $Z in [0,1]$ of conditional expectation at least $1/2$: each incident conjunction is killed with probability $1/2$. This does not require independence between occurrences. The sum of these ratios is at most the initial price, since each denominator is at least one and a killed occurrence never returns.

Put $t=floor(eta B b/4)$. Extend the sequence of ratios by ones after termination. By convexity, $EE[exp(-Z) mid "past"] <= (1+e^(-1))/2$ at each step. The probability of at least $t$ actual steps is at most
$ exp(gamma B b) ((1+e^(-1))/2)^t = exp(-Omega(B b)) $
for sufficiently small $gamma$, by iterating conditional expectations and using the bound on the sum for those steps. On shorter runs at least $B/2$ positions have at most $r_0$ bits exposed, as every other position costs more than $eta b$ exposures. The price condition holds at termination and cannot be spoiled by further pins.

We need a simultaneous bound on the conditional probabilities at the lightly exposed positions, which may have been selected in a value-dependent manner. Fix a word $u$. At position $i$ track $Z_i=M Pr[X_i=u mid "transcript so far"]$, stopping the updates at its $r_0$-th exposure. Each process starts at one and stays between zero and $H$: before stopping a consistent prefix of $j$ revealed coordinates gives $2^j$, an inconsistent one zero. On an update the process doubles or becomes zero with equal probability if still positive. Consequently
$ product_(i=1)^B (1+Z_i/H) $
is a martingale. Only one factor can change in a step. Pad the process with idle steps to the deterministic bound $B b$. Its final mean is $(1+1/H)^B<=exp(B/H)$. Since $ln(1+x)>=x ln 2$ on $[0,1]$, the probability of $sum_i Z_i>4B$ is at most $exp(-(4 ln 2-1)B/H)$. Union bounding over $M$ words costs $exp(-omega(M^alpha))$ because $B/H>=c_0 M^(1-eta)/b$.

Fix a good transcript and let $n>=B/2$ be the number of lightly exposed positions. For these positions the stopped values $Z_i(u)$ are the true likelihood ratios. Select each of the $n$ independently with probability $2k/n<=1$. The expected count is $2k$, and the chance of fewer than $k$ is at most $exp(k-2k(1-e^(-1)))$ by the exponential moment at $-1$. For a fixed word the expected sum of selected ratios is at most $16k$. If this sum is $T$, independence and $exp(x)<=1+(e-1)x$ on $[0,1]$ give $EE exp(T/H)<=exp(16(e-1)k/H)$. Hence the probability of $T>64k$ is at most $exp(-(64-16(e-1))k/H)$. Since $k/H>=M^(alpha-eta)$ the union bound over all words and the count failure is less than one. Trim a successful set to $k$ positions. This is an existence argument: choose the first such set by a fixed ordering, with no sampling error charged.

Pin all addresses outside these positions. For any realized transcript, the original assignments producing it are exactly those agreeing with the revealed bits, since every decision is determined by preceding answers. Thus the remaining bits are independent and fair, and the extra pins do not change the selected laws. This proves the load and price assertions. #h(1fr) $square$

For a good transcript, the pinned positions contribute a single sign depending on the table. It disappears when taking the absolute value of the inner address average. We shall always take $a<alpha<1$ and $k>=M^alpha$. If every good transcript admits a path list satisfying the bounds following Lemma 3, the original absolute correlation is at most
$ exp(-k)+exp(-omega(M^alpha)) < exp(-M^a) $
for large $M$. This uses iterated expectation, not preservation of correlation on individual restrictions. In particular pricing every occurrence at one proves $W_1=Omega(M)$: take $k=ceil(M^alpha)$, and on good transcripts the output is constant in the remaining addresses, with just two possible signs.

*Bounded arity.* Put $f_*=max(1,f)$. For the restriction only, replace each arbitrary bounded-arity occurrence by a unary conjunction of the same price for each distinct address bit it reads. This auxiliary list multiplies the total price by at most $f_*$, so decrease the original threshold $gamma$ by this factor. An occurrence with $j$ remaining free inputs contributes $j v_e$ in live auxiliary price. Thus each live original price is below one, each remaining bit has incidence price below one, and summing over remaining bits still bounds the live original price. In the circuit itself keep the actual gate, describing its table-input values at cost at most $f_* ln 2$. In all following bottom-description charges replace $ln 2$ by $f_* ln 2$ for this extension, including the choice of $theta$ at depth five. The ordinary AND/OR charges remain unchanged.

= Counting local rules

All description costs below are natural logarithms of numbers of alternatives. A live occurrence costs at most $ln 2$ to describe its function on the free addresses: specify whether all table literals hold. A nonlive occurrence is constant in those addresses, but its value can still depend on the table. More generally we work on a part of address space, called a fiber. At each gate some incoming occurrences have known functions on this fiber; the others are constant there, possibly unknown. If the known list has length $t>=1$, the following costs suffice for the output function:

- The threshold direction is fixed. Its known sum takes at most $2^t$ different values. An unknown constant offset permits at most $2^t+1<=3^t$ cuts, including the constant rules.
- A symmetric gate needs only the $t+1$ consecutive truth bits starting at the unknown count on the other wires. This gives at most $2^(t+1)<=4^t$ possibilities.
- A group gate needs one outside shift, with at most $q$ possibilities.

Thus $K t$ suffices with $K=max(ln 4,ln q)$. If $t=0$, mark the result as an unknown constant and do not describe it. Lists are determined by structural propagation from the live occurrences, not by which functions actually vary. A known constant can remain on a list. Complements act on the known functions or contribute to the constant part as appropriate. We count all occurrences; in particular arbitrary parallel wires at a symmetric gate cannot be replaced by one copy per neighbor.

A *hub* is a gate on whose value we split. Once its function is described, its two inverse images give the split. A hub not reached by any known input is already constant; one may label the whole fiber by its actual bit. Include one label bit for every hub along a path, whether reached or not. After a split its wires can be treated as constant on that branch. If a later gate also has inputs not fixed by the split, its outside shift, window or cut is chosen *on this branch*. There need not be a common choice for the different hub values.

At the output the domain has at most $M^k$ tuples. The sum of the known contributions to a threshold therefore has at most $M^k$ values, irrespective of weights, skips or multiplicity. The cost of the last rule is bounded in every case by
$ T_* = ln(M^k+1)+ln q+L. $
Indeed the group shift costs at most $ln q$ and the symmetric outside count has at most $F_*+1$ choices. We shall have $k b=o(M)$, hence $T_*=L+o(M)$. Under the output proviso of Theorem 2 this is at most $lambda M/4+o(M)$. This treatment of a symmetric top is necessary for a bound on $W$ alone. Forward each input bit by unary gates to the penultimate layer, then feed the bits to the top with multiplicities $1,2,4,dots,2^(N-1)$. The count encodes the whole input, so a suitable symmetric truth table computes any function with $W=O(N)$.

The product of the stated numbers of choices along a path bounds the number of possible single paths, counting all branch labels. Indeed, with each earlier choice fixed, the next list of alternatives has the stated bound, and its domain is specified by the preceding choices and labels. One can use an upper bound at each of the structurally listed gates even on empty fibers. For the actual table the branch sets form a partition. Lemma 3 therefore applies without charging the simultaneous specification of rules on all branches.

= Depth four: a tradeoff in the reach price

We first give an abstract price calculation. Each bottom occurrence $e$ enters a gate $i$ of $U$, or has a dummy destination of price zero for a skip. Give it a common description cost $a_e>=0$, and give each gate $i$ a reach cost $d_i>=0$. Put $A=sum_e a_e$, $R'=sum_i d_i$. Suppose that for each set of at most $k$ hubs in $U$, the path count after restriction satisfies
$ D <= T_* + k ln 2 + sum_(e " live") (a_e + d_(i(e)) bold(1)[i(e) " not a hub"]). $
Here $D$ denotes the log of the list size, and at most $2^k$ branches are used. We show that correlation at least $exp(-M^a)$ forces
$ b M^(c-1) A + W_1 ln(1+R'/M) = Omega(M b). $

Choose $a<alpha<c$ and consider powers of two $k$ in $[M^alpha,M^c]$. There are $J=Theta(b)$ of them. Order the gates by nonincreasing $d_i$, padding with zeros as needed, and use the first $k$ as hubs (or all if fewer). Write $theta=lambda/4$. For each scale set
$ v_e(k)=min(1, (k b)/(theta M) (a_e + d_(i(e)) bold(1)[i(e)>k])). $
Dummy destinations have zero reach term. Since the disjoint rank intervals $(k/2,k]$ each contribute at least $(k/2)d_(k+1)$ to $R'$, we have $sum_k k d_(k+1)<=2R'$. At least half the scales satisfy $k d_(k+1)<=4 R'/J$; call them good.

For a fixed $i$ on good scales $k<i$, the numbers $k b d_i/(theta M)$ are bounded by $4 b R'/(theta J M)$ and at least double at each successive such scale when positive. Their sum after clipping at one is $O(ln(1+R'/M))$: below one the geometric tail costs at most twice its largest term, and above one there are at most one plus the binary logarithm of the upper bound when it is at least one. The zero case contributes nothing. For the common term use $sum_k k<=2 M^c$. By subadditivity of clipping, some good scale satisfies
$ sum_e v_e(k) <= O(1)/b (b M^(c-1) A + W_1 ln(1+R'/M)). $
If the claimed price bound fails with a sufficiently small constant, this is at most $gamma B b$. Apply Lemma 4. No live price is clipped, and summing over the at most $k b$ remaining bits bounds the live description sum by $theta M$. Since $k b=o(M)$, the path count has $D<=lambda M$ for large $M$. Lemma 3 and the averaging after Lemma 4 contradict the assumed correlation.

For the physical circuit take $a_e=ln 2+K$ for every occurrence, and $d_i=K deg_P(i)$. Indeed first describe the live bottom functions and the reached $U$ gates. Split by the hubs. On each fiber only reached nonhub gates in $U$ need send functions to $P$. Each such gate has at least one live incoming occurrence, so charging its entire reach once per live input overpays. A bottom skip directly to $P$ uses its $K$ allowance there instead of at $U$. Direct skips from either layer to the top need no intermediate cost: their functions are known or constant on the fiber. The final rule costs $T_*$. This proves the assumed path bound, and $R'=K R$ gives Theorem 2 at depth four. The abstract version also permits nonuniform upper prices when the indicated path bound holds.

= Depth five: two successive splits

Here a direct reach charge for a gate in $U$ could count all two-edge paths through a gate of large in-degree and large out-degree in $V$. Instead we arrange to charge some gates of $V$ just once for *all* their outgoing wires to $P$, no matter how many paths reach them.

Choose $a<alpha<1$ and set $r_1=ceil(6s)$ with $s=log b+log(1+S_2/M)$. Consider the integers
$ r=r_1 8^j <= (1-alpha)b, quad j=0,1,2,dots, quad k=M/2^r. $
If there are no scales, $b/s=O(1)$ and the linear lower bound already suffices. Otherwise their number $J$ satisfies $J=Theta(1+log(1+b/s))$: take one plus the floor of $log((1-alpha)b/r_1)/3$. Constants here may depend on $alpha$. We have $M^alpha<=k<=M/b^6$, so in particular $k<=B/4$ for large $b$.

At a scale $r$ measure degrees in $U$ by outgoing occurrences to $V$ and $P$ together, and in $V$ by outgoing occurrences to $P$. Write $l=2^(r/3)$ and $H=2^(4r/3)$. Degrees below $l$ are light, those at least $H$ heavy, and the remaining ones medium. The medium intervals are disjoint across scales, since the next lower endpoint is $2^(8r/3)$. Suppose for contradiction that $W_1+S_3<=xi M J$ for a sufficiently small fixed $xi>0$. At some scale
$ ("bottom wires to medium " U) + ("wires from medium " V " to " P) <= xi M. $
Indeed the sum of the left sides is at most $W_1+S_3$. Fix this scale before exposing any bits. Use all heavy gates as hubs. Their total number $h$ satisfies
$ h/k <= (S_2+S_3)/(M 2^(r/3)) <= (S_2/M+xi J)/(b^2 (1+S_2/M)^2)=o(1). $

Price each bottom occurrence into a medium $U$ gate at one, and every other occurrence, including skips, at
$ v= (k b l^2)/(theta M)= b/(theta 2^(r/3)), $
where $theta>0$ is fixed small enough that $(ln 2+3K) theta<=lambda/4$. We have $v<=1/(theta b)<1$ for large $b$. The total price is at most $xi M+v W_1<=xi M+o(M)$, since $J=O(log b)$. Taking $xi$ small, Lemma 4 applies. On good transcripts no medium $U$ gate has a live input, and the number $m$ of live bottom occurrences satisfies
$ m <= k b/v=theta M/l^2. $

Describe their functions and all reached gates in $U$ at cost at most $(ln 2+K)m$. Now split by the heavy $U$ values. On a first fiber the reached light $U$ gates send at most $m l$ occurrences to $V$ and $P$ together. Include also live bottom skips to these two layers. In fact the combined number is still at most $m l$: each reached light gate uses at least one live wire into $U$, and every skip uses a different live wire with unit charge at most $l$. Call the counts to $V$ and directly to $P$ respectively $n_V,n_P$.

Describe the reached $V$ gates on this fiber at cost at most $K n_V$. This includes heavy $V$ gates with known inputs. Another $V$ gate may depend only on the first hub values and unknown constants; it is constant on this fiber, not necessarily on the original domain. Split now by the heavy $V$ values. On the resulting fiber the input count needing description at $P$ is at most
$ n_P + l n_V + xi M <= m l^2 + xi M. $
The first term accounts for the direct routes. Each reached light $V$ gate consumes at least one of the $n_V$ occurrences. For medium $V$ gates we used the entire outgoing budget at the selected scale, and heavy $V$ gates have been fixed. Thus no multiplication of the medium budget by the number of routes into it occurs. All skips to the top, including those from heavy gates, are either described or constant on the final fiber.

Including the top and both sets of labels gives
$ D <= T_* + h ln 2 + (ln 2+K)m + K m l + K(m l^2+xi M) <= lambda M $
for large $M$ after requiring $K xi<=lambda/4$. The partition has at most $2^h$ leaves with $h<=k$. Applying Lemmas 3 and 4 as before proves the depth-five assertion. #h(1fr) $square$

= An optimal rate for independent queries

In the path model of Lemma 3 the row laws need not be identical. We can determine the exponent even when their supports or masses differ greatly. Write $I(z)=((1+z)ln(1+z)+(1-z)ln(1-z))/2$ on $[0,1]$, with $0 ln 0=0$. Put
$ J(z)=sum_u I(z_u), quad m_i(z)=sum_u p_i(u)z_u, quad U(D)=max_(z in [0,1]^M: J(z)<=D) (product_i m_i(z))^(1/k). $

*Theorem 5.* Suppose $D/k -> infinity$ and $h=o(k)$. Among lists of at most $exp(D)$ individual paths, the optimal expected absolute conditional correlation, raised to the power $1/k$, is $(1+o(1)) U(D)$. The error is uniform over the laws. The same holds for signed average correlation. The lower bound uses only a single message, without any splits.

*Proof.* Omit unused coordinates. If their remaining number times $ln 2$ is at most $D$, send the table on this support. Otherwise maximize
$ sum_i ln m_i(z)-J(z)/theta $
for $theta>0$. The objective, with $ln 0=-infinity$, is upper semicontinuous on the cube and strictly concave where finite. A positive constant vector gives a finite value. At zero the derivative in any active coordinate is positive; at one the left derivative is negative infinite. Thus the unique optimizer is interior. It varies continuously by compactness and uniqueness. As $theta$ decreases to zero, comparison with each fixed positive constant vector shows $J -> 0$: the log sum is nonpositive and the comparison vector can have arbitrarily small entropy cost. As $theta$ increases to infinity, comparison with the all-ones vector forces each $m_i -> 1$, hence all active coordinates tend to one. These are comparisons for each fixed finite instance. Choose $theta$ with $J(z)=D$. This optimizer also attains $U(D)$.

Put $m_i=m_i(z)$, $v_u=I'(z_u)=1/2 ln((1+z_u)/(1-z_u))$ and $Psi(v)=sum_u ln cosh(v_u)$. Then
$ v_u=theta sum_i p_i(u)/m_i, quad sum_u v_u z_u = theta k >= 2D, quad Psi(v)=theta k-D. $
Indeed $I'$ is convex on the positive axis, so its integral up to $z$ is at most $z I'(z)/2$.

*Upper estimate.* Let $L_i(g)=sum_u p_i(u)g_u$ and take $t=2 floor(theta/2)$, eventually a positive even integer. For each fixed path,
$ EE abs(Q_j)^t <= EE product_i abs(L_i)^t. $
Expand before discarding any signs: the fair table removes every term with an odd total count at some coordinate. In each surviving term the indicators and signs contribute at most one. The unrestricted unsigned sum factors by independence of the rows, proving the inequality even with repetitions.

Use $y^t<=exp(t(y-1))$ for $y>=0$ at $y=abs(L_i)/m_i$. Resolve the absolute values by maximizing over row signs, then bound the exponential of the maximum by a sum. For each sign choice the coefficients of the table signs have absolute values at most $t v_u/theta$. Independence and convexity of $Psi$ give
$ EE product_i abs(L_i)^t <= U(D)^(t k) 2^k exp(-t k+Psi(t v/theta)) <= U(D)^(t k) 2^k exp(-t D/theta). $
The selected sum is bounded by $2^h$ times the maximum over individual paths. Using the $t$-sum to bound this maximum gives expected absolute correlation at most
$ U(D)^k exp(h ln 2+(k ln 2+D(1-t/theta))/t). $
The rounding term $D(1-t/theta)<=k$ and $t -> infinity$, as required.

*Matching descriptions.* Set $H=k+ln D$, $s=sqrt(H/D)$ and $d=D-8sqrt(D H)$. Eventually $s=o(1)$ and $d>0$. Recompute the optimizer, $m_i,v,theta$ at budget $d$. Let $nu$ denote fair signs and $mu$ independent signs of means $z_u$. Set
$ X=product_i (L_i(g)/m_i), quad A={X>=1-1/D}, quad R=ln (d mu)/(d nu)=v dot g-Psi(v). $
Expanding the product gives $EE_mu X>=1$: repeated signs replace powers of $z_u$ by their parity reductions, never smaller. Consequently $EE_mu [X bold(1)_A]>=1/D$ without assuming that $X$ is everywhere positive. With $r=1+s$, Hölder gives
$ 1/D <= (EE_nu [exp(r R) abs(X)^r])^(1/r) nu(A)^(s/r). $
Apply the same exponential tangent estimate, now including the likelihood. The absolute coefficients are at most $(1+w)v_u$ where $w=s+r/theta$. Thus the log moment inside parentheses is at most
$ k ln 2-r(k+Psi(v))+Psi((1+w)v) <= k ln 2+s d + d w^2. $
For the inequality, the radial derivative of $Psi$ at $v$ in direction $v$ is $theta k$, and the second derivative along this ray is decreasing and at most $2d$: integrate $u/cosh^2(u)$ from zero to $v_j$ to obtain $I(tanh v_j)>=v_j^2/(2cosh^2(v_j))$. Since $1/theta<=k/(2d)<=s^2$ eventually, $w<=2s$. It follows that
$ ln nu(A) >= -d-(k ln 2+r ln D+d w^2)/s >= -d-6sqrt(D H) = -D+2sqrt(D H). $

For a fixed table, multiply it coordinatewise by a uniform random reconstruction. This gives fair error signs, and the correlation of the product of reconstructed answers is $U(d)^k X$. In a list of $floor(exp(D))$ independent reconstructions, search all but the last for event $A$. The failure probability is at most $exp(-(floor(exp(D))-1)nu(A))=o(1)$. On failure use the last independent reconstruction: its expected signed correlation is nonnegative by the even-count expansion. Averaging gives a deterministic list with signed average correlation at least $(1-o(1))(1-1/D) U(d)^k$. Convexity of $I$ allows scaling any feasible vector by $d/D$, so $U(d)>=(d/D) U(D)$. The comparison stays relative even if $U(D)$ tends to zero. #h(1fr) $square$

*Pooled laws.* Write $bar(p)=k^(-1) sum_i p_i$, $Delta=norm(bar(p)-1/M)_1/2$ and $c_u=min(bar(p)(u),1/M)$. By the arithmetic-geometric mean inequality the objective is at most $sum_u bar(p)(u) z_u <= Delta + sum_u c_u z_u$. Jensen with weights $c_u/(1-Delta)$ gives
$ U(D)<=Delta+(1-Delta) I^(-1)(min(ln 2,D/((1-Delta)M))). $
For uniform pooled law a constant vector attains equality, even for nonidentical rows. Thus for uniform pooled law under the hypotheses of Theorem 5, with $D/M$ tending to a fixed rate strictly between zero and $ln 2$, the optimal base is the inverse entropy deficit at that rate. The endpoint is asymptotic: for even $k$ a table and its complement give exactly the same target. We do not claim an exact finite message length of $M$ bits.

= Simultaneous pruning and the proof of Theorem 1

The larger symmetric-output budget calls for a pooled distribution close to uniform, not just a bound on the largest mass. We first choose the graph scale without seeing any values. In this section the constants in $O$ may depend on the fixed model and on $epsilon$, but not on the small wire coefficient $zeta$.

*Scale selection.* At depth four take the multiples of $ceil(12 log b)$ between $20 log b$ and $min(epsilon,1/32)b$. At depth five take $r=ceil(20 log b) 8^j$ for integers $j>=0$ up to $r<=b^epsilon$. All these $r$ are at most $b/32$ eventually. Put $k=M/2^r$. As in the tradeoffs, measure degree to the subsequent layers *other than the output*. Mark as heavy degrees at least $2^r b^4$. At four let $l=2^r/b^4$, and at five let $l=2^(r/3)$. Degrees below $l$ are light; the rest are medium. Use this classification for $U$ at both depths and for $V$ at five.

Medium bands at successive scales are disjoint. There are $Theta(b/log b)$ and $Theta(log b)$ scales, respectively. Since $W$ is bounded as in Theorem 1, at one scale the wires entering medium $U$ plus, at five, the wires from medium $V$ to $P$, number at most $C zeta M$ for a fixed $C$. Fix that scale. The total number $h$ of heavy gates is at most $W/(2^r b^4)=o(k)$.

*First pins.* Use the auxiliary occurrence list described after Lemma 4, retaining destinations; it has at most $f_* W_1$ entries. In every block independently choose a uniform $t=floor(b/4)$-subset of coordinates to leave free. Reveal independent fair bits at the other sites. A family of conjunctions touching $s$ distinct address variables survives jointly with probability at most $(5/8)^s$. Indeed each touched pinned bit must take a prescribed value, or survival is impossible. The conditional bound is $2^(-s) product_u (1+bold(1)[u " free"])$ over touched bits. In the expansion the probability of retaining any specified subset of $j$ bits is at most $4^(-j)$ by sampling without replacement within blocks.

Mark each free bit in any surviving occurrence into medium $U$, and also every free bit in at least $b^2$ surviving occurrences. Fix $beta=eta/32$ and $xi=beta c_0/16$. Except with probability $exp(-Omega(M))$, each marking rule hits at most $xi M$ bits:

- There are at most $2^(f_* C zeta M)$ candidate subfamilies into medium $U$. Use the joint bound on families covering more than $xi M$ bits and take $zeta$ sufficiently small.
- Write $n$ for the full auxiliary list size. If $n<b^2$, the second rule is empty. Otherwise sample $j=ceil(n/b^2)$ occurrences with replacement from the surviving list when it is nonempty. Each bit marked by the second rule is covered with probability at least $1-e^(-1)$. If too many are marked, some subfamily of at most $j$ distinct survivors covers at least $xi M/2$ bits. There are at most $sum_(i=0)^j binom(n,i)=exp(o(M))$ candidate subfamilies since $n=O(M b/log b)$. Apply the same joint bound.

Each block lacking $u=floor(b/8)$ unmarked free bits costs more than $b/8$ marks. Thus except on the preceding bad event the fraction of deficient blocks is at most $beta$. Sample a uniform $k$-subset of all blocks independently of the pins. The chance it has more than $2 beta k$ deficient blocks is $exp(-Omega(k))$ conditional on a good first transcript, by the hypergeometric tail bound. Retain $k'=floor((1-2beta)k)$ nondeficient sampled blocks by a fixed tie rule. In each choose $u$ unmarked free coordinates *before* revealing any further values. Pin all remaining coordinates outside these choices.

*Pooling under deletion.* For $j$ independent random row distributions $P_i$, each uniform on a subcube of size $2^v$, let $Q_i=EE P_i$. Then
$ EE norm(1/j sum_i (P_i-Q_i))_1 <= sqrt(M/(j 2^v)). $
Indeed the sum of the coordinate variances of each row is at most $2^(-v)$; apply independence and Cauchy–Schwarz. Changing one row changes this norm by at most $2/j$, so the probability of exceeding its mean by $x>0$ is at most $exp(-j x^2/2)$ by bounded differences.

First apply this to all $k$ sampled first-stage rows, conditioning only on their indices, *not* on successful marking. They have uniform mean and $v=t$. Deleting the unwanted rows changes the normalized pool in total variation by at most $1-k'/k$, whatever the selection. Given the entire first transcript and the choices, the final rows are independent with conditional means the retained first-stage laws; apply the estimate again with $j=k'$ and $v=u$. Both mean bounds vanish since $r<=b/32$. By a union bound the final pooled distance is at most $4beta+1/k<eta/4$ except with probability $exp(-Omega(k))$. Conditional on the revealed data the remaining bits are independent and fair, and the table remains independent. In particular this procedure is an averaging over restrictions, not a change to the original input law.

*Final count.* No input of medium $U$ varies. Each remaining bit touches fewer than $b^2$ surviving auxiliary occurrences, so at most $m=k b^3$ original occurrences are live. At depth four split by heavy $U$; the live bottom and reached layer-two rules cost $O(m)$ and the remaining input count to $P$ is at most $m l$, including direct skips. At depth five the two splits of the preceding section give at most $m l$ inputs to $V$ and direct routes to $P$ together, and at most $m l^2+C zeta M$ inputs needing descriptions at $P$. These bounds are structural, uniform over paths. At four $m l=M/b$, and at five $m l^2=M b^3/2^(r/3)=o(M)$. Output cuts cost at most $T_*$ with $k'$ free blocks. As $k b=o(M)$, including the hub labels gives
$ D<= L+O(zeta M)+o(M)<=(1-eta/2)M ln 2 $
for sufficiently small $zeta$. Apply Theorem 5 with this last *upper budget*, which divided by $k'$ tends to infinity. Since $h=o(k')$ and $Delta<eta/4$, the pooled bound is uniformly below one. Good restrictions therefore contribute at most $exp(-Omega(k))$, as do bad restrictions together. Pinned lookups contribute only a table-dependent sign. Finally $k>=M^(1-epsilon)$ at four and $k>=M/2^(b^epsilon)$ at five. This proves Theorem 1. #h(1fr) $square$

= Masks and randomness

Let additional independent fair bits $A_1,dots,A_B$ select the active positions, with target $product_(i:A_i=1) g_(X_i)$, the empty product being one. The same lower bounds hold with these extra inputs, and $N$ replaced by $N+B$ in the input-size statements. Indeed pin the masks and inactive addresses first. Fewer than $B/4$ active positions has probability at most $exp(B/4)((1+e^(-1))/2)^B=exp(-Omega(B))$ by the negative exponential moment. Otherwise the active count satisfies the same balance conditions with $c_0$ replaced by $c_0/4$. The pinned circuit uses no additional wires and the original occurrence lists can be retained with constant entries. The estimates in the proof of Theorem 1 are uniform on these slices and the exceptional probability is negligible on both its scales. Those of Theorem 2 are uniform on these slices and, below their cost thresholds, give $exp(-omega(M^a))$ rather than just $exp(-M^a)$. The exceptional probability is also $exp(-omega(M^a))$. Averaging gives the assertions without any condition on the parity of the active count.

Finally, for a distribution over circuits with a common cost bound, fixing the coins preserves at least the average uniform agreement for some fixing. In particular Theorem 1 applies to randomized circuits required to attain the stated advantage on every input, with wire and output budgets imposed for every coin fixing. No assertion about expected wire cost alone is needed.

#heading(numbering: none)[Formal proof coverage]

Lean verification is partial. Import `SelectiveLookup`. In that namespace, `parityCollision_le` proves the doubled-draw bound for nonidentical row laws. `tableSign_sum` and `pathEvenMoment_le` prove the character cancellation and even-moment comparison. `partitionCorrelation_le` bounds the mean absolute correlation of an actual table-dependent partition by the row moment, the size of the fixed path list and the maximum selected count. The entropy optimization and matching code, exposure and pruning, gate descriptions, scale tradeoffs and asymptotic circuit theorems are not yet formalized.

#heading(numbering: none)[References]
#show link: underline
#text(size: 9.5pt)[
\[AP\] N. Alon and P. Pudlák. #link("https://doi.org/10.1016/S0022-0000(05)80027-3")[Superconcentrators of depths 2 and 3; odd levels help (rarely)]. Journal of Computer and System Sciences 48 (1994), 194–202.

\[B\] A. Bonami. #link("https://doi.org/10.5802/aif.357")[Étude des coefficients de Fourier des fonctions de $L^p(G)$]. Annales de l'Institut Fourier 20 (1970), no. 2, 335–402.

\[BRW\] A. Ben-Aroya, O. Regev and R. de Wolf. #link("https://arxiv.org/abs/0705.3806")[A hypercontractive inequality for matrix-valued functions with applications to quantum computing and LDCs].

\[CGPT\] A. Chattopadhyay, N. Goyal, P. Pudlák and D. Thérien. #link("https://users.math.cas.cz/~pudlak/cgpt.pdf")[Lower bounds for circuits with $"MOD"_m$ gates].

\[DM\] J. F. Doriguello and A. Montanaro. #link("https://arxiv.org/abs/2011.06535")[Quantum random access codes for Boolean functions].

\[KPT\] M. Koucký, P. Pudlák and D. Thérien. #link("https://iuuk.mff.cuni.cz/~koucky/papers/wires.pdf")[Bounded-depth circuits: separating wires from gates].

\[CSS\] R. Chen, R. Santhanam and S. Srinivasan. #link("https://doi.org/10.4086/toc.2018.v014a009")[Average-case lower bounds and satisfiability algorithms for small threshold circuits]. Theory of Computing 14 (2018), article 9, 1–55.

\[K\] H. Klauck. #link("https://arxiv.org/abs/cs/0111062")[One-way communication complexity and the Nečiporuk lower bound on formula size]. arXiv:cs/0111062, 2001.

\[PL\] _Sharp bottom-wire bounds for lookup sums in prime-power circuits._ Companion manuscript.
]
