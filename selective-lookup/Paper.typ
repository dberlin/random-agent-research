#set document(title: "Small advantage for the parity of table lookups at depths four and five", author: "Daniel Berlin")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let EE = $bb(E)$
#let Corr = math.op("Corr")
#let oddset = math.op("odd")
#let cardop = math.op("card")
#align(center)[#text(size: 16pt, weight: "bold")[Small advantage for the parity of table lookups\ at depths four and five]

Daniel Berlin]

*Abstract.* Independent addresses read a common random Boolean table. To predict the parity of the answers on $N$ input bits, we prove wire lower bounds of $Omega(N log N / log log N)$ at depth four and $Omega(N log log N)$ at depth five. With sufficiently small constants at these wire counts, correlation is exponentially small in $N^(1-epsilon)$ and $N/2^((log N)^epsilon)$, respectively, for any fixed $0<epsilon<1$. Above conjunctions and disjunctions of literals one may mix real thresholds, unweighted symmetric gates and bounded-order abelian group tests. At linear total cost, selecting the depth-four circuit by a sum of independent-side messages requires $Theta(B log b)$ bits of entropy at constant advantage, for $B$ addresses of $b$ bits each. Even with unlimited computation we determine log correlation to additive $O(B)$ given a sketch, fully adaptive individual address reads and charged feedback. Without reads, the exact communication problem reduces to covering a Hamming ball by affine spaces. We also determine the optimal large-budget rate for independent query laws and the wire price of obstructing short circuit descriptions across restriction scales at depth five. The results listed in the proof guide are formalized in Lean.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/selective-lookup")[github.com/dberlin/random-agent-research/tree/main/selective-lookup].]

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

Thus $R=O(M)$ forces $W_1=Omega(M b)$, and $W_1=O(M)$ at depth four forces $R>=M^(1+Omega(1))$. At depth five even $S_2<=M 2^(b^sigma)$ for any fixed $0<sigma<1$ still forces $W_1+S_3=Omega(M log b)$. Theorem 2 uses adaptive exposures and a moment bound for a list of paths. Theorem 1 uses simultaneous pruning and a sharper moment estimate to allow larger output descriptions.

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

Let additional independent fair bits $A_1,dots,A_B$ select the active positions, with target $product_(i:A_i=1) g_(X_i)$, the empty product being one. The lower bounds of Theorems 1 and 2 hold with these extra inputs, and $N$ replaced by $N+B$ in the input-size statements. Indeed pin the masks and inactive addresses first. Fewer than $B/4$ active positions has probability at most $exp(B/4)((1+e^(-1))/2)^B=exp(-Omega(B))$ by the negative exponential moment. Otherwise the active count satisfies the same balance conditions with $c_0$ replaced by $c_0/4$. The pinned circuit uses no additional wires and the original occurrence lists can be retained with constant entries. The estimates in the proof of Theorem 1 are uniform on these slices and the exceptional probability is negligible on both its scales. Those of Theorem 2 are uniform on these slices and, below their cost thresholds, give $exp(-omega(M^a))$ rather than just $exp(-M^a)$. The exceptional probability is also $exp(-omega(M^a))$. Averaging gives the assertions without any condition on the parity of the active count. This argument does not extend the stronger exponential estimate in Theorem 7 to these masks: the constant positive predictor already has correlation at least $2^(-B)$ from the empty active set, since all other table averages are nonnegative.

Finally, for a distribution over circuits with a common cost bound, fixing the coins preserves at least the average uniform agreement for some fixing. In particular Theorem 1 applies to randomized circuits required to attain the stated advantage on every input, with wire and output budgets imposed for every coin fixing. No assertion about expected wire cost alone is needed.

= The cost of describing the circuit at depth six

The path estimates separate two questions. How well can a short list predict the lookup parity? How large a list suffices to describe the circuit itself after probing a few gates? We give a depth-six obstruction to the second step. Even approximate descriptions can cost essentially the entire table. We make no assertion that the circuit predicts lookup parity.

Write $x$ for the $B b$ address bits together. In this section $k>=2$ is a fixed product degree, not a number of addresses. Put
$ H=floor(M/sqrt(b)), quad x_0=(k! M)^(1/k), quad d_1=floor((10^(-4) M b^(0.95))^(1/k)), $
and put $ell_2=b$, $ell_k=1$ for $k>=3$. A probe reads one actual gate below the output. After fixing address coordinates independently of the table, each probe choice depends only on the pins, the table and earlier probe answers. At a leaf the prediction is a fixed sign function from a table-independent list. A path domain is the set of remaining address strings taking a specified branch sequence for one fixed table and tree.

*Theorem 6.* For all sufficiently large $b$ there is one circuit with $O_k(M)$ wires in total, consisting of literals, three XOR layers, ANDs of fan-in at most $k+1$ and an output XOR. Write $P(x,Y)$ for its bit. Leave any $a$ address bits free, put $m=min(a,H)$ and allow at most $h$ probes per path, where
$ k h<=m/2, quad d_* = min(m-k h,d_1)>=x_0+B_k ell_k. $
Here $B_k,c_k>0$ are constants. On every nonempty path domain $A$ so obtained, simultaneously for all $Y!=Y'$,
$ abs(EE_(x in A) (-1)^(P(x,Y)+P(x,Y'))) <= tau, quad tau=2^(-c_k (d_* - x_0)). $
The average is uniform. Neither comparison table need follow the path. This includes the whole free cube. For any fixed $0<epsilon<=1$, choosing $1/k<epsilon$ covers all $a>=M^epsilon$ and $h<=m/(2k)$, with $tau=2^(-Omega_k(d_1))$ for sufficiently large $b$.

*Cost per path.* Fix the pins. Suppose a table-independent list of domain and prediction pairs permits a fraction $alpha$ of tables to select such trees predicting the circuit sign with agreement at least $1/2+delta$, $0<delta<=1/2$. If $4delta^2>tau$, the list size is at least
$ alpha 2^M (4delta^2-tau)/(1-tau). $
Indeed each successful tree has a nonempty leaf with at least this agreement. If $q$ tables select the same such pair, let $S$ be the sum of their signs on its domain. Under uniform probability $norm(S)_2^2<=q+tau q(q-1)$, while its inner product with the prediction is at least $2delta q$. Cauchy--Schwarz gives the claim. For error strictly below $(1-tau)/4$ the list size is at least $alpha 2^M$, since two signs differ on at least $(1-tau)/2$ of the domain. For constant $alpha>0$ even $delta=tau^(1/4)$ costs $2^(M-o(M))$ entries when $tau -> 0$, since $d_1=o(M)$.

*Proof of Theorem 6: the linear layers.* Work over $bb(F)_2$ and write $|y|$ for Hamming weight. We construct two address maps $W_1,W_2$. For $lambda$ the sum of independent uniform rows, one from each map, we need
$ abs(EE (-1)^(lambda(x))) <= b^(-1/8) quad (0<|x|<=H), quad <= M^(-1/5) quad (0<|x|<=M^(0.55)). $
Two separate table maps $W'_1,W'_2$ need only have relative output weight at least $1/32$ on their respective ranges. Put $s=floor(M/b^10)$, $J=floor(M/b^(0.05))$. Both first maps have range of input weights $[1,s]$ and width $M/b^4$; the second maps have ranges $[s,H]$, $[s,J]$ and widths $M/b^(1/8)$, $M/b^(0.01)$ respectively. Round widths up to integers.

For each map of width $v$ with upper endpoint $t_0$, send each of its $n=Theta(M)$ inputs to 16 independent uniform positions in a first parity layer of width $v$. On a fixed $t$-set the probability of at least $4t$ draws repeating earlier positions is at most $2^(16t)(16t/v)^(4t)$ by specifying the repeat times. Summing over sets costs at most
$ sum_(t=1)^(t_0) (C n t^3/v^4)^t=o(1), $
since the base at the upper endpoint is respectively $O(b^(-14))$, $O(b^(-1))$, $O(b^(-0.11))$. Fix a choice with fewer repeats. At least $8t$ positions are singletons, so the output weight lies between $t$ and $16t$.

For each power of two $j<=v$ starting at one (retain only $j>=s/2$ for second maps), take $ceil(C j log(e v/j))$ independent second-layer parity gates, each including each position independently with probability $1/(2j)$. For an intermediate string of weight $w in [j,2j]$ the odd probability is $(1-(1-1/j)^w)/2>1/4$. By Chernoff, for sufficiently large $C$ a fraction at least $1/8$ are odd simultaneously for all such strings and scales with probability tending to one: the number of strings per scale is $exp(O(j log(e v/j)))$, and the failure bound per string is $exp(-Omega(C j log(e v/j)))$. The expected wire cost per scale is $O(v log(e v/j))$, hence in total $O(v b^2)$ for first maps and $O(v (log b)^2)$ for second maps. Fix good gates within twice this expectation by Markov's inequality.

Each of the $v$ final parities independently samples one gate per scale uniformly and includes it with probability $1/2$, independently. Repeat within that parity $ceil(C' b)$ times for $W_1$, $ceil(C' log b)$ times for $W_2$, once for table maps. At a scale containing the intermediate weight the expected sign per repetition is at most $7/8$; all scale expectations lie in $[0,1]$. Thus for large $C'$ the expected address sign is at most half the required tolerance on each applicable range. For tolerance $epsilon$ the empirical mean deviates by more than $epsilon/2$ with probability $2 exp(-Omega(v epsilon^2))$ or less. The log counts of inputs through $s,H,J$ are respectively
$ O(s log b), quad O(H log b), quad O(J log b), $
which are $o(v epsilon^2)$ for the corresponding widths with $epsilon=b^(-1/8)$ on addresses and $epsilon=1/32$ on tables. For the finer first-map bound use $O(M^(0.55)b)=o(M^(0.6)/b^4)$. Thus all bounds hold together, including the table weight requirement since $(7/8+1/32)<1-2/32$. The final wires obey the same total bounds as the second layer, all $O(M)$. The address expectations multiply, as required.

Use as coefficients $L_i(Y)$ eight copies of each table bit and enough full copies of each table map to give between $M$ and $2M$ entries per map. Pass bits by identities as necessary. For $y!=0$ the number $w$ of active entries $L_i(y)=1$ satisfies
$ w>=8|y|, quad w>=M/32 " if " |y|<=J, quad w>=M/b^(0.05) " always" $
for large $b$. Independently sample $k$ rows of law $lambda$ per entry and set
$ P(x,Y)=sum_i L_i(Y) product_(j=1)^k lambda_(i j)(x). $
Expand each product into $2^k$ ANDs before taking the final XOR. Each AND reads one table bit from the coefficient list and $k$ actual address map outputs. The sampled sums are *not* gates. The cost is $O_k(M)$ and the address rows feeding the ANDs come from fixed maps.

*Directions left by the probes.* For every set of $m<=H$ address coordinates list all subspaces $T$ in those coordinates cut out by at most $m/2$ homogeneous equations from address coordinates or rows of the three address layers. There are $O(M)$ rows, hence at most $2^(O(m log(e M/m)))$ choices at each positive $m$ by the binomial bound, and $2^(O(H log b))$ overall. Write $p=dim T>=m/2$, $d=min(p,d_1)$. Consider only $d>=x_0+B_k ell_k$.

Before sampling the products choose a $d$-space $E subset.eq T$ and mark good occurrences in the multiset of row sums for this $T$. We claim the conditional row law $nu$ on the dual $E^*$ given a good occurrence satisfies
$ Pr["not good"]<=2b^(-1/8), quad abs(EE_(lambda tilde.op nu) (-1)^(lambda(z)))<=gamma=M^(-0.01) quad (0!=z in E). $
For $m<=M^(0.55)$ take any $E$ and mark all occurrences good. Otherwise every codimension-$q$ subspace of $T^*$ has mass at most $2^(-q)+b^(-1/8)$: its indicator is the average of the characters indexed by its annihilator. Remove groups of $R=p-ceil(log b)$ independent rows on $T$ until the remaining rank is below $R$. Mark the removed occurrences good. The remainder has mass at most $2b^(-1/8)$ by the subspace estimate.

Choose a random linear map from $bb(F)_2^d$ to $T$ by independent uniform basis images. At the image of any fixed nonzero vector the evaluations of each one group are $R$ independent fair bits. Its average sign exceeds $gamma$ in absolute value with probability at most $2 exp(-Omega(R gamma^2))$. Here $R>=M^(0.55)/3$, beating the union over $O(M^2)$ groups and $2^d-1$ vectors since $d=O(sqrt(M)b^(0.475))$. At least one group exists, so success forces injectivity. Its image gives the claimed $E$ by averaging over groups. We make this choice separately for each $T$.

*Two counts.* Bias below means absolute mean sign. In coordinates on $E^*$ every codimension-$q$ subspace has $nu$-mass at most $2^(-q)+gamma$ by the same character argument. For $2<=j<=k$ the number of scalar $j$-linear forms on $(E^*)^j$ of bias at least $2^(-r)$ under independent $nu$ inputs is
$ 2^(O_k((r+1)d^(j-1))) " or less", quad 1<=r<=b/200+k-j. $
For a bilinear form of rank $p'$ the bias is at most $2^(-p')+2gamma$: average over the second argument, using the subspace estimate for the first-argument kernel. Thus $p'<=r+1$ for large $b$, and matrices of rank at most $l$ have at most $2^(2d l)$ choices by factoring through $l$ dimensions. For $j>=3$ a mass at least $2^(-r-1)$ of first arguments gives contractions of bias at least $2^(-r-1)$ by averaging absolute values. Their span has codimension at most $r+2$ since $gamma=o(2^(-r))$. Start a basis with such arguments spanning it. The basis and split cost at most $d^2+log(d+1)$ bits. Each initial contraction costs $O_k((r+2)d^(j-2))$ bits by induction, each remaining one at most $d^(j-1)$. They determine the form, proving the count.

For uniform inputs on $d$ bits the number of Boolean polynomials of degree at most $j>=2$ and bias at least $2^(-u)$, $u>=1$, is at most
$ 2^(O_j((u+1)d^(j-1))). $
Use squarefree normal forms. The squared mean sign of $f$ equals the mean sign of $Delta_z f(x)=f(x+z)+f(x)$ over independent uniform $x,z$. For quadratics the inner mean vanishes off the radical of the polar matrix, so its rank is at most $2u$. This matrix specifies the quadratic part, leaving $d+1$ affine bits. For $j>=3$ at least a fraction $2^(-2u-1)$ of directions have derivatives of bias at least $2^(-2u-1)$. Start a basis with such directions spanning them; at most $2u+1$ directions remain. The initial derivatives cost $O_j((u+1)d^(j-2))$ bits each by induction, the others $O_j(d^(j-1))$ each by degree. These derivatives and $f(0)$ determine $f$ by walking along basis directions. Including the basis and split gives the bound.

*Leading coefficients.* Fix $T$ and a table difference $y!=0$. An active entry is good if all its factors are good for $T$. The probability that fewer than $w/2$ are good is at most
$ 2^w (2k b^(-1/8))^(w/2)<=2^(-w (log b)/20). $
This sums to $o(1)$ over directions and differences. Through weight $J$ use $w>=M/32$ even against $2^M$ choices. At weight $t>J$ use $w>=8t$ and $binom(M,t)<=(e M/t)^t<=2^((0.05 log b+O(1))t)$; the saving $Omega(J log b)$ dominates the direction count in logarithms.

For this pair only, condition on the good active indices, numbering $g>=w/2$, and the rows at the other active indices. The $g$ products remain independent with independent factors of law $nu$. On any translate of $E$ the squarefree degree-$k$ coefficient vector of a product is the exterior product of its restricted rows. Indeed at distinct coordinates the coefficient is a permanent, hence a determinant in characteristic two, and repetitions reduce degree. Translation contributes only lower terms. The vector space of coefficients has dimension $D_0=binom(d,k)$. Its characters give distinct multilinear sign tests on the factors since elementary wedges span. Thus for the sum $Z$ of all active leading vectors, including the fixed contribution, character inversion gives
$ max_z Pr[Z=z]<=2^(-D_0) sum_A abs(EE_(nu^k) (-1)^A)^g, $
where $A$ ranges over the corresponding alternating forms. Take $r=ceil(2D_0/g)<=1+0.0004 b<=b/200$ for large $b$, using the cap $d_1$ and the lower bound on $w$. Biases below $2^(-r)$ contribute at most $2^(D_0-r g)<=2^(-D_0)$ inside the sum. Use the first count for the rest. If *any* translate gives bias at least $2^(-u)$ for $P(dot.c,y)$, then $Z$ admits a completion counted by the second bound. The conditional probability is therefore at most
$ 2^(-D_0+K_k(1+u+D_0/w)d^(k-1)). $
This also bounds the joint probability of failure and $g>=w/2$ after removing the conditioning. There is no factor for the number of translates or pin values.

*Summing the bounds.* Put $Delta=d-x_0$, $u=c_k Delta$. For $Delta>=2 binom(k,2)$,
$ D_0-M >= (d^k-x_0^k-binom(k,2)d^(k-1))/k! >= Delta d^(k-1)/(2 k!). $
Indeed replacing the factors of $d^k$ successively by those of the falling factorial loses at most $binom(k,2)d^(k-1)$. Choose $c_k$ so $K_k u d^(k-1)<=(D_0-M)/4$, then $B_k$ large enough for this margin and $u>=1$. Since $D_0/w=O(b)$, the remaining loss is $o(D_0)$ uniformly. For $d>=2x_0$ the surplus $D_0-M=Omega_k(D_0)$ pays for this loss and $O(H log b)=o(M)$ direction bits after paying $M$ bits for differences.

For $d<2x_0$ the cap is inactive for large $b$, so $m<=2d$ and the directions cost $O(d b)$ bits at each $d$. Differences of weight below $M/100$ number at most $2^(M/4)$ by the binomial bound, leaving $Omega(M)$ bits to spare. Otherwise $w>=0.08 M$ and $D_0=O_k(M)$. After counting all differences and directions the saving in the exponent is at least
$ 3 Delta d^(k-1)/(8 k!) - O_k(d^(k-1)) - O(d b). $
For $k=2$ take $Delta>=B_2 b$; for $k>=3$ take $Delta>=B_k$ since $d b=o(d^(k-1))$. Increasing $B_k$ gives savings exceeding $log M$ by a factor tending to infinity, enough to sum over $d$. Fix successful samples.

*From translates to paths.* Fix one realizing table. Slice the domain by pinning the other $a-m$ bits outside a chosen set of $m$ free bits. Table probes are constant. Reveal each probed address gate and all $k$ address factors of each probed AND. The resulting values force the answers and hence the adaptive choices on that path. Thus the nonempty pieces are affine spaces cut out by at most $k h$ equations from the list, with directions $T$ of dimension at least $m-k h$. Partition each into translates of its chosen $E$, where $d>=d_*$. For every comparison pair the difference bit is $P(x,Y+Y')$ by table linearity. Averaging the translate bounds over this disjoint partition proves the theorem. #h(1fr) $square$

*Necessary dimension and bias.* Consider more generally affine layers, arbitrary gates on at most $k+1$ affine bits and an XOR output, even allowing mixed address and table inputs. On a fixed affine address domain of dimension $z$ the joint degree is at most $k+1$, so address terms of degree $k+1$ are table-independent. Put
$ L_k(z)=sum_(j=1)^k binom(z,j), quad a_0=min{z : L_k(z)>=M}. $
Pairwise absolute mean signs of differences bounded by $tau<1$ require $z>=a_0$: equal or complementary outputs are forbidden, so nonconstant coefficients through degree $k$ must distinguish the tables. In particular $a_0=ceil((sqrt(1+8M)-1)/2)$ for $k=2$. In general the large real root of $L_k(z)=M$ is $x_0+(k-3)/2+O_k(1/x_0)$, by expanding $k! L_k(z)=z^k+(k-binom(k,2))z^(k-1)+O_k(z^(k-2))$ and using the derivative of order $z^(k-1)$. Thus without probes the sufficient dimension is within $O_k(1)$ for $k>=3$ and $O(log M)$ for $k=2$.

More precisely, for every integer $0<=s<=z$ with $2^(-s)>tau$,
$ M<=L_k(z-s)+log((1-tau)/(2^(-s)-tau)). $
Group the tables by the indicated nonconstant coefficients on one codimension-$s$ subcube in affine coordinates. Within each group flip whole signs as necessary to agree there. For a group of size $q$ the squared norm of their sum on the original domain lies between $2^(-s)q^2$ and $q+tau q(q-1)$. Counting groups gives the inequality. For $a_0<=z<=2x_0$ take $s=z-a_0+3$. Then
$ M-L_k(a_0-3)>L_k(a_0-1)-L_k(a_0-3)=(2/(k-1)!+o(1))x_0^(k-1)>s+1 $
for large $b$. Thus $tau<=2^(-s-1)$ is impossible and $log(1/tau)<=z-a_0+4$. The bias exponent can grow at most linearly in the surplus here.

*Why actual probes cost dimension.* For the separated architecture used above, each actual AND has one linear table coefficient and $k$ affine address factors after pinning. Suppose the separation bound with $tau<1$ holds on every nonempty path of at most $h$ probes and $M-h>L_(k-1)(a)$. Then some such domain has dimension $z=a-k h$, so both necessary bounds apply there. Indeed greedily probe ANDs on the all-ones branch, demanding independent table rows and at each step $k$ independent new address linear parts on the current direction. After $t$ steps the table equations are consistent by independence and the address domain is affine of dimension $a-k t$. If no next gate exists for $t<h$, take table differences annihilating the chosen rows. Terms with table row in their span vanish; every other product has dependent restricted linear parts and hence degree at most $k-1$ there by the determinant formula. The $2^(M-t)$ differences cannot all give distinct outputs modulo constants since $M-t>L_(k-1)(a)$. By linearity a nonzero difference gives a constant, contradicting separation on this realizable path. Thus selection continues through $h$ probes. The argument uses the actual separated ANDs, not an arbitrary circuit of the same degree.

*Scope of the obstruction.* In the depth-five simultaneous pruning for Theorem 1 write $K=M/2^r$ for the sampled block count. There $20 log b<=r<=b/32$, $a=floor((1-2beta)K) floor(b/8)=Theta(K b)$ and $h=O(K log b/b^4)$. Thus $a<H$ and $a-2h$ exceeds $d_1$ already for $k=2$, since $K>=M^(31/32)$. Taking $k=2$, the bias is at most $2^(-Omega(sqrt(M)b^(0.475)))$. At constant positive agreement advantage on a constant fraction of tables the required path budget in nats is at least $M ln 2-O(1)$, incompatible with the fixed fractional saving used there. Even counting only full prediction functions loses at most $o(M)$ in log size: each gate below the output in this construction induces at most two address functions as the table varies, so intersections of at most $h$ signed gate conditions give at most $sum_(j=0)^h binom(O_k(M),j)=2^(o(M))$ domains.

This does not cover every useful regime of Lemma 3. With $b$ whole free addresses, $a=b^2$, $rho=b/M$ and $h=0$, its bound tends to zero for $D$ a sufficiently small positive constant times $M$. Yet the degree count gives an exact unprobed list of at most $2^(1+L_k(a))=2^(o(M))$ predictions for every fixed $k$ in the affine, bounded-arity, XOR model. Nor does Theorem 6 constrain partitions by arbitrary nonlinear predicates in place of actual probes. It rules out a uniform cheap description of circuit signs by these trees at the pruning scales, not a target-specific depth-six lookup bound.

= Shared information and linear wires

We now give a sharp result when the circuit itself may depend on a message. In this section $U$ again denotes the second layer, not the message. Take arbitrary functions $u(X)$ and $v(Y)$ into an abelian group, and give the circuit $w=u(X)+v(Y)$. For each possible total there is a separate circuit $C_w$ in our model. Even the topology can change. Bound $W$ and $L$ separately for each circuit; the encoder and the selection of the circuit are free. Let $p_w$ be the probability of this total. No distribution conditioned on a total is assumed to be a product.

*Theorem 7.* Fix $C,epsilon>0$ and $0<eta<1$. At depth four with $W<=C M$ and $L=O(M/b^epsilon)$, there exists $c>0$ such that
$ abs(EE [bold(1)[u(X)+v(Y)=w] C_w F]) <= min(p_w, K_0), quad K_0=exp(-c B log b). $
The same holds at depth five if each gate in $U$ has at most a fixed number of distinct neighbors in $V$, with no restriction on multiplicities beyond the wire budget. In particular the depth-four conclusion always holds for linear _total_ wires.

At depth four with $W<=C M$ but only $L<=(1-eta)M ln 2$, the conclusion holds with $K_0=exp(-c B)$. At unrestricted depth five under these latter hypotheses it holds with $K_0=exp(-c M/(b^J (log b)^(J-1)))$ for some fixed power of two $J>=1$. Constants may depend on the fixed model and budget parameters.

*Entropy and sharpness.* Let $r$ be the absolute correlation of the selected circuit. With Shannon and Rényi entropies in bits, for $0<=s<1$,
$ r<=sum_w min(p_w,K_0)<=(K_0 2^(H_s(w)))^(1-s), quad H(w)>=(r-K_0)/(1-K_0) log(1/K_0). $
For the first bound sum $p_w^s K_0^(1-s)$ on the support. For the second, $-p log p$ dominates $log(1/K_0)(min(p,K_0)-K_0 p)/(1-K_0)$: use the chord on $[K_0,1]$ and compare directly below $K_0$. Thus constant advantage at linear total cost at depth four needs $Omega(B log b)$ bits even in Shannon entropy. This is sharp. Send the odd set of the addresses; its support size is at most $sum_(j<=B) binom(M,j)<=(e M/B)^B$. For this message the output is just parity of the indicated table bits, using unary copies and a symmetric gate. Even a sum of single-address contributions suffices: add unit vectors modulo two.

The fractional symmetric-output condition is genuinely different. Suppose $B b/M+alpha<=1-eta$ for some fixed $alpha>0$. There is a family of $exp(O(B))$ sets of $floor(alpha M)$ labels covering every address tuple, meaning that one set contains all its entries. A random set contains the at most $B$ distinct entries with probability at least $(alpha/2)^B$ eventually, so $ceil((alpha/2)^(-B)(B ln M+1))$ trials suffice by a union bound. Send the index of a covering set. Pass all $B b$ address bits and just those table bits to the penultimate layer by unary copies. Multiplicities $1,2,4,dots$ at a symmetric output encode these $n'=B b+floor(alpha M)$ bits, with $L=n' ln 2$. Its truth table answers exactly. This matches the $Theta(B)$ scale in this regime, not for every address density, and uses exponentially many output wires.

== One moment for all fibers

Fix $w$. Restrict addresses, always leaving the table independent. In the path estimate of Theorem 5 each fixed path $j$ now has a version $Q_(j,v')$ for each possible table message $v'$, obtained by multiplying its signed indicator by $bold(1)[u(X)=w-v']$ on the restricted tuples. The actual table chooses one $v'$ for all selected paths. For every positive even $t$,
$ sum_(v') EE abs(Q_(j,v'))^t <= EE product_i abs(L_i)^t. $
Indeed expand first and average the signs. For each surviving tuple of $t$ draws, at most one label is consistent with every draw. Taking absolute values of its coefficient therefore costs at most one. Thus the same maximum bound applies over paths _and_ labels with no new factor. Discard the common sign from pinned rows after taking absolute values. In particular if the log path count is at most $D$, the number of splits at most $h$, and $D/k -> infinity$ for $k$ retained rows, the explicit estimate of Theorem 5 gives
$ U(D)^k exp(h ln 2+o(k)). $
Here $U(D)$ is the variational base, not the layer. This use of the estimate allows $h=O(k)$. If the support saturates the budget use the trivial bound one. For each of the estimates below, exceptional restrictions are charged at their unconditional probability. The trivial bound $p_w$ is taken separately, after averaging over restrictions.

== Sunflowers at depth four

Use the first pins of Section 8 with $t=floor(b/4)$. Mark a free bit if it belongs to at least $d_0$ surviving auxiliary occurrences. For any fixed $beta>0$ choose the constant $d_0$ large enough that except with probability $exp(-Omega(M))$, at most $beta B$ rows have fewer than $b/8$ unmarked free coordinates. Indeed the same sampling proof there uses at most $ceil(n/d_0)$ occurrences from a list of $n<=f_* C M$. The log number of candidate subfamilies is $O((M/d_0)ln d_0)+O(ln M)$, which can be made smaller than the fixed exponential saving for covering $beta B b/32$ bits. This argument precedes any conditioning on the loads below.

Choose
$ 0<a<min(epsilon,1/(8d_0^2),1/8), quad T=b^(1-2a), quad p=b^(-3a), quad u_0=ceil(2 log b). $
Call gates in layer two with at least $T$ outgoing wires to $P$ expensive. There are $O(B b^(2a))$. For each eligible bit in a nondeficient row take the set of expensive destinations of its surviving occurrences. Pad each indexed set to size $d_0+1$ by private dummy elements, to handle repetitions and empty sets. The sunflower lemma of Erdős and Rado \[ER\] gives $Omega_(d_0)(b^(1/(d_0+1)))$ sets with a common core and pairwise disjoint petals. For completeness, more than $l! (r-1)^l$ distinct $l$-sets force an $r$-sunflower. Otherwise a maximal disjoint family has size at most $r-1$; one of its at most $l(r-1)$ elements occurs in more than $(l-1)!(r-1)^(l-1)$ sets. Delete it there and induct, starting at singletons. Remove the dummies from the resulting flower.

Independently sample each expensive gate with probability $p$. A row's petals are disjoint, so the number fully sampled dominates a binomial with mean at least
$ Omega_(d_0)(b^(1/(d_0+1)-3a d_0)) = omega(u_0). $
The expected number of sampled gates is $O(B b^(-a))$. On any prescribed set of $Theta(B)$ eligible rows, the expected fraction failing to supply $u_0$ successful petals tends uniformly to zero. Hence a deterministic choice has both $o(B)$ sampled gates and $o(B)$ failures. This is averaging, not independence between rows.

Take $beta=1/8$ and retain $k=floor(B/2)$ eligible successful rows, also avoiding first-stage overload failures as specified next. Keep $u_0$ successful bits in each. Choose these coordinates before revealing any further values; pin all other bits. Split on the sampled gates and all retained cores, at most $h<=o(B)+d_0 k$ hubs. Every expensive gate with a live input is covered. There are at most $m=d_0 k u_0$ live bottom occurrences and at most $m T+m$ known inputs to $P$ after splitting, counting skips. The threshold output has at most $2^(k u_0)$ domain points. Including all local rules and labels, the log path count is
$ D<=L+O(h+k u_0+m T)=O(M/b^a). $
Use an upper budget of order $M/b^a$, so $D/k->infinity$.

At depth five with at most $d_1$ distinct $V$ neighbors per $U$ gate, use the same argument with expensive gates in both layers, using degrees to $V,P$ together in $U$ and to $P$ in $V$. Include in a bit's set all expensive direct destinations in either layer and expensive $V$ neighbors of its $U$ destinations. Replace the neighborhood bound by $d_0(1+d_1)$ throughout, shrinking $a$ accordingly. Split first in $U$, then in $V$. Reached nonhub gates in $U$ send at most $m T$ occurrences forward. At most $(1+d_1)m$ distinct $V$ gates are reached, so after the second split their remaining cost in outgoing wires is at most $(1+d_1)m T$. This also counts repeated wires into those gates at the first step, not just distinct neighbors.

== Two rounds of overload trimming

We need a failure exponent of order $B log b$, not just $B$. All deletions of mass in this argument are analytic bounds; the true rows are never resampled from truncated laws. Put $s=a/8$. Process the $B$ first-stage row laws $P_i$ in order. Before each row let $A_i$ be the set of labels whose cumulative _untrimmed_ load exceeds $b^(2s) B/M$. Its size is at most $M/b^(2s)$. The conditional expectation of $P_i(A_i)$ is at most $b^(-2s)$, since the next row is independent with uniform mean. The conditional probability that this exceeds $b^(-s)$ is at most $b^(-s)$. The chance of at least $B/8$ failures is at most $2^B b^(-s B/8)$. Avoid these rows in the preceding choice. Deleting mass on $A_i$ leaves maximum cumulative load at most $b^(2s) B/M+2^(-t)$: a column overshoots only once. Thus for every set $A$ the retained rows satisfy
$ 1/k sum_i P_i(A)<=b^(-s)+O(b^(2s) abs(A)/M). $

Condition on the full first transcript and the coordinate choices. The final independent row laws $P'_i$ have means $P_i$. Repeat with threshold $b^(4s) k/M$ and sets $A'_i$ defined before each row. Let $I_i$ mark $P'_i(A'_i)>b^(-s/2)$, with conditional probability $p_i$ given earlier rows. Pathwise, by inclusion in the final overload set $A'$ of size at most $M/b^(4s)$,
$ sum_i p_i <= b^(s/2) sum_i P_i(A'_i) <= b^(s/2) sum_i P_i(A') = O(k b^(-s/2)). $
For $lambda=(s/4) ln b$, successive conditioning gives $EE exp(sum_i (lambda I_i-(e^lambda-1)p_i))<=1$. Hence at least half the rows pass except with probability $exp(-Omega(k log b))$.

On those passing rows remove at most $b^(-s/2)$ mass each. Their normalized pool now has largest entry $O(b^(4s)/M)$, since the overshoot is at most $2^(-u_0)$. For every feasible $z$ of Theorem 5, $sum_j z_j^2<=2D$ by $I(x)>=x^2/2$. Cauchy–Schwarz bounds the average of the _original_ $m_i(z)$ on the passing rows by
$ b^(-s/2)+O(sqrt(b^(4s) D/M))=b^(-Omega(1)). $
The other means are at most one. AM–GM gives $U(D)<=b^(-Omega(1))$, absorbing $h ln 2=O(k)$ and proving the first estimate.

== Fractional output budgets

Take $beta=eta/64$ and fix the incidence threshold $d_0$ for this value. At a chosen scale $k$ sample $k$ rows uniformly, independently of the first pins. Require at least $k'=floor((1-3beta)k)$ retained rows. With probability $1-exp(-Omega(k))$ at most $2beta k$ are deficient, provided the global deficient fraction is at most $beta$. Choose any $k'$ successful rows before further revelation. For a final dimension $u_0$ with $k 2^(u_0)/M$ sufficiently large, the pooling proof of Section 8 applies: the first estimate is on the original sample _before_ deletion and the second on the retained rows conditional on the first pins. Both expected deviations are arbitrarily small since $k 2^t/M$ diverges at our scales. Thus except with probability $exp(-Omega(k))$ the final total variation distance is below $eta/4$. With $D<=(1-eta/2) M ln 2$ this gives $U(D)<=1-gamma$ for a fixed $gamma>0$. We can afford $h<=gamma k'/2$ splits.

At depth four take $k=floor(B/R)$ for fixed constants $R>=1$. Choose $c>0$ sufficiently small that $K d_0 c<eta (ln 2)/16$, using the local cost $K$ of Section 4. Choose $Lambda$ so large that $C k/Lambda<=gamma k'/4$. Take sufficiently many fixed scales with successively larger $R$ to make the degree bands
$ [c M/k, Lambda M/k) $
disjoint, with one band having total outgoing degree to $P$ at most $eta M (ln 2)/(16K)$ by summation. Fix this scale. Split all gates above the band. Describe the reached band gates' outgoing wires only once each, not once per incoming path. Below the band apply the sunflower selection to gates of degree at least $T$, with $u_0=ceil(2 log b)$ and $0<a<min(1/(8d_0^2),1/8)$. Choose the flowers on the sampled eligible rows; $o(k)$ failures can be deleted. Split only the sampled gates, not their cores. The at most $d_0 k$ core gates cost at most $d_0 c M$ outgoing wires; lighter gates together cost $o(M)$. Including output and all other descriptions gives the required $D$ and $h$. Since $k=Theta(B)$ this proves the second depth-four estimate.

At unrestricted depth five use scales $x=M/k$ up to integer rounding. More precisely set $x_0=C_1 b$ with $C_1>2/c_0$, $x_(j+1)=C_2 x_j^2 log x_j$, and $k=floor(M/x_j)$. For any fixed number of steps $k<=B$ and $k=M/b^(O(1))$. Set $u_0=ceil(2 log x_j)$, $l=c sqrt(x_j/(log x_j))$, $H=Lambda x_j$. Split all gates of $U,V$ of degree at least $H$ as defined in Section 6; $Lambda$ large gives the required split count. For sufficiently small $c>0$ and sufficiently large $C_2$ the bands $[l,H)$ are disjoint across scales. At some scale both the number of bottom occurrences into band gates of $U$ and the outgoing count from band gates of $V$ to $P$ are at most $xi M$, for an arbitrarily small fixed $xi>0$, by taking sufficiently many scales. Mark also any free bit in a surviving occurrence into the first band. As in Section 8, $2^(f_* xi M)$ subfamilies and the joint survival estimate keep the total deficient fraction below $beta$ with exponentially small failure, choosing $d_0$ for half the tolerance and $xi$ small. No sunflower is required here.

The two successive splits give $m<=d_0 k u_0$ live bottom occurrences, $O(m l)$ known inputs to $V$ or direct to $P$, and at most $m l^2+xi M$ inputs to $P$ after the second split (direct skips are included since $l>=1$). Thus $D<=L+O(xi M+d_0 c^2 M)+o(M)$ as required. The choices are consistent: fix $d_0,gamma,Lambda$, then $xi,c$, then the spacing and number of scales. For final index $j_*$, iteration gives $x_(j_*)=Theta(b^J(log b)^(J-1))$ with $J=2^(j_*)$. Taking the smallest retained count gives the claimed uniform bound. #h(1fr) $square$

*Intermediate budgets and bounded reach.* At depth four and also with the bounded $U$-to-$V$ neighbor condition, the bound throughout $L<=(1-eta)M ln 2$ is in fact
$ K_0=exp(-Omega(B(1+log(1+M/(L+B))))). $
To see this, use a fixed small $a$ from the neighborhood condition alone and put $R=min(b^a,M/L)$, taking $M/0=infinity$. For $R$ above a sufficiently large constant the path cost is $O(M/R)$. In both overload passes replace $b^s$ by $R^(1/8)$ throughout, including in the exponential parameter. The failure bounds become $exp(-Omega(B log R))$ and the last average is $O(R^(-1/16)+R^(-1/4))$. The constants are uniform since $M/(k R)$ diverges and $R<=b^a$. For bounded $R$ use the fractional proof above. At depth five with bounded reach use the same constant scales as for depth four, forming the band for both layers by total outgoing mass to subsequent nonoutput layers. Include expensive successors even of expensive $U$ in each neighborhood. Charge band gates once by total mass. All reached nonsplit expensive gates below the band in either layer are core members; their degrees cost at most $d_0(1+d_1)c M$, and light costs remain $O((1+d_1)m T)$, counting the incoming multiplicities and outgoing degrees separately. Choose $c$ smaller by the enlarged neighborhood factor. This gives the required fractional bound at bounded reach. Finally $1+log R$ is comparable to the displayed logarithmic factor. No matching upper construction at all intermediate prices is asserted.

= The price of reading address bits

Forget circuit depth and size. A decoder sees the whole table $g$ for free and may read at most $t$ of the $B b$ individual address bits. Each choice can depend on the table, the transcript and all previous answers. An encoder knows all addresses but not the table. First consider an arbitrary fixed message $u(X)$ with at most $2^r$ values. Let $C_*(t,r)$ be the greatest absolute correlation over both the fixed encoder and the decoder. Worst-case probe budgets are used throughout. Random coins independent of the inputs cannot improve the optimum, by fixing them.

*Theorem 8.* Uniformly for $0<=t<=B b$ and $r>=0$, put $a=B-t/b$ and $l=log b$. Then
$ log C_*(t,r)=-1/2 max(0,a l-r)+O(B). $
Thus reading up to a fixed fraction $alpha<1$ of all address bits leaves a cost of $(1-alpha)B log b+O(B)$ bits for any fixed positive advantage, even up to exact computation. This applies to a circuit with an additive total as well: given the table one can form the total from $u(X)$, whose image size is at most that of the total by fixing any table. Count all directly visible address bits, not just a designated subset. This theorem has no limitation on later computation.

The fixed-message distinction matters. An address-dependent array with a bit for every possible table could answer in one table-selected probe to that array. Such a probe is not a one-bit message. We will also quantify the effect of explicit communication back to the encoder.

This is related to decision trees with preprocessing \[GHLPY\] and cell sampling \[PTW\]. The obstacle here is that the query tree depends on the very signs over which one would like to use orthogonality. Enumerating the pinned values of all its leaves would be too costly. Instead we cover sets of _unread_ bits at a row-dependent price, and put a single weight on the addresses that controls all resulting parity distributions, including unlikely inputs.

== Covering read patterns

Put $ell=ceil(4l)$. A mask leaves exactly $ell$ free bits in each of $m$ rows, none elsewhere. There are fixed families $cal(F)_m$ such that every read pattern of size at most $t$ misses some mask in their union. For $s_m=(m-a)l/B$ the nonempty families satisfy
$ s_m>=-3, quad ln abs(cal(F)_m)<=O(B(4+s_m)^2). $

For a particular pattern let $q_i$ be the unread fraction in row $i$, set to zero if below $2ell/b$. Thus $sum_i q_i>=a-2ell B/b$. Write $n(x)=cardop \{i:q_i>=x\}$ for $0<x<=1$. Maximize
$ (n(x)-a)l/B+log x. $
A maximum occurs at a positive $q_i$ or at one. Its value is at least the integral over the unit interval, hence at least $-2ell l/b-1/(ln 2)>=-3$ eventually. Put $m=n(x)$ and $s=s_m$. Then $log(1/x)<=s+3$. By maximality,
$ sum_(q_i<x) q_i = integral_0^x (n(y)-m) dif y <= B/l integral_0^x log(x/y) dif y = (B x)/(l ln 2). $
Consequently $sum_(q_i>=x)(1-q_i)<=(m-a)+2ell B/b+(B x)/(l ln 2)<=(B/l)(s+3)$. Since $q log(1/q)<=(1-q)/(ln 2)$, splitting each logarithm with weights $q_i$ and $1-q_i$ gives
$ sum_(q_i>=x) log(1/q_i)<=(s+3+1/(ln 2)) sum_(q_i>=x)(1-q_i). $

A uniform mask on $m$ rows chooses precisely these rows with probability at least $2^(-B)$. In each, avoiding all reads has probability $binom(b q_i,ell)/binom(b,ell)>=q_i^(2ell)$: for $0<=j<ell$, $(b-j)/(b q_i-j)<=1+2(1-q_i)/q_i<=q_i^(-2)$. Thus success probability at this $m$ is at least $exp(-C B(4+s)^2)$ for an absolute $C$. For each eligible $m$ sample $ceil((B b+1)exp(C B(4+s_m)^2))$ masks. The chance of missing a given pattern is at most $exp(-B b-1)$, so some choice covers all $2^(B b)$ possible patterns. This includes the empty mask if needed.

== A common weight for every cylinder

Fixing all bits outside one mask gives a cylinder $A$. Write $R$ for its free rows, $S_R$ for their odd set, $p_i$ for the uniform law on their respective subcubes, and $lambda_z=sum_(i in R)p_i(z)$. We claim there is one positive weight $W_0(X)$ with $EE W_0<=exp(O(B))$ such that for every such cylinder and every set $T$,
$ EE [bold(1)[S_R=T]/W_0(X) mid A] <= e^m b^(-m). $
All cylinder averages are on the original independent fair bits, before imposing message consistency.

First list $exp(O(B))$ functions $h>=1$ on words, each of uniform mean $O(1)$, so that for each cylinder one list member dominates $b lambda_z$ at all words. Take $n=ceil(K B/b^2)$ with a sufficiently large constant $K$. List
$ h=1+2b hat(lambda), quad hat(lambda)=(B/n) sum_(j=1)^n P_j, $
where each $P_j$ is either zero or uniform on any dimension-$ell$ subcube. The count is at most $(1+3^b)^n$ and the means are at most $1+2b B/M$. To see coverage, sample each $P_j$ independently by choosing one of the $B$ rows uniformly, using zero for nonfree rows. At $lambda_z>=1/b$ the sum of the independent $[0,1]$ variables $b^4 P_j(z)$ has mean at least $n b^3/B>=K b$. A multiplicative Chernoff bound and a union bound over $2^b$ labels give one choice with $hat(lambda)_z>=lambda_z/2$ at every such label. The smaller loads are covered by one.

Let $D(X)$ be the set of distinct words over _all_ rows, and put
$ W_0(X)=max_h b^(B-abs(D(X))) product_(z in D(X)) h(z). $
For fixed $h$ expose rows successively. A fresh word multiplies the product by $h(z)$ and a repeated word by $b$. The conditional mean multiplier is at most the mean of $h$ plus $b B/M=O(1)$. Summing over the list proves the claimed expectation. With $D_R$ the distinct free-row words, $B-abs(D(X))>=m-abs(D_R)$. Using the dominating list member and $h>=1$ on a cylinder yields
$ W_0(X)>= b^m product_(z in D_R) lambda_z. $
If $S_R=T$ and $D_R=T union J$ with $J$ disjoint from $T$, each label in $T$ needs one witness and each in $J$ two. Sum over injections of these labeled witnesses into rows, then enlarge the sum of products to all assignments. By independence the event has probability at most $product_(z in T)lambda_z product_(z in J)lambda_z^2$. Divide on each feasible event by the weight bound, whose factors there are positive. Summing in $J$ gives at most $b^(-m) product_z(1+lambda_z)<=b^(-m)e^m$, as claimed.

== Choosing the cylinder after seeing the table

For each message $u$ and table $g$ run the decoder on all address strings, completing infeasible histories arbitrarily within budget. At every leaf choose a mask missing the probes. Refine the leaf by fixing all bits outside that mask. Each resulting piece is a _whole_ cylinder, since those fixed bits force the path. Call this partition $cal(P)_(u,g)$. For every candidate cylinder, write $mu(A)=Pr[X in A]$ and define
$ w_(u,A)=EE [W_0 bold(1)[u(X)=u] mid A], quad Q_(u,A)(g)=EE [bold(1)[u(X)=u] chi_(S_R)(g) mid A], $
where $chi_T(g)=product_(z in T)g_z$. The remaining rows contribute just a common sign. These polynomials are fixed independently of the table. Cauchy–Schwarz on each coefficient and the weight bound give by Parseval
$ norm(Q_(u,A))_2^2=sum_T Pr[u(X)=u,S_R=T mid A]^2<=e^m b^(-m) w_(u,A). $
Write $Z_(u,A)=Q_(u,A)/sqrt(w_(u,A))$, zero for zero weight. Taking absolute values on the pieces and applying weighted Cauchy–Schwarz gives
$ Corr^2 <= (EE W_0) EE_g sum_u sum_(A in cal(P)_(u,g)) mu(A) abs(Z_(u,A)(g))^2. $
Indeed for every $g$, the corresponding sum of $mu(A)w_(u,A)$ is exactly $EE W_0$, since the partitions cover the full space and the indicators choose the true message.

For the other sum fix $u$ and insert an independent uniform point $x$ to sample the selected cylinder. For each mask $F'$ there is exactly one cylinder $A_(F')(x)$ containing this point with that mask. The sampled square is at most
$ sum_(m:cal(F)_m != emptyset) max_(F' in cal(F)_m) abs(Z_(u,A_(F')(x))(g))^2. $
No count of the pinned values is needed. For fixed $x,u,m$ take $p=2+2ceil((ln abs(cal(F)_m))/B)$. Each polynomial has degree at most $m$. Bound the maximum by the $p$-norm and apply Bonami as in Section 2. The expected maximum of squares is at most
$ abs(cal(F)_m)^(2/p)(p-1)^m e^m b^(-m)<=exp(O(B)) b^(-a) 2^(-s_m B)(4+s_m)^(2B)<=exp(O(B)) b^(-a), $
since $2^(-s)(4+s)^2$ is bounded for $s>=-3$. Summing over at most $B+1$ row counts and $2^r$ messages gives $Corr^2<=exp(O(B)) 2^r b^(-a)$. At no point did we condition the table signs on the selected path.

== Attainment

Read the first $floor(t/b)$ complete addresses, fixed publicly in advance, leaving $n=ceil(a)$ rows. There are $N_0$ possible odd sets on these rows, with $log N_0<=n l+O(B)$ by $sum_(j<=n)binom(M,j)<=(e M/n)^n$ for $n>0$ and $n log(B/n)=O(B)$. Partition the sets into at most $floor(2^r)$ bins of size at most $K=ceil(N_0/floor(2^r))$. Send the bin. Conditional on any nonempty bin the unknown product has mean polynomial $P(g)=sum_T p_T chi_T(g)$ with nonnegative coefficients summing to one. Thus $norm(P)_2>=K^(-1/2)$. Interpolation and Bonami give
$ norm(P)_2<=norm(P)_1^(1/3) norm(P)_4^(2/3)<=norm(P)_1^(1/3) 3^(n/3) norm(P)_2^(2/3). $
Predict its sign times the known product, achieving correlation at least $3^(-n)K^(-1/2)$. This proves the matching estimate; singleton bins give exact answers. At zero probes the exact minimal number of messages is $sum_(j<=B, j equiv B " mod " 2)binom(M,j)$ since distinct odd sets give distinct characters and every indicated set occurs. Conversely at zero message bits the single parity table $g(z)=(-1)^(sum_i z_i)$ forces every address bit to be read for exact computation. #h(1fr) $square$

= Charging feedback

In a public binary protocol tree the next speaker or termination is specified by the public transcript. Allow up to $r$ bits from the address encoder to the decoder and up to $q$ bits back in arbitrary rounds. These budgets and $t$ are nonnegative integers. Only the decoder sees the table and makes private address probes, before, during or after the conversation. Repeats count. Neither timing, the probe locations, their number nor the answers provide uncharged feedback. Local computation is free and the decoder outputs. Compare the asymmetric communication setting of Miltersen, Nisan, Safra and Wigderson \[MNSW\].

*Theorem 9.* With $a=B-t/b$ as above and $r>=1$, the optimal absolute correlation satisfies
$ log C_*(t,r,q)=-1/2 max(0,a Lambda_q-r)+O(B), quad Lambda_q=max(0,log(M/max(B,q))). $
If $t<B b$ the minimum forward cost for exact prediction is at least one and equals $a Lambda_q+O(B)$. For $t=B b$ no communication is needed. With $r=0$ feedback is useless, so the zero-message estimate of Theorem 8 applies regardless of $q$.

*Consistency.* Pad each terminal transcript to the two directional budgets with dummy zeros in fixed order. The two directional strings reconstruct a unique public path without an extra interleaving factor. For each forced incoming string $u$ of length $r$ run the decoder on all addresses, completing unreachable histories within budget. At fixed $g$ its private leaves determine both the response string $v$ of length $q$ and the output. Let $A_(u v)(X)$ indicate that the encoder receiving $v$ emits $u$. This indicator does not use $g$. For each $X,g$ exactly one forced string is consistent with its resulting responses: induction at successive public nodes recovers the genuine path.

Replace the message indicator in $Q,w$ of Theorem 8 by $A_(u v)$, using the response attached to each refined cylinder. The first weighted sum is still $EE W_0$ by unique consistency. For fixed $x,u,m$ now maximize over $N'=2^q abs(cal(F)_m)$ mask and response pairs at the unique cylinder containing $x$ for each mask. With $p=2+2ceil((ln N')/B)$, $s=s_m$ and $D=max(1,q/B)$ the expected maximum of squares is at most
$ (N')^(2/p)(p-1)^m(e/b)^m<=exp(O(B)) b^(-m)((4+s)^2+D)^m. $
If $D<=b$, divide by $(D/b)^a$. Since $m<=B$, the remaining factor apart from $exp(O(B))$ is bounded by the $B$th power of
$ (D/b)^(s/l)+(4+s)^2 2^(-s)D^(s/l-1). $
The first term is at most eight even at negative $s$; the second is bounded since $-3<=s<=l$. Sum over row counts and the $2^r$ strings. Now $log(b/D)=Lambda_q+O(1)$. For $D>b$ the balance assumption gives $Lambda_q=O(1)$, so the trivial bound suffices.

*Matching communication.* Read the first $floor(t/b)$ whole rows, fixed in advance, and keep their signs, leaving $n=ceil(a)$. Stop for $n=0$; for $q<B$ use the bin construction of Theorem 8. Otherwise put
$ A=2^((r-1)/n), quad J=min(M,max(n,floor(n A/e))), quad k=floor(q/n). $
Partition the words into $J$ nonempty balanced classes. The encoder sends an $n$-subset of classes containing all occupied residual classes, padding with the least unused class labels. This costs at most $r-1$ bits: if $J>n$ use $binom(J,n)<=(e J/n)^n$. Subdivide every class in advance into up to $k$ balanced nonempty blocks, using all $k$ if possible. The decoder returns the majority signs of all blocks in the selected classes in canonical order, breaking ties by a fixed sign. This costs at most $n k<=q$ bits. The encoder returns the product of the corresponding majorities over all residual addresses with multiplicity, in one bit.

Condition on the ordered block labels of the residual addresses. The class selection is fixed and the addresses are independently uniform in their blocks. For a block $H$ of occupancy $c>0$ the conditional correlation factor given $g$ is $abs(bar(g)_H)^c$, where $bar(g)_H$ is its mean sign. By independence between blocks and Jensen the correlation is at least $(3h)^(-n/2)$ for largest block size $h$: a sum $S$ of $j$ fair signs has $EE S^2=j$, $EE S^4<=3j^2$, hence $EE abs(S)>=sqrt(j/3)$ by interpolation. Repeated addresses require no exception. If $J=M$ then $h=1$; otherwise $J>=n A/(2e)$, $k>=q/(2n)$ and $h<=ceil(M/(J k))<=1+4e M/(q A)$. This proves the lower estimate, since replacing $a$ by $n$ changes the main term by $O(log b)$.

For exactness when $q>=B$ use instead $J=max(n,ceil(M/k))$ classes. Send the covering subset, receive every selected entry, then send the exact residual parity. The forward cost is $1+ceil(log binom(J,n))<=a Lambda_q+O(B)$ since $J/n<=1+2M/q$. For smaller feedback send the residual odd set. The converse follows from the correlation bound and the parity table. #h(1fr) $square$

= Exact communication without probes

Here we sharpen the $O(B)$ in Theorem 9 when $t=0$. Identify each table and odd set with a binary vector of length $M$. The answer bit is their inner product modulo two. For any family $S$ of possible odd sets let $A_q(S)$ be the minimum number of affine spaces of dimension at most $q$ covering it. Computation, including finding a covering space, is still free.

*Theorem 10.* Suppose $abs(S)>=2$. The least forward bit budget for zero error and no private probes is
$ R(0,q)=cases(ceil(log abs(S)) & q=0, 1+ceil(log A_q(S)) & q>=1). $
In particular one feedback bit never saves a forward bit. For the original family a single forward bit suffices exactly when $q>=M-1$ for $M>=4$.

*Proof.* For zero feedback distinct characters must be distinguished. With feedback send a covering index, receive the table's inner products with a basis of the direction space, then send one bit giving the direction contribution. The decoder knows the affine offset. When $q>=M$ this suffices with one forward bit, necessary since the answer can depend on the addresses.

Suppose $1<=q<M$. Fix coins correct on all inputs, possible by finiteness. Take one encoder input per odd set. Pad to exactly $r$ encoder bits as before. Without private probes every public node has a rectangle of feasible input pairs: a bit restricts only its sender's side. Start with all nonzero tables. Stop immediately before the last encoder bit. Up to that point retain every nonempty child at encoder nodes, but at each decoder node keep only the child containing more of the surviving tables, breaking ties arbitrarily. Every encoder input still reaches some last encoder node. There are at most $2^(r-1)$ such nodes. At each, at least $ceil((2^M-1)/2^q)=2^(M-q)$ nonzero tables remain, so their span has dimension at least $M-q+1$.

Fix one such node and one of its input sets $s_0$. On each surviving table $g$ the vector $((s-s_0) dot g)_s$ over its encoder inputs is zero or the same fixed vector of last-bit differences: for this table the decoder has only the last response left to learn, so even after further decoder messages its output is $alpha_g+beta_g b(s)$ over the binary field for last response $b(s)$. Thus the linear map with rows $s-s_0$ has rank at most one on the span of the surviving tables. Its full rank is at most $1+(q-1)=q$. These inputs lie in an affine space of dimension at most $q$, proving the lower bound. A line covers any two points, giving the one-feedback-bit assertion. The full odd-set family has affine dimension $M-1$: differences include every pair by varying one address and all have even weight. #h(1fr) $square$

== How sharp is counting?

Write $N(m,B)=sum_(j<=B, j equiv B " mod " 2) binom(m,j)$, with out-of-range terms zero. For $1<=q<M$ set $d=q+1$. For $1<=B<=M/2$ in our scaling,
$ log(N(M,B)/N(d,B)) <= R(0,q)-1 <= log(N(M,B)/N(d,B))+O(log B). $
Indeed a projection onto at most $q$ coordinates is injective on each affine space of dimension at most $q$, by independent columns of a basis matrix. Projected weights are at most $B$, giving at most $sum_(j<=B)binom(q,j)=N(d,B)$ possibilities by Pascal's identity.

For each allowed weight $j$ put $k_j=min(j,floor(d/2))$ and $K_j=binom(d,k_j)$. Adjoin a fixed $(j-k_j)$-set to all $k_j$-subsets of a disjoint $d$-set. There is room: when $k_j<j$ their union has size $j+ceil(d/2)<=2j$. The family lies in a translate of the even subspace on the $d$ positions. With $V_j=binom(M,j)$, at most $ceil((V_j/K_j)(1+ln V_j))$ permutations cover the layer, since independent uniform permutations leave fewer than one uncovered set in expectation. The ratios $V_j/K_j$ are nondecreasing up to $B$: consecutive ratios grow by $(M-j)/(d-j)$ until the denominator stops growing. Since $N(d,B)<=(B+1)K_B$ and $V_B<=N(M,B)$, the number of spaces is at most $(B+1)^2(2+B ln M)N(M,B)/N(d,B)$. Apply Theorem 10.

The additive logarithmic uncertainty here is necessary. Drop the last coordinate, determined by parity. The family becomes the entire ball of radius $B$ in $m=M-1$ bits. Affine covers transfer both ways by projection and the affine parity completion. With $h=m-q$ we have
$ A_q(S)>=min(B+1,2^h). $
Indeed, if at most $B$ flats cover the ball but miss a point, choose one affine equation per flat holding there and violated at that point. Simultaneously violating all the equations is consistent and has a solution of weight at most the number of equations, by choosing independent columns. This contradicts coverage. Covering the whole cube needs at least $2^h$ flats. A partition by the first $h$ bits attains that number. When $(B+1)h<=m$, another cover uses $B+1$ disjoint blocks of size $h$, requiring a respective block to vanish. In particular take $h=floor(log B)$. The coordinate partition attains equality since $2^h<=B+1$. Thus $R(0,q)=1+h$ whereas the counting logarithm is $O(B h/M)=O(1)$ since $binom(M,j)/binom(M-h,j)<=(1+h/(M-h-B+1))^B$ for $j<=B$.

For comparison, positive private probe budgets behave differently. Without any feedback, one bit suffices for exact computation with $B b-ceil(B/2)$ probes. Send the parity of the last bits of the rows. Read all other bits. In each row the remaining factor is $c_i(-1)^(d_i X_(i,b))$ with known sign $c_i$ and bit $d_i$. Read the smaller group of last bits indexed by $d_i=0,1$; the advice gives the other parity. The rectangle converse above does not apply to such adaptive probing.

== The first bit and arbitrary address distributions

Unlike a one-way XOR game with a local sign at each player \[JPV\], only the decoder outputs here. Sending the encoder's sign therefore costs a bit.

*Theorem 11.* Allow any joint address law independent of the fair table. Order the odd-set probabilities $p_i$ decreasingly, padding by zeros. For $r>=1$ put $K=2^r$, $H=sum_(i<=K)p_i$ and $T=(K sum_(i>K)p_i^2)^(1/2)$. Then
$ (H+T)/(4sqrt(3))<=C_*(0,r,q)<=min(1,H+2^(q/2) T). $
Thus without feedback the logarithm is determined to additive $O(1)$ for every such law.

*Proof.* Discard the first $K$ supports at cost $H$. For each forced forward string $u$ write $G_(u v)$ for tables responding with $v$. These sets partition the tables for each $u$. Write $p_(u v,i)$ for the mass of encoder inputs of odd set $S_i$ consistent with $u$ on receiving $v$. For fixed $v$ the encoder indicators partition its inputs. The tail contribution on this rectangle is at most
$ sqrt(Pr(G_(u v))) (sum_(i>K) p_(u v,i)^2)^(1/2) $
by Cauchy–Schwarz and Parseval on the full table cube. Sum by Cauchy–Schwarz using $sum_(u,v)Pr(G_(u v))=K$ and $sum_u p_(u v,i)^2<=p_i^2$.

For the lower bound ignore feedback. Place the ordered supports cyclically in $k=K/2$ bins and assign each an independent random sign $epsilon_i$, to be fixed publicly. Send its bin and sign. The decoder multiplies that sign by the sign of $sum_(i " in bin")epsilon_i p_i chi_(S_i)(g)$. Averaging over the signs at fixed table gives at least $1/sqrt(3)$ times the sum of the Euclidean norms of the bin vectors, by the same second and fourth moment interpolation as before. Fix an assignment attaining this average over tables. The sum of norms is at least $sum_(i<=k)p_i>=H/2$. Each bin's squared norm also dominates $1/k sum_(i>k)p_i^2$: every entry of a block of $k$ consecutive entries dominates every entry of the following block. Thus the sum is at least $T/sqrt(2)$, proving the claim. #h(1fr) $square$

For uniform independent addresses and $t=q=0$, zero bits give $EE abs(bar(g))^B$ with $bar(g)=M^(-1)sum_z g_z$. One bit gives within constant factors of $norm(p)_2=(EE abs(bar(g))^(2B))^(1/2)$ by Parseval and Theorem 11. The gain is exponential:
$ log(C_*(0,1,0)/C_*(0,0,0))=B/2+O(1+B^2/M). $
Indeed in the $2j$-th moment of $bar(g)$, pairing equal indices bounds the moment above by $(2j)!/(2^j j! M^j)$; counting only distinct pairs gives the same bound from below times $product_(i=0)^(j-1)(1-i/M)$. Stirling's formula gives $ln EE abs(bar(g))^s=(s/2)ln(s/(e M))+O(1+s^2/M)$ for even $s<=2B$. For odd $s=B$ sandwich the $s$-norm between the adjacent even norms before raising to power $s$. Substitution proves the estimate.

= A sharp scale boundary at depth five

Return to the description question of Section 10, not the prediction of lookup parity. A description is a path domain and a fixed sign function there. The list is common to all tables for given pins. Probe choices may use the entire table, the pins and previous answers. The following obstruction needs only two parity layers below the products. Unlike Theorem 6 it separates table pairs outside small Hamming balls, not every distinct pair.

*Theorem 12.* Fix $lambda,Delta>0$, $P_0>lambda/2$, and take
$ lambda<=A<=b/(2 log b), quad H=floor(M/b^lambda), quad J=1+floor((log(A/lambda))/(log(5/4))). $
There is one depth-five circuit of $O(M J)$ total wires with layers literal, XOR, XOR, three-input AND, XOR. Its bit $Q(x,Y)$ is linear in the table and of degree at most two in the addresses. For any pins leaving $a>=M/b^A$ address bits free let $m=min(a,H)$. Allow $h$ probes per path with
$ p_*=m-2h>=max(m b^(-lambda/40),(sqrt(2)+Delta)sqrt(M)). $
On every nonempty path domain $D$ for any realizing table, and for all tables $Y,Y'$ at distance at least $t_0=ceil(M/b^(P_0))$,
$ abs(EE_(x in D) (-1)^(Q(x,Y)+Q(x,Y')))<=tau=2^(-Omega(p_*)). $
The expectation is uniform; the two comparison tables need not realize this path. Thus if a fraction $alpha$ of all tables admit trees of agreement at least $1/2+delta$ with the circuit on the restricted cube, where $0<delta<=1/2$ and $4delta^2>tau$, the list size is at least
$ (alpha 2^M)/(sum_(i<t_0)binom(M,i)) (4delta^2-tau)/(1-tau). $
For fixed $alpha,delta>0$ this is $2^(M-o(M))$. In particular for any fixed $A>lambda$ and $h<=m/4$, linear wires suffice to force nearly a full table of description throughout the stated range.

== Two linear layers

For each $sigma=lambda(5/4)^j$, $0<=j<J$, use width $v=ceil(M/b^(3sigma/4))$ at both parity layers. We will arrange that a uniform row of this map has absolute sign bias at most $b^(-lambda/16)$ on differences of weights
$ M/b^(1.30sigma)<=w<=M/b^sigma. $
Send each input to 64 independently uniform first positions, allowing repetition. For a fixed $w$-set of inputs, at least $16w$ draws repeat previous positions with probability at most $2^(64w)(64w/v)^(16w)$ by specifying their times. Summing over all sets up to the upper endpoint costs at most $sum_(1<=w<=M/b^sigma)(C M w^15/v^16)^w=o(1)$ since the base is at most $C b^(-3sigma)$. Fewer repeats leave at least $32w$ singleton positions. Fix such a first layer. Include each first position independently in each second gate with probability $z=b^(3sigma/2)/M<1/2$. The absolute expected sign is at most $exp(-2z w)<=exp(-2b^(0.20sigma))$. The expected number of wires is $v^2 z=O(M)$. Hoeffding's inequality for the $v$ rows beats the union bound over the indicated inputs: the ratio of $v b^(-lambda/8)$ to $(M/b^sigma)(1+sigma log b)$ tends uniformly to infinity, since it is at least $b^(sigma/4-lambda/8)/(1+sigma log b)$. Markov's inequality allows us to fix a successful map within twice the expected wire count at each scale.

Put $mu=lambda/2$. Build the analogous maps on the table starting at $mu$, increasing by factors $5/4$ through the last scale at most $P_0$. A difference of weight in $[M/b^(P_0),M/b^mu]$ activates at least a third of the output rows of at least one map by the bias bound. Include the identity table literals and enough copies of each map's output list to give between $M$ and $2M$ entries per map. Repeat the combined list $R$ times for a large fixed integer $R$. For a table difference $y$ of weight $t>=t_0$, the count $g$ of active entries $L_i(y)=1$ satisfies
$ g>=R t, quad g>=R M/3 " if " t<=M/b^mu, quad g=O(M). $
For each address scale and entry independently sample two uniform address rows $a_(sigma i),b_(sigma i)$ of that scale with replacement. Form over the binary field
$ Q(x,Y)=sum_(sigma,i) L_i(Y) a_(sigma i)(x)b_(sigma i)(x). $
These are actual gates. Repeated table entries require only wires to the products; literals can skip layers. The total including the final XOR is $O(M J)$, and the output may be a group test with $L=0$.

== Directions and polar kernels

Before sampling products enumerate each choice of $m<=H$ address coordinates and each direction $T$ on them defined by at most $m$ homogeneous equations drawn from coordinate rows and the two address parity layers. There are at most
$ 2^(O(H log(e M J/H)))=2^(O(H log b)) $
possibilities by counting subsets, not ordered transcripts. Use only relevant $m$ and dimensions $p>=p_*$. Choose a scale with $M/b^(1.25sigma)<=m<=M/b^sigma$; for $m=H$ use the first scale. The excluded low weights are below $m b^(-lambda/20)$, so their number has logarithm $O(m b^(-lambda/20) log b)=o(p)$. Intersect $T$ with kernels of that many independent uniform linear equations, rounding the logarithm up and adding one. A union bound gives a choice excluding every nonzero bad vector. Fix such a subspace $E$ of dimension $d=(1-o(1))p$ before sampling products. The row law on its dual has bias at most $gamma=b^(-lambda/16)$ on every nonzero character.

Fix $T,y$ and condition on products at all other scales. On $E$ the polar matrix $Z$ of the difference polynomial is a fixed alternating matrix plus $g$ independent matrices $a b^top+b a^top$ from the chosen scale. Translations change only affine terms. A character of the independent upper triangular entries, indexed by an alternating matrix $F$, takes value $(-1)^(a^top F b)$ on one summand. Its absolute mean is at most $2^(-"rank" F)+2gamma$: average in $b$, then bound the mass of the kernel in $a$ by averaging the characters of its annihilator.

Put $kappa=lambda/64$. Except for at most $2^(O(d log b))$ characters, the bias is at most $2^(-kappa log b)$: factor the exceptional matrices of rank at most $ceil(2kappa log b)$ through that dimension. For a fixed $j$-space $S$ in $E$ the condition $Z S=0$ imposes $N'=d j-j(j+1)/2$ independent equations on alternating matrices, in a basis beginning with $S$. Expanding the zero indicator of just those equations as the average of their characters gives
$ Pr[Z S=0]<=2^(-N'+O(d log b))+2^(-kappa g log b). $
If the kernel has dimension at least $s>=j$, an independent uniform $j$-space lies inside it with probability at least $c 2^(-(d-s)j)$ by multiplying $(2^s-2^i)/(2^d-2^i)$ over $0<=i<j$ and using $product_(i>=1)(1-2^(-i))>0$. Choose
$ s=ceil(max(d/2,(sqrt(2)+Delta/2)sqrt(M))), quad j=min(s,floor((kappa g log b)/(2d))). $
Eventually $1<=j<=s<d$, since $g>=Omega(M/b^mu)$ and $d<=H$. As $d j<=kappa g log b/2$, we get
$ Pr[dim ker Z>=s]<=O(1) 2^(-s j+j(j+1)/2+O(d log b)). $
For $j=s$ the saving is at least $(sqrt(2)+Delta/2)^2 M/2-o(M)$ bits, beating all $2^M$ differences and all directions. Otherwise $j>=kappa g log b/(4d)$ and the saving is at least $kappa g log b/32$ even after counting directions since $H=o(g)$. Below weight $M/b^mu$ this beats $2^M$ choices. Above it use $binom(M,t)<=2^((mu log b+log e)t)$ and take $R>64(mu+1)/kappa$. The sum of failure probabilities tends to zero. Fix successful products.

== All paths and the converse price

The polar rank is now $Omega(p_*)$. On each translate of $E$ the squared sign bias equals the mean over directions of the mean derivative sign. The inner mean vanishes outside the polar kernel, so absolute bias is at most two to minus half the rank. No union over translation values is needed. Fix a realizing table and path. Slice by assigning all but any $m$ free bits. Pure table gates are constant. An address literal or parity costs one equation. Refine each product answer by _both_ address factors, including on a zero branch. Their values force the path by induction. Nonempty pieces are affine of directions $T$ as counted above. Partition each into translates of the chosen $E$ and average, using $Q(x,Y)+Q(x,Y')=Q(x,Y+Y')$.

Every successful tree has a positive-mass leaf of conditional agreement at least $1/2+delta$. Among tables using a given such description greedily retain tables at distance at least $t_0$, deleting at most $sum_(i<t_0)binom(M,i)$ per choice. If $z$ remain, their sum of signs on this common domain has squared norm at most $z+tau z(z-1)$ and inner product at least $2delta z$ with the prediction. Cauchy–Schwarz proves the list bound. Counting only full prediction functions instead costs at most another $2^(o(M))$ factor: each gate below the output has at most two address functions as the realizing table varies, and the intersection of at most $h$ signed gate conditions ignores order. #h(1fr) $square$

*Sharp wire price.* Under $L<=(1-eta)M ln 2$ the order $M J$ is necessary to force lists of size $2^(M-o(M))$ for every such restriction with a probe allowance of $floor(m/4)$, in the range $M/b^A$ above a sufficiently large constant times $sqrt(M)$. Indeed take $r=lambda log b dot 4^i<=A log b$ for $i>=0$, $a=ceil(M/2^r)$ and $l=2^(r/3)$. The $J'=1+floor(log(A/lambda)/2)$ bands $[l,l^4)$ are disjoint. If $W<=c M J'$, at some scale the bottom occurrences into medium $U$ plus outputs of medium $V$ to $P$ number at most $c M$. Split all gates in $U,V$ of degree at least $l^4$ as in Section 6. Their number is at most $c M J'/l^4=o(a)$, within the allowance since $m$ and $a$ differ by at most two here.

Use the auxiliary bottom occurrences described in Section 8. For each surviving occurrence into medium $U$ touching a free bit, pin such a bit to kill it, using at most $f_* c M$ pins. While any remaining unpinned bit touches at least $D_b=b^(lambda/6)$ surviving occurrences, assign it to kill at least half of those. This takes at most $2 f_* W/D_b=o(M)$ more pins. The choices ignore the table. For sufficiently small $c$ there remain enough coordinates to leave exactly $a$ free. There are at most $a D_b$ live occurrences. The successive splits of Section 6 give an exact log list count at most
$ L+O(a+a D_b l^2)+K c M, $
where $K$ is the local cost of Section 4. Light gates cost a factor at most $l$ in each layer, including direct skips; medium $V$ is paid once in full. Since $a D_b l^2=O(M b^(-lambda/6))$, this is at most $(1-eta/2)M ln 2$ for small enough $c$. This converse uses arbitrary coordinate restrictions, not necessarily balanced free rows. For $a>=M^epsilon$ with fixed $1/2<epsilon<1$ the resulting sharp price is $Theta(M log b)$. With no probes, the necessity of the leading threshold $sqrt(2M)$ for quadratic signs also follows from counting: on $a$ bits there are at most $2^(1+a+binom(a,2))$ such signs. None of these obstructions rules out a target-specific proof for unrestricted depth-five lookup.

#heading(numbering: none)[Formal proof coverage]

Import `Headline` in Lean 4. The statements below are in `SelectiveLookup`; the numbered results use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The proof files separate the finite statements, constructions, and limiting arguments. Some arguments differ from those above.

*Circuit lower bounds.* `Circuit` specifies the layers, legal pins, gate rules, correlation, charged wires and output cost. `theorem1_depth4` and `theorem1_depth5` give Theorem 1. The `Wire` results transfer to agreement, input length, total wires, and fixed coins; `Wire.Unpadded` charges only the actual literal pins. The mask results retain the table-dependent baseline. `theorem2` gives the two reach tradeoffs; `Thm2.Prices.nonuniform_restricted` only charges the descriptions required on successful restrictions. `lemma3_max` and `lemma3Bound_small` give the partition maximum and its small-budget specialization. For Lemma 4, `Thin.exact_rows` selects exactly the requested number of rows; `Thin.product_law` and `Thin.disintegrate` account for the conditional laws. The separate proof of Theorem 1 uses independent row sampling. It controls the first adaptive exposure by a product supermartingale, and the simultaneous marking step by a potential bound.

*Independent queries and selectors.* `theorem5`, `theorem5_max`, `theorem5_pooled` and `theorem5_uniform_rate` treat the stationary tilt, the matching code, attainment and the limiting rates. `theorem7Interpolation` includes the output budget, the depth-four estimate and the bounded-reach depth-five estimate. `theorem7Entropy` treats the selector entropy; the fractional variants bound the contribution of each possible total separately.

*Communication.* `ReadPrice.theorem8` and `ReadPrice.theorem9` use private address probes. The latter charges the two directions separately on the public tree. `ReadPrice.theorem8_parityBins` counts the residual parity-compatible sets. `ReadPrice.Rounding.protocol9_rounded` implements the rounded class construction and `ReadPrice.Rounding.exactFwd_choose` gives the finite binomial cost for exact prediction. With no private probes, `exactForward_eq` and `exactForward_zero` give the general affine-cover and zero-feedback formulas. `ReadPrice.theorem10_ball` gives the Hamming-ball reduction; `ReadPrice.theorem10_gap` compares with counting. `FirstBit.theorem11` and `FirstBit.optCorr_attained` apply to arbitrary address laws independent of the table. `FirstBit.theorem11_uniform_gain` specializes the gain to uniform addresses.

*Description obstructions.* `theorem6` constructs a single depth-six circuit before choosing pins and probes. `theorem6Prediction` applies the simultaneous-pruning scales and also counts lists of whole predictions, counting constant gate functions only once each. `Thm6.Physical.product_obstruction` realizes the greedy argument with actual AND probes. The `Thm6.AffineXor` results give the dimension and bias obstructions and the small exact lists. `theorem12`, `theorem12Full` and `theorem12Group` give the multiscale depth-five construction, the loss for whole predictions and the order-two output variant. `theorem12Sharp` and `theorem12SharpPower` combine construction and converse at the quarter-probe allowance. These are obstructions to short descriptions, not lower bounds against depth-six circuits computing the lookup target.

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

\[ER\] P. Erdős and R. Rado. #link("https://doi.org/10.1112/jlms/s1-35.1.85")[Intersection theorems for systems of sets]. Journal of the London Mathematical Society 35 (1960), 85–90.

\[GHLPY\] S. Garg, S. He, Y. Li, P. A. Papakonstantinou and X. Yang. #link("https://doi.org/10.4230/LIPIcs.CCC.2026.41")[Systematic data structure lower bounds via the query-with-sketch model]. CCC 2026, article 41.

\[JPV\] M. Junge, C. Palazuelos and I. Villanueva. #link("https://arxiv.org/abs/1706.02653")[Classical vs. quantum communication in XOR games]. See equation (2.7) and Lemma 2.1.

\[MNSW\] P. B. Miltersen, N. Nisan, S. Safra and A. Wigderson. #link("https://www.brics.dk/RS/94/41/BRICS-RS-94-41.pdf")[On data structures and asymmetric communication complexity]. BRICS RS-94-41, 1994.

\[PTW\] R. Panigrahy, K. Talwar and U. Wieder. #link("https://arxiv.org/abs/1005.0418")[Lower bounds on near neighbor search via metric expansion]. arXiv:1005.0418, 2010.

\[PL\] _Sharp bottom-wire bounds for lookup sums in prime-power circuits._ Companion manuscript.
]
