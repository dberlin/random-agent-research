# Nondeterministic primality tests need exponential size or quadratic discovery span

[PDF](paper.pdf) · [LaTeX](main.tex) · [DiscoverySpan.lean](DiscoverySpan.lean)

## Abstract

Fix the leading bit of an integer and let $m$ bits vary. For some $\epsilon,\delta>0$, every nondeterministic Boolean branching program for primality with at most $2^{\delta m}$ nodes has the following property. On all but at most $2^{(1-\delta)m}$ primes, every accepting path has at least $\epsilon m^2$ pairs of distinct bits $i,j$ for which the first test of $j$ falls between the first and last tests of $i$. There is no time bound. The result holds within any prescribed set of at least $\alpha m$ bits, with constants depending on $\alpha>0$.

Jukna [5] proves exponential size for deterministic programs computing a graph function even with a small linear number of repeated bits. Cook, Edmonds, Medabalimi and Pitassi [6] give an exponential nondeterministic semantic read-once bound over three symbols. For Boolean primality the companion bound [1] requires at most $(1+c)m$ tests on one witness per prime, or $Km$ tests and subexponentially many read-count vectors. Here all bits may be repeated arbitrarily often if the repetitions are sufficiently local. At a linear deadline we also prove a tradeoff allowing exponentially many vectors: log size plus advice, path selection and input sparsity costs is $\Omega(m/(1+C))$ when the numbers of reads have local certificates of total size at most $Cm$.

## 1. Discovery span

Write $[m]=\{0,\ldots,m-1\}$, $n=m+1$ and $N(x)=2^m+\sum_{j\in[m]}2^jx_j$ for $x\in\{0,1\}^m$. A nondeterministic branching program is a finite directed acyclic graph with a source and an accepting sink. Each edge is unlabelled or requires one specified bit to have one specified value. The program accepts $x$ if some source-to-sink path is consistent with $x$, meaning that all its tests hold. We count tests, not unlabelled edges. Write $S$ for the logarithm of the number of nodes. All logarithms are binary.

We require only that no input with a prime divisor at most $2^{\lfloor n/6\rfloor}$ be accepted. This holds for primality at all sufficiently large lengths. We impose no condition on inconsistent paths. Given $U\subseteq[m]$ and a path $P$, increment a counter at the first test of each position in $U$, starting from zero. For $i\in U$ let $s_i(P)$ be the difference between the counter values just after the last and first tests of $i$, or zero for an unread position. The discovery span is

$$
\sigma_U(P)=\sum_{i\in U}s_i(P)\le\binom{|U|}{2}.
$$

Indeed, each unordered pair contributes at most once. Two full scans attain equality. A scan repeating each test a million times before moving on has span zero.

**Theorem 1.** Fix $0<\alpha\le1$. There are $\epsilon,\delta>0$ such that for all sufficiently large $m$, if $S\le\delta m$ and $|U|\ge\alpha m$, at most $2^{(1-\delta)m}$ inputs have even one consistent accepting path $P$ with $\sigma_U(P)\le\epsilon m^2$.

By the prime number theorem [3], the interval contains $\Theta(2^m/m)$ primes. For a correct test the exceptional fraction among primes is therefore $2^{-\Omega(m)}$. The same holds simultaneously for a prescribed list of $2^{o(m)}$ choices of $U$, by a union bound. We do not choose $U$ arbitrarily after seeing the path.

**What must overlap.** At the cut immediately before discovery $t+1$ in $U$, let $c_t$ count the positions of $U$ tested on both sides. Each position contributes exactly once per discovery in its span, so $\sigma_U=\sum_t c_t$. If $\sigma_U>\epsilon m^2$, more than $\epsilon m/2$ cuts have $c_t>\epsilon m/2$, and more than $\epsilon m/2$ positions have $s_i>\epsilon m/2$: in either sum there are at most $m$ terms bounded by $m$. Thus the conclusion concerns simultaneous overlap, not quadratic time.

**Related bounds.** Jukna [5] calls the maximum number of distinct repeated variables along accepting computations the replication number. For quadratic functions of Ramanujan graphs he proves exponential size at replication number $cm$ for a sufficiently small constant $c>0$. With $U=[m]$, $R$ repeated variables give $\sigma_U\le mR$. Theorem 1 therefore gives a replication bound for nondeterministic primality even when just one path per prime has few repeated variables. The converse implication between the path conditions fails, as the repeated scan with span zero shows.

For nondeterministic programs Jukna [7, Theorem 1] proves an exponential bound in the word length for code membership, allowing $k$ tests per word symbol on average and unrestricted tests of the check matrix, over fields of size at least $2^{3k+10}$. His proof already counts segments containing a variable [7, Claim 1]. Cook et al. [6, Corollary 2] obtain a three-symbol bound for semantic read-once programs, where every consistent accepting path reads each symbol at most once. The binary question is posed in [8, Problem 16.12]. In contrast, the nondeterministic syntactic read-$k$ bound $\exp(\Omega(m/(4^k k^3)))$ of Borodin, Razborov and Smolensky [9] for an explicit Boolean function limits occurrences even on inconsistent paths.

For primes, Schlage-Puchta [10, Theorem 1.1] proves alternating state complexity at least $c2^{n/2}(\log n)/n$. This counts states reachable after at most $n$ digits in least-significant-first order for an automaton recognizing the whole language. Our length is fixed, order is adaptive and alternation is not allowed. The deterministic linear-time bound [2, Theorem 1] for primality does not require a span or certificate condition. The nondeterministic bound [1] uses a fixed vector of total read counts after path selection. We instead minimize segment incidences in Section 2, and in Section 4 preserve only the particular counts needed to combine two paths.

## 2. Cutting at discoveries

**Proof of Theorem 1.** If the assertion fails, take $\epsilon,\delta\to0$ along a sequence of counterexamples with $m\to\infty$. Then $S=o(m)$ and we can mark $2^{m-o(m)}$ inputs and choose one accepting path of span $o(m^2)$ for each, uniformly in the marked inputs. Every consistent accepting path reads at least $m-1$ distinct positions: two unread ones allow a completion divisible by three, since the two weights are each $1$ or $-1$ modulo three and their subset sums cover every residue.

Fix a sufficiently large constant $r$ depending only on $\alpha$, as in Lemma 2. Put $\ell=\lceil |U|/r\rceil$. Cut the chosen paths immediately before discoveries $i\ell+1$ in $U$ for $1\le i<r$. These exist since $(r-1)\ell+1\le |U|-1$ eventually. Fix a common tuple of boundary nodes, losing at most $(r-1)S=o(m)$ bits of log density. No path lengths are fixed.

**The cost of a cut.** The $c_t$ crossing positions have distinct first ranks $a_i\le t$. Their last ranks are at least $t+1$, because the first edge after the cut discovers a different position. Consequently

$$
\frac{c_t(c_t+1)}2\le\sum_{i\text{ crossing}}(t+1-a_i)\le\sigma_U(P).
$$

Let $Q_i$ be the set of positions in $U$ tested in segment $i$, numbering segments from zero. Charge each position once for its first occupied segment and then to the cut before each later occupied segment. Even after a gap the position crosses that cut. Only the $\ell$ new discoveries and crossings of the starting cut can occur in a segment. Thus, with $c_0=0$,

$$
|Q_i|\le\ell+c_{i\ell},\qquad
\sum_{i=0}^{r-1}|Q_i|\le |U|+(r-1)\sqrt{2\sigma_U(P)}=|U|+o(m).
$$

**Choosing paths again.** Between each pair of fixed endpoints order all internally consistent paths by increasing number of distinct positions of $U$ tested, with fixed tie-breaking. Delete paths testing more than $\lceil2m/r\rceil$ such positions; the original segments survive eventually. At each input take the first satisfied path separately in each list. Each segment can only decrease its contribution to the two bounds. The choices concatenate to a consistent accepting path by the common endpoints and acyclicity. They need not preserve the discovery order, length or span. This is where rejection without a deadline is used.

For each $j\in U$ let $b_j$ count segments testing $j$ on the newly selected path. By coverage at most one count is zero, and $\sum b_j\le |U|+o(m)$. The excess over one on the positive coordinates is uniformly bounded by some $e=o(m)$. Recording the missing coordinate, if any, and distributing at most $e$ excess units gives at most

$$
(|U|+1)\binom{|U|+e}{e}=2^{o(m)}
$$

vectors, by the binomial estimate. Keep a largest class $H$ with one vector. Adjoin an auxiliary scan of $U$ in $r$ balanced segments, ignoring the answers. It adds one to each incidence count; it can always be removed again.

**Combining paths.** Apply Lemma 2 with $K=1$, $C=0$, $D=m-\log|H|+\log m$ and no message. It gives a marked point $x$, a red and white partition of the segments and two sets of variations on disjoint sets $A,B$. On the $A$ variations the white paths stay fixed. For each $j\in B$ they already account for all incidences at $x$, so the common counts forbid any red test of $j$ on those variations. Likewise white cannot test $A$ on the $B$ variations. Take red segments from any first variation and white segments from any second variation. All tests agree with the input taking its $A$ and $B$ bits from the respective variations and its remaining bits from $x$. Removing the scan leaves acceptance throughout this Cartesian product, contrary to Lemma 2. $\square$

The same argument starting at path selection excludes witnesses on $2^{m-o(m)}$ distinct marked inputs in space $o(m)$ whenever each can be cut into $r$ pieces testing at most $\lceil 2m/r\rceil$ distinct positions of $U$ each and at most $|U|+o(m)$ in sum. The cuts need not use a common rule.

## 3. Two sets of variations at a smaller restriction scale

Let $H$ have deficiency $d=m-\log|H|$ and $X$ be uniform on $H$. For fixed $K\ge1$ and $|U|\ge\alpha m$ take $r$ ordered lists of segment paths and the $r$ scan segments. Each term is a conjunction of tests on at most $w=\lceil 2Km/r\rceil+1$ distinct positions of $U$, with unrestricted tests outside $U$. Write $L_i$ for the first satisfied index in list $i$, with a default for failure, and $L_I=(L_i)_{i\in I}$. No default occurs on $H$. The scan covers $U$ on every input.

**Lemma 2.** Fix $r$ sufficiently large in terms of $K,\alpha$. Suppose $D\ge d+\log m$, $C\ge0$ and $(1+C)D=o(m)$. There is a choice of $p\to0$ with $D=o(pm)$ and $pC=o(1)$. Retain positions of $U$ independently with probability $p$ in $F$, independently of $X$, and put $R=(F,X_{\bar F})$. After $p$ is chosen, allow any message $Z=Z(R,X)$ of conditional entropy $H(Z\mid R)=o(pm)$. Along a subsequence there exist a fixed cell of $(R,Z)$ with $M=|F|\sim p|U|$, a point $x\in H$ in it, and a red and white partition of the segments with the following properties.

There are disjoint sets $A,B\subseteq F$ (the feet) with $s=\min(|A|,|B|)=\Theta(M)$ and $\max(|A|,|B|)\le3s$. Varying only $A$ at $x$ preserves the white labels and stays in the marked cell for a set of assignments of density $2^{-o(M)}$ on $A$. The analogous assertion holds for $B$ and red. Neither foot contains a position fixed throughout the cell. At $x$ no white segment tests $A$ and no red segment tests $B$. The Cartesian product of the two sets of assignments, with the other bits fixed at $x$, contains an input with a prime divisor at most $2^{\lfloor n/6\rfloor}$.

**Proof.** We adapt the restriction in [1, Lemma 2] and the moment estimate of [2, Lemma 3]. It is important here that $pm$ can be much smaller than $\sqrt m$ and that the message need not be defined until the scale is fixed.

**Choosing the scale.** Put $v=(1+C)D/m$. Use the interval

$$
\frac{v^{2/3}}{1+C}\le p\le\frac{v^{1/3}}{1+C}.
$$

It has logarithmic length tending to infinity, and $D/(pm),p(1+C)\le v^{1/3}$. For each $I$ put $B_I(p)=p|U|-H(X_F\mid R,L_I)$. Total correlation is the sum of marginal entropies minus the joint entropy; for conditional laws we average this quantity over cells. Differentiating the expectation over $F$ in each retention probability gives [1, Equation (1)] in the form

$$
\mathbb E\,\mathrm{TC}(X_F\mid R,L_I)=B_I(p)-pB'_I(p).
$$

Indeed adding $j$ to a live set increases the joint conditional entropy by the entropy of $X_j$ given the new frozen coordinates and $L_I$, by the chain rule. Multiplication by $p$ counts each live marginal once. Bits outside $U$ remain frozen. The right side divided by $p^2|U|$ is the negative derivative of $B_I(p)/(p|U|)\in[0,1]$. Integrating and summing over the fixed $2^{2r}$ tuples gives one $p$ with sum of mean total correlations $o(pm)$.

Conditioning also on $Z$ increases each mean by at most $H(Z\mid R)$: the marginal entropy sum cannot increase on average, and the joint entropy drops by at most this much. The mean deficiency without labels is at most $d+H(Z\mid R)=o(pm)$ by the chain rule. Since $Z$ is determined by $R,X$, the resulting marked cells are uniform.

**Exceptional inputs.** Before realizing $R$ define

$$
s_*=pm\max\{p,\sqrt{D/(pm)}\},\qquad h=\lceil512\log(2\mathrm e/p)\rceil,
\qquad d'=\lfloor m/(16h)\rfloor,\quad P=2^{d'}.
$$

Thus $s_*=o(pm)$, $s_*/D\to\infty$, $h=O(\log m)$ and $h^2p=o(1)$. For primes $q\in\mathcal P=(P/2,P]\cap\{\text{primes}\}$ use the centered test [2, Equation (8)]

$$
G(N)=\frac1{|\mathcal P|}\sum_{q\in\mathcal P}(q\mathbf1_{q\mid N}-1).
$$

For any fixed ordered disjoint feet of minimum size $s\in[s_*,2pm]$ and maximum size at most $3s$, let $G_z$ be its matrix on assignments to the feet, fixing all other bits to $z$. Write $L_z=2^{-(|A|+|B|)/2}\|G_z\|_{\rm op}$. For uniform $z$ the proof of [2, Lemma 3] gives

$$
\mathbb E_z L_z^{4h}\le 2^{O(h\log m)}(2^{-hs/8}+2^{4s}/P).
$$

Here we use the proof, not the original range of parameters. In the expansion into $h$ four-cycles, the nonzero total frequencies are separated by $P^{-8h}$ even after a binary shift, since the reduced denominators are odd and at most $P^{4h}$. The two disjoint windows of $8hd'$ bits in [2, Equations (11) and (12)] fit by definition; together they lose at most $2^{(|A|+|B|)/2}\le2^{2s}$. For zero total frequency the collision estimate [2, Equation (13)] excludes at most $2^{s+1}m/(d'-1)$ primes using $s$ positions per foot. For the other primes the matching of at least $h/4$ free edges saves a factor at most $2^{1-s/2}$ per edge [2, Equation (14)]. The partition factors and prime normalization cost $2^{O(h\log m)}$ since $h=O(\log m)$, $d'\to\infty$ and $|\mathcal P|\gg P/d'$ by [3]. None of these steps needs a lower bound of order $\sqrt m$ on $s$.

Since $h^2s=o(m)$ we have $4s-d'\le-hs/8$ eventually. Markov's inequality at $2^{-s/64}$ bounds the probability of failure by $2^{-hs/16+O(h\log m)}$. For each size pair the number of choices is at most

$$
(\mathrm e m/s)^{4s}\le(\mathrm e/p^2)^{4s}\le2^{hs/64}.
$$

Sum over at most $(m+1)^2$ size pairs. Since $s_*/\log m\to\infty$, outside a set of cube density $2^{-\Omega(hs_*)}$ every input simultaneously satisfies $L_z\le 2^{-s/64}$ for all these feet, using its own projection $z$ each time. The exceptional set has marked probability at most $2^{d-\Omega(hs_*)}=o(1)$.

**Fixing a cell.** For any original marked input each selected term has live width dominated by a binomial variable with parameters $w,p$. Thus with probability $1-o(1)$ all selected terms have live width at most $W=\lceil2pw\rceil$ and $M\sim p|U|$. By averaging we can fix $R,Z$ with this size, deficiency and mean conditional total correlations $o(M)$, and both width failures and exceptional points of conditional probability $o(1)$.

Delete impossible terms and those of live width greater than $W$, keeping original indices as outputs. The selected index is preserved whenever the original winner was short. Lovett, Wu and Zhang [4, Theorem 1.1] give a sublist with $2^{O(W)}$ outputs and uniform error at most $2^{-W}$. Its error on the marked cell is at most $2^{-W+o(M)}=o(1)$ relative to the truncated list. The fraction of points mapping to any of these outputs whose original label class has size less than $2^{M-cW}$ is at most $2^{O(W)-cW+o(M)}$, negligible for an absolute $c$ large enough. Thus, typically, all individual original label classes have deficiency at most $cW=O(KM/(\alpha r))$. We do not change labels or discard points in the conditional entropy estimates.

**Extracting the feet.** We specify how [1, Lemmas 3 and 4] apply. In the fixed cell a position is nearly determined by a label if its minority probability given the label is at most the vanishing threshold chosen in [1, Section 3] along a subsequence. All positions read are determined. By subadditivity and the preceding deficiency bound, typically each label nearly determines at most $BM/r$ positions for a constant $B$ depending only on $K,\alpha$. The scan ensures every position has an owner. In a fair independent coloring of the $2r$ segments, the expected number of positions whose owners are all red is at least $2^{-2B}M$ by convexity. Its variance is at most $2B^2M^2/r$ by counting pairs sharing an owner. The same holds for white. Choosing $r$ sufficiently large at the outset, Chebyshev and averaging give one coloring for which both exclusive sets have size at least $2^{-2B-1}M$ on a positive fraction of points.

By the noise argument [1, Lemma 3], for sufficiently small fixed $\theta>0$ both exterior tuples have a linear number of positions of minority probability greater than $\theta$ on a common positive fraction of points. Indeed the red-exclusive set lies outside the union of white nearly determined sets, and conversely. The noise argument uses only deficiency $o(M)$ and mean total correlation $o(M)$ for all tuples. There are finitely many colorings. Choose the same fixed number $\ell'=\Theta(M)$ of qualifying positions for each exterior tuple whenever possible, as a function of that tuple. The two candidate sets at a common point are disjoint by the scan, and no qualifying bit is fixed throughout the cell.

For clarity, in each exterior class the product of marginal laws represents each candidate as a fair bit with probability $2\theta$ and a residual Bernoulli bit otherwise. Independently mixing under this product law defines a mask of fair positions. Given the point, sample the mask by the same posterior rule under the true law [1, Lemma 4]. Adjoining the mask preserves the relative entropy from the product experiment. Its mean is $o(M)$ by total correlation. Under the product experiment, given the mask and remaining bits, the masked bits are uniform. The chain rule therefore bounds their mean conditional deficiency under the true experiment by $o(M)$, giving support size at least $2^{|A|-o(M)}$ on a typical realized mask $A$. Also the size lies between $3\theta\ell'/2$ and $5\theta\ell'/2$ with probability $1-o(1)$ when candidates suffice: the product failure probability is exponentially small, so applying relative entropy to its indicator transfers the bound. Sample both masks at the same point, independently given that point. Both conclusions hold together at some nonexceptional point, with size ratio at most $5/3$.

Finally $s=\Theta(M)$ lies in $[s_*,2pm]$ eventually. If the product of the two supports $V_A,V_B$ avoided all forbidden divisors, $G_z$ would be identically $-1$ there, since $d'\le\lfloor n/6\rfloor$. Applying its operator norm to the support indicators yields

$$
2^{-o(M)}=\sqrt{\frac{|V_A||V_B|}{2^{|A|+|B|}}}\le L_z\le 2^{-s/64},
$$

which is impossible. This proves the last assertion. $\square$

## 4. Local certificates for read counts

For a path $P$ write $v_j(P)$ for the number of tests of $j$. Fix $K\ge1$, $0<\alpha\le1$ and a deadline $T\le Km$. By default time counts all tests. More generally fix a set $V\subseteq[m]$ and charge only tests in $V$. In this section we require rejection of inputs with a forbidden divisor only by the deadline, using this same time convention.

Let $G$ be a marked set of cube density $\rho>0$. Give edges fixed nonnegative weights. For each $x\in G$ put probability proportional to the product of edge weights on consistent accepting paths by the deadline, with positive total weight required. Unit weights give the uniform distribution on these paths.

An advice scheme is a set of triples $(x,P,a)$ with $x\in G$, $P$ such a path and $a$ a binary word of length at most $b$. For each marked input the paths with at least one advice word must have mass at least $\eta>0$. Each word specifies a set $U\subseteq V$ of at least $\alpha m$ positions. For every triple and every $j\in U$ there must be a set $T_j\subseteq[m]\setminus\{j\}$ such that, for every triple $(y,P',a)$ with the same word,

$$
y_j=x_j,\quad y_{T_j}=x_{T_j}\quad\Longrightarrow\quad v_j(P')=v_j(P).
$$

The certificates may depend on the triple and need not be supplied in the advice. Require $\sum_{j\in U}|T_j\cap U|\le Cm$ per triple. In particular, a bound of $Cm$ on the full certificate volume suffices.

**Theorem 3.** Under these hypotheses, uniformly in the deadline, weights and advice scheme, for all sufficiently large $m$,

$$
(1+C)\big(S+b+\log(1/\eta)+\log(1/\rho)\big)=\Omega_{K,\alpha}(m).
$$

**Proof.** Suppose the left side is $o(m)$ along a sequence. The coverage argument of Section 2 still applies: varying unread bits preserves the path and its time. Thus $S\ge\log m$ by acyclicity, and every path under consideration has at least $|V|-1\ge\alpha m-1$ charged tests. In particular the cost of specifying the time can be absorbed into $S$.

**Selecting advised paths.** Choose a uniform marked input and then a path according to the weights. Cut into $r$ segments, with $r$ as in Lemma 2 and charged lengths determined by the total time, differing by at most one. All are positive eventually. Cut immediately after each prescribed charged test. There are at most

$$
N_0=(\lfloor Km\rfloor+1)2^{(r-1)S}
$$

choices of time and boundary nodes. Some choice $E$ has joint probability at least $\eta/N_0$ with the event of admitting advice.

For fixed input and fixed $E$, the positive-weight paths factor into a Cartesian product of feasible segments. Each nonfinal segment must end with a charged edge; the last may have trailing uncharged edges. These rules make decomposition unique, and conversely concatenation has precisely the stated cuts. The product of edge weights therefore induces independent choices conditional on $x,E$. Do not condition on having advice at this step.

Give each distinct positive-weight segment path an independent exponential key with rate equal to its weight, and order each list by increasing key. The same random orders serve every input. Among feasible terms of rates $w_i$, the probability of selecting term $i$ is $\int_0^\infty w_i\exp(-t\sum_j w_j)\,dt=w_i/\sum_j w_j$. Thus for each $x$ with $E$ possible the first satisfied indices reproduce the conditional path distribution. Their probability of admitting advice is at least the original joint probability of advice and $E$ given $x$; for impossible $E$ use zero on both sides. By averaging, some fixed orders give advised paths on a fraction at least $\eta/N_0$ of the marked inputs.

Choose one word per surviving input, then keep a largest common word class $H$, fixing $U$. Its deficiency satisfies

$$
d\le\log(1/\rho)+\log(1/\eta)+\log N_0+b+1.
$$

Each segment tests at most $\lceil Km/r\rceil$ distinct positions of $U$ since $U\subseteq V$. Add the auxiliary scan in separate segments. It adds one to each count on $U$ and does not change the certificate implication. The original deadline is applied after removing the scan.

**Protecting the opposite foot.** Take $D=d+\log m$ in Lemma 2; indeed $(1+C)D=o(m)$. Choose the certificates for each retained triple before sampling $F$. Call a live $j$ bad if $T_j\cap F\ne\varnothing$. If $B_0$ counts bad positions, independence for $j\ne k$ gives

$$
\mathbb E B_0\le p^2\mathbb E\sum_{j\in U}|T_j\cap U|\le p^2Cm=o(pm).
$$

Send as $Z$ the bad subset of $F$ and its values. Writing $h_2$ for binary entropy, we have

$$
H(Z\mid R)\le p|U|\,h_2\big(\mathbb E B_0/(p|U|)\big)+\mathbb E B_0=o(pm).
$$

Indeed, sum the membership entropies within each restriction and use concavity with weights proportional to the number of live positions, whose mean is $p|U|$. The values cost at most one additional bit per bad position.

In the cell of Lemma 2 every bad value is fixed, so neither foot contains a bad position. For $j\in B$ the anchor certificate is entirely frozen, and $x_j$ itself does not change on the $A$ variations. These variations belong to the same advice class. Thus the total count of $j$ is unchanged, and the fixed white segments already account for all of it. No red segment can begin testing $j$. The same reasoning excludes white tests of $A$ on the $B$ variations. Splice exactly as in Section 2. The original charged lengths are preserved, so every mixed input is accepted by the deadline, contradicting Lemma 2. $\square$

**Consequences and limits.** For primality, unit weights and at most $L$ accepting paths by the deadline per prime, one advised witness per prime suffices with $\eta=1/L$. With bounded $C$ and $b+\log L=o(m)$ the node count is exponential. More generally if $b+\log L=O(\log m)$, polynomial size requires $C=\Omega(m/\log m)$. Without a bound on ambiguity, one advised witness alone need not give appreciable mass. No mass hypothesis occurs in Theorem 1.

For comparison with [1], if all paths by the deadline have at most $R_0$ distinct total count vectors collectively, use the vector index as advice, $V=U=[m]$, $C=0$ and $\eta=1$. This recovers $S+\log R_0+\log(1/\rho)=\Omega_K(m)$. Local certificates need not imply few vectors. Scan all bits once, then scan them again, repeating a test in the second scan immediately if its value is one. On the middle layer there are $\binom{m}{m/2}$ count vectors for even $m$, yet every $T_j$ can be empty. The span is maximal. This illustrates the hypotheses, not the arithmetic promise. Neither argument rules out unrestricted semantic read-twice programs: widely separated reads may have counts depending on distant bits.

## 5. Formal proofs

[ChargedAdvice.lean](ChargedAdvice.lean) proves a strengthening of Theorem 3 (`charged_tradeoff`): $S+\log(1/\rho)=\Omega_{K,\alpha}(m)$ when at least $\alpha m$ coordinates are charged. A single accepting path within the charged deadline suffices on each marked input; no bound on the other tests is needed. [ChargeLayers.lean](ChargeLayers.lean) records the charged count in the state, increasing the number of nodes by a factor of at most $T+1$. Cutting at equal charged intervals bounds the support on the charged coordinates. The slice argument below applies to these coordinates, and the extra $\log(T+1)$ bits are absorbed by the linear bound. `charged_advice` adds the nonnegative advice and certificate costs of Theorem 3.

[DiscoverySpan.lean](DiscoverySpan.lean) proves Theorem 1 (`discovery_span`) and the exponentially small exceptional fraction among primes (`prime_fraction`). The set of coordinates is given by an arbitrary injection into the input positions. The exceptional inputs are those with at least one accepting path of small span, regardless of its length.

The formal proof uses the [growing-budget entropy estimate](../growing-budget/FormalEntropy.lean) in place of the count-vector argument. [DiscoveryCuts.lean](DiscoveryCuts.lean) cuts a path into segments of small support. [SpanScale.lean](SpanScale.lean) chooses a single exceptional set for every restriction scale on the prescribed coordinates. Outside this set we fix the exterior bits and cut nodes. [SpanProduct.lean](SpanProduct.lean) splices paths on the resulting slice, and [SliceTransport.lean](SliceTransport.lean) lifts the product back to the full cube.

`ReadSpanBounds.lean` proves the triangular crossing bound (`cut_load`) and the summation inequality (`incidence_bound`). For actual finite sets of positions in successive segments, `occurrence_charge` charges each occupied segment except the first to its own preceding cut, without a contiguity assumption. Combining these results, `segment_incidence_bound` proves $\sum_i|Q_i|\le |U|+r' b'$ for $r'$ cuts and $(b')^2\ge2\sigma_U$, given distinct first ranks on occupied positions and the rank inequalities at the cuts. It does not take a charging or load bound as a hypothesis.

`collision_bound` counts certificate collisions given a bound on each ordered pair's joint survival frequency in a finite experiment. `frozen_certificate` gives count invariance, and `certified_no_switch` deduces zero reads in every varying segment from the certificate and preservation of the fixed contribution. The seven statements depend only on `propext`, `Classical.choice` and `Quot.sound`.

## References

1. [*Exponential size for nondeterministic Boolean branching programs testing primality in $(1+c)n$ queries*](../semantic-primality/paper.pdf), companion manuscript, Sections 1–5.
2. [*Exponential size for linear-time adaptive branching programs testing bounded divisibility or primality*](../adaptive-divisor-bounds/paper.pdf), companion manuscript, Sections 1, 3 and 4.
3. D. Zagier, [*Newman's short proof of the prime number theorem*](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.2307/2975232/fulltext.pdf), American Mathematical Monthly 104 (1997), 705–708.
4. S. Lovett, K. Wu and J. Zhang, [*Decision list compression by mild random restrictions*](https://eccc.weizmann.ac.il/report/2019/137/revision/1/download), ECCC TR19-137, revision 1 (2020), Theorem 1.1.
5. S. Jukna, [*Expanders and time-restricted branching programs*](https://eccc.weizmann.ac.il/report/2005/079/), Theoretical Computer Science 409 (2008), 471–476.
6. S. Cook, J. Edmonds, V. Medabalimi and T. Pitassi, [*Lower bounds for nondeterministic semantic read-once branching programs*](https://doi.org/10.4230/LIPIcs.ICALP.2016.36), ICALP 2016, Article 36, Corollary 2.
7. S. Jukna, [*A nondeterministic space-time tradeoff for linear codes*](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf), Information Processing Letters 109 (2009), 286–289.
8. S. Jukna, [*Exponential lower bound for semantic read-once branching programs*](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html), Boolean Function Complexity, online supplement to Research Problem 16.12.
9. A. Borodin, A. Razborov and R. Smolensky, [*On lower bounds for read-$k$-times branching programs*](https://doi.org/10.1007/BF01200404), Computational Complexity 3 (1993), 1–18.
10. J.-C. Schlage-Puchta, [*Alternating state complexity of the set of primes and squarefree integers*](https://doi.org/10.1007/s00013-024-02075-w), Archiv der Mathematik 124 (2025), 151–156.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With `../growing-budget` and `../restriction-envelope` in place, run `lake exe cache get` and `lake build` here.
