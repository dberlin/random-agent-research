# Exponential size for nondeterministic Boolean branching programs testing primality in $(1+c)n$ queries

[PDF](paper.pdf) · [LaTeX](main.tex) · [SemanticPrimality.lean](SemanticPrimality.lean)

## Abstract

For some absolute $c>0$, a nondeterministic Boolean branching program for primality with an accepting path of at most $(1+c)n$ tests on every $n$-bit prime must have $2^{\Omega(n)}$ nodes. This includes semantic read-once programs. There is no limit on ambiguity. It suffices to forbid acceptance on inputs with a prime divisor at most $2^{\lfloor n/6\rfloor}$. At any fixed linear deadline we obtain a tradeoff between size, the density of inputs accepted by the deadline and the number of distinct vectors of read counts.

Cook, Edmonds, Medabalimi and Pitassi proved an exponential semantic read-once lower bound over a three-symbol alphabet, improving the earlier alphabet size $2^{13}$. The issue for two symbols is that the locations of the tested bits may themselves encode the input. We select the first consistent path in each of a constant number of segments. Decision-list compression controls these labels. At a common restriction scale, conditioning on any subset of the labels leaves little dependence among the remaining bits, as measured by total correlation per bit. An entropy calculation with independent bit flips shows that combining labels determines few extra bits beyond those already nearly determined by individual labels. This gives two large sets of variations through the same accepted input. A common vector of read counts permits the variations to be combined.

## 1. Model and result

Fix the leading bit of an $n$-bit integer to one. Write $m=n-1$, $N(x)=2^m+\sum_{j=0}^{m-1}2^jx_j$, $Y$ for the inputs giving primes, and $D$ for inputs with a prime divisor at most $2^{\lfloor n/6\rfloor}$. Logarithms are binary. A nondeterministic branching program is a finite directed acyclic graph with a source and an accepting sink. Edges may be unlabelled or require one specified bit to have one specified value. A path is consistent with an input when all its tests hold. The program accepts if some consistent path reaches the accepting sink. Size counts nodes, and time on an accepted input is the least number of tests on such a path. Unlabelled reachability can be absorbed into transitions without increasing the number of tested edges on a path: take the closure before each test and at the end. Multiple identical transitions may be merged. We make no restriction on inconsistent paths.

**Theorem 1.** There are absolute $c,\delta>0$ such that for all sufficiently large $n$, a program accepting each member of $Y$ within $(1+c)m$ tests and never accepting a member of $D$ has at least $2^{\delta m}$ nodes. The same holds with any subset of the complement of $D$ of density at least $n^{-3}$ in place of $Y$.

**Read-count tradeoff.** Fix $K\ge1$. For an integer deadline $T\le Km$, let $R$ count the different vectors $(v_j)_{j<m}$ of test multiplicities on **all** consistent accepting paths of length at most $T$. Let $S$ be the number of nodes and mark any nonempty set of inputs accepted by time $T$, of cube density $\rho$. If no member of $D$ is accepted by time $T$, then for some $\eta_K>0$ and all sufficiently large $m$ depending only on $K$,

$$
 \log S+\log R+\log(1/\rho)\ \ge\ \eta_K m. \tag{*}
$$

To prove (*) it suffices to rule out a sequence with $m\to\infty$ and all three terms $o(m)$: otherwise choose increasing lengths with their sum below $m/j$ for $j=1,2,\ldots$. We construct an accepted rectangle contradicting the simultaneous operator bound of [2]. Section 2 also deduces Theorem 1 from (*) with $K=2$. The prime number theorem [1] gives density $\gg 1/n$ for $Y$.

A semantic read-once program has no repeated bit on any consistent accepting path. The theorem applies even if this is required only of one path per required input. Fixing the leading bit of a program on all $n$ bits and deleting its tests preserves this conclusion. Since $(1+c/2)n\le(1+c)(n-1)$ eventually, one can also state the result with the full input length, decreasing the constant. Primality is in polynomial time [3]; here we bound the number of tests by $(1+c)n$.

**Earlier work.** Jukna [4, Theorem 1] gives an exponential bound in the word length for code membership over fields of size at least $2^{3k+10}$, charging at most $k$ tests per word symbol on average and not charging queries to the check matrix. His Section 4 asks about binary inputs even for time $(1+\epsilon)n$. Cook, Edmonds, Medabalimi and Pitassi [5] reach three symbols for semantic read-once programs. Edmonds, Medabalimi and Pitassi [6, Section 1.1.2] distinguish the binary question. Li and McKenzie [10, Section 8, challenge (b)] ask for a Boolean function with an exponential semantic nondeterministic read-once lower bound. Theorem 1 gives such a function in P.

The distinction from syntactic read-once matters: for example, the 1-NBP bounds of Glinskih and Riazanov [11] require the read restriction on every source-to-sink path. For primality, Schlage-Puchta [12, Theorem 1.1] proves exponential alternating state complexity, counting states reachable after at most $n$ symbols read least significant bit first. Here the length is fixed and the query order is arbitrary, but there is no alternation. The Boolean deterministic and randomized bounds of [7] do not supply the nondeterministic extraction: fixing the states at segment boundaries need not fix the query sets, even for a given input.

## 2. Canonical segment labels and a common restriction

**From (*) to Theorem 1.** Every consistent accepting path of at most $T$ tests reads at least $m-1$ distinct positions. Indeed its tests hold throughout the subcube obtained by varying the unread bits. Two free bits give all three residues modulo three, since each weight is $1$ or $-1$ modulo three. A multiple of three belongs to $D$ for $n\ge12$. Put $e=T-m+1\ge0$. A vector is specified by the missing position, if any, and the counts in excess of one at the positions read. Distributing at most $e$ excess tests among $m$ positions, with one extra bin for unused budget, gives

$$
 R\le (m+1)\binom{m+e}{e}.
$$

Take $T=\lfloor(1+c)m\rfloor$ with $0<c<1$. For fixed $c$, the limsup of $m^{-1}\log R$ is at most $(1+c)h(c/(1+c))$ by the binomial bound, where $h$ is binary entropy. Choose $c$ so this is less than $\eta_2/3$. Since $\log(1/\rho)\le3\log n$ for the sets in Theorem 1, (*) gives the theorem with $\delta=\eta_2/3$.

**Selecting paths.** Assume now a counterexample sequence to (*) as in Section 1. Select one accepting path of length at most $T$ per marked input. Prepend a scan of the $m$ bits, ignoring its answers. Fix a sufficiently large constant $r$ depending only on $K$, as specified in Lemma 4. Retain a largest class sharing a common length and common states at $r-1$ cuts dividing that length as evenly as possible. This costs at most $\log(T+1)+(r-1)\log(S+m)=o(m)$ bits of log density. Each segment has length at most $w=\lceil(K+1)m/r\rceil+1$.

For each segment separately order all internally consistent paths of its prescribed length between its prescribed endpoints. Each is a conjunction of at most $w$ literals. Define $L_i(x)$ to be the index of the first satisfied term in segment $i$, with a separate default label if none is satisfied. On retained inputs the selected paths concatenate to a consistent accepting path. They need not reproduce the original witness. Only **after** this choice, retain a common vector of total read counts for these new paths. The dummy scan adds one to each count. Call the resulting set $H$ and write $d=m-\log|H|=o(m)$.

In fact removing the scan from each concatenation leaves an accepting path of the prescribed length, at most $T$, so taking a largest vector class costs at most $\log R$ further bits. This is why the count in (*) includes paths other than the initially chosen witnesses.

Write $X$ for a uniform random element of $H$. For $I\subseteq[r]$ put $L_I=(L_i)_{i\in I}$. On a finite cube, the total correlation of a law $P$ is

$$
 {\rm TC}(P)=\sum_j H_P(X_j)-H_P(X)=D_{\rm KL}\left(P\,\middle\|\,\prod_j P_j\right),
$$

where $P_j$ denotes its marginal. Entropy uses bits. We use the chain rule, subadditivity and data processing for relative entropy [8].

**Lemma 2.** There is a restriction to $M\sim pm$ live coordinates, $p\to0$, $p\ge m^{-1/16}$, $d=o(p^2m)$, with the following properties. The restricted marked set has deficiency $o(M)$ in its cube. For every $I$, the mean total correlation conditional on $L_I$ is $o(M)$. For a typical marked point, every individual label cell has at least $2^{M-C(K+1)M/r}$ marked points, for an absolute $C$. One can in addition exclude from the choice of the final point any prescribed set of original cube density $2^{-\Omega(p^2m)}$ depending on $p$ but not on the restriction.

**Proof.** Choose a random live set $F$ with independent retention probability $p$, independently of $X$. Define

$$
 B_I(p)=pm-H(X_F\mid F,X_{\bar F},L_I).
$$

The conditional entropy here averages the entropies for each realization of $F$. Differentiate its multilinear expression in the retention probabilities along the diagonal. Adding $j$ to a fixed set of live coordinates increases the entropy by $H(X_j\mid X_{\overline{F\cup\{j\}}},L_I)$ when $j\notin F$, by the chain rule. Multiplication of the derivative by $p$ therefore counts each live marginal once. Hence

$$
 B_I(p)-p B'_I(p)=\mathbb E\,{\rm TC}(X_F\mid F,X_{\bar F},L_I), \tag{1}
$$

where the right side means the mean over conditional cells. Since $0\le B_I(p)/(pm)\le1$, integrating the right side divided by $pm$ against $dp/p$ over any subinterval of $(0,1)$ gives at most one, by differentiating this ratio. Put

$$
 a=\max\{(d/m)^{1/8},m^{-1/16}\}.
$$

Summing (1) over the fixed $2^r$ subsets and averaging on $[a,\sqrt a]$ with respect to $dp/p$ gives one $p$ for which the sum of expected total correlations is $o(pm)$. Indeed the logarithmic interval length tends to infinity. We also have $d\le p^8m$.

The mean deficiency without labels is at most $d$ by the chain rule. For a given original $X$ the number of distinct live bits queried by each chosen segment is dominated by a binomial variable with parameters $w,p$. With probability $1-o(1)$ every selected term therefore has restricted width at most $2pw$, and $|F|\sim pm$. The extra excluded set has probability at most $2^{d-\Omega(p^2m)}=o(1)$ under the marked law. By averaging and Markov's inequality we can fix $F,X_{\bar F}$ satisfying the mean entropy bounds and for which the width failures and excluded points together have conditional probability $o(1)$. No labels are changed in this step.

In each restricted decision list, delete impossible terms and those of width greater than $W=\lceil 2pw\rceil$. The deletion preserves the original index wherever the previously selected term is short. Keep the default. Apply Lovett, Wu and Zhang [9, Theorem 1.1] with error $2^{-W}$ and with original indices as output values. The approximating sublist has at most $2^{O(W)}$ outputs. Its uniform error remains negligible on the restricted marked set, since $W=\Theta(M/r)$ and the deficiency there is $o(M)$ for fixed $r$. Among these outputs the fraction of marked inputs belonging to original cells smaller than $2^{M-C(K+1)M/r}$ is at most $2^{O(W)-C(K+1)M/r+o(M)}$. Choose the absolute $C$ large enough and take the union over $r$ segments. The resulting statement concerns the original cells, not the approximating lists. $\square$

## 3. Which bits are nearly determined?

From now on $X$ denotes the uniform restricted marked input on $M$ coordinates. All labels are deterministic functions of $X$. For a label value $l$ of positive probability define

$$
 b_{I,j}(l)=\min_{v\in\{0,1\}}\Pr(X_j=v\mid L_I=l).
$$

Along a common subsequence the laws of $b_{I,J}(L_I)$ for an independent uniform coordinate $J$ converge weakly to measures $\mu_I$ on $[0,1/2]$. This uses compactness and the finiteness of the collection. Write $\lambda_I=\mu_I(\{0\})$. Choose $\gamma_M\downarrow0$ slowly enough that for

$$
 D_i(l)=\{j:b_{\{i\},j}(l)\le\gamma_M\}
$$

we have $\mathbb E|D_i(L_i)|/M\to\lambda_{\{i\}}$ simultaneously. For instance take successively smaller common continuity points of the limiting distribution functions and then sufficiently large sample sizes. Every live position read by the selected segment belongs to $D_i$, since its value is fixed by that path index.

**Lemma 3.** Write $U_I=\bigcup_{i\in I}D_i(L_i)$. Then

$$
 \lim_{\theta\downarrow0}\limsup_{M\to\infty}
 \frac1M\mathbb E\left|\{j\notin U_I:b_{I,j}(L_I)\le\theta\}\right|=0. \tag{2}
$$

**Proof.** For each $I$ let $u_I=\liminf_{M\to\infty}\mathbb E|U_I|/M$. Work first on a subsequence attaining this liminf for the given $I$. Let $E$ be an independent vector of Bernoulli-$\delta$ errors with $0<\delta<1/2$ and $Y'=X\oplus E$. Adding independent noise cannot increase total correlation in any conditional cell: the same product channel maps the product of marginals to the new product of marginals. Also $H(Y')\ge H(Y'\mid E)=H(X)=M-o(M)$. For each fixed $\delta$, the chain rule and Lemma 2 give

$$
 \lim_{M\to\infty}\frac{H(L_I\mid Y')}{Mh(\delta)}=
 \int\frac{h(b+\delta-2b\delta)-h(b)}{h(\delta)}\,d\mu_I(b). \tag{3}
$$

Indeed $H(L_I\mid Y')=H(X)-H(X\mid L_I)+H(Y'\mid L_I)-H(Y')$, and both conditional entropies differ from their marginal sums by $o(M)$. The continuous integrand lies in $[0,1]$ by the entropy bound for the sum of independent bits, and tends to $\mathbf1_{b=0}$ as $\delta\downarrow0$. Thus the iterated limit is $\lambda_I$.

Let $E_i$ be the indicator of the error positions inside $D_i(L_i)$. Given $Y',L_i$, predict the original bit on $D_i$ by its more probable value. This predicts $E_i$ with mean Hamming error at most $M\gamma_M$. The entropy of its error vector is at most $Mh(\gamma_M)$ by subadditivity and concavity. In the other direction $H(E\mid Y')\ge Mh(\delta)-o(M)$, and $E$ is determined by $E_i$ together with the error positions outside $D_i$. Consequently, with $u_i^{(M)}=\mathbb E|D_i|/M$,

$$
 H(E_i\mid Y')\ge Mh(\delta)-o(M)-Mh(\delta(1-u_i^{(M)})).
$$

Here the outside-error vector is zero on $D_i$ and has expected weight $\delta M(1-u_i^{(M)})$ by independence. By the chain rule,
$$
 H(L_i\mid Y',E_i)=H(L_i\mid Y')+H(E_i\mid Y',L_i)-H(E_i\mid Y').
$$
Divide by $Mh(\delta)$ and take the limsup in $M$. The middle term vanishes and $u_i^{(M)}\to\lambda_{\{i\}}$. Since $h(\delta t)/h(\delta)\to t$ for fixed $t\in[0,1]$, (3) gives

$$
 \lim_{\delta\downarrow0}\limsup_{M\to\infty}
 \frac{H(L_i\mid Y',E_i)}{Mh(\delta)}=0.
$$

Encode the tuple $(E_i)_{i\in I}$ by its union and at most $|I|$ membership bits at each union position. The union has expected size $\delta\mathbb E|U_I|$, so the joint entropy is bounded by

$$
 Mh(\delta\mathbb E|U_I|/M)+|I|\delta M.
$$

Given this tuple and $Y'$, the remaining conditional entropy of $L_I$ is at most the sum of the individual residual entropies. By (3), taking $M$ to infinity first and then $\delta$ to zero gives $\lambda_I\le u_I$. This counts a bit nearly determined by several labels only once.

On the full sequence of weak convergence, $U_I$ is determined by $L_I$. For each position in $U_I$ predict from the first available individual label determining the bit to within $\gamma_M$. Summing over individual errors gives at most $|I|M\gamma_M$ expected mistakes. The optimal joint prediction can do no worse. Hence the mean fraction of all coordinates in $U_I$ with joint minority probability greater than $\theta$ is at most $|I|\gamma_M/\theta$. By weak convergence the limsup fraction with minority probability at most $\theta$ anywhere is at most $\mu_I([0,\theta])$. Subtracting the contribution inside the union bounds the inner limsup in (2) by $\mu_I([0,\theta])-u_I$. This tends to at most zero. $\square$

## 4. Two large fibers through one point

**Lemma 4.** On the restriction of Lemma 2 there is a partition of the segments into red and white and a nonexceptional marked point $x$ with the following property. There are disjoint sets $A,B$ of live positions of comparable sizes $\Theta(M)$, with larger size at most three times the smaller, such that changing only $A$ preserves the white labels for at least $2^{|A|-o(M)}$ assignments, and changing only $B$ preserves the red labels for at least $2^{|B|-o(M)}$ assignments. These assignments stay in the restricted marked set. No white segment at $x$ tests $A$, and no red segment at $x$ tests $B$.

**Proof.** For a typical point an individual label cell has entropy at least $M-C(K+1)M/r$. This follows from Lemma 2 and uniformity on the cell. By subadditivity each position in $D_i$ contributes at least $1-h(\gamma_M)$ to the sum of marginal deficiencies. Thus $|D_i|\le BM/r$ for all segments, with $B$ temporarily denoting $2C(K+1)$. Choose $r$ large enough in terms of this constant at the outset. Every position belongs to some $D_i$ by the scan.

Color the segments independently red or white with equal probability. If $t_j$ sets $D_i$ contain $j$, the probability all its owners are red is $2^{-t_j}$, and likewise for white. By convexity the expected size of either exclusive set is at least $2^{-B}M$. Its variance is at most $\sum_i|D_i|^2\le B^2M^2/r$, since indicators sharing no owner are independent. Put $\alpha=2^{-B-1}$ and take $r\ge8B^2/\alpha^2$ before choosing the restriction. By Chebyshev the probability either size falls below $\alpha M$ is at most $2B^2/(r\alpha^2)\le1/4$. By averaging, a coloring works for at least half the marked inputs for large $M$. It may depend on $M$; (2) holds uniformly over the finitely many choices.

Apply (2) to both exterior sets of segments. For a sufficiently small fixed $\theta>0$, on a positive fraction of inputs each exterior label has at least $\alpha M/2$ positions with joint minority probability greater than $\theta$. For instance the red-exclusive positions are outside the white union, so all but a small fraction of them qualify for the white exterior label. Each exterior label value selects its first $l=\lfloor\alpha M/2\rfloor$ qualifying coordinates, or none if there are too few. The two selected sets at a common input are disjoint: each qualifying bit is unread by that exterior, while every bit is read somewhere.

**Obtaining dense legs.** In one exterior cell let $P$ be its conditional law and $Q$ the product of its marginals. At each selected coordinate, a Bernoulli law of parameter $t\in(\theta,1-\theta)$ is a mixture of a fair bit with weight $2\theta$ and a bit with parameter $(t-\theta)/(1-2\theta)$ otherwise. Use independent mixtures under $Q$ and denote the set of fair positions by $A$. For each sampled string use the conditional law of $A$ given that string under $Q$. Apply the identical conditional sampling rule under $P$, which is supported wherever $Q$ is positive.

The joint divergence of string and mask is unchanged by adjoining this same conditional law. Under $Q$, given $A$ and the other bits, the bits on $A$ are uniform. By the chain rule, averaged over cells and masks under $P$,

$$
 \mathbb E\big[|A|-H_P(X_A\mid A,X_{\bar A},L_I)\big]
 \le \mathbb E D_{\rm KL}(P\|Q)=o(M), \tag{4}
$$

where the entropy in brackets refers to the realized conditional distribution. Since entropy is bounded by log support, the actual cell through the sampled point has at least $2^{|A|-o(M)}$ completions on this mask with probability $1-o(1)$, by Markov's inequality. When $l$ positions were selected, under $Q$ the chance of a deviation of the mask size from $2\theta l$ by more than $\theta l/2$ is at most $2^{-\Omega(M)}$ by the binomial tail bound. For any event of $Q$-probability at most $2^{-cM}$, its $P$-probability is at most $(1+D_{\rm KL}(P\|Q))/(cM)$ by applying data processing to its indicator. Apply this to the joint laws including the mask and average over cells. Cells with too few candidates are not counted as size failures.

Use these two posterior sampling rules independently conditional on the same marked point, one for each exterior. Both size and fiber requirements now hold simultaneously on a positive fraction of the joint samples, even after removing the excluded points from Lemma 2. The masks are disjoint subsets of the two candidate sets. Their size ratio is at most $5/3$, which suffices. $\square$

## 5. Splicing and the arithmetic contradiction

**Proof of (*).** We specify the exceptional set as a function of $p$ alone, before fixing the live coordinates or their complement's values in Lemma 2. Use the least integer $k\ge8$ such that

$$
 q=2^{-50}k^{-4},\qquad s_0=m q^{2k^2}/2\le p^{3/2}m.
$$

Write $a_k=1+2k^2(50+4\log k)$ and $L=\log(1/p)$. As $p\to0$, $k\to\infty$. Minimality gives $a_{k-1}<3L/2\le a_k$, and $a_k/a_{k-1}\to1$, so eventually $a_k\le2L$. Hence $p^2m\le s_0\le p^{3/2}m$, $k^2=O(L)$ and $q^2/p\to\infty$. Since $p\ge m^{-1/16}$,
$$
 k^2q^{-4k^2}\le k^2/(4p^4)=O(m^{1/4}\log m)\le m.
$$
Thus [2, Lemma 4] applies with a parameter $k$ independent of the time budget. Its exceptional density is at most $2^{-h's_0/64}\le2^{-p^2m/64}$, with $h'$ defined below. The masks in Lemma 4 have smaller size $s=\Theta(pm)$, eventually at least $s_0$, and larger size at most $\min(3s,3m q^2/2)$. The estimate is simultaneous for every such pair of masks through every nonexceptional point, not just for masks chosen independently of the point.

Fix the common point $x$. Let $x'$ vary in the first fiber and $x''$ in the second. The white paths at $x'$ are those at $x$. On $B$ they account for all the reads at $x$, since red does not read $B$ there. The total multiplicity at each position is the same at $x'$ as at $x$, so red cannot read any bit of $B$ at $x'$. Similarly white cannot read $A$ at $x''$. Concatenate the red segments from $x'$ and the white segments from $x''$ at their common boundary states. Every query agrees with the input taking its $A$ bits from $x'$ and its $B$ bits from $x''$, with all other bits unchanged. The mixed path has the same segment lengths. Removing the scan gives acceptance by time $T$ throughout the Cartesian product. Its mixed points need not be marked.

For completeness the arithmetic test of [2] is

$$
 K_0(N)=\frac1{|\mathcal P|}\sum_{p'\in\mathcal P}(p'\mathbf1_{p'\mid N}-1),
$$

where $\mathcal P$ consists of the primes in $(2^{d'-1},2^{d'}]$, $h'=\lceil128\log(2\exp(1)q^{-2k^2})\rceil$ and $d'=\lfloor m/(16h')\rfloor$. These primes are all at most $2^{\lfloor n/6\rfloor}$ for large $m$. On the accepted rectangle this test is identically $-1$, since no point in $D$ is accepted by the deadline. Let $G$ be its matrix on all assignments to $A,B$, with the other bits fixed at $x$, and $U,V$ the two legs. By [2, Lemma 4],

$$
 \sqrt{\frac{|U||V|}{2^{|A|+|B|}}}
 =\frac{|\mathbf1_U^\top G\mathbf1_V|}{\sqrt{|U||V|\,2^{|A|+|B|}}}
 \le 2^{-(|A|+|B|)/2}\|G\|_{\rm op}\le2^{-s/64}.
$$

Both leg densities are $2^{-o(M)}$ and $s=\Theta(M)$, a contradiction. $\square$

In particular, at any fixed linear deadline, if $\log(1/\rho)=o(m)$ and $\log R=o(m)$ then size is exponential. The counting step cannot simply be dropped from this proof. For example, on bits $a,b$ take a red segment testing $a$ and then testing $a$ again if $a=0$, or requiring $b=0$ if $a=1$. A white segment reads $b$ and accepts either value. At $00$ the two positions are private, and $10$ and $01$ preserve the opposite labels. Yet $11$ is rejected. Even the segment lengths have stayed fixed: it is the new read of $b$ that prevents splicing.

## 6. Formal proofs

[NearLinear.lean](NearLinear.lean) proves Theorem 1 for every accepted subset of density at least $(m+1)^{-3}$ (`dense_subset`) and the full-width bound for primes (`primes`). The [fixed-linear theorem](../linear-semantic-bounds/LinearDeadline.lean) permits $c=1$ and implies $(*)$ even without the read-vector term (`vector_tradeoff`). This proof uses the stronger companion bound rather than counting read vectors.

`SemanticPrimality.lean` proves that a binary subcube avoiding multiples of three has at most one free position (`coverage_mod_three`). For any finite set of read vectors whose cylinders avoid multiples of three and whose totals are at most $m+e-1$, `multiplicity_bound` proves the bound $(m+1)\binom{m+e}{e}$. The file also proves that common counts and unchanged exterior segments exclude cross-queries (`no_switch`) and yield a consistent mixed choice (`splice`).

## References

1. D. Zagier, [*Newman's short proof of the prime number theorem*](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.2307/2975232/fulltext.pdf), American Mathematical Monthly 104 (1997), 705–708.
2. [*Exponential size for linear-time adaptive branching programs testing bounded divisibility or primality*](../adaptive-divisor-bounds/paper.pdf), companion manuscript, Lemma 4.
3. M. Agrawal, N. Kayal and N. Saxena, [*PRIMES is in P*](https://doi.org/10.4007/annals.2004.160.781), Annals of Mathematics 160 (2004), 781–793.
4. S. Jukna, [*A nondeterministic space-time tradeoff for linear codes*](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf), Information Processing Letters 109 (2009).
5. S. Cook, J. Edmonds, V. Medabalimi and T. Pitassi, [*Lower bounds for nondeterministic semantic read-once branching programs*](https://doi.org/10.4230/LIPIcs.ICALP.2016.36), ICALP 2016, Article 36.
6. J. Edmonds, V. Medabalimi and T. Pitassi, [*Hardness of function composition for semantic read once branching programs*](https://doi.org/10.4230/LIPIcs.CCC.2018.15), CCC 2018, Article 15.
7. P. Beame, M. Saks, X. Sun and E. Vee, [*Time-Space Trade-Off Lower Bounds for Randomized Computation of Decision Problems*](https://homes.cs.washington.edu/~beame/papers/randomts.pdf), Journal of the ACM 50 (2003), 154–195.
8. T. Cover and J. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, Chapter 2.
9. S. Lovett, K. Wu and J. Zhang, [*Decision list compression by mild random restrictions*](https://eccc.weizmann.ac.il/report/2019/137/revision/1/download), Theorem 1.1, 2020.
10. Y. Li and P. McKenzie, [*Perspective on complexity measures targeting read-once branching programs*](https://doi.org/10.1016/j.ic.2024.105230), Information and Computation 301 (2024), 105230. [Preprint, Section 8](https://arxiv.org/pdf/2305.11276#page=28).
11. L. Glinskih and A. Riazanov, [*Partial Minimum Branching Program Size Problem Is ETH-Hard*](https://doi.org/10.4230/LIPIcs.ITCS.2025.54), ITCS 2025, Article 54, Section 2.
12. J.-C. Schlage-Puchta, [*Alternating state complexity of the set of primes and squarefree integers*](https://doi.org/10.1007/s00013-024-02075-w), Archiv der Mathematik 124 (2025), 151–156.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With `../linear-semantic-bounds`, `../growing-budget` and `../restriction-envelope` in place, run `lake exe cache get` and `lake build` here.
