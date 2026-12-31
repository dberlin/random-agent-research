#set document(title: "Relative entropy of adaptive transcripts and batched search on a slice", author: "Daniel Berlin")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let EE = $bb(E)$
#let supp = math.op("supp")
#let Var = math.op("Var")
#let one = $bold(1)$
#align(center)[#text(size: 16pt, weight: "bold")[Relative entropy of adaptive transcripts\ and batched search on a slice]

Daniel Berlin]

*Abstract.* Given a string with exactly $K$ ones among $W$ bits, how many probes does it take to put probability at least $alpha$ on a single position containing a one? Neither uniqueness nor verification of the answer is required. Put $R=W-K+1$. With $d>=2$ batches and $alpha>0$ both fixed, we prove a lower bound of $(alpha-o(1))(d-1)! R(frac(ln ln R,ln R))^(d-1)$ on worst-case expected probes on the promise. For $d=o(ln R)$ the bound is $R^(1-o(1))$. We control the relative entropy of adaptive transcripts under a change from a product law by the probabilities of first querying each coordinate in each batch. We need these probabilities only on the support of the changed law. A second argument incurs a logarithmic loss with no batch restriction. For search we balance both probes and outputs under a product law, stopping runs that have become unlikely under conditioning on the exact weight. All four theorems are formalized in Lean, relative to Brouwer's fixed-point theorem.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/adaptive-search")[github.com/dberlin/random-agent-research/tree/main/adaptive-search]]

= Model and results

A randomized query algorithm chooses a deterministic tree by a seed $I$ independent of the input. In each of $d>=1$ batches it specifies the entire set of coordinates to read before seeing any of their answers. Later sets can depend arbitrarily on earlier answers. Empty batches are allowed. We cache repeated reads and include all queried values in the transcript $T_I$. The query sets, stopping decisions and output are determined by the seed and the answers. On finite spaces one may group seeds giving the same tree. Even without a batch bound, after removing rereads and empty stages one can use at most one stage per coordinate on any path.

*Search.* For $1<=K<W$ the promise is $x in {0,1}^W$, $abs(x)=K$, where $abs(x)=sum_i x_i$. An output is an index or a blank. We ask that
$ max_(i:x_i=1) Pr_I["output"=i ∣ x] >= alpha quad "on every promised input", quad 0<alpha<=1. $
Call such a probability a valid output atom. Its index may depend on the input. In particular, if a set of at most $s$ valid indices receives total probability at least $beta$, one may use $alpha=beta/s$. Pseudodeterministic search, with a particular correct answer of probability at least $2/3$ on each input, is a special case. Ordinary randomized success is not enough: even an always valid output can be spread uniformly over all the ones.

Let $T$ bound the expected number of probes on each promised input, with no budget elsewhere. It suffices to count distinct probes. A tree specified only on the promise can be completed arbitrarily at histories inconsistent with it. Put
$ R=W-K+1, quad n=d-1, quad L=ln(20 d R^(3/2)), quad G=product_(k=1)^n frac(6L,k ln(e L/k)). $
All logarithms are natural and an empty product is one.

#block(breakable: false)[
*Theorem 1.* If $alpha R>=16$ and $n<=L$, then
$ T >= min {frac(alpha R,8192), frac(alpha R ln(alpha R/(4e)),25.6 L G)}. $
For fixed $alpha>0$ this gives $T=Omega_alpha(R/G)$, in particular $T>=R^(1-o(1))$ if $d=o(ln R)$. For fixed $d>=2$ and fixed $alpha>0$ we have the stronger estimate
$ T >= (alpha-o(1))(d-1)! R (frac(ln ln R,ln R))^(d-1). $
Here $R -> infinity$, with no further relation between $W$ and $R$.
]

Reading $R-1$ specified positions and defaulting to one more if necessary suffices deterministically in one batch. With zero cost the best guaranteed atom is $1/R$: guess uniformly among $R$ fixed positions. Conversely the decision to make any probe is input independent, and in a fixed output law at most $R-1$ indices have mass greater than $1/R$. Put the $K$ ones outside these indices. For $K=W$ a fixed answer suffices. The fixed-depth coefficient in Theorem 1 is a lower bound; we do not assert a matching algorithm.

*Information.* Let $P=product_(j=1)^W P_j$ on arbitrary finite alphabets, and let $mu$ be any law absolutely continuous with respect to $P$. Restrict to letters of positive reference probability and hardwire deterministic coordinates. Unless specified otherwise, coordinate maxima and sums in the information bounds concern only stochastic coordinates. An empty maximum of nonnegative quantities is zero. Put
$ D=D(mu ∥ P), quad cal(L)=EE_I D(mu_(T_I) ∥ P_(T_I)), quad D(Q ∥ M)=sum_y Q(y) ln frac(Q(y),M(y)), $
with zero summands at $Q(y)=0$. Thus $cal(L)$ is the divergence of the transcript including the seed. Let $p_(j r)(x)$ be the probability over the seed of first requesting $j$ in batch $r$ on $x$, and set
$ p_j(x)=sum_r p_(j r)(x), quad b=max_(x in supp mu,j) p_j(x). $

#block(breakable: false)[
*Theorem 2 (batch profile).* For $delta_1,dots,delta_(d-1)>0$ and $delta_d=0$, put
$ C=max_(x in supp mu,j,r) exp(sum_(ell<r) frac(p_(j ell)(x),delta_ell)) (sum_(ell<=r) delta_ell + p_(j r)(x)). $
Then $cal(L)<=C D$. In particular $cal(L)<=b D$ for one batch and $cal(L)<=e(d-1)b D$ for $d>=2$.
]

*Theorem 3 (unrestricted trees).* Write $X_(-j)$ for all coordinates other than $j$, and put
$ D_star=sum_j EE_mu D(mu_(j ∣ X_(-j)) ∥ P_j) <= W D. $
For every integer $k>=1$,
$ sqrt(cal(L)) <= sqrt(k b D)+2^(-k) sqrt(b D_star). $
In particular $cal(L)=O(b ln(W+1))D$. If for each $j$ the function $p_j$ takes at most $M$ distinct positive values on $supp mu$, then $cal(L)<=2 M b D$.

*Context.* For a uniform choice among $m$ fixed sets of coordinates, each coordinate belonging to at most $k$ sets, $b<=k/m$. Applying the one-batch bound to the upper tail of the fraction of accepting tests gives the read-$k$ bound of Gavinsky, Lovett, Saks and Srinivasan \[GLSS, Theorem 1.1\]. In the adaptive setting a coordinate can occur somewhere in every tree yet be rarely read on any particular input. We use no common ordering of the trees' requests across batches. The loss relative to $b$ cannot always be removed, as three small trees will show.

Goldwasser, Impagliazzo, Pitassi and Santhanam \[GIPS\] prove an $Omega(sqrt(W))$ pseudodeterministic query lower bound for FIND1 with at least half the positions one, without a batch restriction. Theorem 1 applies to that promise by restriction to $K=ceil(W/2)$, but its near-linear conclusion uses a batch bound. Ben-David and Ebtehaj \[BE\] give a polylogarithmic-query *faux*-deterministic algorithm for FIND1. Their guarantee concerns the difficulty of finding a failure of a fixed random tree, not the mass on one answer across fresh seeds on each input. The probes here are classical; see Aaronson, Gur and Li \[AGL\] for the quantum model.

= Integral scores for a fresh query

For a law $M$ write $M g=sum_y M(y)g(y)$. Given $Q$ and a positive reference law $M$ on a finite alphabet, put
$ f(y)=Q(y)/M(y), quad w(t)=t/(1+t)^2, quad h_t(y)=frac(f(y)-1,t+f(y)) quad (t>0). $
The following is the mixture representation of relative entropy by chi-squared divergences (compare Nishiyama and Sason \[NS, (24)\], with mixture parameter $t/(1+t)$). We give the details to keep track of the score at zero densities. For $u>=0$,
$ u ln u-u+1 = integral_0^infinity w(t) frac((u-1)^2,t+u) dif t. $
Indeed the integrand is $u/(1+t)-u/(t+u)-(u-1)/(1+t)^2$, whose integral gives the claim for $u>0$; at zero it is $1/(1+t)^2$. Below $integral w A$ denotes integration of $w(t) A_t$ over this interval. Averaging gives
$ D(Q ∥ M)=integral w (Q-M)h = integral w (Q+t M)h^2. $
Since $(Q-M)(y)=(Q+t M)(y)h_t(y)$, Cauchy–Schwarz gives, for any family of real functions $g_t$ of finite quadratic cost,
$ abs(integral w (Q-M)g)^2 <= D(Q ∥ M) integral w (Q+t M)g^2. $

Order queries within each batch by increasing index. A local history includes earlier answers in that order. On requesting $j$ in tree $i$, use the function $h_(i j)$ above for $Q$ the conditional law of $X_j$ under $mu$ given the local history and $M=P_j$. Use zero on null histories and for absent requests. The reference law at a fresh query is $P_j$ because each history fixes just its observed coordinates. The chain rule gives
$ cal(L)=EE_(mu,I) sum_j integral w (h_(I j)(X_j)-P_j h_(I j))
= EE_(mu,I) sum_j integral w (h_(I j)(X_j)^2+t P_j h_(I j)^2). $
Indeed the likelihood ratio of a transcript is the product of the successive conditional likelihood ratios. The same chain rule on a transcript followed by the remaining input gives data processing by nonnegativity of divergence.

We shall simulate several trees on a common input, revealing each coordinate only once globally. Let $B$ contain the independent simulation randomness and the resulting global transcript. Give each fresh global reveal of $j$ a score function $g$ known before that reveal. Write $A$ and $J$ for the expected sums of the linear and quadratic expressions in the last display with these global scores in place of the local ones. Conditioning just before each reveal, applying the score inequality and then Cauchy–Schwarz over the histories and reveals gives
$ abs(A)^2 <= D(mu_B ∥ P_B) J <= D J. $
Only the function must be known in advance, not its evaluation at $X_j$. In applying these identities one can first restrict the integrals to $[1/N,N]$. The local linear expectations then equal the restricted nonnegative quadratic costs, increasing to the divergences. If the omitted global quadratic cost is $J'$, the omitted linear expectation has absolute value at most $sqrt(D J')$. Thus the finite quadratic bounds below justify passage to the full interval.

= A simultaneous simulation

*Proof of Theorem 2.* Take $m>=1$ independent seeds. Independently for each seed draw a last batch $S in {0,dots,d}$ with survival probabilities
$ s_0=1, quad s_r=Pr[S>=r]=(1+m sum_(ell<=r) delta_ell)^(-1). $
Simulate the surviving trees by batch. In each batch sort the union of requests by index and use cached values whenever available. Write $B$ for this simulation as above. We will prove the finite estimate
$ cal(L) <= C_m D(mu_B ∥ P_B), quad C_m=max_(x in supp mu,j,r) exp(sum_(ell<r) frac(p_(j ell)(x),delta_ell)) (1/m+sum_(ell<=r) delta_ell+p_(j r)(x)). $
Retaining the transcript divergence here will be important on the exact-weight promise.

Fix $x,j,r$. For a sampled seed, let $ell$ be the first request batch of $j$ in the original tree, or $infinity$ if absent. Define a function $Y$ and a scalar $U$ by
$ Y=one[ell=r,S>=r] h_(I j)/s_r, quad U=cases(
 1 & "if" ell>=r "or" S<ell-1,
 s_(ell-1)/(s_(ell-1)-s_ell) & "if" ell<r "and" S=ell-1,
 0 & "if" ell<r "and" S>=ell.). $
With the copies indexed by $a$, use the global score
$ H_(j r)=1/m (product_(a=1)^m U_a) sum_(a=1)^m Y_a. $

This function vanishes unless $j$ is first revealed globally in batch $r$: an earlier reveal kills the product and a missing current request kills the sum. At a fresh reveal it is known in time. A stopped tree knows the next set from its completed history. If it stopped just before an earlier request it can therefore assign the exceptional positive weight. Otherwise, if it stopped before batch $r-1$ and its next set omits $j$, every possible continuation gives weight one. A tree surviving through batch $r-1$ knows whether it made an earlier request. Current requesters know their local pre-query histories from the common within-batch order. Thus no unobserved suffix or value of $X_j$ is needed.

For the moments hold $x$ fixed and evaluate all functions pointwise at any $t,y$. The pairs are independent across copies. Conditional on an earlier request $ell<r$, the first moment of $U$ is one and the second is
$ 1-s_(ell-1)+frac(s_(ell-1)^2,s_(ell-1)-s_ell)=1+1/(m delta_ell). $
Consequently $EE U=1$, $U Y=Y$, and $u=EE U^2=1+m^(-1) sum_(ell<r) p_(j ell)(x)/delta_ell$. Put $V_0=EE_I one[ell=r] h_(I j)^2$. Then
$ EE Y=EE_I one[ell=r] h_(I j), quad EE Y^2=V_0/s_r, quad (EE Y)^2<=p_(j r)(x)V_0. $
The product leaves the mean unchanged, $EE H_(j r)=EE Y$. Expanding diagonal and cross terms gives
$ EE H_(j r)^2 = frac(u^(m-1),m) EE Y^2 + frac(m-1,m) u^(m-2)(EE Y)^2 <= C_m V_0 $
for $x in supp mu$, since $1/(m s_r)=1/m+sum_(ell<=r) delta_ell$ and $u^(m-1)<=exp(m(u-1))$.

Sum over $j,r$, integrate and average over $mu$. The first moment gives $A=cal(L)$, and the second gives $J<=C_m cal(L)$. For the term $t P_j H_(j r)^2$ we average the free argument $y$ against $P_j$ with all histories fixed at $x$. We never rerun the trees at a changed input. This is why the maximum on $supp mu$ suffices. The global score inequality proves the finite estimate, including the trivial case $cal(L)=0$. Use data processing and let $m -> infinity$.

For $d=1$ this gives $C=b$. Zero load makes the transcripts constant on the reference support: a first stochastic request cannot depend on any stochastic answer. Otherwise take $delta_ell=b$ for $ell<d$. With $v=sum_(ell<r)p_(j ell)(x)/b in [0,1]$ each coefficient is at most $b e^v(d-v)<=b e(d-1)$ when $d>=2$. #h(1fr) $square$

*When the coefficient is exact.* If each $p_j$ is constant on $supp mu$, even with different constants for different $j$, then $cal(L)<=b D$ without a batch bound. To see this, expose the input in any fixed order. Given a prefix, consider the expected divergence of the tree transcript conditional on that prefix, averaged over seeds. By expanding the joint divergence of the next bit or letter $X_j$ and the transcript in two orders, the drop on exposing $j$, in conditional expectation, is the divergence $D(Q ∥ P_j)$ of the current letter law $Q$ minus its expected divergence given the transcript as well. The latter divergence is zero on leaves reading $j$, and on the others the reference law is still $P_j$. These other leaves, mixed over seeds with their conditional probabilities under $mu$, have total mass $1-p_j$ and letter measure $(1-p_j)Q$: each completion in the support contributes exactly this fraction. By convexity their contribution is at least $(1-p_j)D(Q ∥ P_j)$. Sum the resulting drop bound over the prefix chain, at the end of which the transcript divergence is zero.

*Three trees.* Take three independent fair bits. Choose $j$ uniformly modulo three. Tree $j$ reads $j$, stops on zero, otherwise reads $j+1$, stops on one, otherwise reads $j+2$. A coordinate can be a second read only if its predecessor is one and a third read only if that predecessor is zero. Thus $b=2/3$ on the full cube.

Let $g$ have values $(1,1,-1,-2)$ in increasing Hamming weight, and give $mu$ density $1+epsilon(g-EE_P g)$ for small positive $epsilon$. Then $8 Var_P(g)=87/8$. In each tree the first stopping leaf has values $(1,1,1,-1)$ and the second has $(-1,-2)$; the remaining leaves are singletons. Thus eight times the expected conditional variance left by each tree is $3+1/2$. The transcript density is the conditional expectation of the input density. Expanding $(1+z)ln(1+z)=z+z^2/2+O(abs(z)^3)$ and using the variance decomposition gives
$ lim_(epsilon -> 0^+) frac(cal(L),D) = 1-frac(3+1/2,87/8)=59/87 > 2/3. $
This rules out coefficient $b$ in general, not a universal constant times $b$.

= Serial first requests

*Proof of Theorem 3.* The bound on $D_star$ follows by putting each coordinate last in the input chain rule. Assume $b>0$. Run independent full seeds one after another, again caching answers globally. If the first seed requesting $j$ is number $n+1$, give its first read of $j$ the local score multiplied by $c_(j n)$, where $F_j(z)=sum_(n>=0)c_(j n)z^n$ has real coefficients and radius of convergence greater than one. These coefficients are known before the reveal. At fixed $x$ and $j$ the first $n$ seeds all miss with probability $(1-p_j(x))^n$, independently of the next tree. Thus the expected global score function is
$ F_j(1-p_j(x)) bar(h)_j, quad bar(h)_j=EE_I h_(I j), $
where nonrequests have zero score. Its expected squared value is bounded by $(sum_n c_(j n)^2) EE_I h_(I j)^2$ pointwise. These assertions follow first for a finite number of trees with truncated series. Absolute convergence, or the quadratic tail bound and the global score inequality, allows the limit.

Suppose $sum_n c_(j n)^2<=A_0$ for every $j$ and $abs(1-F_j(1-p_j(x)))<=eta$ at every positive load on $supp mu$. The global linear contribution is at most $sqrt(A_0 D cal(L))$ in absolute value. For the missing contribution condition on $X_(-j)$. The event that a tree ever requests $j$, and its history before that request, depend only on these other letters. Thus the missing score $(1-F_j(1-p_j))bar(h)_j$ is fixed under this conditioning. Its square is at most $eta^2 p_j EE_I h_(I j)^2$ by Cauchy–Schwarz over requesting seeds, also at zero load. The score inequality with $Q=mu_(j ∣ X_(-j))$, summed by Cauchy–Schwarz, bounds the missing contribution by $eta sqrt(b D_star cal(L))$. Indeed averaging the conditional quadratic costs of the original local scores gives exactly $cal(L)$. Adding and dividing gives
$ sqrt(cal(L)) <= sqrt(A_0 D)+eta sqrt(b D_star). $

For general loads take $F_j=1-H^k$ for every $j$, where
$ H(z)=frac((1-b/2)(1-z),1-(1-b)z). $
On the unit circle the squared denominator modulus minus the squared numerator modulus is $b^2 abs(1+z)^2/4$. Hence $abs(H)<=1$ there. The circle average of $abs(1-H^k)^2$ equals the sum of squared coefficients by orthogonality, and is at most $2(1-H(0)^k)<=k b$. Also $H(1-p)=(1-b/2)p/(b+(1-b)p)$ increases from zero to $1/2$ on $[0,b]$. This gives the first assertion. Taking $k=ceil(ln(W+1)/(2 ln 2))$ gives the logarithmic bound.

For finitely many positive load values $p_a$ of coordinate $j$, put $z_a=1-p_a$ and
$ B_j(z)=product_a frac(z_a-z,1-z_a z), quad F_j(z)=1-B_j(0) B_j(z). $
Then $F_j(z_a)=1$ and $abs(B_j)=1$ on the unit circle. The squared coefficient sum is $1-B_j(0)^2=1-product_a z_a^2<=2 M b$. Here $eta=0$, proving the remaining assertion. #h(1fr) $square$

= From transcript bounds to rare events

Consider a Boolean test determined by the seed and transcript. Its acceptance probability over seeds is a function of $x$ with product mean at most $f$. Let $E$ be an event on which acceptance is at least $s>f$ and the profile coefficient in Theorem 2 is bounded by $C>0$. For $P(E)>0$ take $mu=P(dot ∣ E)$. Data processing to the test bit, with the seed included in the transcript, gives for $0<f<s<=1$
$ C ln(1/P(E)) >= cal(L) >= s ln(s/f)+(1-s)ln((1-s)/(1-f)) >= psi(s,f), $
$ psi(s,f)=s ln(s/f)-s+f. $
The binary divergence increases in its first argument and decreases in its second in this range, and $u ln u>=u-1$ gives the last step. Zero mean forces a null event. For the finite simulation we may instead bound $cal(L)$ above by $C_m D(mu_B ∥ P_B)$.

*Weighted union.* Suppose tests indexed by $i$ have means bounded by $f_i<=a$, $sum_i f_i<=R a$, with a common threshold $s>a>0$ and common bound $C$ on their respective events $E_i$. Then
$ psi(s,f_i)>=psi(s,a)+(s-a) ln(a/f_i) $
for positive $f_i$, since $a-f_i<=a ln(a/f_i)$. If $s-a>=C$, summing gives
$ P(union_i E_i)<=R exp(-psi(s,a)/C). $
Indeed the individual bounds have an extra factor $(f_i/a)^((s-a)/C)<=f_i/a$. This union costs $R$ rather than the number of tests. If a threshold exceeds one the corresponding events are simply empty.

= A balanced product law for the search algorithm

Write $P=P(p)$ for independent Bernoulli bits of means $p_i$ on the hypersimplex $0<=p_i<=1$, $sum_i p_i=K$. In the rest of the proof $p_i$ denotes a bit mean, not a query probability. Let $P_K$ denote the conditional law on the slice $abs(X)=K$. Write $v_i=p_i(1-p_i)$, $V=sum_i v_i<=R-1$.

*Slice estimates.* For every such product,
$ P(abs(X)=K)>=(2 pi e (V+1/12))^(-1/2)>=1/(5 sqrt(R)). $
Indeed the probabilities of the sum are log-concave on an integer interval. Convolution of a log-concave sequence $a_j$ of interval support with a Bernoulli law gives $b_j=u a_j+v a_(j-1)$ for $u,v>=0$. In $b_j^2-b_(j-1)b_(j+1)$ the square terms are nonnegative by log-concavity and the mixed coefficient is $a_j a_(j-1)-a_(j-2)a_(j+1)>=0$ by decreasing successive ratios. This proves the assertion by induction. Linearly interpolating the log masses and applying Jensen at the integer mean bounds the log mass at $K$ below by minus the entropy. Adding an independent uniform variable on $[-1/2,1/2]$ gives a density with that same entropy and variance $V+1/12$. Its divergence from the Gaussian of the same mean and variance is nonnegative, giving the displayed estimate.

For any sum of independent Bernoulli variables of variance $U>0$, the largest atom and largest absolute difference of adjacent masses are at most, respectively,
$ min(1,sqrt(pi/(8U))), quad min(1,pi/(4U)). $
Indeed the characteristic function has modulus at most $exp(-2 U sin^2(t/2))<=exp(-2 U t^2/pi^2)$ for $abs(t)<=pi$, by multiplying the single-bit bounds. Integrate against the Fourier characters with measure $dif t/(2 pi)$, inserting a factor of modulus $abs(1-e^(i t))<=abs(t)$ for a difference, and extend the Gaussian bounds to the real line.

*Pruning.* Take $T>0$, a multiplier $lambda>1$ and a weight $gamma>0$. Before each batch of the original tree, let $Z$ be the conditional probability of weight $K$ divided by its prior probability. With independent randomness continue with probability $min(1,lambda Z)$, otherwise stop with blank output. Compute the numerator as the probability that the unseen sum equals $K$ minus the observed count. This formula extends continuously in $p$ even to histories of product probability zero. At any stopped history of positive probability the same $Z$ is the likelihood ratio of the slice history law to the product history law: the decisions use only observed values and independent coins.

The product expectation of the pruned cost is at most $lambda T$. For each original batch request the probability, given its original history and tree, of surviving to make it is at most $lambda Z$. Multiplication by the product probability of that history and summation therefore charge at most $lambda$ times the original slice expectation. This uses no off-promise cost assumption. Under the slice law itself the expected pruned cost is at most $T$ by coupling.

Write $D_(i k)(x)$ for the pruned probability of querying $i$ by batch $k$, $D_(i 0)=0$, and $A_i(x)$ for the probability of outputting $i$, valid or not. Put $f_i=EE_P D_(i d)$, $f'_i=EE_(P_K) D_(i d)$ and $u_i=EE_P A_i$. These quantities are continuous in $p$ by the finite tree description, the residual formula and positivity of the slice probability. For any $zeta>=0$ balance the three quantities with the scores
$ c_i=f_i+zeta f'_i+gamma T u_i, quad sum_i c_i<=(lambda+zeta+gamma)T. $

Call $i$ live if $p_i>0$, including $p_i=1$. There exists a choice of $p$ for which on every live coordinate
$ f_i<=a=frac((lambda+zeta+gamma)T,R), quad zeta f'_i<=a, quad u_i<=a_0=frac(lambda+zeta+gamma,gamma R). $
Indeed project $p-c$ in Euclidean distance onto the hypersimplex. Projection onto this compact convex set is unique by strict convexity and continuous by compactness. Take a fixed point by Brouwer's theorem. The minimum-distance condition gives $c dot (p'-p)>=0$ for every other feasible $p'$ by differentiating along the segment. From a live coordinate one can move mass to any other coordinate below one, so each such recipient has score at least the donor's. There are at least $R-1$ such others: if the donor is one, at most $K-1$ others equal one, and if fractional, again at most $K-1$ others equal one. The sum bound now gives $c_i<=a$. Also $sum_i f_i<=R a$ and $sum_i u_i<=1<=R a_0$. Fix this product henceforth. The pruned algorithm is now an input-independent mixture of trees, by sampling all its branch coins in advance.

*Loss from pruning.* At any stopped prefix let $v$ be the sum of the exposed $v_i$ and $H$ the sum of the exposed $X_i-p_i$. For $V>0$,
$ (1-Z)_+ <= 8 (abs(H)+sqrt(v))/sqrt(V). $
For $v>V/2$ this is immediate. Otherwise hold the exposed set fixed and resample just those bits independently from their marginals. The average residual mass is the prior slice probability. The mean absolute change of its integer argument is at most $abs(H)+sqrt(v)$ by Cauchy–Schwarz. Hence the deficit is bounded by this quantity times the adjacent difference bound at $U=V-v$, divided by the prior slice probability. For $V<=1/2$ use difference bound one, and for $V>=1/2$ use $pi/(2V)$; in either case the resulting multiplier is at most $8/sqrt(V)$ by the slice estimate.

At termination under $P$, orthogonality of fresh centered answers gives
$ EE_P H^2=EE_P v=sum_i v_i f_i<=a V, $
where the expectations include the coins. Indeed, conditional on the history before each fresh query its centered answer has mean zero and variance $v_i$. Squaring the deficit bound gives $EE_P (1-Z)_+^2<=256 a$. Pruning implies $Z<1/lambda$, so changing measure at termination gives
$ Pr_(P_K)["pruned"] <= frac(256 a,lambda (1-1/lambda)^2). $
If $V=0$ the slice has full probability and there is no pruning on the support.

= First crossings and the finite bound

Take $lambda=gamma=2$, $zeta=0$, so $a=4T/R$ and $a_0=2/R$. Suppose $T$ is less than both terms of the finite bound in Theorem 1. The zero-cost case was settled above. With probability at least $1/2$ under $P_K$ the probability of pruning given the input is at most $1024a<alpha/2$, by the preceding bound and Markov's inequality. On these inputs some valid output atom of the pruned algorithm is at least $alpha/2$ by coupling with the original run.

Put $t_1=a$, $t_(k+1)=g_k t_k$ with $g_k=6L/(k ln(e L/k))$ for $1<=k<=n$. These ratios are nonincreasing and at least six since $k ln(e L/k)$ increases up to $L$. The first batch loads are input independent and bounded by $t_1$ on live coordinates. At stage $k<d$, consider for each live $i$ the event
$ D_(i,k+1)>=t_(k+1), quad D_(j ell)<=t_ell quad "for all live" j "and" ell<=k. $
The test is whether the tree requests $i$ by batch $k+1$. This is known after just $k$ batches because it does not use the answers to batch $k+1$. Its mean is at most $f_i$. At stage $k=d$ use instead the event $A_i>=alpha/2$ with the same prefix conditions through $d$, and test actual output of $i$ using the same $d$ batches. Its mean is $u_i$. No verification query is made.

For each of these events use Theorem 2 for the $k$-batch test with $delta_ell=sqrt(t_ell t_k)$ for $ell<k$, $delta_k=0$. The stochastic coordinates are live. Their first-request probabilities are $D_(j ell)-D_(j,ell-1)$. The coefficient is at most $3.2t_k$. In detail, for $k=1$ it is at most $t_1$. Otherwise set $z_ell=sqrt(t_ell/t_k)$, $q=1/sqrt(6)$. We have $sum_(ell<k) z_ell<=q/(1-q)$. Summation by parts with the cumulative bounds gives
$ sum_(ell<k) frac(D_(j ell)-D_(j,ell-1),sqrt(t_ell t_k)) <= sum_(ell<k) z_ell - sum_(ell<k-1) z_ell^2/z_(ell+1) <= q+q^2. $
The middle expression increases in each variable on $z_ell<=q z_(ell+1)$, since its partial derivative is at least $1-2q$. Increasing the variables in reverse order to $q^(k-ell)$ gives the final bound by a geometric sum. Each individual request load is at most $t_k$, and $exp(q+q^2)/(1-q)<3.2$.

For $x>=1$, the minimum of $frac(ln(frac(6x,ln(e x)))-1,ln(e x))$ is $1-e/6$, by differentiation in $ln(e x)$. Consequently $ln(t_(k+1)/a)>= k ln g_k$ gives
$ psi(t_(k+1),a) >= t_(k+1) k (ln g_k-1) >= (6-e) L t_k > 3.2 L t_k. $
Also $t_(k+1)-a>=5t_k$. At the output stage $s=alpha/2$ satisfies
$ psi(s,a_0)>=s ln(alpha R/(4e))>3.2 L t_d, quad s-a_0>=3s/4>3.2 t_d. $
Indeed $t_d=4T G/R$ and the second assumed strict bound on $T$ gives the first inequality with $3.2 L t_d$; use $ln(alpha R/(4e))<=ln R<=2L/3$ for the last one.

By the weighted union estimate, all stages together cost at most $d R e^(-L)=1/(20 sqrt(R))$ in product probability, at most a quarter of the slice probability. Outside their union each live load stays within its threshold by induction, and every live output has probability less than $alpha/2$. This contradicts the good half of the slice, since every valid index is live almost surely there. This proves the finite bound.

For fixed $alpha>0$, $n<=L$ implies $L=O(ln R)$ since $d<=1+L$; hence the bound is $Omega_alpha(R/G)$ as $R -> infinity$. For $n>=1$,
$ 1/G=frac(n!,(6L)^n) product_(k=1)^n ln(e L/k) >= (frac(n ln(e L/n),6e L))^n, $
using $n!>=(n/e)^n$ by integrating $ln x$. If $n=o(ln R)$ then $n ln(6e L/n)=o(ln R)$, giving the growing-depth assertion, also immediate for $n=0$.

= A refined recurrence on the slice

Passing from a product event to the slice in the preceding proof cost up to $frac(1,2)ln R+O(1)$ in the exponent. Retaining the divergence of the finite simulation lets us work directly with slice probabilities. In this section put
$ M=ln R, quad A=ln(alpha R), quad beta=A/M, quad U_0=1. $
Define positive ratios $r_k$ and their products by
$ U_k=r_k U_(k-1), quad r_k (ln U_k-1)=M, quad ln U_k>1. $
The equation balances the leading terms of the traffic exponent with the logarithm of the union factor.

#block(breakable: false)[
*Theorem 4.* Suppose $A -> infinity$ and $1<=n=d-1=o(M)$. Write $theta=r_1^(-1/3)$. Uniformly in this range,
$ T >= frac(alpha beta R,U_n) exp(-O(theta+frac(ln(e A),A)+n sqrt(frac(n ln(e M/n),M)))). $
For fixed $d>=2$ and fixed $alpha>0$, writing $J=ln M$, this implies
$ T >= (1-O_d((J/M)^(1/3))) frac(alpha R,U_n). $
]

*The ratios.* Put $H_k=ln U_k-1$. Then $H_0=-1$ and
$ H_k+ln H_k=H_(k-1)+ln M, quad r_k=M/H_k. $
There is a unique positive solution at each step by strict increase and the endpoint limits. For large $M$, $H_k$ increases and stays below $M$ by induction. Also $H_k<=k ln(e M/k)$ for $1<=k<=n$. Indeed if it exceeded this value it would exceed $k$, so its increment $ln(M/H_k)$ would be less than $ln(M/k)$. But the increment of $x ln(e M/x)$ from $k-1$ to $k$ is at least $ln(M/k)$ by integration, with value zero at $x=0$. This proves the bound by induction. Thus the $r_k$ decrease, $r_n -> infinity$, and $r_1$ is asymptotic to $frac(M,ln M)$ by the equation for $H_1$.

*Parameters.* Take $epsilon=max(theta,1/A)$ and balance with $lambda=1+epsilon$, $gamma=zeta=epsilon$. Thus
$ a=(1+3epsilon)T/R, quad a_0=(1+3epsilon)/(epsilon R), quad EE_(P_K) v<=a V/epsilon. $
The last inequality follows by summing $v_i f'_i$. Write
$ w_k=r_(k-1)^(-1/2)+(epsilon U_(k-1))^(-1/2) quad (2<=k<=d), $
$ l=frac(ln(8d),M), quad z_1=theta+l, quad z_k=w_k+l quad (2<=k<=d). $
All $z_k$ tend to zero uniformly: $r_n -> infinity$ and $epsilon U_1>=r_1^(2/3)$. Inflate the ideal ratios by setting
$ t_1=a, quad t_(k+1)=r_k(1+C z_k)t_k quad (1<=k<=n), $
for an absolute constant $C$ chosen below. Put $xi=epsilon+frac(ln(e A),A)+z_d$. We claim
$ t_d >= (1-C' xi) alpha beta $
for an absolute constant $C'$. Suppose otherwise. The case $T=0$ is excluded for large $R$. Then $0<a<=alpha/U_n<=alpha theta^3$ and all $t_k<=1$. In particular $a/epsilon=o(1)$. If $V=0$ the product is concentrated at one promised input and there is no pruning there, contradicting $a_0=o(alpha)$ for each live output. Take $V>0$.

By the pruning bound the slice probability of pruning is at most $1024 a/epsilon^2$ for $epsilon<=1$. Two applications of Markov's inequality give a subset $F$ of slice probability at least $1/2$ on which
$ Pr_I["pruned" ∣ x]<=4096 a/epsilon^2, quad EE_I v(x)<=4 a V/epsilon. $
Each input there has a pruned valid atom of mass at least $s=alpha-4096 a/epsilon^2>=alpha(1-4096theta)$. Intersect the first-crossing and output events of the preceding section with $F$, now using the new thresholds and output threshold $s$.

*The price of conditioning.* For any of these events $E$ of positive slice probability, put $mu=P_K(dot ∣ E)=P(dot ∣ E)$. For a simulation $B$ of the test, inserting the slice transcript law and using data processing gives
$ D(mu_B ∥ P_B) = D(mu_B ∥ (P_K)_B)+EE_(mu_B) ln Z_B <= ln(1/P_K(E))+EE_(mu_B) ln Z_B. $
Here $Z_B$ is the residual slice ratio at the final global history. Indeed, after fixing the independent coins, that history fixes exactly the revealed letters. Always $Z_B<=5 sqrt(R)$. If the residual variance is at least $c V$ for $0<c<=1$, then $Z_B=O(1/sqrt(c))$: divide the residual atom bound by the prior slice lower bound, using the trivial atom bound for $V<=1$.

At stage $k$ we will obtain common bounds $C_k$ and $B_k$ with
$ cal(L)<=C_k D(mu_B ∥ P_B), quad EE_(mu_B) ln Z_B<=B_k. $
Thus for a test threshold $s'$ and mean bounds $f_i<=a'$ with $sum_i f_i<=R a'$, the weighted union estimate on the slice becomes
$ sum_i P_K(E_i)<=R exp(B_k-psi(s',a')/C_k) quad "if" s'-a'>=C_k. $
This follows from the same individual binary divergence inequality, now with the additive correction $B_k$. Use $u_i,a_0$ for the output test.

*Later stages.* For $2<=k<=d$ use the finite simulation of Theorem 2 with $m=ceil(sqrt(epsilon/(a t_k)))$ and $delta_ell=sqrt(t_ell t_k)$ for $ell<k$. The previous ratios are all at least $r_(k-1)$, so both the profile exponent and $sum_(ell<k) delta_ell/t_k$ are at most $1/(sqrt(r_(k-1))-1)$. Also $1/(m t_k)<=sqrt(a/(epsilon t_k))<=(epsilon U_(k-1))^(-1/2)$. Consequently we can take
$ C_k=t_k(1+O(w_k)), quad B_k=O(1+M w_k). $
For the second estimate, conditional on any input in $F$ the union exposes expected variance at most $4m a V/epsilon$ by the good-input bound. The probability of exposing more than $V/2$ is thus $O(m a/epsilon)=O(w_k)$: use $m a/epsilon<=sqrt(a/(epsilon t_k))+a/epsilon$ and $t_k<=1$. Use the global ratio bound on this exceptional event and the constant bound elsewhere.

*The first stage.* Here $m$ independent full first batches could cover most of the variance. We first modify only the test for requesting $i$ by batch two. Put $h=theta^2$. Replace any seed exposing more than $h V$ in its first batch by a tree reading nothing and rejecting, without renormalization. The first set is input independent and has expected variance at most $a V$, so on the original event acceptance remains at least
$ s_1=t_2-a/h=a r_1(1+C z_1-theta). $
The mean bound $f_i$ is still valid and the coordinate loads can only decrease.

Use $m=ceil(frac(ln r_1,3a))$ independent modified first batches; $B$ includes their seeds and the answers on their union. For this nonadaptive simulation we can take
$ C_1=frac(a,1-(1-a)^m)<=a(1+O(theta)). $
Indeed reveal the union in coordinate order, assigning each coordinate to the first sample containing it. Conditional on all sampled sets and seeds, its expected divergence given the earlier union letters is at least that given just the earlier letters in its assigned set, by convexity against the fixed product marginal. For a coordinate of inclusion probability $p<=a$, summing the assigned local contributions over samples therefore counts its original expected local divergence with multiplier $sum_(j=0)^(m-1)(1-p)^j >= (1-(1-a)^m)/a$. The factor $(1-p)^j$ comes from independent earlier samples missing that coordinate, not from conditioning on the input. Sum over coordinates and use $(1-a)^m<=theta$.

Let $Y_j$ be the fraction of variance left uncovered after $j$ samples, $Y_0=1$. Given the preceding sets with $Y_(j-1)=u$, the decrement $Delta=u-Y_j$ is at most $h$ and its conditional mean is at most $a u$ by the inclusion bound on every remaining stochastic coordinate. For $u>0$ the identity for a difference of reciprocals and $u-Delta+h>=u$ give
$ EE[1/(u-Delta+h) ∣ "past"]<=frac(1,u+h)(1+frac(EE[Delta ∣ "past"],u))<=(1+a)/(u+h). $
The same final bound holds at zero. Iterating and applying Markov gives
$ Pr[Y_m<=h]<=2 h e^(m a)=O(theta). $
On the complement $Z_B=O(1/sqrt(h))$. Thus $B_1=O(1+ln(1/h)+theta M)=O(theta M)$. This estimate is uniform under conditioning on $E$, because all these sets are input independent.

*Exponents.* At traffic stage $k$ put $s_k=t_(k+1)$ for $k>=2$, retaining the reduced $s_1$ above. For $C>=2$,
$ s_k>=r_k t_k (1+(C-1)z_k), quad s_k/a>=U_k. $
Hence $psi(s_k,a)>=s_k(ln U_k-1)>=(1+(C-1)z_k) M t_k$. Moreover $s_k-a>=C_k$ for all large $R$ since $r_n -> infinity$. The bounds just proved give $C_k/t_k<=1+c z_k$ and $B_k+ln(8d)<=c M z_k$ with an absolute $c$ independent of the inflation constant. Choosing $C>3c+2$ gives
$ psi(s_k,a)/C_k>= M+B_k+ln(8d) $
for all large $R$, uniformly in the traffic stages.

At the output stage $a_0/alpha<=(1+3epsilon) A e^(-A)$ and $s>=alpha(1-4096theta)$. Thus
$ s-a_0>=alpha(1-O(xi)), quad psi(s,a_0)>=alpha A(1-O(xi)). $
For the second inequality use $ln(s/a_0)>=A-ln A-O(1)$ and $psi(s,a_0)>=s(ln(s/a_0)-1)$. Since $C_d<=t_d(1+c z_d)$ and $B_d+ln(8d)<=c M z_d$, the assumed $t_d<(1-C' xi)alpha beta$ with sufficiently large absolute $C'$ gives both $s-a_0>=C_d$ and $psi(s,a_0)/C_d>=M+B_d+ln(8d)$, using $beta<=1$ and $A=beta M$. The weighted unions now cost at most $1/(8d)$ per stage under the slice law. Yet they must cover $F$ up to a null set by first crossing and validity of the output atom. The first-stage modification only bounded the original event. This proves the claim on $t_d$.

*Evaluating the product.* Substitute $t_d=(1+3epsilon)(T/R) U_n product_(k=1)^n(1+C z_k)$ into the claim. Since $r_n -> infinity$, a geometric series gives
$ sum_(k=2)^d (epsilon U_(k-1))^(-1/2) <= 2(epsilon r_1)^(-1/2)<=2theta. $
The other terms $r_(k-1)^(-1/2)$ total at most $n sqrt(n ln(e M/n)/M)$ by the bound on $H_n$. Also $d l=O(n sqrt(n ln(e M/n)/M))$ in the stated range. Using $ln(1+x)<=x$ and $ln(1-C' xi)>=-2 C' xi$ for sufficiently small $xi$ proves Theorem 4. For fixed $alpha$ we have $beta=1+O_alpha(1/M)$; at fixed depth the exponent loss is $O_d((J/M)^(1/3))$, with any fixed $alpha$ affecting how large $R$ must be. #h(1fr) $square$

*Fixed-depth expansion.* For fixed $n$, $H_k=k J-1-sum_(i=1)^k ln H_i$. The recursion first gives $H_i=i J+O_d(ln J)$ by induction, then
$ H_k=k J-k ln J-ln(k!)-1+O_d(frac(ln J,J)). $
Since $1/U_n=product_(k=1)^n (H_k/M)$, for fixed $alpha>0$ we obtain
$ T >= alpha n! R (J/M)^n (1-frac(n ln J+sum_(k=1)^n (ln(k!)+1)/k,J)-O_d((ln J)^2/J^2)). $
In particular the leading coefficient is the one in Theorem 1. The expansion concerns the lower bound, not the optimal query cost.

#heading(numbering: none)[Formal proof coverage]
All four theorems are proved in Lean 4 with Mathlib, with no `sorry` and no added axioms; `Headline.lean` restates them and ends with `#print axioms`, which reports only `propext`, `Classical.choice` and `Quot.sound`. One standard result is cited instead of proved: Brouwer's fixed-point theorem for compact convex subsets of $RR^W$. It enters as the explicit hypothesis `SearchBalance.Brouwer W` in every search bound and is used only to balance the product law. The model in `Basic.lean` uses finite seed types and one common finite alphabet. Neither loses generality: a seed law pushes forward to a law on the finitely many deterministic trees, and finite alphabets embed in their union.

- Theorem 1: `theorem1_finite` is the finite bound. `theorem1_omega` gives $T>=c R\/G$ and `theorem1_growing_depth` gives $T>=R^(1-epsilon)$ when $d-1<=eta ln R$. `theorem1_fixed_depth` gives $(alpha-epsilon)(d-1)! R(ln ln R\/ln R)^(d-1)$ for $R$ large, through Theorem 4.
- Theorem 2: `theorem2`, `theorem2_one` and `theorem2_load` cover the general profile bound and the one-batch and $d$-batch forms.
- Theorem 3: `theorem3_Dstar` gives $D_star<=W D$. `theorem3_sqrt`, `theorem3_log` (constant $8$) and `theorem3_values` give the three transcript bounds. For loads constant on the support, `unrestricted_constant` gives the coefficient $b$. The three-tree example is `ThreeTrees.counterexample`; `ThreeTrees.ratio_limit` gives the limit $59\/87$.
- Theorem 4: `theorem4_explicit` has explicit constants. There are absolute $A_0$ and $eta_0>0$ (the proof uses $A_0=2^130$ and $eta_0=2^(-44)$) such that $A>=A_0$ and $1<=n<=eta_0 M$ imply the displayed bound, with $65536$ for the constant in the exponent. `theorem4_fixed` is the fixed-depth form $(1-C_d (J\/M)^(1\/3))alpha R\/U_n$. The ratio equations are `theorem4_ratios`.

The proof of Theorem 4 follows the argument above and makes every constant explicit. The constants are $C=20$ in the inflated ratios and $16384$ for $C'$. The first stage applies the nonadaptive union lemma with coefficient $a\/(1-(1-a)^m)$ to the modified test. For $2<=k<=d$ the finite simulation of Theorem 2 runs on the first $k$ batches with $delta_ell=sqrt(t_(ell+1) t_k)$. The slice pruning bound is $256 a(1+epsilon)\/epsilon^2<=512 a\/epsilon^2$, and the Markov threshold $2048 a\/epsilon^2$ suffices. The fixed-depth expansion of $H_k$ is proved as `Hseq_expansion`, and the product lower bound for $1\/U_n$ as `one_div_Useq_ge`. The combined second-order lower bound is `theorem4_expansion`, with coefficient one in the final error term once $R$ is sufficiently large. In `theorem4_fixed`, the multiplicative constant depends on $d$ alone; the threshold for $R$ may also depend on $alpha$. `hypotheses_satisfiable` and `theorem1_instance` check that the hypotheses are not vacuous: reading every position satisfies them at every size.

The finite applications are `zeroCost_bound`, `zeroCost_algorithm`, `deterministic_search`, `list_to_atom`, `find1_restriction`, `find1_lower_bound` and `readK_tail`.

Checking the argument found one minor imprecision. The bound $H_k<=k ln(e M\/k)$ needs $k<=M$ as well as $1<=k<=n$. This holds throughout the range $n=o(M)$ used here, and the Lean lemma `Hseq_le_mul_log` carries the assumption $k<=M$ explicitly.

#heading(numbering: none)[References]
#show link: underline
#text(size: 9.5pt)[
\[AGL\] H. Aaronson, T. Gur and J. Li. #link("https://doi.org/10.4230/LIPIcs.ICALP.2026.3")[Pseudo-deterministic quantum algorithms]. ICALP, 2026, 3:1–3:22.

\[BE\] S. Ben-David and M. H. Ebtehaj. #link("https://doi.org/10.4230/LIPIcs.CCC.2026.39")[Faux determinism]. CCC, 2026, article 39.

\[GIPS\] S. Goldwasser, R. Impagliazzo, T. Pitassi and R. Santhanam. #link("https://doi.org/10.4230/LIPIcs.CCC.2021.36")[On the pseudo-deterministic query complexity of NP search problems]. CCC, 2021, 36:1–36:22.

\[GLSS\] D. Gavinsky, S. Lovett, M. Saks and S. Srinivasan. #link("https://arxiv.org/abs/1205.1478")[A tail bound for read-$k$ families of functions]. arXiv:1205.1478, 2012.

\[NS\] T. Nishiyama and I. Sason. #link("https://doi.org/10.3390/e22050563")[On relations between the relative entropy and $chi^2$-divergence, generalizations and applications]. Entropy 22 (2020), 563.
]
