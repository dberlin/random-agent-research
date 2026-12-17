# Exponential size for linear-time nondeterministic Boolean branching programs testing primality

[PDF](paper.pdf) · [LaTeX](main.tex) · [LinearSemanticBounds.lean](LinearSemanticBounds.lean)

## Abstract

For each fixed $K\ge1$, every nondeterministic Boolean branching program accepting every $n$-bit prime within $Kn$ tests and rejecting every composite requires $2^{\Omega_K(n)}$ nodes. It suffices to reject numbers with a prime divisor at most $2^{\lfloor n/6\rfloor}$ by the deadline. No restriction is placed on the number of witnesses or the number of tests of any one bit. In particular this covers semantic read-$k$ programs for every fixed $k$.

Cook, Edmonds, Medabalimi and Pitassi proved an exponential semantic read-once lower bound over three symbols. A companion argument for binary inputs gives the bound at $(1+c)n$ tests for an absolute $c>0$, and at $Kn$ tests if the number of read-count vectors is subexponential. Here we remove the latter hypothesis. We group path segments at two scales, perturb only bits whose values are uncertain in each group and extract an accepted rectangle with unequal sides. A product of centered divisibility tests measures the loss of density separately on the two sides.

## 1. The deadline and the obstruction to combining paths

Write $m=n-1$, identifying a string $x$ of $m$ bits with $N(x)=2^m+\sum_{j=0}^{m-1}2^jx_j$. All logarithms are binary, and $e$ denotes the base of natural logarithms. A nondeterministic program is a finite directed acyclic graph with a source and accepting sink. An edge is unlabelled or requires a specified value at one position. An input is accepted by time $T$ if some path from source to sink has at most $T$ tests and all its tests agree with the input. We do not count unlabelled edges. Fixing and removing tests of the leading bit can alternatively be done by first layering the program by test count up to the deadline, with a polynomial cost. For an exact primality test, simply deleting the fixed tests suffices.

**Theorem 1.** Fix $K\ge1$. Let $S$ be the logarithm of the number of nodes. At a deadline $T\le Km$ suppose the density of inputs accepted by that time is $\rho>0$ and none of them has a prime divisor at most $2^{\lfloor n/6\rfloor}$. There is a constant $c_K>0$ such that for all sufficiently large $m$,

$$
 S+\log(1/\rho)\ge c_Km.
$$

**Proof outline.** We rule out a sequence on which the left side is $o(m)$. This suffices by taking successively smaller candidate constants on increasing lengths. A path is cut into a constant number of segments. We keep common boundary nodes but choose a path separately in each segment. On a smaller cube a few segments, called red, can vary through many inputs leaving all other segment choices, called white, fixed. The difficult point is that the red segments can start testing positions that they did not test before. A second variation of the white segments may change precisely those positions.

We pay for the identity of the red positions on a much larger white side. Conversely, the white positions are chosen uniformly, so a significant fraction of the short red paths miss them. For this exchange to work we need a lower bound on the size of the red side in terms of the number of red queries. Section 3 gives it. Sections 4 and 5 carry out the exchange and prove the required arithmetic estimate.

**Comparison.** The prime number theorem [1] gives $\rho\gg1/n$ for primality. Replacing $K$ by $2K$ absorbs the leading bit. Cook et al. [2] prove an exponential lower bound for semantic read-once programs on a ternary alphabet, improving the earlier alphabet size $2^{13}$. Li and McKenzie [3, Section 8] identify the Boolean case as a separate question. The binary argument of [4] fixes the read-count vector to prevent a change of readers. The overlap bound of [5] allows unlimited time but two full scans already have maximum discovery span. Neither argument by itself covers general semantic read-twice programs: which positions are reread may vary with the input and path. The deterministic and randomized results of Beame et al. [6] use decision trees in the segments, not arbitrary choices of paths. Primality is in polynomial time [7]; the restriction here is the linear query budget.

## 2. Choosing labels and a restriction

Assume $S+\log(1/\rho)=o(m)$. Choose a path witnessing acceptance by the deadline on each accepted input. Prepend a scan of all free bits, ignoring the answers. Fix a large square $r=q^2$ independent of $m$. Retain a common number of tests and common boundary states at cuts into $r$ segments with test counts differing by at most one. The scan adds only $O(m)$ nodes. The retained set $H_0$ has deficiency $d_0=m-\log|H_0|=o(m)$: the loss from these choices is $O(\log m+r(S+\log m))$. Choose cut vertices immediately after the designated tests; keep any final unlabelled edges in the last segment.

In segment $i$ order all internally consistent paths with the prescribed endpoints and test count. Let $L_i(x)$ be the index of the first path consistent with $x$, using a default if none exists. These are decision lists of width at most $w=\lceil(K+1)m/r\rceil+1$. On $H_0$ the selected paths concatenate to accepting paths and the scan still covers every bit. We impose no read-count condition. Write $L_I$ for tuples of labels.

**Lemma 2.** For some $p\to0$ with $p\ge m^{-1/16}$ and $d_0\le p^8m$ there is a restriction leaving $M\sim pm$ bits live such that the retained set $H$ in this cube has size $2^{M-o(M)}$. For $X$ uniform on $H$ the following hold, with $C_0$ depending only on $K$:

* For every $I$, the mean conditional total correlation $\mathrm{TC}(X\mid L_I)$ is $o(M)$.
* The label entropies satisfy $\sum_i H(L_i)\le C_0 M+o(M)$. On a set of probability $1-o(1)$ each chosen segment tests at most $3(K+1)M/r$ distinct live positions.
* A prescribed set of original cube density $2^{-\Omega(pm)}$ contains only an $o(1)$ fraction of $H$. It may depend on $p$ but not on the realized restriction.

**Proof.** This is the restriction calculation of [4, Lemma 2] applied before conditioning on any multiplicities. We recall it for clarity. For a random set $F$ retaining bits independently with probability $p$, and $X^0$ uniform on $H_0$ independently, set $R=(F,X^0_{\bar F})$ and $B_I(p)=pm-H(X^0_F\mid R,L_I)$. Here the labels are those of $X^0$. Total correlation is the sum of marginal entropies less joint entropy, averaged over the conditioning variables. Differentiating in each retention probability along the diagonal gives

$$
 B_I-p B'_I=\mathrm{TC}(X^0_F\mid R,L_I).
$$

Indeed the entropy increase on adding one live bit is that bit's entropy given the new frozen bits and labels. Integrating the right side divided by $p^2m$ costs at most one, by differentiating $B_I/(pm)\in[0,1]$. Sum over all fixed $2^r$ tuples and average with respect to $dp/p$ on $[u,\sqrt u]$, $u=\max\{(d_0/m)^{1/8},m^{-1/16}\}$. Its logarithmic length tends to infinity, giving a common $p$ with sum of mean correlations $o(pm)$.

The mean deficiency without labels is at most $d_0$ by the chain rule. The excluded set has marked probability at most $2^{d_0-\Omega(pm)}$. For each input the selected paths are fixed before sampling $F$, so binomial tails give width at most $W=\lceil2pw\rceil$ on every selected segment with probability $1-o(1)$. Fix the restriction by averaging, including $|F|\sim pm$ and all these bounds. Delete impossible terms and terms of restricted width greater than $W$, retaining original indices. The selected label is unchanged when its term survives. By Lovett, Wu and Zhang [8, Theorem 1.1] the resulting list has an approximation with at most $2^{O(W)}$ outputs and uniform error $2^{-W}$. This error is still $o(1)$ on $H$ since $W=\Theta_K(M/r)$ and $r$ is fixed. Encoding the exceptional labels by the input itself gives $H(L_i)\le O(W)+o(M)$, as required. $\square$

## 3. A quantitative bound for a small group of segments

For a value of $L_I$ let $b_{I,j}$ be the smaller of the two conditional probabilities for bit $X_j$. Write $h_2$ for binary entropy. All statements below take $m$ to infinity with $q$ fixed; we choose $q$ sufficiently large in terms of $K$ only.

**Lemma 3.** Some fixed red set of at most $D=O_K(1)$ segments has this property. For $W$ the remaining white segments, on a positive fraction of the inputs there are at least $\ell=\lfloor\eta M/4\rfloor$ bits with $b_{W,j}>\gamma$, where

$$
 \eta=1/(2\binom rD),\qquad G=(D+1)q,\qquad L=\log(3e/\eta),\qquad \gamma=2^{-8GL}.
$$

**Proof.** Partition the $r$ segments into $q$ blocks of $q$ segments. For a pair $(X,j)$, call a singleton or block $I$ an owner if $b_{I,j}\le1/4$. Its expected number of owned positions is at most

$$
 \frac{M-H(X)+H(L_I)}{1-h_2(1/4)}.
$$

This follows by adding the marginal entropy deficiencies in each label cell. The sum of label entropies on the two levels is at most twice the sum for the singletons. Thus for $j$ uniform, independently of $X$, the expected number of owners is at most $2C_0/(1-h_2(1/4))+o(1)$. Choose an integer $D$ greater than twice this limiting bound. At least half the pairs have at most $D$ owners. Each such pair admits a set of $D$ red segments including all singleton owners and meeting every block owner. Average over the $\binom rD$ choices to fix a set covering at least an $\eta$ fraction of pairs.

Partition $W$ into the untouched blocks and individual white segments of the touched blocks. This gives $g\le G$ pieces $I$. Let $J$ consist of positions with $b_{I,j}>1/4$ for every piece. It is a function of $L_W$, and $\alpha=\mathbb E|J|/M\ge\eta$. No white path tests a position in $J$ since a path index fixes its tested bits.

Given $X$, flip each bit of $J$ independently with probability $\gamma$, leaving all other bits unchanged. Call the result $Y$ and the error vector $E=X\oplus Y$. The entropy chain rule gives

$$
 H(X)-H(Y)=H(E\mid Y)-H(E\mid X)\le M[h_2(\gamma\alpha)-\alpha h_2(\gamma)]\le\gamma\alpha M\log(e/\alpha).
$$

For each piece put $\Delta_I=H(Y\mid L_I)-H(X\mid L_I)$. Conditional on its label, a bit whose original minority is at most $1/4$ cannot be flipped. Otherwise the change in the probability of one is at most $\gamma\Pr(j\in J\mid L_I)$ in absolute value. Concavity of $h_2$ and the tangent slope bound $\log 3$ on $[1/4,3/4]$ imply

$$
 \Delta_I\le\mathrm{TC}(X\mid L_I)+(\log 3)\gamma\alpha M.
$$

Since labels are functions of $X$, we have $H(L_I\mid Y)=\Delta_I+H(X)-H(Y)$. Subadditivity for the tuple of piece labels now yields

$$
 \Delta_W\le\sum_I\Delta_I+(g-1)(H(X)-H(Y))\le GL\gamma\alpha M+o(M).
$$

Conditional on the full white label, the noise is a product channel with fixed set $J$. By data processing, total correlation cannot increase: the product of the original marginals is sent to the product of the new ones. Hence

$$
 \Delta_W\ge\mathbb E\sum_{j\in J}\big[h_2(b_{W,j}+\gamma(1-2b_{W,j}))-h_2(b_{W,j})\big].
$$

Every summand is nonnegative. When $b_{W,j}\le\gamma$, integration of the derivative up to at most $2\gamma$ bounds it below by $\gamma(1-2\gamma)\log((1-2\gamma)/(2\gamma))\ge(\gamma/2)\log(1/\gamma)$ for $\gamma\le1/16$. The expected number of these small-minority positions in $J$ is therefore at most $\alpha M/4+o(M)$. At least $\eta M/2$ positions qualify in expectation, giving the assertion with probability at least $\eta/4$ for large $M$. $\square$

## 4. Two unequal sides of an accepted rectangle

Write $\epsilon=3D(K+1)/r$. Call a marked input good if the red paths together test at most $\epsilon M$ distinct live positions; this holds with probability $1-o(1)$. Set

$$
 a=\lfloor\gamma\ell\rfloor,\qquad b=\lceil2^{14}a\log(eM/a)\rceil.
$$

For fixed $q$ both sizes are $\Theta_{K,q}(M)$. Crucially $\log(M/a)=O_K(q\log q)$, so $\epsilon\log(eM/a)$ tends to zero as $q$ increases. We choose $q$ at the outset large enough that eventually $b\le M/8$, $6\epsilon<1/2048$ and $6\epsilon b\le a/1024$. No parameter depends on the realized restriction except through $M$ and the choice of colors.

**Lemma 4.** There is an input outside the exceptional set of Lemma 2, and disjoint sets $A,B$ of respectively $a,b$ live positions, such that fixing all other bits at this input gives a wholly accepted product of two sets of assignments of sizes at least $2^{a-a/256}$ and $2^{b-b/256}$.

**Proof.** In a white cell with sufficiently many qualifying bits choose the first $\ell$ from Lemma 3, using only the white label. Denote the cell law by $P$ and the product of its marginals by $Q$. Under $Q$, on each chosen bit with parameter $t$, independently use a fair bit with probability $2\gamma$ and a bit of parameter $(t-\gamma)/(1-2\gamma)$ otherwise. The set of fair positions has mean size $2\gamma\ell$. If at least $a$ are available retain the first $a$ as $A$. Given the full mask and all bits outside $A$, the bits on $A$ are uniform. Cells with too few qualifying bits are not used.

Given the string, sample the mask under $P$ using the same conditional law as under $Q$. The joint divergence in bits is unchanged and averages to $o(M)$ by Lemma 2. Under $Q$ the failure to obtain $a$ positions has probability $2^{-\Omega(M)}$ by a binomial tail bound. Also, for a given mask and outside assignment, the probability of drawing a good marked member of this very cell with fewer than $2^{a-\tau M}$ good completions in the cell is at most $2^{-\tau M}$ by uniformity. Choose $\tau\to0$ so slowly that $\tau M$ dominates one plus the mean divergence. The inequality $P(E)\le(1+D_{\rm KL}(P\|Q))/\log(1/Q(E))$, applied to the joint distributions, transfers both exceptional events to average probability $o(1)$. This inequality follows by retaining only the event indicator in relative entropy.

Consequently on a positive fraction of marked inputs $x$ there exists a mask $A(x)$ with a set of at least $2^{a-o(M)}$ good variations on $A(x)$ retaining the white paths. Choose one such mask deterministically at each successful input and assign a failure symbol elsewhere. No white path at a successful input queries its chosen mask. The scan therefore forces the red paths at every one of its good variations to query all bits of the mask.

Now draw a uniform $b$-subset $B$ of all live bits independently. For each fixed $B$, classify successful inputs by the pair $(A(x),x_{\bar B})$. At most

$$
 \binom Ma 2^{M-b}2^{b-b/512}
$$

inputs lie in classes of size below $2^{b-b/512}$. Count a failure only if $x$ is successful and its class is this small. Dividing by $|H|$ and using $\log\binom Ma\le a\log(eM/a)\le b/2^{14}$ bounds the average failure probability by $2^{-31b/2^{14}+o(M)}$. By Markov, for all but a vanishing fraction of marked inputs the conditional failure probability is at most $2^{-b/1024}$. Choose such a successful anchor $x$ outside the prescribed exceptional set. This counting uses no conditioning on the red labels.

Each good variation on $A=A(x)$ has probability at least $(1-2\epsilon)^b\ge2^{-6\epsilon b}$ of having all its red queries miss $B$, by sampling without replacement. Subtracting the failure probability and averaging gives a nonfailing $B$ and at least $2^{a-o(M)-6\epsilon b-1}$ surviving variations. In particular $A$ and $B$ are disjoint. For the other side take the entire class of the anchor, of size at least $2^{b-b/512}$. Its white paths avoid $A$ because its chosen mask is the same. Concatenate red segments from any survivor with white segments from any member of the class. Their endpoints and test counts agree, and every test is consistent with the mixed input. Removing the dummy scan leaves an acceptance by the deadline. The parameter inequalities give the claimed sizes. $\square$

## 5. An arithmetic estimate for unequal densities

Fix constants $0<c_1<c_2$ such that $c_1pm\le a\le b\le c_2pm$ for all the preceding choices with $M\sim pm$. They may be chosen before the restriction. For each possible pair of sizes put

$$
 t=\lceil b/a\rceil,\quad h=\lceil512\log(e/(c_1p))\rceil,\quad d=\lfloor m/(16th)\rfloor,\quad P=2^d.
$$

Let $\mathcal P$ be the primes in $(P/2,P]$, $J_0=|\mathcal P|$ and $K_0(N)=J_0^{-1}\sum_{p'\in\mathcal P}(p'\mathbf1_{p'\mid N}-1)$. For disjoint positions $A,B$ and exterior assignment $z$, use rows consisting of $t$ assignments $u_i$ to $A$, and columns indexed by assignments $v$ to $B$. Define

$$
 T_z((u_1,\ldots,u_t),v)=\prod_{i=1}^t K_0(N(u_i,v,z)),\qquad L_z=2^{-(ta+b)/2}\|T_z\|_{\rm op}.
$$

**Lemma 5.** Outside a set of original inputs of density at most $2^{-\Omega(pm)}$, every such pair of positions has $L_z\le2^{-b/64}$ at the exterior assignment of the input.

**Proof.** We give the changes to the fourth-trace calculation in [9, Lemma 3]. For fixed positions and uniform $z$ we claim

$$
 \mathbb E_z L_z^{4h}\le2^{O(th\log m)}(2^{-hb/8}+2^b/P).
$$

Bound the fourth power of the norm by the trace of the squared normalized Gram matrix and take $h$ copies sharing the same $z$. Each copy uses two independent row tuples and two independent columns. Expand $p'\mathbf1_{p'\mid N}-1$ as the sum of the nontrivial additive characters modulo $p'$. There are $4th$ frequency positions, each with frequency $\beta_i=k_i/p_i$, $0<k_i<p_i$. All signs may be positive since the original entries are real. For digit set $E$ put $g_E(v)=\prod_{j\in E}|\cos(\pi 2^jv)|$. Averaging the digits gives, in absolute value, a factor $g_Z(\Delta)$ for the exterior $Z$ with $\Delta=\sum_i\beta_i$ modulo one. Each copy contributes $2t$ factors $g_A$ on the sums of pairs sharing a row component across the columns, and two factors $g_B$ on the sums of all $2t$ frequencies in the respective columns. The normalization in the character sum is $J_0^{-4th}$.

Partition positions by equality of their primes. There are at most $(4th)^{4th}$ partitions. For $l$ prime groups and a specified $\Delta$, the numerator sum modulo each prime is fixed, by multiplying by the product of distinct primes and reducing. For nonzero $\Delta$ some prime of its denominator must be used, so at most $lP^{l-1}$ assignments of primes and $P^{4th-l}$ numerator choices occur per partition. The distinct frequencies have odd denominator at most $P^{4th}$, and remain separated by $P^{-8th}$ modulo one after multiplication by any power of two. The two-window large sieve argument of [9, Equations (11)–(12)] with windows of $8thd$ digits therefore gives $\sum_{\Delta\ne0}g_Z(\Delta)\ll2^{(a+b)/2}$. Indeed in each window the sum of squares is at most a constant times two to the number of missing digits there. Apply Cauchy–Schwarz to the two windows. As $J_0\gg P/d$, this yields at most $2^{O(th\log m)}2^b/P$.

For $\Delta=0$ all group sums vanish modulo their primes, so no group is a singleton. For $E=A,B$ call a prime bad if two independent uniform subset sums on $E$ agree modulo that prime with probability greater than $2^{1-|E|}$. There are at most $(2^a+2^b)m/(d-1)$ bad primes by counting the prime divisors of nonzero differences below $2^m$. Prescribing one such prime for a group thus again costs at most $2^{O(th\log m)}2^b/P$. For every remaining prime, character orthogonality and Cauchy–Schwarz give uniformly in the shift $v$ [9, Equation (14)]

$$
 (p'-1)^{-1}\sum_{k=1}^{p'-1} g_E(k/p'+v)\le2^{1-|E|/2}.
$$

Choose one independent uniform pivot in each group. Its numerator is determined by the others. In a copy having at least $t$ row pairs that are not entire two-element groups, retain all such pairs with both endpoints nonpivots. Each is retained with probability at least $1/4$: in different groups the probabilities multiply, and in a common group of size $s\ge3$ the probability is $(s-2)/s$. Their expected weight, counting $a$ per pair, is at least $ta/4\ge b/4$. Every other copy contains a row pair forming a whole two-element group. Retain just the column factor containing its free endpoint, of weight $b$. Some choice of pivots therefore retains weight at least $hb/4$ in total.

Drop the other factors and allow solved pivot residues to vanish. Free numerators now range independently over nonzero residues. Average the retained column factors first: each has a private free numerator whose pivot is in the opposite, discarded column. It affects no other retained factor. Its remaining shift may involve other pivots, which is why the order matters. The surviving row pairs then use disjoint free numerators. The last display saves a factor at most $2^{2th-hb/8}$ in the product. Counting at most $P^l$ prime assignments and $P^{4th-l}$ free choices proves the moment estimate.

The integer $t$ is bounded independently of $m$, $h=O(\log m)$ and $d/(hb)\to\infty$ since $ph^2\to0$. Markov at $2^{-b/64}$ gives failure probability $2^{-hb/16+O(th\log m)}$. For each size pair there are at most $(em/a)^{a+b}\le2^{hb/256}$ choices. As $b\gg pm\ge m^{15/16}$, the size sum and error term are absorbed. The exception depends on $p$, not on the realized restriction. $\square$

**Proof of Theorem 1.** Use the exceptional set of Lemma 5 in Lemma 2. On the accepted product of Lemma 4, $K_0=-1$ since the primes in the test are below the forbidden threshold. Thus the matrix is constant of absolute value one on the product with the first side repeated $t$ times. Testing against its two indicator vectors gives

$$
 L_z\ge2^{-(ta+b)/512}\ge2^{-3b/512}>2^{-b/64},
$$

because $ta\le2b$. This contradicts Lemma 5. $\square$

## 6. Formal proofs

[LinearDeadline.lean](LinearDeadline.lean) proves Theorem 1 (`tradeoff`) with the reciprocal of the companion paper’s tower as the rate. It derives exponential size from inverse-polynomial acceptance density (`dense_size`) and then proves the bound for all primes (`prime_size`), counting tests of the leading bit. The proof uses the stronger [growing-budget theorem](../growing-budget/Superlinear.lean) rather than the fixed-scale argument above.

`LinearSemanticBounds.lean` proves the bound on the mass of small classes under a finite classifier, selection of a mask from a sum of survivor counts after excluding bad masks, and consistency of the two sets of segments on the mixed input.

## References

1. D. Zagier, [*Newman's short proof of the prime number theorem*](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.2307/2975232/fulltext.pdf), American Mathematical Monthly 104 (1997), 705–708.
2. S. Cook, J. Edmonds, V. Medabalimi and T. Pitassi, [*Lower bounds for nondeterministic semantic read-once branching programs*](https://doi.org/10.4230/LIPIcs.ICALP.2016.36), ICALP 2016, Article 36.
3. Y. Li and P. McKenzie, [*Perspective on complexity measures targeting read-once branching programs*](https://doi.org/10.1016/j.ic.2024.105230), Information and Computation 301 (2024), 105230.
4. *Exponential size for nondeterministic Boolean branching programs testing primality in $(1+c)n$ queries*, companion manuscript, `../semantic-primality/paper.pdf`, Lemma 2.
5. *Nondeterministic primality tests need exponential size or quadratic discovery span*, companion manuscript, `../read-span-bounds/paper.pdf`.
6. P. Beame, M. Saks, X. Sun and E. Vee, [*Time-Space Trade-Off Lower Bounds for Randomized Computation of Decision Problems*](https://homes.cs.washington.edu/~beame/papers/randomts.pdf), Journal of the ACM 50 (2003), 154–195.
7. M. Agrawal, N. Kayal and N. Saxena, [*PRIMES is in P*](https://doi.org/10.4007/annals.2004.160.781), Annals of Mathematics 160 (2004), 781–793.
8. S. Lovett, K. Wu and J. Zhang, [*Decision list compression by mild random restrictions*](https://arxiv.org/abs/1909.10658), Theorem 1.1.
9. *Exponential size for linear-time adaptive branching programs testing bounded divisibility or primality*, companion manuscript, `../adaptive-divisor-bounds/paper.pdf`, Lemma 3.

## Reproduction

Run `tectonic main.tex` here to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With `../growing-budget` and `../restriction-envelope` in place, run `lake exe cache get` and `lake build` here.
