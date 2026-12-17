# Exponential size for linear-time branching programs computing one bit of the least prime factor

[PDF](paper.pdf) · [LaTeX](main.tex) · [LeastPrimeBitBounds.lean](LeastPrimeBitBounds.lean)

## Abstract

On an odd $n$-bit integer, consider the second least significant bit of its least prime factor. A deterministic branching program with space $S=o(n)$ needs $\Omega(n\sqrt{L/\log L})$ bit queries, where $L=\log_2(n/S)$. Queries may be adaptive and repeated. Even on squarefree inputs congruent to $1$ modulo $4$, linear time requires exponential size. It suffices to allow more than two prime factors in just one output class. With pointwise error at most $1/3$ the time bound is $\Omega(n\sqrt L/(\log L)^{3/2})$.

Beame, Saks, Sun and Vee obtained this time bound for a Boolean quadratic form. A companion bound for the same factor bit gives $\exp(\Omega((n^{1/4}/\log n)^{1/(D-1)}))$ gates for depth-$D$ modular circuits on a different promise, with least prime near $\sqrt n$. Here both classes have a least prime of the same prescribed bit length, which can be $\Theta(n/\log n)$ for polynomial-size programs. A signed sieve compares the two prime classes on accepted rectangles. Compensating shifts of pairs of frequencies give a norm bound simultaneous over the possible choices of free digits.

## 1. The bit and a narrow promise

Let $p(N)$ be the least prime factor of $N$. For odd $N>1$ the low bit of $p(N)$ is constant. The next bit is zero for $p(N)\equiv1\pmod4$ and one for $p(N)\equiv3\pmod4$. We restrict even the input residue: set $m=n-3$ and write

$$
 N(x)=2^{n-1}+1+\sum_{j=0}^{m-1}2^{j+2}x_j,\qquad x\in\{0,1\}^m.
$$

Probabilities and expectations without a subscript are uniform on this cube. Logarithms are binary except for $\ln$. A deterministic nonuniform branching program queries one input bit at each step. Its state and layer determine the query and both next states. Take $S\ge1$ to be the logarithm of the maximum width, including absorbing output states, or the logarithm of total node count including sinks. In the latter case keeping the current node at each time gives the required width bound. We count a computation as accepted by time $T$ only if it reaches the accepting output by then.

**Theorem 1.** Suppose the program computes the indicated bit on all squarefree inputs in the cube. It suffices that it accepts the zero class by time $T$ and never accepts the one class by then. For $k=\max\{8,2+\lceil T/m\rceil\}$,

$$
 S\ge m\,2^{-O(k^2\log k)}. \tag{1}
$$

Consequently for $S=o(n)$ and $L=\log(n/S)$,

$$
 T=\Omega\!\left(n\sqrt{L/\log L}\right). \tag{2}
$$

The two classes may be interchanged. In particular, a constant bound on reads per bit on the required accepting executions implies size $2^{\Omega(n)}$. We need no read restriction on inconsistent graph paths.

**The promise.** Let $A$ be a sufficiently large absolute integer and put

$$
\begin{aligned}
 q&=2^{-A}k^{-5}, & s_0&=m q^{2k^2}/2, & r&=\lceil100k^2q^{-2k^2}\rceil,\\
 h&=\lceil512\log(2e q^{-2k^2})\rceil, & d&=\lfloor m/(256 A h)\rfloor, & P&=2^d.
\end{aligned} \tag{3}
$$

For any integer $k\ge8$ satisfying

$$
 m\ge k^2q^{-4k^2}, \tag{4}
$$

we have $s_0\ge4\sqrt m$, $h=O(\log m)$ and $d=\Theta(n/(k^2\log k))$. Let $\mathcal P_+,\mathcal P_-$ be the primes in $(P/2,P)$ congruent to $1,3$ modulo $4$, respectively. The promise consists of the following members of the cube:

* $Y$: $N=pQ$, with $p\in\mathcal P_+$ and $Q>P$ prime.
* $D$: $N=pM$, with $p\in\mathcal P_-$ and $M$ a product of at most $b=\lceil C\log k\rceil$ distinct primes, all greater than $P$.

Here $C$ is a sufficiently large absolute constant. Both classes have a unique prime divisor at most $P$. In particular, testing for the existence of such a divisor does not distinguish them.

**Theorem 2.** For all sufficiently large $m$ under (3)–(4), suppose a program accepts at least half of $Y$ by time $(k-2)m$. If $Sr\le s_0/4096$, it accepts at least an $\Omega(d/n)$ fraction of $D$ by that time. In particular a separator needs

$$
 S=\Omega\!\left(m q^{4k^2}/k^2\right). \tag{5}
$$

The same statements hold for any two disjoint sets of primes in $(P/2,P)$ of sizes $J_+,J_-\ge P2^{-s_0/4096}$ in place of the two classes. These sets are fixed before selecting the rectangles. The original classes have $J_\pm\asymp P/d$ by the prime number theorem modulo $4$ [1, Theorem 1.3]. No uniform exceptional set over all choices of prime classes is asserted.

For each fixed $0<\epsilon<1$, there is a promise independent of the program with $d=\Theta_\epsilon(n/\log n)$ and $b=O(\log\log n)$ on which $S\le n^{1-\epsilon}$ requires $T=\Omega_\epsilon(n\sqrt{\log n/\log\log n})$. In contrast, for fixed linear time we can take $d=\Theta(n)$ and $b=O(1)$. Neither statement restricts both classes to semiprimes.

**Earlier bounds.** Beame, Saks, Sun and Vee (BSSV) [2, Theorem 6.6] prove the rate (2) for a Boolean quadratic-form family, even with error at most a small constant times input length divided by time. Sauerhoff and Woelfel [3, Theorem 1] prove exponential size for the middle bit of multiplication for fixed syntactic read bounds on binary inputs, and a time-space tradeoff over sufficiently large alphabets. Their input supplies the two operands. Allender [4, Section 5] explains the exclusion of indexed ordered factorization from polynomial-size constant-depth circuits with modular gates of a fixed prime modulus. The index is part of that input. For a fixed bit, the companion modular-circuit theorem [5, Theorem 5] gives the bound in the abstract even for constant prediction advantage on a uniform squarefree promise with $\lfloor\sqrt n\rfloor<p(N)\le2\lfloor\sqrt n\rfloor$ and no other prime divisor in that range.

For primality and bounded divisibility, the companion papers [6, 7] give (2) deterministically and $\Omega(n\sqrt L/(\log L)^{3/2})$ with bounded error. In those applications every required acceptance avoids the entire test interval of primes. Here the accepting examples must hit the very interval used to test the other class. We compare two weighted counts instead of ruling out all hits.

## 2. Rectangles selected by the computation

For disjoint sets $A_1,A_2$ of free positions (the feet), let $Z$ be their complement. An embedded rectangle fixes $x_Z=z$ (the spine) and takes an independent subset of assignments on each foot. The leg densities are the fractions of available assignments used. Write $s=\min_i|A_i|$. We require

$$
 s\ge s_0,\qquad \max_i|A_i|\le\min(3s,3m q^2/2). \tag{6}
$$

**Lemma 3.** Suppose $Sr\le s_0/4096$ and a set of accepted inputs has density $\rho\gg 2^{-s_0/4096}/n$ at time $(k-2)m$. There are pairwise disjoint wholly accepted rectangles satisfying (6), covering at least $1/16$ of this set, with both leg densities at least $2^{-s/1024}$.

**Proof.** We adapt the marked-input argument of [6, Lemma 2] and BSSV [2, Lemmas 2.2 and 4.1–4.12]. Using slightly more scales lets us choose just one partition of each forest rather than a separate one at each scale. This removes a factor $O(k)$ from the eventual error charge.

**Forests.** Reject unfinished paths at the deadline. Prepend a scan of the $m$ variables ignoring the answers, pad to $(k-1)m$ steps and cut into $r$ nearly equal intervals. Under (4), $k\le r\le m$, so each interval has length at most $km/r$. Guess the states at the cuts and verify each interval by a separate decision tree, checking acceptance in the last. This gives at most $2^{Sr}$ forests with disjoint accepting sets, since accepting state sequences are unique. Simulating the full intervals including the scan ensures every variable is read even on inputs failing a check.

Assign each tree to group $1,2$ or $0$. On an input $x$, the $j$-core, $j=1,2$, consists of the variables read only by trees of group $j$. Its stem specifies the values outside the core. Any extension leaves the paths of all trees outside group $j$ unchanged and hence has the same $j$-core, since all variables are read. Thus distinct $j$-stems have disjoint sets of extensions. Partition the forest acceptances by the two cores and the assignment outside both. Each part is a rectangle: mixing the first core from one member and the second from another preserves the first member's $2$-stem and the second member's $1$-stem. Every tree therefore follows an accepting path and both cores persist.

**Many suitable scales.** Put $w=q^{4/5}$ and choose a center $a$ uniformly from $3,\ldots,\lfloor5k/2\rfloor$. Thus $u=w^a$ lies in $[q^{2k},q^2]$. Fix a marked input within this forest. Let $t_i$ trees read digit $i$ and let $v_t$ count digits with $t_i=t$. Then $t_i\ge1$, $\sum_i t_i\le km$ and by convexity

$$
 m z^k\le\mu(z):=\sum_t v_t z^t\le m z\qquad (0<z<1).
$$

For each integer $c\ge1$ let $t(c)$ be the least maximizer of $v_t w^{ct}$. It is nonincreasing in $c$, since larger indices lose a larger factor. At $c=1$ the tail $t>k$ contributes at most $mw^{k+1}$ and some term with $t\le k$ contributes at least $mw^k(1-w)/k>mw^{k+1}$. So $t(1)\le k$. At most $2(k-1)$ centers have a change of maximizer between $a-1$ and $a+1$. At least $\lfloor k/2\rfloor$ centers remain, a fraction at least $1/6$. At any such center let $\ell=t(a)$, $\mu=\mu(u)$. Comparing at the two neighboring exponents gives

$$
 v_t u^t\le v_\ell u^\ell w^{|t-\ell|}.
$$

**Choosing one partition.** Assign the trees independently to groups $1,2,0$ with probabilities $u,u,1-2u$. For either core the expected size is $\mu$ and the variance is at most

$$
 (km/r)\sum_i t_i u^{t_i}\le(k^2m/r)\mu.
$$

Indeed a digit shares a tree with at most $t_i km/r$ digits, each covariance is at most $u^{t_i}$, and the sequences $t_i,u^{t_i}$ are oppositely ordered. Chebyshev bounds the probability of size outside $[\mu/2,3\mu/2]$ by $4k^2/(ru^k)\le1/24$. These size bounds imply (6).

Within the $j$-core let $E_j$ be the digits with $t_i\ne\ell$. Let $E'_j$ be the digits read by exactly $\ell$ trees of group $j$, at least one opposite tree and no group-$0$ tree. At a suitable center,

$$
 \mathbb E|E_j|\le 4w\mu,\qquad
 \mathbb E|E'_j|=\sum_{t>\ell}v_tu^t\binom t\ell\le2kw\mu.
$$

These follow by summing the geometric tails, using $\binom{\ell+i}{\ell}\le(k+1)^i$ and $w\le1/(4k)$. Apply Markov with factor $24$ for each count. Both sizes and all four counts meet their bounds with conditional probability at least $3/4$. Including the random center, some single grouping and center retain at least $1/8$ of the marked inputs in this forest.

**Leg densities.** Fix a $j$-stem with $t$ free digits and compare two retained inputs with that stem and the same $\ell$. A digit in the opposite core for the first but not the second belongs to the first opposite $E$ or the second opposite $E'$: all opposite paths persist, so unless exceptional at first it retains its $\ell$ opposite readers but gains a group-$j$ reader. Reversing the roles and using $\mu\le2t$ for each input bounds the symmetric difference of opposite cores by $240kwt$. The opposite core determines the part for this stem. Thus across all $\ell$ at most $k\sum_{i\le vt}\binom mi$ parts meet the retained inputs, with $v=240kw$. Since $s\le t\le3s$,

$$
 \log\sum_{i\le vt}\binom mi\le 3sv\log\!\left(\frac{2e}{v q^{2k^2}}\right)\le s/4096.
$$

Indeed the coefficient of $s$ is $O(2^{-4A/5}(A+\log k)/k)$. In any part whose $j$-leg has density below $2^{-s/1024}$ there are at most $2^t 2^{-s/1024}$ extensions of this stem. For this stem the left side of the binomial estimate is independent of $s$. Sum using the smallest such $s\ge s_0$ and then the disjoint stem cylinders. Across the two legs and all forests the lost cube density is at most $2k\,2^{Sr-3s_0/4096}=o(\rho)$. Keeping the whole remaining parts proves the lemma. $\square$

## 3. A moment bound for mixed denominators

Put $B=2^{d/(2k)}$, $D_0=\lfloor m/(16h)\rfloor$ and $\mathrm e(t)=\exp(2\pi\mathrm i t)$. Let $F$ be real-valued and have the expansion

$$
 F(N)=\sum_t\sum_{\substack{0\le a<t\\(a,t)=1}} c_{a,t}\,\mathrm e(aN/t),\qquad
 |c_{a,t}|\le m^{O(1)}2^{s_0/4096}/t. \tag{7}
$$

The $t$ are odd squarefree integers at most $2^{D_0}$, each with $O(\log^2 m)$ prime factors and at least one prime factor greater than $B$. For given feet and spine let $F_z$ be the matrix of values on all row and column assignments, and put $L_z=2^{-(|A_1|+|A_2|)/2}\|F_z\|_{\rm op}$.

**Lemma 4.** For any fixed $F$ as in (7), outside a set of inputs of density at most $2^{-hs_0/32}$, every pair (6) satisfies $L_{x_Z}\le 2^{-s/256}$ simultaneously.

**Proof.** For fixed feet put $g_U(t)=\prod_{j\in U}|\cos(\pi 2^{j+2}t)|$. This is the absolute characteristic function of the uniform digit sum on $U$. We prove

$$
 \mathbb E_z L_z^{4h}\le
 2^{O(\log^4 m)+hs_0/1024+2s}
 \left(2^{-h(s-1)/8}+2^s/B\right). \tag{8}
$$

**Cycles.** The fourth power of the largest singular value of the normalized matrix is at most the sum of the fourth powers. The latter is the average product of the four entries of $F_z$ at the corners of two independent uniform rows and columns. Take $h$ independent such four-cycles with common spine and expand (7). At each vertex $i$ there is a frequency $\alpha_i=a_i/t_i$. Put $\Delta=\sum_i\alpha_i$ modulo one. After averaging and taking absolute values the factors besides the coefficients are

$$
 g_Z(\Delta)\prod_{\{i,j\}\text{ edge}}g_{U_{ij}}(\alpha_i+\alpha_j),
$$

where the foot $U_{ij}$ corresponds to the shared row or column. The fixed bits give only a phase. All factors displayed are at most one.

**Spine sum.** Distinct $\Delta$ have odd reduced denominators at most $2^{4hD_0}$. After multiplication by any power of two they remain distinct and $2^{-8hD_0}$-separated modulo one. In a window of $8hD_0$ consecutive digits containing $f$ spine digits, their product of cosine magnitudes is the absolute value of a trigonometric sum sampled at such points. After shifting the window down, its coefficients are uniform probabilities on $2^f$ distinct integers below $2^{8hD_0}$. The additive large sieve [8] bounds the sum of squared magnitudes by $O(2^{8hD_0-f})$. Use two disjoint such windows, possible since $16hD_0\le m$. Drop the other factors and apply Cauchy–Schwarz to get

$$
 \sum_{\Delta}g_Z(\Delta)\ll 2^{(|A_1|+|A_2|)/2}\le 2^{2s}. \tag{9}
$$

**Counting a fiber.** Fix $\Delta$ of reduced denominator $E$ and a list $(t_i)$ of least common multiple $M$. Only $E\mid M$ is possible. First check whether a reduced tuple exists; if not, omit the list. Bound the coefficients by (7), then allow all residues in the numerator sum. There are exactly $\prod_i t_i/M$ tuples: addition from the product of the cyclic groups onto fractions of denominator dividing $M$ is surjective since $\gcd_i(M/t_i)=1$. The extra coefficient allowance for sparse prime sets costs $2^{4hs_0/4096}=2^{hs_0/1024}$. Thus before the edge factors the cost is at most $2^{O(h\log m)+hs_0/1024}/M$. For given $M$ the number of lists is at most $2^{4h\omega(M)}\le2^{O(\log^4 m)}$, since each prime specifies a subset of slots and $\omega(M)=O(h\log^2m)$. For any $l\ge1$,

$$
 \sum_{M\le 2^{4hD_0},\ l\mid M}1/M\ll m/l. \tag{10}
$$

If $E$ contains a prime greater than $B$, (10) with $l=E$ already saves $1/B$ up to polynomial factors.

**Collision exceptions.** Choose $s$ digits in each foot. For either chosen set $U$, let $X_U$ be its $2^s$ distinct digit sums and let $C_p(U)$ be the probability that two independent uniform members agree modulo $p$. A nonzero difference has magnitude below $2^n$, hence fewer than $n$ distinct prime divisors. Counting ordered pairs yields $\sum_p(C_p(U)-2^{-s})\le n$. At most $O(m2^s)$ primes fail $C_p(U)\le 2^{1-s}$ for one of the two choices. A list involving such a prime $p>B$ is charged using (10) with $l=p$, saving $2^s/B$ up to polynomial factors after summation. For any other $p>B$ and any real $v$, orthogonality and Cauchy–Schwarz give

$$
 \left(\frac1p\sum_{a=0}^{p-1}g_U(v+a/p)\right)^2
 \le\frac1p\sum_{a=0}^{p-1}g_U(v+a/p)^2\le C_p(U)\le 2^{1-s}. \tag{11}
$$

Indeed the square average retains only congruent pairs, each with a phase of modulus one.

**Compensating shifts.** It remains to treat lists in which all primes above $B$ are good and none divides $E$. Mark at each vertex a prime $p_i>B$ dividing $t_i$. Each mark divides at least one other denominator: otherwise the original reduced tuple, after clearing denominators and reducing modulo $p_i$, forces $p_i\mid E$. This is why feasibility was checked before dropping coprimality.

Call an edge usable if an endpoint's mark divides a denominator at a vertex outside that edge. Each vertex can fail this test for its own mark on at most one incident edge. Thus at least $2h$ edges are usable. One of the two alternating matchings contains at least $h$ usable edges. For each of those fix a witnessing endpoint, its prime $p$, and a compensating vertex outside the edge. Independently color the matching edges red or blue with equal probability. Keep a usable edge if it is red and its compensating vertex lies on a blue edge. The two colors are on distinct edges, so some coloring keeps at least $h/4$ edges.

On the unrestricted fiber add $a/p$ to the witnessing frequency and subtract it at the compensating vertex, modulo one. These shifts preserve the denominator grids and total sum. For any simultaneous choice of shifts this is a permutation of the fiber, inverted by negating the shifts. Even if compensating vertices coincide, no compensation touches a retained edge. Drop all other edge factors and restrict each retained foot to its selected $s$ digits. Averaging over independent uniform shifts now costs at most $2^{(1-s)/2}$ per retained edge by (11). This saves $2^{-h(s-1)/8}$ on the entire fiber. Apply (10) with $l=1$ and then (9) to obtain (8).

**Taking the union.** We have $\log B\ge hs$ for large absolute $A$: indeed $d\ge m/(512Ah)$, $h=O(Ak^3)$ and $s\le3m2^{-2A}k^{-10}/2$, so $Akh^2s/m=O(A^3 2^{-2A}k^{-3})$. In (8) the term $O(\log^4 m)$ is $o(s_0)$. Markov's inequality at $2^{-s/256}$ therefore gives failure probability at most $2^{-hs/16}$ for fixed feet. The fraction of full inputs with a failing spine is the same. For fixed sizes there are at most $(em/s)^{4s}\le 2^{hs/128}$ choices of positions by (3) and (6). Summing over these and at most $(m+1)^2$ size pairs proves the lemma. $\square$

## 4. A signed test for two prime classes

We want a test comparing the two classes without paying for inputs with additional small prime divisors. The high primes contribute to a signed difference whose constant frequency vanishes. The low primes supply a common nonnegative multiplier. Only the error from the low primes will have to be small on the scale $1/n$ rather than $1/d$.

**Band weights.** Partition the odd primes up to $P$ into bands

$$
 G_j=(P^{2^{-j-1}},P^{2^{-j}}]\cap\{\text{odd primes}\},\qquad j\ge0.
$$

Omit empty bands. Write $J=\lceil\log k\rceil$ and call the bands $j<J$ high, the rest low. Every high prime exceeds $B$. For a distinguished prime $p$ in the top dyadic interval, delete $p$ from its band in all high weights bearing superscript $(p)$. Take $r_j$ to be the smallest even integer at least $A(j+1)+Ak\mathbf{1}_{j\ge J}$. If $v_j$ primes in the band divide $N$, put

$$
 U_j=\sum_{a=0}^{r_j}(-1)^a\binom{v_j}a,\qquad D_j=\binom{v_j}{r_j},\qquad I_j=\mathbf{1}_{v_j=0}.
$$

Then $0\le U_j-I_j\le D_j$: when $v_j>0$ the alternating sum is $\binom{v_j-1}{r_j}$ by Pascal's identity. This is a bandwise truncation of the combinatorial sieve [9]. For a collection of bands $K$ define

$$
 U_K=\prod_{j\in K}U_j,\qquad I_K=\prod_{j\in K} I_j,\qquad
 E_K=\sum_{j\in K}D_j\prod_{i\in K,\ i\ne j}U_i.
$$

Telescoping gives $0\le U_K-I_K\le E_K$. Denote the high and low collections by $H,L$ and put $W=U_L$. In particular

$$
 W(U_H^{(p)}-E_H^{(p)})\le I_L I_H^{(p)}+E_L U_H^{(p)}. \tag{12}
$$

Indeed the left side is at most $W I_H^{(p)}$. The exact product on the right means no other odd prime at most $P$ divides the input; it does not rule out $p^2$.

**Means.** A bar denotes expectation for independent divisibility indicators with probabilities $1/\ell$ for prime $\ell$. By partial summation of [1, Theorem 1.3] in the two odd classes, $\sum_{3\le\ell\le x}1/\ell=\ln\ln x+O(1)$ over primes, and hence $\prod_{3\le\ell\le x}(1-1/\ell)\asymp1/\ln x$. In each band the prime harmonic sum is bounded by an absolute constant $K_0$, so $\bar U_j\ge\bar I_j\gg1$ and $\bar D_j\le K_0^{r_j}/r_j!$ by expanding the elementary symmetric sum. These estimates are uniform under deletion of $p$. Independence across bands gives $\bar E_K/\bar U_K=\sum_{j\in K}\bar D_j/\bar U_j$. Since $r!\ge(r/e)^r$, summing first over all bands and then just the low ones gives

$$
 \frac{\bar E_H^{(p)}}{\bar U_H^{(p)}}\le\tfrac18,\qquad
 \frac{\bar E_L}{\bar W}\le \exp(-cAk\log k),\qquad
 \bar W\bar U_H^{(p)}\asymp 1/d. \tag{13}
$$

Here $c>0$ is absolute. For example, for large $A$ the relative error in band $j$ is at most $\exp(-c' r_j\ln r_j)$, summable geometrically in $j$. The last comparison follows by sandwiching each exact product between the upper product and that product minus its error. The comparison constants are uniform for all sufficiently large $A$.

**Normalization and centering.** For $i\in\{+,-\}$ and $V=U_H,E_H$ define

$$
 \Lambda_i=\sum_{p\in\mathcal P_i}1/p,\qquad
 H_i^V=\Lambda_i^{-1}\sum_{p\in\mathcal P_i}\mathbf{1}_{p\mid N}V^{(p)},\qquad
 c_i^V=\Lambda_i^{-1}\sum_{p\in\mathcal P_i}\bar V^{(p)}/p.
$$

Use superscripts $U,E$ for these two choices. The weights give the same mass to each promised example in one class, regardless of $p$. Set

$$
 \lambda=(c_-^U-c_-^E)/c_+^U,\qquad F=W(H_-^U-H_-^E-\lambda H_+^U). \tag{14}
$$

By (13), $\lambda\asymp1$. The expression in parentheses has zero constant frequency: each squarefree divisor indicator has constant coefficient the reciprocal of its modulus, exactly its independent mean. This uses the deletion of $p$ before multiplying by its indicator. High and low moduli are coprime, so every surviving frequency after multiplication by $W$ still has a high prime in its reduced denominator.

**Lemma 5.** The test (14) satisfies (7) and all its support restrictions.

**Proof.** In each product of weights expand the binomial polynomials as sums over subsets of primes. There are $O(\log m)$ nonempty bands. A term uses at most $1+\sum_j r_j=O_A(\log^2 m)$ primes by (4), including the distinguished prime. Its log modulus is at most

$$
 d\left(1+\sum_{j\ge0}2^{-j}r_j\right)\le d(1+4A+2Ak2^{-J}+4)\le 7Ad\le D_0.
$$

All moduli are odd and squarefree. For fixed $p$ the other primes of a divisor $a$ uniquely specify the chosen subsets. An error weight can distinguish one band in $O(\log m)$ ways. Hence the absolute coefficient of $\mathbf{1}_{pa\mid N}$ before normalization is $O(\log m)$. Its Fourier expansion assigns weight $1/(pa)$ to a given reduced frequency of denominator $t$ if $t\mid pa$ and zero otherwise. Since then $t/(t,p)\mid a$, harmonic summation over $a\le 2^{D_0}$ bounds the contribution of class $i$ by

$$
 \frac{O(m\log m)}{\Lambda_i t}\sum_{p\in\mathcal P_i}\frac{(t,p)}p
 \le \frac{O(m\log m)}{t}\left(1+\frac{\omega(t)}{\Lambda_i}\right).
$$

As $\Lambda_i\ge J_i/P\ge2^{-s_0/4096}$, this proves (7). $\square$

## 5. Transfer on the promised inputs

Let $\rho_Y,\rho_D$ denote the two cube densities. For a fixed $p\in\mathcal P_+$ we count primes $Q$ in $[2^{n-1}/p,2^n/p)$ congruent to $p$ modulo $4$. By [1, Theorem 1.3] there are $\asymp 2^n/(pn)$ such primes, uniformly since $d\le n/4$. They exceed $P$ and different pairs give distinct products. Thus $\rho_Y\asymp\Lambda_+/n$.

**Lemma 6.** For any fixed $\gamma>0$, taking $A$ and then $C$ sufficiently large, there is a nonnegative function $R$ with $\mathbb E R\le\gamma/n$ such that

$$
 \frac{\lambda}{\Lambda_+}\mathbf{1}_Y\le \frac{\mathbf{1}_D}{\Lambda_-}+R-F. \tag{15}
$$

Also $\rho_D\ll\Lambda_-/d$.

**Proof.** On $Y$ we have $W H_+^U=1/\Lambda_+$, and elsewhere this product is nonnegative. In (12), on multiples of $p\in\mathcal P_-$ let $B_p$ be the event that the exact product is one but the cofactor does not meet the requirements for $D$. The exact product contributes once on $D$, by uniqueness of $p$. Thus (15) holds with

$$
 R=E_L H_-^U+\frac1{\Lambda_-}\sum_{p\in\mathcal P_-}\mathbf{1}_{p\mid N}\mathbf{1}_{B_p}.
$$

**Low-band error.** Each odd modulus $l$ divides a uniform member of the cube with probability $1/l+O(2^{-m})$, since the progression has step four. In $W H_-^U$ and $E_L H_-^U$, for each $p$ there are at most $2^{D_0}$ other divisor indices with coefficients $O(\log m)$ before normalization. As $J_-/\Lambda_-\le P$, the total rounding error is $O(P2^{D_0-m}\log m)=2^{-\Omega(m)}$. The independent means are $\bar W c_-^U$ and $\bar E_L c_-^U$. By (13),

$$
 \rho_D/\Lambda_-\le\mathbb E W H_-^U\ll1/d,\qquad
 \mathbb E E_L H_-^U\ll \exp(-cAk\log k)/d+2^{-\Omega(m)}.
$$

Here $n/d\ll A k^2(A+\log k)$, so the second quantity is at most $\gamma/(3n)$ for large $A,m$.

**Repeated primes.** Count multiples below $2^n$ without any residue restriction, which costs at most a factor eight in cube density. For each $p$, inputs divisible by $p^2$ or by $p\ell^2$ for some prime $\ell>P$ have density $O(1/p^2+p^{-1}\sum_{l>P}l^{-2})$. Summing and dividing by $\Lambda_-$ gives $O(1/P)=o(1/n)$.

**Too many factors.** It remains to consider distinct cofactor primes greater than $P$. For $j>b$ count the largest one last. Given the other $j-1$ with product $a$, there are at most $O(2^n/(pad))$ choices: if the upper limit is below $P$ there are none, and otherwise use the prime counting bound with logarithm at least $d\ln 2$. The other primes form an unordered set, so summing their reciprocal products costs at most $(\ln(n/d)+O(1))^{j-1}/(j-1)!$ by the reciprocal-prime estimate. After normalization the tail is at most

$$
 \frac{O(1)}d\sum_{i\ge b}\frac{(\ln(n/d)+O(1))^i}{i!}. \tag{16}
$$

For fixed $A$ the numerator base is at most $K_A\log k$. Choose $C>2eK_A$. By the factorial bound the series is at most $2(eK_A/C)^b$, which upon increasing $C$ makes (16) at most $\gamma/(3n)$ uniformly for $k\ge8$. This proves the lemma. $\square$

**Proof of Theorem 2.** Mark the accepted members of $Y$. Their cube density is at least $\rho_Y/2\gg2^{-s_0/4096}/n$. Use Lemma 3 and discard rectangles whose spine fails Lemma 4 for their feet and the test (14). Every point of a discarded rectangle is exceptional. The union $U$ of the remaining disjoint rectangles therefore satisfies $\Pr(U\cap Y)\ge \rho_Y/64$ for large $m$.

For each retained rectangle $Q$, let $u$ be the product of its leg densities. Testing the matrix on the two leg indicators gives

$$
 |\mathbb E_Q F|\le L_z/\sqrt u\le 2^{-3s/1024}.
$$

Here $\mathbb E_Q$ is uniform on $Q$. Sum (15) on the rectangles and use disjointness both for the error and for counting accepted inputs. Writing $\mathcal A$ for acceptance by the deadline gives

$$
 \frac{\lambda\rho_Y}{64\Lambda_+}
 \le\frac{\Pr(\mathcal A\cap D)}{\Lambda_-}+\frac\gamma n+2^{-3s_0/1024}. \tag{17}
$$

The left side is bounded below by an absolute positive constant times $1/n$, uniformly for large $A$. Choose $\gamma$ smaller than half that constant. Thus $\Pr(\mathcal A\cap D)\gg\Lambda_-/n$, which with Lemma 6 proves the asserted fraction. A separator must have $Sr>s_0/4096$, giving (5). $\square$

**Proof of Theorem 1.** Use the $k$ in Theorem 1. When (4) holds, the program separates the promise in Theorem 2. When (4) fails, $mq^{4k^2}/k^2<1$ and $S\ge1$ suffices. This proves (1). If $S=o(n)$ then $L\to\infty$ and $L=O(k^2\log k)$. For $k\le L$ substitute $\log k\le\log L$; otherwise $k> L$ suffices directly. Thus $k=\Omega(\sqrt{L/\log L})$ and eventually $T/m\ge k-3$, proving (2). $\square$

## 6. Fixed promises and bounded error

Let $1\le S_{\max}(n)=o(m)$ be a space envelope. Before considering any program, put

$$
 L_*=\log(m/S_{\max}),\qquad k=\lfloor c_0\sqrt{L_*/\log L_*}\rfloor
$$

and use the promise of Section 1 with (3). For small enough absolute $c_0>0$ we have $4k^2\log(1/q)\le L_*/2$ eventually. Hence (4) holds, $d=\Theta(m/L_*)$, and

$$
 (S_{\max}+O(\log\log k))r/s_0
 \ll k^2(1+\log\log k)2^{-L_*/2}=o(1).
$$

Thus every deterministic separator in this space needs $\Omega(m\sqrt{L_*/\log L_*})$ time, giving the fixed promise asserted after Theorem 2 for $S_{\max}=n^{1-\epsilon}$.

**Corollary 7.** A distribution over deterministic branching programs with space at most $S_{\max}$, accepting each member of $Y$ by $T$ with probability at least $2/3$ and accepting each member of $D$ by $T$ with probability at most $1/3$, satisfies

$$
 T=\Omega\!\left(\frac{m\sqrt{L_*}}{(\log L_*)^{3/2}}\right).
$$

**Proof.** Let $c_1d/n$ be the fraction guaranteed by Theorem 2, decreasing $c_1$ to at most one. Reject unfinished paths at $T$. By Hoeffding's inequality [10], $O(\log(n/d))=O(\log k)$ independent repetitions and majority give pointwise error at most $\eta=c_1d/(8n)$. Run them successively with a tally, increasing log width by $O(\log\log k)$. If the amplified length were at most $(k-2)m$, fix the coins. At least $1-2\eta$ of coin choices accept at least half of $Y$, by Markov's inequality for the missed fraction. Each such choice accepts at least $c_1d/n$ of $D$. Thus the mean accepted fraction of $D$ is at least $(1-2\eta)c_1d/n>\eta$, a contradiction. This gives $T=\Omega(mk/\log k)$ as claimed. $\square$

For the full squarefree bit problem take the envelope to be the space bound itself. The loss of a logarithmic factor comes from amplification here, not an upper bound on the power of randomization. The estimate (16) discards a large-factor-count tail; it does not discard all composite cofactors.

## 7. Finite lemmas in Lean

The Lean 4 file `LeastPrimeBitBounds.lean` proves `compensation`, the product saving on a finite frequency fiber given permutations implementing the independent shifts and the individual sum bounds. It proves the alternating-sum formula and even truncation inequalities in `band`, combines arbitrary lists of bands in `Sieve.bands`, and checks (12) and its weighted prime sum in `Sieve.signed_bound` and `prime_charge`. The theorem `cover_charge` gives the finite signed summation step used in (17), allowing bounded overlap. It assumes the per-rectangle discrepancy and the pointwise upper charge on the cover.

## References

1. M. A. Bennett, G. Martin, K. O'Bryant and A. Rechnitzer, [*Explicit bounds for primes in arithmetic progressions*](https://arxiv.org/abs/1802.00085), Theorem 1.3.
2. P. Beame, M. Saks, X. Sun and E. Vee, [*Time-Space Trade-Off Lower Bounds for Randomized Computation of Decision Problems*](https://homes.cs.washington.edu/~beame/papers/randomts.pdf), Journal of the ACM 50 (2003), 154–195.
3. M. Sauerhoff and P. Woelfel, [*Time-Space Tradeoff Lower Bounds for Integer Multiplication and Graphs of Arithmetic Functions*](https://pages.cpsc.ucalgary.ca/~woelfel/paper/llMUL/llmul.pdf), STOC 2003, extended abstract.
4. E. Allender, [*Some Pointed Questions Concerning Asymptotic Lower Bounds, and News from the Isomorphism Front*](https://www.cs.rutgers.edu/~allender/papers/ws.pdf), Section 5.
5. [*Success below $2^{-n^{1/6}}$ for approximate prime factor recovery in $\mathrm{AC}^0[p]$*](../modular-factor-bounds/paper.pdf), companion manuscript, Theorem 5.
6. [*Exponential size for linear-time adaptive branching programs testing bounded divisibility or primality*](../adaptive-divisor-bounds/paper.pdf), companion manuscript, Lemma 2.
7. [*Superlinear randomized branching-program time for bounded divisibility and primality*](../randomized-divisor-bounds/paper.pdf), companion manuscript, Theorem 1.
8. H. L. Montgomery and R. C. Vaughan, [*The Large Sieve*](https://doi.org/10.1112/S0025579300004708), Mathematika 20 (1973), 119–134.
9. T. Tao, [*Some sieve theory*](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/), 254A, Notes 4, 2015, Section 1.
10. W. Hoeffding, [*Probability Inequalities for Sums of Bounded Random Variables*](https://doi.org/10.1080/01621459.1963.10500830), Journal of the American Statistical Association 58 (1963), 13–30.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
