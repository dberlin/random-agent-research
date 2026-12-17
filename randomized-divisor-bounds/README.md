# Superlinear randomized branching-program time for bounded divisibility and primality

[PDF](paper.pdf) · [LaTeX](main.tex) · [RandomizedDivisorBounds.lean](RandomizedDivisorBounds.lean)

## Abstract

Let $S=o(n)$ and $L=\log_2(n/S)$. A randomized branching program of width at most $2^S$ needs $\Omega(n\sqrt L/(\log L)^{3/2})$ bit queries to decide, with error at most $1/3$, whether an $n$-bit integer has a divisor in $[2,2^{\lfloor n/6\rfloor}]$. The same lower bound holds for primality and for separating numbers with such a divisor from products of two primes whose smaller factor has between $n/3$ and $n/2$ bits. The program can choose each query from the answers to earlier queries and can revisit any bit.

Beame, Saks, Sun and Vee obtained the same randomized time bound for an explicit Boolean quadratic-form problem. The companion deterministic arithmetic bound is $\Omega(n\sqrt{L/\log L})$. To handle errors on arithmetic inputs, we multiply a centered divisibility test by a Selberg square. This reduces the mass that can be lost to false acceptances from order one to within a polynomial in the time ratio of the density of the required acceptances. A high-moment estimate permits the positions of both varying sets of digits to depend on the execution.

## 1. The promise and the computational model

Fix the leading digit to one, let $m=n-1$, and identify the remaining cube with $I_n=[2^m,2^{m+1})\cap\mathbb Z$. We write $\mathbb E$ for uniform expectation on this cube unless another distribution is indicated. All logarithms are binary. Put $B=2^{\lfloor n/6\rfloor}$, and let $D$ consist of inputs divisible by a prime at most $B$. Equivalently, these are the inputs with a divisor between 2 and $B$.

A deterministic layered branching program queries one of the $m$ digits at a time; its present state and layer determine the digit and its two successors. The width includes absorbing states for halted computations. A randomized program is a distribution over such programs, each of length at most $T$ and width at most $2^S$, where $S\ge1$. We require the error bound separately on each promised input. A depth bound on the promised executions is sufficient, since the computation can be truncated elsewhere.

**Theorem 1.** Let $Y\subseteq I_n\setminus D$ have density $\rho\ge c/m$ for a fixed $c>0$. Every randomized branching program accepting $Y$ and rejecting $D$ with error at most $1/3$ and $S=o(m)$ satisfies, for $L=\log(m/S)$,

$$
 T=\Omega_c\left(\frac{m\sqrt L}{(\log L)^{3/2}}\right). \tag{1}
$$

**Proof outline.** Section 2 gives the signed test. Section 3 proves the moment estimate needed to apply it on rectangles selected by the execution. Section 4 counts errors on overlapping accepted rectangles and Section 5 completes the proof.

Taking $Y$ to be all primes in $I_n$ proves the assertion about primality. The same choice also suffices for the total bounded-divisibility predicate, after exchanging its output labels. For the two-prime application take $Y$ to consist of products of two distinct primes with the smaller prime of bit length $j$ in $[\lceil n/3\rceil,\lfloor n/2\rfloor]$. For each such $j$, take primes in $2^j(3/4,7/8)$ and $2^{n-j}(3/4,7/8)$. Every product is in $I_n$. By the prime number theorem [1], after removing equal pairs and counting each product once we get $\gg 2^n/n^2$ inputs per length. Distinct smaller lengths give disjoint families. The resulting density is $\gg 1/n$. Restricting to just the one balanced length instead gives only $\Theta(1/n^2)$; the distinction matters in Section 5.

**Prior bounds.** Beame, Saks, Sun and Vee [2, Corollary 6.7] proved the rate in (1), with log size as the space measure, for a Boolean quadratic form built from a Hankel matrix. Their extraction of embedded rectangles is also the computational ingredient here. The arithmetic argument in [3] gives $\Omega(n\sqrt{L/\log L})$ for deterministic programs even with just the balanced length required. It exploits the fact that every accepted input avoids small primes. A deterministic program obtained by fixing the coins of a randomized one need not have this property. The Selberg weight in [4] addresses the error issue for a fixed partition of all digits. Here a single estimate must work with two much smaller sets of digits, chosen after the other values are known.

## 2. A test supported on the correct side of the promise

Throughout the proof let $k\ge8$ be an integer time parameter, and set

$$
 q=2^{-50}k^{-4},\quad s_0=m q^{2k^2}/2,\quad
 h=\lceil128\log(2e q^{-2k^2})\rceil,\quad d=\lfloor m/(16h)\rfloor.
$$

Here $e$ is the base of natural logarithms. We work with $m\ge q^{-8192k^2}$ and sufficiently large $m$. Put $P=2^d$, $R=\lfloor P^{1/(64h)}\rfloor$, let $\mathcal P$ be the primes in $(P/2,P]$ and $J=|\mathcal P|\gg P/d$. In particular $R<P/2$ and $P\le B$. Define

$$
 K(N)=\frac1J\sum_{p\in\mathcal P}(p\mathbf1_{p\mid N}-1).
$$

On $I_n\setminus D$ this is $-1$. To reduce its absolute mass we use an upper-bound sieve [5]. In the next definitions, the indices $a,b,r$ range over odd positive integers at most $R$. Put

$$
 G=\sum_r\frac{\mu(r)^2}{\varphi(r)},\qquad
 \lambda_a=\frac aG\sum_{a\mid r}\frac{\mu(r/a)\mu(r)}{\varphi(r)},\qquad
 W(N)=\left(\sum_{a\mid N}\lambda_a\right)^2,\qquad Z=WK.
$$

Here $\mu$ and $\varphi$ are the Möbius and Euler functions. Keeping only odd moduli is useful for the digit estimates below. We have $\lambda_1=1$ and $\lambda_a=0$ unless $a$ is squarefree. Writing $r=au$ gives $|\lambda_a|\le a/\varphi(a)\le a$. We also use the uniform bound $a/\varphi(a)=O(\log R)$ from Mertens' product estimate [1]. Grouping the reciprocals of odd integers at most $R$ by their radical gives $G\gg\log R$: for fixed squarefree odd $r$ the sum over all integers of radical $r$ is $1/\varphi(r)$.

**Lemma 2.** We have $Z=-1$ on $I_n\setminus D$, $Z_+=\max(Z,0)$ vanishes off $D$, and $\mathbb E Z_+\ll h^2/m$.

**Proof.** The sign assertions follow from $W\ge0$ and $W=1$ off $D$. By inversion on multiples, $\sum_{r\mid a}\lambda_a/a=\mu(r)/(G\varphi(r))$. Use $\gcd(a,b)=\sum_{r\mid a,\,r\mid b}\varphi(r)$ to obtain

$$
 \sum_{a,b}\frac{\lambda_a\lambda_b}{\operatorname{lcm}(a,b)}
 =\sum_r\varphi(r)\left(\sum_{r\mid a}\lambda_a/a\right)^2=1/G.
$$

Since $Z_+\le W(K+1)$, count the multiples of $p\operatorname{lcm}(a,b)$ in $I_n$. The prime $p$ is coprime to $ab$, so each count after multiplication by $p/2^m$ is $1/\operatorname{lcm}(a,b)+O(P2^{-m})$. As $\sum_a|\lambda_a|\le R^2$, the expectation is bounded by $1/G+O(PR^4 2^{-m})\ll h^2/m$. $\square$

## 3. A simultaneous estimate for adaptive restrictions

For two disjoint sets $A_1,A_2$ of the $m$ positions let $s=\min_i|A_i|$ and let $F$ be the remaining positions. Fixing their digits to $z$ gives the matrix $Z_z$ with rows and columns indexed by the two free assignments. Put $L_z=2^{-(|A_1|+|A_2|)/2}\|Z_z\|_{\rm op}$. We consider

$$
 s\ge s_0,\qquad \max_i|A_i|\le \min(3s,3mq^2/2). \tag{2}
$$

**Lemma 3.** Except on a set of full inputs of density $2^{-\Omega(hs_0)}$, every pair in (2) simultaneously satisfies $L_{N|_F}\le 2^{-s/64}$.

**Proof.** Write $e(t)=\exp(2\pi\mathrm i t)$ and $g_U(t)=\prod_{j\in U}|\cos(\pi 2^jt)|$. For fixed sets we prove

$$
 \mathbb E_z L_z^{4h}\le
 2^{O(h\log m)}\left(P^{-3/4}2^{2s}+
 2^{2s+O(2^{8h}\log m)}(2^s/P+2^{-hs/8})\right). \tag{3}
$$

**Frequency expansion.** Each term of $K$ has frequencies $u/p$, $1\le u<p$, with coefficient $1/J$. In $W$ each pair $a,b$ has frequencies $v/l$ for $0\le v<l=\operatorname{lcm}(a,b)$, with coefficient $\lambda_a\lambda_b/l$. We call these the large and small frequencies, respectively, referring to their denominators. The leading bit contributes only phases of modulus one.

Normalize the matrix by $2^{-(|A_1|+|A_2|)/2}$. The trace of the square of its Gram matrix dominates $L_z^4$. Since the entries are real, this trace is the expectation of the product of the four entries on two independent rows and two independent columns of the original matrix. Take $h$ independent copies sharing the fixed digits. Expanding and taking absolute values after averaging leaves $4h$ large frequencies $\alpha_i$ and $4h$ small frequencies $\beta_i$, one of each at each corner. Put $\Delta=\sum_i\alpha_i$ and $\beta=\sum_i\beta_i$ modulo one. The fixed positions give $g_F(\Delta+\beta)$. Each pair of corners $i,j$ sharing a row or column gives

$$
 g_{A_t}(\alpha_i+\alpha_j+\beta_i+\beta_j)
$$

for the corresponding side $t$. All these factors are at most one. We retain the two types of factors separately, following the unweighted argument of [3].

**Two-window estimate.** For distinct rationals $v$ modulo one with odd denominators at most $P^{4h}$ and any common shift $w$,

$$
 \sum_v g_F(v+w)\ll 2^{(|A_1|+|A_2|)/2}\le 2^{2s}. \tag{4}
$$

Indeed use two disjoint consecutive windows of $8hd$ positions each. After multiplying by the power of two at a window's start, the sample points remain $P^{-8h}$-separated, since differences of the unshifted fractions have odd denominators at most $P^{8h}$. In a window with $f$ fixed positions the product is the absolute value of a normalized sum on $2^f$ distinct integers below $P^{8h}$. The additive large sieve [6] bounds its sum of squares by $O(P^{8h}2^{-f})$. Cauchy–Schwarz across the two windows proves (4). Missing digits outside them can only decrease the product.

**Nonzero large sum.** Fix all the small labels. For given $\Delta\ne0$, group the $4h$ large labels by equality of their prime denominators. If there are $j$ groups, their numerator sums are prescribed modulo the respective primes by clearing denominators. This gives at most $P^{4h-j}$ numerator choices. At least one prime divides the reduced denominator of $\Delta$, leaving at most $(4h)^2P^{j-1}$ choices for the primes. Including the groupings and dividing by $J^{4h}$ costs at most $2^{O(h\log m)}/P$ per value. Sum over $\Delta$ using (4) with $w=\beta$. The absolute coefficient sum of all the small labels is at most $R^{16h}\le P^{1/4}$. This gives the first term of (3).

**Zero large sum.** Here each prime group has at least two positions. Choose $s$ digits on each side. For either chosen set $U$ let $C_p(U)$ be the probability that two independent uniform digit sums on $U$ coincide modulo $p$. Distinct sums differ by a nonzero integer of magnitude below $2^m$. Counting its prime divisors gives

$$
 \sum_{p\in\mathcal P}(C_p(U)-2^{-s})\le m/(d-1).
$$

Hence $O(m2^s)$ primes fail $C_p(U)\le2^{1-s}$ on one or both sides. A tuple involving any such prime contributes to a normalized count of at most $2^{O(h\log m)}2^s/P$, by fixing one exceptional prime in the grouping count.

For the other tuples choose one pivot corner per prime group. Its numerator is forced by the others. There is a choice with at least $h/4$ disjoint edges of the four-cycles having both ends nonpivots. In fact in each cycle at most two edges can themselves be groups of size two. On every other edge, independently choosing a uniform pivot per group leaves both ends free with probability at least $1/4$, including for ends in the same group of size at least three. The expected number of free edges is at least $h/2$. Choose the better of the two alternating matchings in each cycle.

Retain just these disjoint edge factors. Drop the condition that the forced pivot numerators are nonzero. The other numerators now vary independently. Orthogonality and Cauchy–Schwarz give, uniformly in any shift $w$,

$$
 \frac1{p-1}\sum_{u=1}^{p-1}g_U(u/p+w)
 \le \sqrt{\frac p{p-1} C_p(U)}\le 2^{1-s/2}.
$$

Indeed, adding the zero numerator in the squared sum leaves only pairs of digit sums equal modulo $p$, with phases bounded by one. Each retained edge therefore saves this factor, uniformly in the small labels. Including the prime choices, the normalized large-label count for $\Delta=0$ is bounded by $2^{O(h\log m)}(2^s/P+2^{-hs/8})$ before summing the small labels with $g_F(\beta)$.

**Why the sieve weight does not exhaust the saving.** A bound by $R^{16h}$ here would be too large. Instead fix the total small frequency $\beta$. For fixed $8h$ moduli $a_1,\ldots,a_{8h}$, put $l_i=\operatorname{lcm}(a_{2i-1},a_{2i})$ and $M=\operatorname{lcm}_i l_i$. The sum map from the product of cyclic groups of orders $l_i$ onto the fractions of denominator dividing $M$ is surjective: the generators $M/l_i$ together have gcd one. Thus at most $\prod_i l_i/M$ numerator tuples give this sum. The absolute coefficient mass at $\beta$ is consequently bounded by

$$
 (C\log R)^{8h}\sum_{a_1,\ldots,a_{8h}}\frac1M
 \le (C\log R)^{8h}\prod_{p\le R}\left(1+\frac{2^{8h}-1}{p}\right)
 \le 2^{O(h\log m+2^{8h}\log m)}. \tag{5}
$$

The sum is over squarefree moduli; for each prime choose a nonempty subset of the $8h$ slots or omit it. The final inequality uses Mertens' reciprocal-prime estimate. Every $\beta$ has odd denominator at most $R^{8h}\le P^{4h}$, so (4) applies once more. This proves (3).

**Simultaneous conclusion.** Our parameters give $2^{8h}\le m^{1/3}$, $s_0\ge m^{0.99}$ and $h^2s\le m/1024$ for large $m$. For example, the last inequality follows by substituting $h\le 130\log(2e q^{-2k^2})$ and $s\le3mq^2/2$. Thus $d\ge 32hs$ and $2^{8h}\log m=o(s_0)$. Markov's inequality applied to (3) at $2^{-s/64}$ gives exceptional probability at most $2^{-hs/20}$. For each pair of sizes there are at most $(em/s)^{4s}\le2^{hs/32}$ choices of positions. Taking the union over these and the at most $(m+1)^2$ size pairs proves the lemma. For each fixed choice, the fraction of full inputs with an exceptional restriction equals the fraction of exceptional fixed assignments. $\square$

## 4. Charging errors on accepted rectangles

An embedded rectangle fixes the digits in $F$ and takes a Cartesian product of two sets of assignments on $A_1,A_2$. Its leg densities are the fractions of possible assignments used on each side. We use the following consequence of [2, Lemmas 2.2 and 4.12], in the parameter form of [3, Lemma 2]. Put $r=\lceil100k^2 q^{-2k^2}\rceil$. For a deterministic program of length at most $(k-2)m$, width at most $2^S$, and **any subset** of its accepted inputs of cube density $\sigma>0$, there is a collection of accepted rectangles covering at least half that subset. Each input lies in at most $2k$ rectangles, their sizes of free position sets satisfy (2), and each leg density is at least

$$
 \frac{\sigma\,2^{-Sr-s/512}}{16k^2}.
$$

The subset provision follows by applying [2, Lemma 4.12] to the selected inputs in each access class of each forest, with additive loss parameter $\sigma 2^{-Sr}/(16k)$. For fixed class and forest the rectangles partition the accepted inputs, and the forests have disjoint accepting sets. Thus the multiplicity bound holds on all inputs, not only those selected.

**Lemma 4.** Suppose $Sr+\log(128k^2/\rho)\le s_0/256$, $\rho\ge c/m$, and a randomized program of length at most $(k-2)m$ and width at most $2^S$ has pointwise error at most $\epsilon$. Then

$$
 \left(\frac{1-\epsilon}{2}-\frac18\right)\rho
 \le 2k\left(\epsilon\,\mathbb E Z_+ + 2^{-s_0/128}\right). \tag{6}
$$

**Proof.** For each fixed coin string let $\sigma$ be the density of accepted members of $Y$. If $\sigma<\rho/8$, use the empty collection. Otherwise apply the preceding extraction to these members. Each leg density is at least $2^{-s/128}$. Discard rectangles with exceptional fixed digits as in Lemma 3. Every input of a discarded rectangle is exceptional for that particular pair of free sets. This loses at most $\rho/8$ of full cube mass for large $m$, regardless of the choices made by the program. In either case the retained union contains a fraction of the full cube in $Y$ of at least $\sigma/2-\rho/8$.

In a retained rectangle $Q$ of relative density $u$ on its free digits, the operator bound gives $|\sum_{N\in Q} Z(N)|\le 2^{-s/64}|Q|/\sqrt u\le 2^{-s_0/128}|Q|$. Since $\mathbf1_Y\le Z_+-Z$ pointwise, we obtain

$$
 |Y\cap Q|\le\sum_{N\in Q}Z_+(N)+2^{-s_0/128}|Q|.
$$

Sum over the retained collection. The first term charges only accepted inputs in $D$, each at most $2k$ times. The total rectangle size is at most $2k\cdot2^m$. Average over coins: every input where $Z_+>0$ is accepted with probability at most $\epsilon$, and each member of $Y$ with probability at least $1-\epsilon$. This proves (6). In particular no correctness assumption has been made about gap inputs. $\square$

## 5. Amplification and limits

**Proof of Theorem 1.** Let $L=\log(m/S)$ tend to infinity. Choose $k=\lfloor c_0\sqrt{L/\log L}\rfloor$ with $c_0>0$ sufficiently small. Then $k\ge8$ eventually. Since $\log(1/q)=50+4\log k$, we may ensure $8192 k^2\log(1/q)\le L/2$. In particular $m\ge q^{-8192k^2}$. Repeat independently and take majority to bring the error below $k^{-8}$ using $O(\log k)$ copies [7]. A running tally increases log width to $S'=S+O(\log\log k)$. The additional bound on $k$ gives

$$
 S'r/s_0=O\left((S'/m)k^2 q^{-4k^2}\right)=o(1),
$$

and $\log(128k^2/\rho)=o(s_0)$. If the amplified length were at most $(k-2)m$, (6) would bound a quantity $\gg_c 1/m$ by $O(k^{-7}h^2/m)+o(1/m)=o(1/m)$, since $h=O(k^2\log k)$. Thus $T=\Omega(mk/\log k)$, proving (1). $\square$

The argument also works for $\rho\ge c/(m k^a)$ with any fixed $a\ge0$, by reducing the error to $k^{-8-a}$. For example, the allowed smaller-factor lengths may fill a fraction $\gg k^{-a}$ of the interval in Section 1. This still does not reach a single balanced length. At density $\Theta(m^{-2})$, (6) with Lemma 2 would require error of order at most $1/(mkh^2)$ to give the same contradiction. A logarithmic number of repetitions in $m$ defeats this time bound. This is a cost of the proof, not an upper bound for programs on the narrower promise.

## 6. Finite lemmas in Lean

`RandomizedDivisorBounds.lean` checks the finite weighted-rectangle argument of Section 4. It derives the error charge from the per-rectangle signed bound, the coverage and overlap inequalities, and pointwise correctness on the required inputs. It allows a different collection for every seed. For (5) it proves the fiber count given surjectivity of the sum map, and the Euler product bound for the squarefree incidence patterns. It also proves a finite moment-to-exceptional-set estimate for simultaneous choices of free positions.

## References

1. G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008.
2. P. Beame, M. Saks, X. Sun and E. Vee, [*Time-Space Trade-Off Lower Bounds for Randomized Computation of Decision Problems*](https://homes.cs.washington.edu/~beame/papers/randomts.pdf), Journal of the ACM 50 (2003), 154–195, Lemmas 2.2 and 4.12, Corollary 6.7.
3. *Exponential size for linear-time adaptive branching programs testing bounded divisibility or primality*, companion manuscript, `../adaptive-divisor-bounds/paper.pdf`, Lemma 2.
4. *Near-quadratic formula size and exponential approximate rank for bounded divisibility*, companion manuscript, `../divisor-profiles/paper.pdf`, Sections 4–5.
5. T. Tao, [*Some sieve theory*](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/), 254A, Notes 4, 2015.
6. H. L. Montgomery and R. C. Vaughan, [*The Large Sieve*](https://doi.org/10.1112/S0025579300004708), Mathematika 20 (1973), 119–134.
7. W. Hoeffding, [*Probability Inequalities for Sums of Bounded Random Variables*](https://doi.org/10.1080/01621459.1963.10500830), Journal of the American Statistical Association 58 (1963), 13–30.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
