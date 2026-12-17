# Near-quadratic formula size and exponential approximate rank for bounded divisibility

[PDF](paper.pdf) · [LaTeX](main.tex) · [DivisorProfiles.lean](DivisorProfiles.lean)

## Abstract

On $n$-bit integers, deciding whether some divisor lies in $[2,2^{\lfloor n/6\rfloor}]$ requires $\Omega(n^2/\log n)$ leaves in Boolean formulas over arbitrary binary gates and $\Omega(n^2/\log^2 n)$ nodes in deterministic branching programs. The bounds persist under a promise separating products of two balanced primes from integers with a prime divisor at most $n^5$. They reach the respective ceilings of the Nečiporuk method, previously attained by indirect storage access and element distinctness. For the total bounded-divisor predicate and for primality, real approximate rank is $2^{\Omega(n)}$ and bounded-error public-coin communication costs $\Omega(n)$ bits across every balanced partition of the binary digits.

Elsholtz bounded the number of translates below $X$ making at least $(\log X)^6$ prescribed offsets simultaneously prime by $O_\epsilon(X^{9/14+\epsilon})$. We count profiles without requiring simultaneous primality, even allowing a fixed fraction of erroneous acceptances. For approximate rank we use a signed divisibility test, a bound on pairs of paths through complementary sets of digits, and a Selberg sieve weight.

## 1. Two different measures of dependence on the bits

For $2^{n-1}\le N<2^n$ let $D_B(N)$ indicate that $N$ has a divisor $d$ with $2\le d\le B$. It is convenient to let acceptance mean $D_B(N)=0$. Either convention gives the same formula and branching-program bounds. The threshold is fixed for each length. We work with ordinary binary digits, without any advice about divisors. All logarithms are binary except $\ln$.

**Prior bounds.** The Nechiporuk bounds for indirect storage access and element distinctness, and the limitations of the method, are discussed by Beame, Grosshans, McKenzie and Segoufin [1, §§7–8]. Schlage-Puchta [2, Theorem 1.1] obtains alternating state complexity at least $2^{s/2-o(s)}$ for the primes, counting the profiles that can follow a prefix of length $s$ in least-significant-digit order. That argument uses an estimate of Elsholtz for simultaneous primality. We do not require primality of any entry in a profile. A set of accepted offsets rules out residue classes for the base of the block. We use the large sieve [3] to count how many bases remain. Unlike the companion estimates for predicting factor bits [4], this is a single-output problem.

Elsholtz [8, Theorem 1] gives an earlier route to the exact primality example: the case $r=6$ proved there bounds the multiplicity of a dense prime profile by $O_\epsilon(X^{9/14+\epsilon})$ for $X=2^n$. Use the actual offsets $2^j x$ and shift the base down by one to keep offsets positive. Thus many restrictions of primality already follow from prime-tuple bounds. Here a row may accept composites without any large-prime certification, and Section 3 allows errors even at the forbidden small primes.

**Two distinctions.** We count subfunctions for many small blocks separately, not merely for a single prefix. For the rank bound the two input parts are instead linear in $n$, and we allow arbitrary real entries within an absolute error tolerance. Neither result rules out polynomial time. Indeed both arguments apply also to primality, which belongs to deterministic polynomial time [5].

## 2. Many different restrictions in every short block

A block consists of $k$ consecutive positions not including the leading one. Put $M=2^k$. If the first position of the block has weight $2^j$, each fixing of the outside bits gives the row $N=C+2^j x$, $0\le x<M$, where $C$ has zeros in the block. A profile is the set $A$ of accepted offsets in that row.

**Theorem 1.** Fix $D\ge5$ and $c>0$. Suppose a Boolean function accepts at least $c2^n/n^2$ integers of length $n$ and rejects every integer of that length divisible by a prime in $[n^D/2,n^D]$. For $k=\lceil(2D+1)\log n\rceil$, every such block has at least $2^{(1-2/D-o(1))n}$ different profiles. In particular, formula size is $\Omega(n^2/\log n)$ and deterministic branching-program size is $\Omega(n^2/\log^2 n)$.

**Proof.** Write $Q=n^D$. Call a row dense if its size $L=|A|$ is at least $cM/(2n^2)$. The sparse rows account for at most $c2^n/(2n^2)$ acceptances. There are thus at least $c2^n/(2Mn^2)$ dense rows.

Fix one dense profile. For prime $p$ let $L_p(a)$ count the offsets in $A$ congruent to $a$ modulo $p$, and let $u_p$ be the fraction of unoccupied classes. Parseval and the large sieve give

$$
 L^2\sum_{Q/2\le p\le Q}u_p
 \le \sum_{Q/2\le p\le Q} p\sum_{a\bmod p}(L_p(a)-L/p)^2
 \le (M+Q^2)L. \tag{1}
$$

Indeed, each missing class contributes $L^2/p$ after multiplication by $p$. The middle sum is the sum of squared exponential sums at the nonzero fractions $a/p$, which are distinct and $Q^{-2}$-separated modulo one. Thus $\sum_p u_p=O_c(n^2)$. By the prime number theorem [6], all but a vanishing fraction of the primes in this range satisfy

$$
u_p\le n^{2-D}(\log n)^2.
$$

Choose $s=\lfloor n/\log Q\rfloor$ such primes, depending on $A$ but not on the base, with product $P\le2^n$. For each one, $-C2^{-j}\bmod p$ must be a missing class: otherwise an accepted input has a forbidden divisor. Multiplication by $2^j$ is invertible since the primes are odd. By the Chinese remainder theorem the number of possible bases, even ignoring their prescribed zero digits, is at most

$$
 \left\lceil 2^n/P\right\rceil P\prod_{p\mid P}u_p
 \le 2^{n+1}\big(n^{2-D}(\log n)^2\big)^s
 =2^{(2/D+o(1))n}. \tag{2}
$$

Divide the dense row count by (2). For completeness, if a block occurs on $a$ leaves of a fixed binary formula, the number of restrictions to that block is at most $2^{O(a+1)}$. Keep the tree connecting these leaves to the root; along each path between branch points all side subtrees become constants and the path induces one of four unary functions. There are $O(a+1)$ paths and the surviving variable labels are fixed. In a deterministic acyclic branching program with $a$ nodes querying the block, bypass all other nodes after restriction. Each of the $2a$ edges and the entry point now chooses among at most $a+2$ destinations. This gives at most $(a+2)^{2a+1}$ restrictions. Hence each block charges $\Omega(n)$ formula leaves or $\Omega(n/\log n)$ program nodes. Add over $\lfloor(n-1)/k\rfloor$ disjoint blocks. $\square$

**Applications.** For $D=5$ the hypotheses hold for $1-D_B$ whenever $n^5\le B<2^{\lceil n/2\rceil-1}$. In fact it suffices to accept the $n$-bit products of two distinct $\lceil n/2\rceil$-bit primes and reject integers with a prime factor at most $n^5$, with arbitrary answers elsewhere. The promised products number $\gg 2^n/n^2$: for $m=\lceil n/2\rceil$ take both primes in $2^m(3/4,1)$ for even $n$ and $2^m(1/2,2/3)$ for odd $n$, then use unique factorization.

## 3. Allowing false positives

Let $D\ge5$ be fixed, $H=\ln(D/4)$ and $\mathcal P$ the primes in $[n^4,n^D]$. An error here means that an accepted input has a divisor in $\mathcal P$. The error rate is measured among accepted inputs, not among all inputs.

**Theorem 2.** Suppose the number of acceptances is at least $c2^n/n^2$ and the error rate is at most a fixed $\rho<H/(1+H)$. Then every block of $k=\lceil(4D+1)\log n\rceil$ positions excluding the leading bit has $2^{\Omega_{c,D,\rho}(n)}$ profiles. The size bounds of Theorem 1 follow.

**Proof.** Fix a profile $A$ of size $L\ge c'M/n^2$ for a fixed $c'>0$. We show that outside at most $2^{n-\Omega(n)}$ bases the fraction of its offsets producing an error is at least $H/(1+H)-o(1)$. Constants are uniform over the block position and the choice of $A$.

For distinct primes let $L_{pq}(a,b)$ count offsets satisfying both residues. Define

$$
 E_{pq}(a,b)=L_{pq}(a,b)-L_p(a)/q-L_q(b)/p+L/(pq).
$$

The two subtractions and the correction remove exactly the frequencies in which one or both characters are trivial. The remaining frequencies have reduced denominator $pq$. Applying the large sieve once, to distinct reduced fractions of denominator at most $n^{2D}$, gives

$$
 \sum_p p\sum_a(L_p(a)-L/p)^2+
 \sum_{p<q}pq\sum_{a,b}E_{pq}(a,b)^2\le(M+n^{4D})L. \tag{3}
$$

Set $\epsilon=1/\log n$. Call a residue or a pair bad if the corresponding absolute deviation in (3) exceeds $\epsilon L/p$ or $\epsilon L/(pq)$, respectively. If $\beta_p,\beta_{pq}$ denote the fractions of bad residues, (3) implies

$$
 \sum_p\beta_p+\sum_{p<q}\beta_{pq}=O_{c'}(n^2\log^2 n).
$$

Give each prime weight $w_p=p^{-1}/\sum_{q\in\mathcal P}q^{-1}$. The denominator is $H+o(1)$ by Mertens' theorem [6]. Since $\max w_p=O_D(n^{-4})$, the expected bad fraction for one sampled prime is $O(n^{-2}\log^2 n)$, and for an ordered independent pair it is $O(n^{-6}\log^2 n)$, taking a repeated prime to contribute zero.

For a given $C$ the tested residues are $-C2^{-j}$ modulo the sampled primes. Except on an exponentially small fraction of bases, the weight of bad singles is at most $1/\log n$ and that of bad pairs at most $n^{-3}$. To see this, in either experiment denote the indicated cutoff by $\tau$ and take $t=\lfloor n/(2D\log n)\rfloor$ independent draws. If the bad weight exceeds $\tau$, the probability all draws are bad and involve disjoint primes is at least $(\tau/2)^t$. Excluding primes from earlier draws costs at most $4t\max w_p=o(n^{-3})$ per draw. Conversely, for any disjoint sequence the product of all moduli is at most $2^n$. Counting bases by the Chinese remainder theorem as in (2) bounds the probability by twice the product of the bad fractions. Averaging the draws gives an exceptional proportion at most $2(2\mathbb E\beta/\tau)^t=2^{-\Omega(n)}$.

For a nonexceptional base discard the bad single primes. Let $Z$ count the remaining prime hits of a uniform offset in $A$. Then $\mathbb EZ=H+o(1)$. A good pair has joint probability at most $(1+3\epsilon)/(pq)$. For a bad pair the trivial bound $\lceil M/(pq)\rceil/L=O_{c'}(n^2/(pq))$ suffices; their total contribution is $O(1/n)$. Thus $\mathbb E Z^2\le H+H^2+o(1)$. Cauchy–Schwarz gives $\Pr[Z>0]\ge H/(1+H)-o(1)$.

Finally fix $\rho'$ strictly between $\rho$ and $H/(1+H)$. At least a $1-\rho/\rho'$ fraction of all acceptances lie in rows of error rate at most $\rho'$. Choose $c'>0$ small enough that sparse rows remove at most half this mass. Each remaining profile occurs at exponentially few bases relative to $2^n$, proving the assertion by division as in Theorem 1. $\square$

## 4. Exponential approximate rank at contiguous cuts

The next result uses the total predicate. For $n/3\le r\le 2n/3$ use rows $2^{n-r-1}\le x<2^{n-r}$ and columns $0\le y<2^r$, so $N=2^r x+y$. Let $X=2^{n-1}$ be the number of entries. The approximate rank of a Boolean matrix is the least real rank of an entrywise approximation with absolute error at most $1/3$.

**Theorem 3.** For $B=2^{\lfloor n/6\rfloor}$ the approximate rank of the matrix of $D_B$ at every such cut is $2^{\Omega(n)}$.

**Proof.** Let $P=2^{\lfloor n/12\rfloor}$, $R=2^{\lfloor n/192\rfloor}$ and $J$ be the number of primes in $(P/2,P]$. Define the centered matrix

$$
 K(N)=J^{-1}\sum_{P/2<p\le P}(p\,\mathbf 1_{p\mid N}-1).
$$

For any real vectors $u,v$, expand each summand in nontrivial additive characters. The two sets of frequencies are $2^r a/p$ and $a/p$ modulo one, $1\le a<p$. Each set is $P^{-2}$-separated since the primes are odd. Cauchy–Schwarz over the frequency pairs and the large sieve on the two intervals give

$$
 |u^\top K v|\le J^{-1}\sqrt{(2^{n-r-1}+P^2)(2^r+P^2)}\,\|u\|_2\|v\|_2.
$$

Thus $\|K\|_{\rm op}\ll\sqrt X/J$. To retain constant relative mass on the rough inputs we use a Selberg square [7]. Put $G=\sum_{q\le R}\mu(q)^2/\varphi(q)$ and

$$
 \lambda_d=\frac dG\sum_{q\le R:\,d\mid q}\frac{\mu(q/d)\mu(q)}{\varphi(q)},
 \qquad W(N)=\left(\sum_{d\le R:\,d\mid N}\lambda_d\right)^2.
$$

Here $\mu$ is the Möbius function and $\varphi$ Euler's totient. We have $\lambda_1=1$ and $|\lambda_d|\le d$. Also $G\gg\log R$ by the positive density of squarefree integers and partial summation. Inverting the finite sum over multiples gives $\sum_{d\le R:q\mid d}\lambda_d/d=\mu(q)/(G\varphi(q))$. Since $\gcd(d,e)=\sum_{q\mid d,\,q\mid e}\varphi(q)$,

$$
 \sum_{N}W(N)=X\sum_{d,e\le R}\frac{\lambda_d\lambda_e}{\operatorname{lcm}(d,e)}+O(R^4)
 =X/G+O(R^4)\ll X/n. \tag{4}
$$

Write $Z=W K$ for the entrywise product. Each indicator of divisibility by $\operatorname{lcm}(d,e)$ is an average of additive characters. Multiplying $K$ entrywise by a character of $N$ multiplies its rows and columns by unit complex phases, preserving operator norm. The triangle inequality therefore yields

$$
 \|Z\|_{\rm op}\le \left(\sum_{d\le R}|\lambda_d|\right)^2\|K\|_{\rm op}
 \ll R^4\sqrt X/J. \tag{5}
$$

Testing against all-ones vectors gives $|\sum_N Z(N)|\ll R^4 X/J=o(X/n)$. Since $K\ge-1$ and $W\ge0$, (4) implies $\sum_N |Z(N)|\ll X/n$.

Let $F=1-D_B$. On its support $K=-1$ and $W=1$, and this support includes all $n$-bit primes. Thus $|\langle Z,F\rangle|\gg X/n$ by the prime number theorem. Any real matrix $A$ within a sufficiently small constant error of $F$ satisfies the same bound. By singular-value duality and (5),

$$
 X/n\ll |\langle Z,A\rangle|\le \|Z\|_{\rm op}\sqrt{\operatorname{rank} A}\,\|A\|_F
 \ll R^4 X\sqrt{\operatorname{rank} A}/J.
$$

As $J\gg P/n$, the required rank is exponential. To pass from error $1/3$ for $D_B$, first subtract the approximation from the all-ones matrix. Rescale the entry interval $[-1/3,4/3]$ affinely to $[0,1]$, leaving the two classes in $[0,2/5]$ and $[3/5,1]$. The probability of a majority of a fixed odd number of independent Bernoulli trials is a polynomial taking these intervals within the required constant error of zero and one. Applying a fixed degree $h$ polynomial entrywise to a rank-$a$ matrix gives rank at most $\sum_{i=0}^h a^i$ by expanding products of rank-one summands. This preserves an exponential lower bound. $\square$

The proof does not use the small-divisor promise in Theorem 1. In particular, for the total predicate the comparison with primes in the last step cannot simply be used on a promise excluding primes. A contiguous matrix cut is not an arbitrary partition of the input wires of a circuit.

## 5. Arbitrary partitions of the digits

Now put $m=n-1$, fix the leading bit to one and assign the other positions to disjoint sets $S,T$ covering $[0,m)$. Each side has at least $\eta m$ positions for fixed $0<\eta<1/2$. Write $k=\lfloor m/12\rfloor$ and $P=2^k$, and use the same centered matrix $K$ as in Section 4 with these new parameters. The definition of $K$ does not depend on the partition, only its arrangement into a matrix does.

**Lemma 4 (complementary digits).** Uniformly over these partitions,
$$
2^{-m/2}\|K\|_{\rm op}\le P^{-c_\eta}
$$
for some $c_\eta>0$ and sufficiently large $n$.

**Proof.** Write $e(t)=\exp(2\pi i t)$ and let $\mathcal F$ consist of the frequencies $a/p$, $P/2<p\le P$ prime, $1\le a<p$. For $L=S,T$ put
$$
g_L(u)=\prod_{i\in L}|\cos(\pi 2^i u)|.
$$
Form matrices $U,V$ with unit-length columns indexed by $\alpha\in\mathcal F$. On the $S$ side the entries are the normalized characters $e(\alpha(2^m+\sum_{i\in S}2^i x_i))$, and on the $T$ side the normalized characters $e(-\alpha\sum_{i\in T}2^i y_i)$. Thus $2^{-m/2}K=UV^*/J$, and the entry magnitudes of $A=U^*U$ and $C=V^*V$ are $g_S(\alpha-\beta)$ and $g_T(\alpha-\beta)$. The nonzero spectra of products in opposite orders agree, so $\|UV^*\|_{\rm op}^2$ is the spectral radius of $AC$.

**Row sums.** Put $s_L=|L\cap[0,12k)|$ and $R_L=P^2 2^{-s_L/6}$. We have
$$
\sum_{\beta\in\mathcal F} g_L(\alpha-\beta)^{1/2}\ll R_L,\qquad R_SR_T=P^2. \tag{6}
$$
Divide the first $12k$ positions into six windows of $2k$ bits. If a window starting at $j$ contains $s$ positions of $L$, its cosine product is the modulus of a normalized sum on $2^s$ distinct integers below $P^2$ at frequency $2^j(\alpha-\beta)$. These sample points are $P^{-2}$-separated because multiplication by $2^j$ permutes the numerators at each odd prime. The large sieve bounds the sum of squares by $O(P^2 2^{-s})$. Apply Hölder with six exponents equal to six to the square roots of the six products; the third powers are at most the squares. Positions outside the windows can only lower the product.

Delete entries of magnitude below $P^{-\tau}$ from $A,C$, obtaining $A_0,C_0$, for a small fixed $\tau>0$. By (6) and symmetry the deleted matrices have operator norms $O(P^{-\tau/2}R_L)$, and the full and retained matrices have norms $O(R_L)$. Telescoping gives
$$
\|(AC)^2-(A_0C_0)^2\|_{\rm op}\ll P^{4-\tau/2}. \tag{7}
$$

**Two paths with common endpoints.** Bound the squared Frobenius norm of $(A_0C_0)^2$ by summing absolute products on the pairs of paths
$$
 a\xrightarrow{S} b\xrightarrow{T} c\xrightarrow{S} d\xrightarrow{T} e,
 \qquad a\xrightarrow{S} b'\xrightarrow{T} c'\xrightarrow{S} d'\xrightarrow{T} e.
$$
Here the letters are frequencies. For a retained edge of type $L$ with difference $u$, at most $\tau k/(-\log\cos(\pi/32))$ positions in $L$ have distance of $2^iu$ from an integer greater than $1/32$. Set
$$
 \Delta=-b+c-d+b'-c'+d'\pmod 1.
$$
The signed difference of the two sums of $S$-edge increments is $\Delta$, up to sign; the $T$-edges give the opposite value. Outside $O(\tau k)$ positions, $2^i\Delta$ therefore has distance at most $1/8$ from an integer. This uses both colors and does not require a run of consecutive digits of either color.

In particular the first $12k+1$ binary digits of the fractional part of $\Delta$ have $O(\tau k)$ transitions, using terminating expansions at dyadic rationals. There are at most $2\sum_{j\le O(\tau k)}\binom{12k}{j}$ such prefixes. Distinct values, each with denominator at most $P^6$, differ by at least $P^{-12}$. A prefix interval contains at most one value. By the binomial entropy bound choose $\tau$ small enough that at most $P^{1/2}$ values occur.

For fixed internal labels sum over $a,e$ by retaining just one incident weight at each endpoint and applying (6). This costs $O(P^2)$. We next bound the weighted internal count.

**Nonzero difference.** Group the six internal positions by their prime denominators. For a fixed grouping, fixed denominators and fixed $\Delta$, the signed numerator sum in each group is prescribed modulo its prime: multiply by the product of the distinct denominators and reduce modulo that prime. A group of size $h$ thus has at most $P^{h-1}$ numerator choices. Each group costs at most $P$ prime choices, but at least one prime must divide the reduced denominator of the nonzero $\Delta$. This saves a factor of $P$ up to a constant, since the denominator has at most six prime factors. With only constantly many groupings, the count is $O(P^5)$ per value, or $O(P^{11/2})$ in total.

**Zero difference.** Every group has size at least two. Choose a partner of $c$ in its group and a neighbor $v$ of $c$ among $b,d$ other than the partner. Keep the weight $g_L(c-v)$ of this edge. Fix all numerators except $c$ and its partner in this group, and satisfy every other group's congruence by choosing all but one numerator freely. Now $v$ is fixed and the partner is determined by $c$.

Among the first twelve windows of length $k$, one contains $s\ge\eta k/2$ positions of $L$ for large $k$. The corresponding normalized exponential sum uses $2^s$ distinct integers below $P$. At most two occupy any residue class modulo the prime $p>P/2$ of $c$. Orthogonality over the numerators modulo $p$, followed by Cauchy–Schwarz, gives
$$
 \sum_{a=1}^{p-1}g_L(a/p-v)\le \sqrt{2}\,p\,2^{-s/2}\ll P^{1-\eta/4}.
$$
Indeed the phase shift by $v$ has modulus one in each coefficient and the window multiplier is invertible modulo $p$. This saves $P^{\eta/4}$ against the bound $O(P^6)$ including the prime choices.

Combining the cases gives
$$
 \|(A_0C_0)^2\|_F^2\ll P^2(P^{11/2}+P^{6-\eta/4}).
$$
Together with (7) this bounds $\|(AC)^2\|_{\rm op}$ by $O(P^{4-\kappa})$ for some $\kappa>0$. Take fourth roots and use $J\gg P/\log P$ to conclude. $\square$

**Theorem 5.** For every fixed $\epsilon<1/2$ with $\epsilon\ge0$, every balanced partition as above has real $\epsilon$-approximate rank $2^{\Omega_\eta(n)}$ and public-coin communication complexity $\Omega_\eta(n)$ at error $\epsilon$ for both $D_B$ and primality. The implied constants may also depend on $\epsilon$.

**Proof.** Repeat (4) and (5) with $R=\lfloor P^\delta\rfloor$ and $0<4\delta<c_\eta$. Divisibility characters still factor across the partition, so $2^{-m/2}\|Z\|_{\rm op}=2^{-\Omega_\eta(n)}$. Both primality and $1-D_B$ are supported where $W=1$ and $K=-1$, and both have mean at least a constant times $1/n$. The correlation and rank bounds of Section 4 follow unchanged. For error $\epsilon<1/2$ the rescaling from $[-\epsilon,1+\epsilon]$ to $[0,1]$ still leaves a constant gap around $1/2$.

For communication, first amplify by a constant number of independent repetitions to the required small error. For fixed coins a protocol using $a$ bits partitions the inputs into at most $2^{a+1}$ monochromatic rectangles, allowing one final output bit. Its acceptance matrix therefore has rank at most $2^{a+1}$. Apply the correlation upper bound to each such matrix before averaging over coins. The average acceptance matrix has correlation of magnitude $\gg X/n$, so $a=\Omega_\eta(n)$. No rank bound on the average is needed. $\square$

**A consequence for varying partitions.** For either primality or $1-D_B$, every all-one rectangle of density $u$ in a balanced partition has $K=-1$ throughout. Testing Lemma 4 on the two indicator vectors gives $u\le P^{-c_\eta}\sqrt u$. Even when each rectangle chooses its own balanced partition, covering the accepting inputs requires exponentially many rectangles. This is the multipartition measure of Ďuriš et al. [9]; in particular it yields exponential size for nondeterministic syntactic read-once branching programs for these two functions. To see the transfer, pad paths to test all variables. At each vertex take the union of the sets of variables tested on paths leading to it. On an incoming edge insert dummy queries for the variables missing from this union after that edge. No inserted variable is tested below the vertex by syntactic read-once. Include a common accepting sink with target set all variables. This costs at most a polynomial factor. At each vertex halfway through the tests, acceptance through that vertex is a rectangle between the already tested set and its complement, because any prefix and suffix there can be concatenated. These rectangles cover the accepting inputs. This last argument is one-sided; it does not give the same nondeterministic bound for the complement.

## 6. Finite lemmas in Lean

The Lean 4 file `DivisorProfiles.lean` proves the finite missing-class contribution in (1), the exclusion of a residue by an accepted offset, the finite Chinese remainder bound in (2), and the passage from bounded profile multiplicity to a lower bound on the number of different profiles.

## References

1. P. Beame, N. Grosshans, P. McKenzie and L. Segoufin, [*Nondeterminism and an Abstract Formulation of Nechiporuk's Lower Bound Method*](https://arxiv.org/abs/1608.01932), ACM Transactions on Computation Theory, 2017.
2. J.-C. Schlage-Puchta, [*Alternating State Complexity of the Set of Primes and Squarefree Integers*](https://arxiv.org/abs/2307.11745), Theorem 1.1 and §2.
3. H. L. Montgomery and R. C. Vaughan, [*The Large Sieve*](https://doi.org/10.1112/S0025579300004708), Mathematika 20 (1973), 119–134.
4. *Predicting prime factor bits on input-dependent positions requires superlinear wires in bounded-depth threshold circuits*, companion manuscript, `../aligned-cell-sieve/paper.pdf`.
5. M. Agrawal, N. Kayal and N. Saxena, [*PRIMES is in P*](https://doi.org/10.4007/annals.2004.160.781), Annals of Mathematics 160 (2004), 781–793.
6. G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008.
7. T. Tao, [*Some sieve theory*](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/), 254A, Notes 4 (2015), Selberg and large sieves.
8. C. Elsholtz, [*Some Remarks on the Additive Structure of the Set of Primes*](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers06urbana2000proc.pdf), Theorem 1, pp. 419–420.
9. P. Ďuriš, J. Hromkovič, S. Jukna, M. Sauerhoff and G. Schnitger, [*On Multipartition Communication Complexity*](https://eccc.weizmann.ac.il/report/2001/066/), ECCC TR01-066, 2001.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
