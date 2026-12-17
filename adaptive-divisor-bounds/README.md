# Exponential size for linear-time adaptive branching programs testing bounded divisibility or primality

[PDF](paper.pdf) · [LaTeX](main.tex) · [AdaptiveDivisorBounds.lean](AdaptiveDivisorBounds.lean)

## Abstract

A deterministic branching program on $n$-bit integers accepts all products of two distinct $\lceil n/2\rceil$-bit primes and rejects every integer with a divisor in $[2,2^{\lfloor n/6\rfloor}]$. It may answer arbitrarily elsewhere. In space $S=o(n)$ it needs $\Omega(n\sqrt{\log(n/S)/\log\log(n/S)})$ bit queries, even if time is bounded only on the required acceptances. In particular, linear time requires exponential size. The same bounds hold for primality. The next query can depend on the state, and there is no restriction on repeated queries.

Beame, Saks, Sun and Vee obtained this deterministic tradeoff for a Boolean family based on quadratic forms. For bounded divisibility, a companion profile count gives $\Omega(n^2/\log^2 n)$ nodes without a time bound. Here we use the decision forests of Beame et al. and a high moment of a centered divisibility test. It bounds the fraction of inputs on which even one of the possible choices of two sets of free digits gives a large operator norm.

## 1. A promise with an unrestricted gap

Write $m=n-1$ and fix the leading bit, so that the input is

$$
N(x)=2^m+\sum_{i=0}^{m-1}2^i x_i,\qquad x\in\{0,1\}^m.
$$

All densities unless qualified are with respect to this cube, and logarithms are binary. Put $b_0=\lceil n/2\rceil$. Let $Y$ consist of the inputs for which $N$ is a product of two distinct $b_0$-bit primes. Let $D$ consist of those with a divisor between $2$ and $2^{\lfloor n/6\rfloor}$ inclusive. These sets are disjoint for large $n$. A separator accepts $Y$ and rejects $D$; neither value is prescribed on the gap.

A deterministic branching program queries one input digit per step, choosing the digit and both successor states as functions of its current node. We allow a different program for each length. Take $S=\log W$ for maximum layer width $W$ including the halting states carried forward, or $S=\log W$ for $W$ the total node count of an ordinary branching program including sinks. The latter program unrolls to width at most $W$: at time $t$ keep the current node, retaining a halted node until the deadline. A query to the leading digit has a fixed answer. Dummy queries with identical successors can always fill unused steps. Both outputs count, so $S\ge1$ for a separator.

**Theorem 1.** Suppose a deterministic program accepts every $x\in Y$ by time $T$ and does not accept any $x\in D$ by that time. With $k=\max\{8,2+\lceil T/m\rceil\}$ and $q=2^{-50}k^{-4}$, for all sufficiently large $n$,

$$
 S=\Omega\left(\frac{m q^{4k^2}}{k^2}\right)
 \quad\text{and hence}\quad S\ge m\,2^{-O(k^2\log k)}. \tag{1}
$$

The constants are absolute. In particular for $S=o(m)$,

$$
 T=\Omega\left(m\sqrt{\frac{\log(m/S)}{\log\log(m/S)}}\right). \tag{2}
$$

Both conclusions also hold if the required acceptances are instead all $n$-bit primes, with the same forbidden set $D$.

Thus (1) applies to the complement of bounded divisibility and to primality. Swapping the outputs gives the same worst-case bounds for the opposite conventions. For fixed $c$, if each variable is queried at most $c$ times on each actual execution on $Y$, then $T\le cn$ there and size is $2^{\Omega_c(n)}$. This includes semantic read-twice programs: no assumption is made on paths with inconsistent query answers. Polynomial size implies $T=\Omega(n\sqrt{\log n/\log\log n})$.

**Comparison with earlier bounds.** Beame, Saks, Sun and Vee (BSSV) [1, Theorem 6.6] prove the rate in (2) for their Boolean quadratic-form construction, even allowing error at most a sufficiently small constant times the input length divided by time. We use their combinatorial method, not the rank property of their matrices. Sauerhoff and Woelfel [2, Theorem 1] give exponential bounds for the middle bit of multiplication for fixed syntactic read limits on binary inputs and a length tradeoff for sufficiently large alphabets. Those inputs specify two operands. Here the only input is a single binary integer, and the query budget is global.

For primes, Schlage-Puchta [3, Theorem 1.1] gives exponential alternating state complexity for least-significant-digit-first reading. That order is not imposed here, but we do not allow alternation. For bounded divisibility the companion manuscript [4, Theorem 1] counts restrictions to short blocks, obtaining $\Omega(n^2/\log^2 n)$ deterministic nodes even with only primes up to $n^5$ forbidden. Its balanced-partition argument also gives exponential size for syntactic read-once programs for the total predicates. Here a rectangle may instead fix almost all bits, with the fixed positions depending on the computation. Our bound requires a time restriction and uses a larger forbidden range than the short-block result.

**Scope.** The rejection condition on the second input class is essential. Primality itself is in deterministic polynomial time [5].

## 2. Accepted rectangles covering marked inputs

Use the following parameters for integer $k\ge8$:

$$
 q=2^{-50}k^{-4},\qquad s_0=\tfrac12 m q^{2k^2},\qquad
 r=\lceil100k^2 q^{-2k^2}\rceil.
$$

Until Section 5 suppose

$$
 m\ge k^2 q^{-4k^2}. \tag{3}
$$

Then $k\le r\le m$ since $r\le101k^2q^{-2k^2}$, and $s_0\ge k\sqrt m/2$. For disjoint sets of digits $A,B$ (the feet), let $Z$ be their complement. An embedded rectangle fixes $x_Z=z$ (the spine) and allows $x_A\in U$, $x_B\in V$ independently. The legs $U,V$ have densities $|U|/2^{|A|}$ and $|V|/2^{|B|}$. Call the feet admissible if, writing $s=\min(|A|,|B|)$,

$$
 s\ge s_0,\qquad \max(|A|,|B|)\le\min(3s,\tfrac32 m q^2). \tag{4}
$$


**Lemma 2 (Marked acceptances).** For a deterministic program of length at most $(k-2)m$ and width at most $2^S$, let $H$ be any subset of the accepting inputs of cube density $\rho>0$. Under (3) there is a collection of wholly accepted rectangles with admissible feet covering at least $|H|/2$ points of $H$. Each cube point belongs to at most $2k$ rectangles. Both leg densities of each rectangle are at least

$$
 \frac{\rho}{16k^2}\,2^{-Sr-s/512}. \tag{5}
$$

In particular both are at least $2^{-s/128}$ if $Sr+\log(16k^2/\rho)\le s_0/256$. The rectangles need not be contained in $H$.

**Proof.** We give the argument of BSSV [1, Lemmas 2.2 and 4.1–4.12] with the marked set and upper foot bound explicit. The option $I\subseteq C^b$ in their Lemma 4.12 is important here.

**Cutting the computation.** Pad the program to $(k-2)m$ steps and prepend an oblivious scan of all $m$ digits, ignoring the answers. Cut the full $(k-1)m$ steps into $r$ consecutive intervals of lengths differing by at most one. Their lengths are at most $(k-1)m/r+1\le km/r$. Fix states at the $r-1$ internal cuts. In each interval a decision tree follows the program from the specified initial state and checks the specified final state, or acceptance in the last interval. Simulate the entire interval even on a mismatch. The conjunction of these trees is a forest. The scan ensures that every variable is read by some tree on every input, even for a forest that rejects it. This is the inquisitiveness condition. There are at most $2^{Sr}$ forests, and their acceptance sets partition the program's acceptances by determinism.

**A partition within one forest.** Assign trees to groups $1,2,0$. For an input $x$, let $A_j(x)$, $j=1,2$, be the digits read only by trees of group $j$, each read at least once. These cores are disjoint. The $j$-stem is the restriction of $x$ to the complement of $A_j(x)$. Every extension of this stem gives the same paths to all trees outside group $j$, so has the same $j$-core and stem by inquisitiveness. Consequently distinct $j$-stems have disjoint extension sets.

Partition the forest's acceptances by both cores and the assignment outside their union. Each class is a rectangle. Indeed, take the first core from one member and the second from another. The mixed input extends the first member's $2$-stem and the second member's $1$-stem. It therefore has both prescribed cores, and each tree accepts by following one of those two members' paths. For a given $j$-stem the other core determines the rectangle, since the common spine is then known.

**Selecting a scale.** For a fixed input let $t_i$ count the trees reading digit $i$, and $v_t$ the number of digits with $t_i=t$. We have $t_i\ge1$ and $\sum_i t_i\le km$. For $0<u<1$ set $\mu(u)=\sum_t v_tu^t$. By convexity and inquisitiveness,

$$
 mu^k\le\mu(u)\le mu.
$$

For $a=1,\ldots,2k+1$ take the least maximizer $t(a)$ of $v_tq^{at}$. At $a=1$ the tail $t>k$ contributes at most $mq^{k+1}$, whereas some term with $t\le k$ contributes at least $mq^k(1-q)/k>mq^{k+1}$. Thus $t(1)\le k$. The maximizers cannot increase as $a$ increases, since higher indices lose a larger factor. Among $2k+1$ entries with at most $k$ constant runs, three consecutive entries coincide. Choose a center $2\le b\le2k$ of such a triple, breaking ties consistently, and write $\ell=t(b)$. For $u=q^b$ and $\mu=\mu(u)$, comparison at $b-1$ for $t>\ell$ and at $b+1$ for $t<\ell$ gives

$$
 v_tu^t\le v_\ell u^\ell q^{|t-\ell|}. \tag{6}
$$

The scale $b$ and index $\ell$ may depend on the input.

**Choosing the groups.** In each forest work separately with each class $I$ of marked inputs accepted by it with a common $b$. Assign each tree independently to group $1,2,0$ with probabilities $u,u,1-2u$. Fix $x\in I$. For either $j$, the expected core size is $\mu$. Indicators for two digits are independent unless a tree reads both; at most $t_i km/r$ digits share a tree with $i$, and the covariance with any such digit is at most $u^{t_i}$. Hence

$$
 \operatorname{Var}|A_j|\le\frac{km}{r}\sum_i t_i u^{t_i}\le\frac{k^2m}{r}\mu.
$$

The last inequality follows by summing $(t_i-t_{i'})(u^{t_i}-u^{t_{i'}})\le0$ over ordered pairs. Put $\epsilon=1/24$. Chebyshev's inequality bounds the probability that $|A_j|$ lies outside $[\mu/2,3\mu/2]$ by $4k^2/(ru^k)\le\epsilon$, since $r\ge4k^2/(\epsilon q^{bk})$. These size bounds imply (4), because $mq^{2k^2}\le\mu\le mq^2$.

Let $E_j$ consist of digits in $A_j$ with $t_i\ne\ell$. Let $E'_j$ consist of digits read by exactly $\ell$ trees of group $j$, at least one of the opposite group, and none of group $0$. By (6),

$$
 \mathbb E|E_j|\le 2\mu\sum_{a\ge1}q^a\le4q\mu,\qquad
 \mathbb E|E'_j|=\sum_{t>\ell}v_tu^t\binom t\ell\le2kq\mu.
$$

Indeed $\binom{\ell+a}{\ell}\le(k+1)^a$ by the product formula, and $\sum_{a\ge1}((k+1)q)^a\le2kq$ since $q\le1/(4k)$ and $k\ge8$. Markov's inequality gives bounds $4q\mu/\epsilon$ and $2kq\mu/\epsilon$ on these two counts except with probability at most $\epsilon$ each. Taking both groups and all six tests, some assignment retains at least $(1-6\epsilon)|I|$ inputs meeting all bounds.

**Leg density.** Fix $j$ and a $j$-stem with $a$ unfixed digits. Among retained inputs extending it with common $\ell$, compare the opposite cores for $x,y$. If a digit belongs to the opposite core for $x$ but not $y$, then it is in $E_{3-j}(x)$ or in $E'_{3-j}(y)$: in the second case all $\ell$ opposite readers and the absence of group $0$ readers persist, so a group $j$ tree must now read it. Reverse the roles for the other difference. Since each input has $\mu\le2a$, the symmetric difference is at most

$$
 (16+8k)qa/\epsilon\le240kqa.
$$

Relative to any one such opposite core there are therefore at most $B(a)=\sum_{i\le240kqa}\binom mi$ possibilities, hence at most that many rectangles meeting these inputs for this stem and $\ell$.

Put $\delta=\rho 2^{-Sr}/(16k)$. If a rectangle's $j$-leg has density below $\delta/(kB(a))$, it covers fewer than $2^a\delta/(kB(a))$ extensions of the stem. Summing over the possible rectangles and then the disjoint stem cylinders loses at most $2^m\delta/k$ points for this $\ell,j$. Summing over $\ell\le k$ and both legs loses at most $2\delta 2^m$ per class. Keep the whole rectangles containing survivors, once per partition. Over all forests and scales the number of marked points covered is at least

$$
 (1-6\epsilon)|H|-2^{Sr}(2k)2\delta 2^m=|H|/2.
$$

There is only one partition per scale in each forest, even though the counting used $\ell$. The forests accept disjoint sets. This proves the multiplicity bound.

Finally with $v=240kq$ and $s\le a\le3s$, the binomial estimate gives

$$
 \log B(a)\le va\log(em/(va))
 \le 3sv\log\left(\frac{2e}{v q^{2k^2}}\right)<s/512.
$$

For the first inequality, weight the binomial expansion of $(1+va/m)^m$ and use $va/m<1$. For the last, $\log(1/q)=50+4\log k\le8k$, so the logarithm is at most $17k^3$ and $3v\cdot17k^3=12240\cdot2^{-50}$. This proves (5) and its stated consequence. $\square$

## 3. A high moment over fixed digits

Take the integer parameters and prime set

$$
 \begin{aligned}
 h&=\left\lceil128\log(2e q^{-2k^2})\right\rceil, & d&=\lfloor m/(16h)\rfloor,\\
 P&=2^d, & \mathcal P&=\{p\text{ prime}:P/2<p\le P\}.
 \end{aligned} \tag{7}
$$

Under (3), $h=O(\log m)$ and $d$ tends to infinity uniformly. Thus $J=|\mathcal P|\gg P/d$ by the prime number theorem [6]. All these primes are odd and at most $2^{\lfloor n/6\rfloor}$ for large $m$. Write $\mathrm e(t)=\exp(2\pi\mathrm i t)$. The centered test used also in [4] is

$$
 K(N)=\frac1J\sum_{p\in\mathcal P}(p\mathbf 1_{p\mid N}-1)
 =\frac1J\sum_{p\in\mathcal P}\sum_{a=1}^{p-1}\mathrm e(aN/p). \tag{8}
$$

In particular, $K=-1$ wherever none of these primes divides $N$. For fixed admissible feet and spine $z$, form the real matrix $K_z$ with rows and columns all assignments on $A,B$ and entries (8). Let

$$
 L_z=2^{-(|A|+|B|)/2}\|K_z\|_{\rm op},\qquad
 g_E(t)=\prod_{i\in E}|\cos(\pi 2^i t)|.
$$

The norm is Euclidean operator norm. The second expression is the absolute characteristic function of the uniform subset sums of $\{2^i:i\in E\}$, in the convention $\mathrm e(t)$.

**Lemma 3 (Moment for a fixed pair of feet).** Under (3)–(7), uniformly in the admissible feet, for a uniform spine $z$,

$$
 \mathbb E_z L_z^{4h}\le 2^{O(h\log m)}\left(2^{-hs/8}+\frac{2^{4s}}P\right). \tag{9}
$$


**Proof.** Put $M_z=2^{-(|A|+|B|)/2}K_z$. The fourth power of its largest singular value is at most $\operatorname{tr}((M_zM_z^\top)^2)$. The trace is the average of

$$
 K_z(x_1,y_1)K_z(x_2,y_1)K_z(x_2,y_2)K_z(x_1,y_2)
$$

over two independent uniform rows and two independent uniform columns. Take $h$ independent copies of those variables, with the same $z$, to expand the $h$-th power. Each of the $4h$ positions carries a frequency $\alpha_i=a_i/p_i$ from (8). All signs may be positive since the matrix is real. The positions in each copy form a four-cycle; edges join positions sharing a row or a column, alternately. Put $\Delta=\sum_i\alpha_i$ modulo one. Averaging the characters over rows, columns and finally the common spine, then taking absolute values, bounds the left side of (9) by

$$
 J^{-4h}\sum_{(p_i,a_i)}g_Z(\Delta)
 \prod_{\{i,j\}\text{ edge}} g_{E_{ij}}(\alpha_i+\alpha_j), \tag{10}
$$

where $E_{ij}=A$ for a shared row and $B$ for a shared column. The fixed leading bit contributes a phase of absolute value one.

**Grouping the denominators.** Partition the positions by equality of their primes, in at most $(4h)^{4h}$ ways. For a partition into $t$ groups with assigned distinct primes, a given $\Delta$ specifies at most one residue for the numerator sum in each group: indeed, multiply by the product of the primes and reduce modulo the group's prime. This leaves at most $P^{4h-t}$ numerator choices by solving for one per group. If $\Delta\ne0$, fix any prime divisor of its reduced denominator. It must occur among the groups. There are then at most $tP^{t-1}$ prime assignments, so the multiplicity for this $\Delta$ is at most $(4h)^{4h+1}P^{4h-1}$.

**Summing the nonzero frequencies.** The distinct $\Delta$ have odd reduced denominators at most $P^{4h}$. After multiplication by any power of two they remain distinct, with circular separation at least $P^{-8h}$. We need the sampling inequality for $1/M$-separated points $\theta$ modulo one,

$$
 \sum_\theta |f(\theta)|^2\ll M\sum_{j=0}^{M-1}|c_j|^2,
 \qquad f(t)=\sum_{j=0}^{M-1}c_j\mathrm e(jt). \tag{11}
$$

This is a constant-factor large sieve bound; see Montgomery and Vaughan [7] for the sharp form. To see (11), surround each point by an interval of length $1/M$. Its value of $|f|^2$ is at most the interval average plus the integral of $2|f'||f|$ there. The intervals have disjoint interiors. Summing, then using Cauchy–Schwarz and Parseval with $\|f'\|_2\le2\pi M\|f\|_2$, proves (11).

Use two disjoint windows of $8hd$ consecutive digits, possible since $16hd\le m$. In a window $W$ starting at index $j$ take $M=2^{8hd}=P^{8h}$ and let $c_i$ be the uniform probability on those integers using just the digits $Z\cap W$ shifted down by $j$. Thus $|f(2^j\Delta)|=g_{Z\cap W}(\Delta)$ and $\sum_i|c_i|^2=2^{-|Z\cap W|}$. By (11) the sum of squares is $O(2^{|W\setminus Z|})$. Dropping all other spine factors and applying Cauchy–Schwarz to the two windows gives

$$
 \sum_{\Delta\ne0} g_Z(\Delta)\ll2^{(|A|+|B|)/2}\le2^{2s}, \tag{12}
$$

where the sum is over distinct values. With the multiplicity bound and $J\gg P/d$, this part of (10) costs at most $2^{O(h\log m)}2^{2s}/P$.

**Exceptional primes for the zero frequency.** If $\Delta=0$, all group sums vanish modulo their primes. No group is a singleton since its numerator is nonzero. Select exactly $s$ digits from each foot. For either selection $E$ let $X$ be its $2^s$ distinct subset sums, and put

$$
 C_p(E)=|X|^{-2}\#\{(x,y)\in X^2:x\equiv y\pmod p\}.
$$

Each distinct pair has nonzero absolute difference below $2^m$, divisible by at most $m/(d-1)$ primes in $\mathcal P$, since their product divides the difference. The diagonal contributes exactly $2^{-s}$ for each prime. Summing over the ordered pairs gives

$$
 \sum_{p\in\mathcal P}(C_p(E)-2^{-s})\le m/(d-1). \tag{13}
$$

Call a prime bad if $C_p(E)>2^{1-s}$ for either selection. There are at most $2^{s+1}m/(d-1)$ bad primes. For a given partition, prescribing one bad prime and its group leaves at most $P^{t-1}$ other prime choices and $P^{4h-t}$ numerator choices. Thus the zero-frequency terms using any bad prime cost at most $2^{O(h\log m)}2^s/P$ in (10).

**Free numerators for good primes.** Fix a partition and distinct good primes for its groups. For each group independently choose one pivot position uniformly; its numerator will be determined by the congruence. In each cycle, at most two edges lie inside groups of size two because such edges are vertex-disjoint. Each other edge has probability at least $1/4$ of avoiding the pivots: for different groups the probabilities multiply, and in a common group of size $a\ge3$ the probability is $(a-2)/a$. Some pivot choice therefore leaves at least $h/2$ edges with both endpoints free. Of the two alternating matchings in each cycle choose one containing more of these edges, taking either in a tie. This retains at least $h/4$ vertex-disjoint free edges overall.

Drop all factors except those edges and restrict each edge product to the selected $s$ digits of its foot, increasing the bound. Allow the solved pivot residues to be zero, so all remaining numerators range independently over $1,\ldots,p_i-1$, even within a group. For any real shift $v$, orthogonality gives

$$
 \frac1p\sum_{a=0}^{p-1}g_E(a/p+v)^2
 =\frac1{|X|^2}\sum_{\substack{x,y\in X\\x\equiv y\pmod p}}\mathrm e(v(x-y))
 \le C_p(E).
$$

The sum is real and the inequality follows by absolute values. Consequently

$$
 \frac1{p-1}\sum_{a=1}^{p-1}g_E(a/p+v)
 \le\sqrt{\frac{p}{p-1}C_p(E)}\le 2^{1-s/2}. \tag{14}
$$

For each retained edge average over one endpoint with the other fixed. No endpoint is reused, so the savings multiply. Counting at most $P^t$ prime choices and $P^{4h-t}$ free assignments before this averaging, the good contribution in (10) is at most

$$
 (4h)^{4h}(P/J)^{4h}2^{(1-s/2)h/4}\le 2^{O(h\log m)}2^{-hs/8}.
$$

The pivot and matching choices were made before the numerator average and require no union bound. Adding the three contributions proves (9), with room in its second term. $\square$

## 4. Simultaneous control for adaptive choices

**Lemma 4 (Uniform spines).** For all sufficiently large $m$ satisfying (3), outside a set of cube density at most $2^{-hs_0/64}$, every input $x$ satisfies

$$
 L_{x_Z}\le 2^{-s/64} \tag{15}
$$

for every admissible pair $A,B$, with $Z$ and the matrix in (15) formed anew for that pair.

**Proof.** The bound $\log(1/q)\le8k$ gives $h\le2^{12}k^3$. By (4),

$$
 h^2s\le 2^{24}k^6\cdot\tfrac32m\,2^{-100}k^{-8}\le2^{-75}m.
$$

Since $h=O(\log m)$ we have $d\ge m/(32h)$ for large $m$. Thus $4s-d\le-hs/8$. For fixed feet the projection $x_Z$ is uniform. By (9) and Markov's inequality the failure probability in (15) is at most

$$
 2^{4hs/64-hs/8+O(h\log m)}=2^{-hs/16+O(h\log m)}.
$$

For a fixed pair of sizes $a,b$ with minimum $s$, the number of choices is at most

$$
 \binom ma\binom mb\le(em/s)^{4s}\le 2^{hs/32},
$$

using $m/s\le2q^{-2k^2}$ in (7). Summing over these choices and at most $(m+1)^2$ size pairs gives the result since $s_0\ge4\sqrt m$. This counts inputs with a bad projection, not all assignments to every possible spine separately. $\square$

## 5. From forbidden divisors to a time bound

**Proof of Theorem 1.** Truncate the program at $T$, rejecting unfinished paths. Its length is at most $(k-2)m$ and its width at most $2^S$. First assume (3). More generally let $H$ be any nonempty subset of the acceptances of density $\rho$, and suppose no accepted integer has a prime divisor in $\mathcal P$. We claim

$$
 Sr+\log(16k^2/\rho)>s_0/256. \tag{16}
$$

Otherwise the rectangles of Lemma 2 have both leg densities at least $2^{-s/128}$, and cover marked points of cube density at least $\rho/2\ge8k^2 2^{-s_0/256}$. This exceeds the exceptional density in Lemma 4. Choose a covered nonexceptional point and one of its rectangles, with legs $U,V$ and spine $z$. The matrix equals $-1$ on the entire rectangle, since every point of the rectangle is accepted, including any gap points. Put $u=|U||V|/2^{|A|+|B|}$. Testing the operator norm on the leg indicators gives

$$
 u=2^{-|A|-|B|}\left|\mathbf 1_U^\top K_z\mathbf 1_V\right|\le L_z\sqrt u.
$$

Thus $2^{-s/128}\le\sqrt u\le L_z\le2^{-s/64}$, a contradiction. Only this last use of the rectangles requires the divisibility promise.

Take $H=Y$. The prime number theorem gives $\rho\gg n^{-2}$. For even $n$ choose both primes in $2^{b_0}(3/4,1)$; for odd $n$ use $2^{b_0}(1/2,2/3)$. Both intervals give products of the required length. Removing equal pairs and dividing by two counts distinct products by unique factorization. For the prime version take $H$ to be all $n$-bit primes, giving $\rho\gg n^{-1}$. In either case all primes in $\mathcal P$ are forbidden, and $\log(16k^2/\rho)=O(\log m)=o(s_0)$ uniformly by (3). Hence (16) gives $S\ge s_0/(512r)$ for large $m$, proving (1). If (3) fails then $mq^{4k^2}/k^2<1$, and $S\ge1$ suffices without any forest or sieve estimate.

Finally let $L=\log(m/S)\to\infty$. By (1), $L=O(k^2\log k)$. If $k\le L$, use $\log k\le\log L$; if $k>L$, the bound $k=\Omega(\sqrt{L/\log L})$ is immediate. Thus $k\to\infty$ and $T/m\ge k-3$ eventually, proving (2). $\square$

## 6. Finite lemmas in Lean

The Lean 4 file `AdaptiveDivisorBounds.lean` proves the bound for prime divisors of a difference, the unnormalized collision sum in (13) and the bad-prime count for one finite set of distinct integers below $2^m$. It also proves the overlap count given partition labels and uniqueness, and the finite union-bound step selecting a simultaneously good retained point from the coverage and exceptional-set budgets.

## References

[1] P. Beame, M. Saks, X. Sun and E. Vee, [Time-Space Trade-Off Lower Bounds for Randomized Computation of Decision Problems](https://homes.cs.washington.edu/~beame/papers/randomts.pdf), Journal of the ACM 50 (2003), 154–195.

[2] M. Sauerhoff and P. Woelfel, [Time-Space Tradeoff Lower Bounds for Integer Multiplication and Graphs of Arithmetic Functions](https://pages.cpsc.ucalgary.ca/~woelfel/paper/llMUL/llmul.pdf), STOC 2003, extended abstract.

[3] J.-C. Schlage-Puchta, [Alternating State Complexity of the Set of Primes and Squarefree Integers](https://arxiv.org/abs/2307.11745), arXiv:2307.11745, 2023.

[4] [Near-quadratic formula size and exponential approximate rank for bounded divisibility](../divisor-profiles/paper.pdf), companion manuscript, `../divisor-profiles/paper.pdf`.

[5] M. Agrawal, N. Kayal and N. Saxena, [PRIMES is in P](https://doi.org/10.4007/annals.2004.160.781), Annals of Mathematics 160 (2004), 781–793.

[6] D. Zagier, [Newman's Short Proof of the Prime Number Theorem](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.2307/2975232/fulltext.pdf), American Mathematical Monthly 104 (1997), 705–708.

[7] H. L. Montgomery and R. C. Vaughan, [The Large Sieve](https://doi.org/10.1112/S0025579300004708), Mathematika 20 (1973), 119–134.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
