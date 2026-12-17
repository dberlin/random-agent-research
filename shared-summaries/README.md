# Lower bounds on shared information and AND gates for prime factor recovery

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean](SharedSummaries.lean)

## Abstract

Let $N$ be the product of two independent uniform $b$-bit primes. Each output bit may read an arbitrary common $r$-bit summary of $N$ and ask up to $t$ adaptive parity queries about its binary digits. Agreement with either prime on a $1/2+\delta$ fraction of the bits with inverse-polynomial probability requires $r\ge c_\delta b\log(t+2)/(t+1)-O(\log b)$ for fixed $\delta>0$. For nonadaptive raw-bit queries the lower bound is $\Omega_\delta((b/t)\log^2(t+2))-O(\log b)$ for $1\le t\le b/2$.

In a separate model, exact recovery with inverse-polynomial probability requires at least $1.1942b-O(\log b)$ binary AND gates at arbitrary depth, even with free XOR and negation. Boyar and Find proved $2n-3$ AND gates for an explicit multi-output function; a preprint of Braulov et al. gives $5n/2-O(\log n)$ for a different $n$-input, $n$-output family. Those bounds concern exact computation of specified total functions. Our input length is $2b$, and the output may be either of two $b$-bit words on a promise distribution.

## 1. Introduction

A shared intermediate result can influence every output bit. Counting that result separately for each use can therefore overstate what a circuit must compute. We ask how many bits must be shared if each output also has limited access to the input. The summary can cost arbitrarily much to compute; only its length is charged. In a second model we charge for nonlinear gates instead, with no bound on the amount of shared linear computation.

**Prior bounds.** The query-with-sketch model of Garg et al. [3] provides a comparison for the first question. Our outputs are judged together: many of them must agree with the same factor, and a successful run may choose either factor. For the second question we use the output-elimination method of Boyar and Find [1] and Braulov et al. [2]. In our bound the constant $1.1942$ multiplies the factor length, not the input length.

**Results and method.** A weighted Walsh estimate in Section 2 gives the summary tradeoff in Section 3 and the multiplicative-complexity bound in Section 4. Section 5 gives $T(S+\log b)=\Omega(b^2)$ for parity-query programs with $S$ bits of space and $T$ queries, and a cumulative-memory bound for classical parity queries and quantum bit queries. Section 6 translates simultaneous recovery into a lower bound on information across a cut, then applies a graph theorem for bounded depth. The AND-gate and summary theorems do not require a depth bound.

### 1.1. Model and counting measure

All logarithms are binary unless indicated. Put $B=2^{b-1}$, $X=2^{2b}$, and let $\mathcal P$ be the primes in $[B,2B)$. Words are little-endian binary digits padded to the specified length; $n<X$ occupies $2b$ bits. The output is one $b$-bit string. No condition is imposed on behavior off the promise. Write $\mathbb E_n$ for uniform averaging over $0\le n<X$. Fixed-length nonuniform computation is allowed. For any nonnegative predicate $D(n,p)$,

$$
\Pr_{p,q\in\mathcal P}[D(pq,p)=1\text{ or }D(pq,q)=1]
\le \frac{2X}{|\mathcal P|^2}\mathbb E_n\sum_{p\in\mathcal P:p\mid n} D(n,p).
\tag{1}
$$

Here and below a predicate has values zero or one. Indeed, for fixed $p$ each $q$ produces a distinct $n$, and dropping the restriction on the cofactor can only increase the sum. This includes squares. The prefactor is $O(b^2)$ by the prime number theorem. In particular we never assume that the product of two random primes is uniform. The auxiliary sum includes $n=0$ and all its prime divisors.

## 2. Walsh discrepancy for divisibility

For any $g:\mathcal P\to\mathbb C$ with $|g|\le1$, define

$$
F_g(n)=\sum_{p\in\mathcal P}g(p)(1_{p\mid n}-1/p),\qquad
\beta=1-2\log_2 P>0,
$$

where $P>1$ solves $P^3=P+1$. Define
$$
D=\frac1{2P^2},\quad \lambda=P/2,\quad \alpha=(\sqrt2-1)/2,\quad
\sigma=\sqrt{1-\frac{D\alpha}{4\lambda^3(1+D)}},\quad
\tau=\log_2(1+\sigma^2).
$$

**Lemma 1.** Uniformly in $g$ and every Walsh character $\chi(n)=(-1)^{a\cdot n}$ on the $2b$ input bits, writing $z(a)$ for the number of zeros in $a$,

$$
|\mathbb E_n F_g(n)\chi(n)|\le C b\,2^{-\beta b}\sigma^{z(a)}.
\tag{2}
$$

**Proof.** Write $e(u)=\exp(2\pi i u)$ and $W(\theta)=\mathbb E_n\chi(n)e(n\theta)$. Orthogonality modulo each prime expands the left side into a sum over $j/p$ for $1\le j<p$, with coefficients of modulus at most $1/B$. These frequencies are distinct and separated on the circle by at least $1/X$ since denominators are below $2^b$. Interpolate $W$ on the grid $k/X$ by discrete Fourier inversion:

$$
W(\theta)=\sum_{k=0}^{X-1}W(k/X)D_X(\theta-k/X),\qquad
D_X(u)=X^{-1}\sum_{n=0}^{X-1}e(nu).
$$

The geometric sum gives $|D_X(u)|\le\min(1,(2X\|u\|_{\mathbb R/\mathbb Z})^{-1})$, taking the value 1 at integers. For each fixed $k$ the sum of these absolute values over the separated frequencies is $O(\log X)$ by grouping distances in intervals of width $1/X$. It suffices to estimate the grid sum of $|W|$.

Independence gives $|W(\theta)|=\prod_{i=0}^{2b-1}f_{a_i}(2^i\theta)$, where $f_0(x)=|\cos(\pi x)|$ and $f_1(x)=|\sin(\pi x)|$. Set
$$
L_j h(x)=\tfrac12\sum_{v=0,1} f_j((x+v)/2)h((x+v)/2).
$$
The grid average of $|W|$ is $(L_{a_{2b-1}}\cdots L_{a_0}1)(0)$: at each step average over the two preimages under doubling. On $[0,1]$ put $z=\sin(\pi x)$ and $\psi=1+Dz$. Direct substitution gives
$$
L_0 1=L_1 1=\tfrac12\sqrt{1+z},\qquad L_0z=z/2,\qquad L_1z=1/2.
$$
The tangent to $\sqrt{1+z}$ at $z=1/P$ gives $\sqrt{1+z}\le P-D+z/(2P)$ since $P^2=1+1/P$. Consequently $L_1\psi\le\lambda\psi$ and $L_0\psi\le\lambda\psi-D(1-z)/2$. We also have $L_0(1-z)\ge\alpha$ and $L_1(1-z)\ge\alpha z$, by concavity and the endpoint values.

Parse the mask in order of application into blocks $1$, $00$, $010$, $011$, leaving at most two trailing bits. The block $00$ sends $\psi$ to at most $\lambda^2\psi-D\alpha/2$. After $01$ the bound is $\lambda^2\psi-D\alpha z/2$. A further $1$ gives at most $\lambda^3\psi-D\alpha/4$; a further $0$ gives the same bound since $\lambda^2(1-z)+\alpha z/2\ge\alpha/2$. Thus every block containing a zero costs at most $\lambda^{\text{length}}\sigma^2\psi$, using $\psi\le1+D$ and $2\lambda\ge1$. Each such block contains at most two zeros. Positivity and $1\le\psi$ now give
$$
\sum_k|W(k/X)|\le X\sigma^{-2}\lambda^{2b}\sigma^{z(a)}.
$$
Multiplication by $O(\log X)/B$ proves (2). $\square$

For a function $f$ on the input cube, put $\|f\|_A=\sum_a |\widehat f(a)|$ with uniform-normalized Walsh coefficients. Walsh expansion now yields

$$
\left|\mathbb E_n f(n)\sum_{p\mid n,\ p\in\mathcal P}g(p)
-\mathbb E_n f(n)\sum_{p\in\mathcal P}g(p)/p\right|
\le Cb\,2^{-\beta b}\|f\|_A.
\tag{3}
$$

The comparison measure is positive but is not a probability distribution. For any nonnegative function $L$ of a $b$-bit word, $\sum_{p\in\mathcal P} L(p)/p\le 2\mathbb E_u L(u)$ with $u$ a uniform $b$-bit word. This simple majorization is used only after applying (3) to the full expansion of a nonnegative test.

## 3. A summary shared across all output positions

The preprocessing map $H$ may be any function of $n$ with at most $2^r$ possible values. Given its value, each output position uses a separate decision tree of depth at most $t$; each query returns an arbitrary parity of the input bits, including a single raw bit. Trees may depend on the position, the entire summary and previous answers in that tree. All computation between queries is free. The summary is charged only once, even if every output reads it. Extra information exchanged between trees must be included in the summary.

**Theorem 2.** For fixed $0<\delta\le1/2$, the probability of agreement on at least $(1/2+\delta)b$ positions with either factor is at most

$$
O_\delta(b^3)\,2^{r-c_\delta b\log(t+2)/(t+1)}
\tag{4}
$$

for a constant $c_\delta>0$. In particular inverse-polynomial success requires $r\ge c_\delta b\log(t+2)/(t+1)-O(\log b)$. For constant $t$ the shared summary must have linear length. The estimate need not be informative for $t$ comparable to $b$.

**Proof.** Fix one summary value, without conditioning the input on it. For outputs $y_i(n)\in\{-1,1\}$ use $Z(n,p)=\sum_{i=1}^b y_i(n)(-1)^{p_i}$. A parity decision tree has at most $2^t$ leaves. Each nonempty leaf is an affine subspace with indicator of Walsh norm one (expand the independent defining equations). Thus $\|y_i\|_A\le 2^t$. The norm is submultiplicative by convolution. Expand $Z^{2h}$ for a positive integer $h$. Each of the $b^{2h}$ terms has a bounded prime character and an input coefficient function of norm at most $2^{2ht}$. In the comparison term, for each fixed $n$, use the uniform-word majorization from §2. Only index tuples with every multiplicity even contribute to the uniform moment; pairing the indices gives at most $(2hb)^h$. By (3) and division by $(2\delta b)^{2h}$ the average divisor count passing the test is at most

$$
2\left(\frac{h}{2\delta^2 b}\right)^h
+Cb\,2^{-\beta b+2h(t+\log(1/(2\delta)))}.
\tag{5}
$$

Choose $h=\lfloor a_\delta b/(t+1)\rfloor$ for a sufficiently small positive constant, for example $a_\delta=\min(\delta^2/2,\beta/[8(1+\log(1/(2\delta)))])$. When the number inside the floor is at least two, $h$ is at least half that number, the base of the first term is at most $1/(4(t+1))$, and the second exponent is at most $-3\beta b/4$. In the remaining range the claimed polynomial prefactor makes (4) trivial for sufficiently small $c_\delta$. Apply (1) and take a union over the $2^r$ whole-cube predictors. No conditional independence after observing $H$ is used. $\square$

The same proof applies if every fixed-summary sign output has $\|y_i\|_A\le 2^t$, regardless of its implementation. For example an arbitrary conjunction of affine tests has sign norm at most three: its indicator is zero or the indicator of an affine subspace. This gives a linear summary lower bound for these outputs even when each conjunction involves all input coordinates.

### 3.1. Nonadaptive raw-bit access

**Theorem 2a.** Suppose that after fixing the summary each output reads a predetermined set of at most $t$ raw positions. For $1\le t\le b/2$, inverse-polynomial probability of the same agreement requires
$$
r=\Omega_\delta\left(\frac{b}{t}\log^2(t+2)\right)-O(\log b).
$$
The probe sets can depend arbitrarily on the summary. We prove the result for large $t$; bounded $t$ follows from Theorem 2.

**Cell estimate.** Let $C_0=\{0,2,\ldots,2b-2\}$ and $S\subseteq C_0$, $s=|S|$. For uniform $n<X$,
$$
\|\mathbb E[F_g(n)\mid n_{\bar S}]\|_2\le 12\gamma^s,\qquad \gamma=2\sqrt2/3.
\tag{5a}
$$
Here $n_{\bar S}$ denotes the digits outside $S$. For completeness, for weights $w_v$ supported on sums of the powers $2^i$, $i\in S$, with digits in $\{-1,0,1\}$, we first bound
$$
\mathbb E_n\left|\sum_v w_v F_g(n+v)\right|^2
\le (1+4\pi)\left(\|w\|_2^2+(2/B)\|w\|_1^2\right).
$$
The weight norms use counting measure. To see the inequality, a trigonometric polynomial $T$ with frequencies $0,\ldots,X-1$ satisfies $\sum_\theta |T(\theta)|^2\le(1+4\pi)X\int_0^1|T|^2$ on the separated frequencies from §2. Indeed on each disjoint arc of length $1/X$ bound the center value squared by its arc average plus the integral of $|(|T|^2)'|$; then use Cauchy–Schwarz and $\|T'\|_2\le 2\pi X\|T\|_2$. Apply the transposed operator bound to the divisibility expansion. For each prime, summing the squared coefficients over all residues, including zero, contributes at most $p^{-1}\sum_{v\equiv v'\bmod p}|w_v w_{v'}|$. The diagonal costs at most $\|w\|_2^2$. Each nonzero difference has magnitude below $2X$ and thus has at most two distinct prime divisors $\ge B$ for large $b$, giving the other term.

Use the one-digit convolution identity
$$
(1,1)=v_+*w_++v_-*w_-,\qquad v_\pm=(1,\pm1),\qquad
w_+=(1/6,2/3,1/6),\quad w_-=(-1/6,0,1/6),
$$
where $v$ has indices $0,1$ and $w$ has indices $-1,0,1$, with zero extension. Tensor at strides $2^i$ for $i\in S$. Signed sums are unique by base four. Write $n=h+u$ with $h$ zero on $S$ and $u$ a uniform binary subset sum on $S$. Each tensor term of the cell average is an average over $u$ of a sign times $\sum_v w_v F_g(h+u+v)$. Jensen in $u$ and then averaging over $h$ give the preceding norm bound for each term. Sum the norms by the triangle inequality. The one-digit sums of the two weight norms are $1/\sqrt2+1/(3\sqrt2)=\gamma$ and $4/3$, respectively. The result is bounded by $\sqrt{1+4\pi}[\gamma^s+\sqrt{2/B}(4/3)^s]\le 12\gamma^s$, since $s\le b$.

**Weighted moment.** Fix a summary and pad each output's probes in $C_0$ to exactly $t$ positions $J_i$, adding unused positions. Draw $k$ independent uniform positions from $C_0$ with replacement to form a multiset $T$. Test with the nonnegative quantity
$$
\mathbb E_T\left[b^{-1}\sum_i y_i(n)(-1)^{p_i}1_{T\cap J_i=\varnothing}\right]^{2k},
$$
where the expectation averages the power. On success Jensen gives at least $[2\delta(1-t/b)^k]^{2k}$. The comparison term after replacing each divisibility indicator by $1/p$ is at most $2(2k/b)^k$ by the pairing argument. For a tuple of $2k$ positions in the expansion, write $U=C_0\setminus\bigcup J_i$ over that tuple and $u=|U|$. Averaging the survival indicator contributes $(u/b)^k$. The product of the corresponding answers is determined by the digits outside $U$, hence (5a) bounds the absolute centered contribution before normalization by
$$
12(u/b)^k\gamma^u\le12(k/(a b))^k,\qquad a=-\ln\gamma.
$$
The normalized tuple weights sum to one. Using (1), summing over summaries, and using $-\ln(1-t/b)\le 2t/b$ yields
$$
\Pr[\text{success}]\le O(b^2)2^r
\left[\frac{k}{4a\delta^2 b}\exp(4kt/b)\right]^k.
$$
Take $k=\lfloor (b/(16t))\ln t\rfloor$. For sufficiently large $t$ the bracket is at most $t^{-1/2}$, proving Theorem 2a. $\square$

## 4. Arbitrary-depth circuits with free affine computation

Consider circuits with arbitrary fan-out, binary AND, free XOR, negation and constants. Count only the $k$ AND gates. This counts nonlinear gates over the full binary Boolean basis, since each binary function is an affine function plus possibly the product of its arguments over $\mathbb F_2$. The summary model in §3 is not assumed here.

**Theorem 3.** For $0\le s\le k$, let $m=\max(0,b-k+s)$. Let $E\subseteq\mathbb F_2^b$ be a nonempty fixed set of allowed XOR errors, $V=|E|$. The probability that the output differs from either factor by an element of $E$ is at most

$$
O(b^2)\left(2V\,2^{-m}+Cb\sqrt V\,2^{\tau s-\beta b}\right).
\tag{6}
$$

Consequently exact recovery with inverse-polynomial success requires

$$
k\ge(1+\beta/\tau)b-O(\log b),\qquad 1+\beta/\tau\approx1.19422.
\tag{7}
$$

**Proof.** Order AND gates topologically. Each output is affine in the input and the $k$ gate values. Choose a rank-$m$ linear map $P:\mathbb F_2^b\to\mathbb F_2^m$ annihilating all output coefficient columns belonging to the last $k-s$ gates. This is possible by rank-nullity. Thus the projected output $P y(n)$ is affine in the input and the first $s$ gate values. This is simultaneous output elimination, in the spirit of Boyar and Find [1, 2].

Here $P$ denotes a projection, not the constant of §2. Each input to the first $s$ AND gates is affine in the raw bits and earlier AND values. List the at most $2s$ linear forms consisting of the raw-bit parts of these inputs. Inductively the first $s$ AND values depend only on that list. Each sign character $f$ of $P y(n)$ is therefore a raw character times a function of these forms. Its Walsh support lies in a translate of a space of dimension $d\le 2s$. Some $d$ coordinate positions project this translate bijectively onto the $d$-cube, by choosing pivot columns. Since $\sigma<1$, counting zeros just on these positions and using Parseval gives
$$
\sum_a|\widehat f(a)|\sigma^{z(a)}
\le \left(\sum_{a\in\operatorname{supp}\widehat f}\sigma^{2z(a)}\right)^{1/2}
\le (1+\sigma^2)^{d/2}\le 2^{\tau s}.
$$

Success implies $P y(n)+P p\in P(E)$ for a factor $p$. Write $L=1_{P(E)}$ on $m$ bits. Its Walsh norm is at most $\sqrt{|P(E)|}\le\sqrt V$ by Cauchy–Schwarz and Parseval. Expand $L(P y(n)+P p)$ and apply the weighted estimate (2) to the input expansion of each term. The total error is at most $Cb\sqrt V\,2^{\tau s-\beta b}$. For each $n$, the comparison term is at most $2|P(E)|2^{-m}$ by the uniform-word majorization and surjectivity of $P$. Now (1) gives (6).

For exact recovery $V=1$. If $k\le(1+\beta/\tau)b-K\log b$, choose $s=\min(k,\lfloor(\beta/\tau)b-(K/2)\log b\rfloor)$ for sufficiently large $b$. Then $m\ge\min(b,(K/2)\log b-1)$ and (6) is $O(b^{3-\tau K/2})$. Taking $K$ large relative to the desired success exponent proves (7). A fixed positive linear gap below $(1+\beta/\tau)b$ similarly forces exponentially small success. $\square$

For Hamming errors of radius $\rho b$, $0\le\rho<1/2$, one may take $V\le 2^{H_2(\rho)b}$ by the binary entropy bound. In particular for $H_2(\rho)<2\beta$ the same optimization gives $k\ge(1+\beta/\tau-(1+1/(2\tau))H_2(\rho))b-O(\log b)$ at inverse-polynomial success: take $s$ near $(\beta b-\tfrac12\log V)/\tau-(K/2)\log b$, capped by $k$. This particular argument is not a 51% agreement bound at the coefficient in (7).

## 5. Time versus space for parity queries

**Theorem 4.** Consider a layered branching program with at most $2^S$ states at each step and at most $T$ steps. A transition can ask one parity of arbitrary input bits and append a list of indexed output bits to a write-only stream. On a successful run, every index occurs exactly once and the answers agree with either factor on at least $(1/2+\delta)b$ positions. For fixed $\delta>0$ and success at least $b^{-A}$,
$$
T(S+\log b)=\Omega_{\delta,A}(b^2).
$$
In particular, logarithmic working space requires $\Omega_{\delta,A}(b^2/\log b)$ queries. Output order need not be fixed in advance.

**Proof.** Use the slicing method of Borodin and Cook [4]. From a fixed state, unfold a block of at most $h=\lfloor\beta b/2\rfloor$ steps into a parity tree. Its nonempty leaves are disjoint affine subspaces with indicator norm one. Ignore leaves repeating an index or writing fewer than $k$ bits. At each other leaf $L$ let $g_L(p)$ indicate agreement with its list on at least a $1/2+\delta/2$ fraction. For a uniform word, this happens with probability at most $\exp(-\delta^2 k/2)$ by Hoeffding. Apply (3) to each $1_L,g_L$. Since the leaf masses sum to at most one and there are at most $2^h$ leaves, (1) bounds the probability of such a block from this state, for either factor, by
$$
O(b^2)\left[2\exp(-\delta^2 k/2)+Cb\,2^{h-\beta b}\right].
$$
This probability is measured on the original input distribution, not conditioned on reaching the state. Taking the initial state and $k=b$ shows that $T>h$ is necessary for large $b$. We can assume $T<b^2$, since otherwise the conclusion already holds.

Split the whole computation into $J=\lceil T/h\rceil$ blocks. On a successful run, use the same witnessing factor throughout. Blocks with agreement below $1/2+\delta/2$ contribute at most $\delta b/2$ total excess over half. The remaining blocks must therefore write at least $\delta b$ bits altogether. One of them writes at least $k=\lceil\delta b/J\rceil$ bits. Union bound the displayed estimate over at most $J2^S$ starts. If $S\ge\beta b/4$, the conclusion follows from $T>h$. Otherwise the second term remains exponentially small and the first forces $k=O_{\delta,A}(S+\log b)$. Since $J\le 2T/h$, this gives the claimed tradeoff. $\square$

### 5.1. Cumulative memory and quantum bit queries

**Theorem 5.** Let $S_j$ measure all information retained just before query $j$, including input-dependent classical control. A classical parity-query program may have $2^{S_j}$ states there. Alternatively, a quantum algorithm may use a memory of dimension at most $2^{S_j}$ and the usual bit oracle $|i,w\rangle\mapsto |i,w\oplus n_i\rangle$, not a quantum oracle for arbitrary parities. The initial state is input independent. In either model use a fixed schedule of $T$ query slots, with indexed classical output records emitted on a write-only stream; no information from earlier slots may be used except through the retained state. Input-independent operations and fresh randomness between queries are free. With the same success event as Theorem 4,
$$
\sum_{j=1}^T (S_j+\log b)=\Omega_{\delta,A}(b^2).
$$

**Proof.** First analyze a segment of at most $h=\lfloor b/100\rfloor$ consecutive queries started in a fixed input-independent state. Retain the first reported value per index within this segment, in signs $z_i\in\{-1,1\}$, setting unreported positions to zero. With $\theta=\min(\delta,1/100)$ use the nonnegative score
$$
M(z,p)=\prod_{i=1}^b(1+\theta z_i(-1)^{p_i}).
$$
In the expansion of the expected score, each subset $U$ has coefficient $\theta^{|U|}f_U(n)$ times the corresponding prime character, where $f_U(n)=\mathbb E[\prod_{i\in U}z_i\mid n]$. In the classical case the tree has at most $2^h$ leaves, so $\|f_U\|_A\le 2^h$. In the quantum case the probabilities of output records are polynomials of degree at most $2h$ by [5, Lemma 4.2]. Indeed each bit query raises amplitude degree by at most one, and taking squared moduli doubles the degree. Intermediate measurements can be recorded coherently within this isolated segment; mixed states are convex combinations. Summing probabilities with fixed signed coefficients gives the degree bound for $f_U$. Since $|f_U|\le1$, Parseval bounds its Walsh norm by
$$
\sqrt{\sum_{i\le 2h}\binom{2b}i}\le 2^{b H_2(1/100)}.
$$
The comparison term for the entire score is at most two: for a fixed record the uniform-word average of $M$ equals one. By (3) the total discrepancy is at most $Cb\,2^{-\beta b+bH_2(1/100)}(1+\theta)^b=o(1)$ in either case. Using the ordered-pair count as in (1), now for a nonnegative score, gives $\mathbb E_{p,q,\mathrm{run}} M(z,p)=O(b^2)$ for this input-independent start.

At a true segment start $j$, the input-dependent density matrix is bounded in positive semidefinite order by $2^{S_j}$ times the maximally mixed state on the retained register. The expected nonnegative score is a positive linear functional of that matrix for each fixed input. Thus the bound increases by at most $2^{S_j}$. The classical analogue uses the uniform distribution on states. At the initial start there is no loss.

By symmetry the event $E$ of successful output specifically for the first prime has probability at least $b^{-A}/2$. For each segment, conditional Jensen yields
$$
\mathbb E[\ln M\mid E]\le S_j\ln 2+O_A(\log b),
$$
with the memory term omitted at the initial start. On $E$, every coordinate occurs just once across the stream. Since $\ln(1+u)\ge u-u^2$ for $|u|\le1/100$, the sum of segment log scores is at least $(2\delta\theta-\theta^2)b\ge\delta\theta b$. A single initial segment cannot meet both bounds for large $b$, so $T>h$.

For each offset $a=1,\ldots,h$, take an initial segment of length $a$, then successive segments of length $h$, possibly shortening the last one. For each offset the sum of the upper bounds is at least $\delta\theta b$. Across the $h$ offsets each noninitial start occurs once, and the initial $O_A(\log b)$ cost occurs $h$ times. Since $T>h$, summation proves the result. $\square$

The quantum bound counts bit queries and retained qubits, not all elementary gates.

## 6. Information across a circuit cut

**Theorem 6.** Suppose a deterministic vector output $y$ succeeds as in Theorem 2 with probability at least $b^{-A}$. There is a set $G$ of $\Omega_\delta(b)$ output indices with the following property. For every $S\subseteq C_0$ from §3.1 and every $J\subseteq G$, if $y_J$ can be recovered from the digits outside $S$ and any $r$ additional bits, then
$$
r\ge c_\delta\min(|S|,|J|)-O_{\delta,A}(\log b).
$$
The additional bits may be selected separately for each pair $S,J$.

**Proof.** Condition only for the purpose of defining $G$ on the event $E$ of agreement with the first factor on at least $(1/2+\delta)b$ positions. Its probability is at least $b^{-A}/2$ by symmetry. The average conditional correlation of the output signs with the corresponding prime signs is at least $2\delta$. At least $\delta b/(1-\delta)$ indices therefore have conditional correlation at least $\delta$. Let $G$ consist of those indices.

Write $s=|S|$, $k=|J|$, both positive, and take $\theta=\min(\delta/2,s/(100k))$. For each fixed additional string use the score of §5.1 just on $J$, with the predicted signs functions of the digits outside $S$. For each term in the expansion, its input sign depends only on those digits. Thus by (5a) its centered contribution is bounded by $12\gamma^s$ before multiplication by its power of $\theta$. The total error is at most $12\gamma^s(1+\theta)^k\le12$ since $-\ln\gamma>1/100$. The comparison term is again at most two. The nonnegative score for the actual string is bounded above by the sum of the scores over all strings, so its expectation over prime pairs is $O(b^2)2^r$. Jensen on $E$ gives
$$
(\delta\theta-\theta^2)k\le\mathbb E[\ln M\mid E]\le r\ln2+O_A(\log b).
$$
The left side is at least a positive $\delta$-dependent constant times $\min(s,k)$. Since the choice of $G$ preceded the arbitrary choice of $S,J$, the conclusion is simultaneous. $\square$

**Corollary.** For any fixed depth, even with arbitrary unbounded-input Boolean gates and an additional $r_0=o(b)$ free bits of preprocessing accessible to all gates, the number of ordinary wires is $\omega(b)$. The free bits here are additional inputs to a fixed wiring graph, not permission to change that graph.

Add separate single-wire output terminals, including for repeated taps. Ignore edges from the free bits. Any directed vertex cut between $S$ and $J$ supplies a summary: knowing the cut values, the free bits and the other raw inputs suffices to evaluate the indicated outputs, by tracing dependencies backwards to the cut. By Theorem 6 and Menger's theorem every pair of $k$-sets from $C_0$ and $G$ has $\Omega_\delta(k)$ vertex-disjoint paths whenever $k\ge K=C_{\delta,A}(r_0+\log b)$ for a sufficiently large constant. Choose equal numbers $n=\Theta_\delta(b)$ of designated inputs and terminals; keep just the paths between them. Layer by subdivision to a fixed depth $d\ge3$ large enough for the circuit including the terminal edges, increasing the wire count to at most $O_d(W+b)$. With uniform $k$-subsets this satisfies the dense regularity condition of [7, Definition 4.1] with parameters $(\epsilon,1,1/R)$ for a fixed $\epsilon>0$ and $R=\lfloor n/K\rfloor$. By [7, Theorem 4.3] the layered graph has $\Omega_{\delta,d}(n\lambda_d(R))$ edges. Here $\lambda_1(x)=\lfloor\sqrt x\rfloor$, $\lambda_2(x)=\lceil\log_2 x\rceil$, and $\lambda_{d+2}$ counts iterations of $\lambda_d$ needed to reach at most one. Each is unbounded for fixed $d$, and $R\to\infty$. This proves the corollary. The cut statement itself has no depth hypothesis; the last graph bound does.

## 7. Scope of the results

All probability bounds hold for randomized algorithms with independent coins by fixing the coins and averaging. Polynomial lists with the stated bounds per candidate incur a polynomial union factor. Neither argument estimates the time needed to compute the best summary. Theorem 2 concerns local access after preprocessing, not an arbitrary circuit with $r$ wires. Theorem 3 is a linear lower bound in the factor length, not a superlinear lower bound in the input length.

The cumulative bound follows the distinction between peak and total memory studied by Beame and Kornerup [6]. It counts retained information and queries, not elementary quantum gates. The graph consequence uses the dense regularity theorem of Drucker and Li [7]; the depth restriction enters only at that step.

## 8. Formal proofs

[SharedSummaries.lean](SharedSummaries.lean) proves the three bounds in the abstract. The probability space counts ordered pairs of primes, including equal pairs. Success permits either prime, and the summary can be any function of the input.

| Model | Lean theorem |
|---|---|
| Adaptive parity trees, one per output bit | `parity_summary_bits` |
| Nonadaptive raw-bit queries, $1\le t\le b/2$ | `raw_summary_bits` |
| Arbitrary-depth AND circuits with free affine operations | `and_gates_exact`, `and_gates` |

The proofs include the weighted Walsh estimate, the raw-bit cell estimate, and the conversion from a uniform word to the prime-pair distribution. The bound $1.1942\le 1+\beta/\tau$ is [proved separately](SharedSummaries/Rate.lean).

## References

1. Joan Boyar and Magnus Gausdal Find. *Multiplicative complexity of vector valued Boolean functions*. Theoretical Computer Science 720 (2018), 36–46. [Preprint](https://arxiv.org/abs/1407.6169).
2. Grigorii Braulov et al. *Explicit Lower Bounds on Multiplicative Complexity* (2026), [§3.2](https://arxiv.org/pdf/2612.22834#page=7). The output-elimination argument there concerns a different family of functions, not factoring.
3. Sumegha Garg et al. *Systematic Data Structure Lower Bounds via the Query-With-Sketch Model*, CCC 2026, [doi:10.4230/LIPIcs.CCC.2026.41](https://doi.org/10.4230/LIPIcs.CCC.2026.41). Context for systematic preprocessing and query tradeoffs; their theorems address other problems.
4. John E. Savage. *Models of Computation*, [§10.11, The Borodin–Cook Lower-Bound Method](https://cs.brown.edu/people/jsavage/book/pdfs/ModelsOfComputation_Chapter10.pdf#page=37). Background for the time–space argument.
5. Robert Beals, Harry Buhrman, Richard Cleve, Michele Mosca and Ronald de Wolf. *Quantum Lower Bounds by Polynomials*, [Lemma 4.2](https://arxiv.org/abs/quant-ph/9802049).
6. Paul Beame and Niels Kornerup. [*Cumulative Memory Lower Bounds for Randomized and Quantum Computation*](https://arxiv.org/abs/2301.05680). Context for the cumulative-memory extension in §5.1.
7. Andrew Drucker and Yuan Li. [*On the Minimum Depth of Circuits with Linear Number of Wires Encoding Good Codes*](https://arxiv.org/abs/2402.00378), Definition 4.1 and Theorem 4.3.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With `../growing-budget` and `../restriction-envelope` in place, run `lake exe cache get` and `lake build` here.
