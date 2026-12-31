#set document(title: "Inverse-polynomial false acceptance in linear-time nondeterministic primality tests", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let lg = math.op("log")
#let ex = math.bb("E")
#let pr = math.op("Pr")
#let endproof = h(1fr) + $square$
#align(center)[#text(size: 18pt, weight: "bold")[Inverse-polynomial false acceptance in linear-time \ nondeterministic primality tests]

Daniel Berlin#footnote[Theorem 1 and the inverse-polynomial bounds are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/local-acceptance")[github.com/dberlin/random-agent-research/tree/main/local-acceptance].]]

*Abstract.* A polynomial-size nondeterministic Boolean branching program accepting a constant fraction of the primes in $[2^m,2^(m+1))$ within $K m$ bit tests, for fixed $K$, accepts at least $2^m/m^(O(1))$ composites within the same deadline. Moreover, for almost every accepted prime, flipping a random set of $Theta(lg m)$ digits reaches an accepted composite with inverse-polynomial probability. The zero-error bound in [1] gives exponential size when the program rejects every integer with a small prime divisor. We quantify the error forced by small size, even when a random seed selects a nondeterministic program. The proof tests an entire family of possible path segments against the original column of the input, rather than counting the points in overlapping accepted rectangles.

= Errors near individual inputs

Identify a word $x$ of $m$ bits with $N(x)=2^m+sum_(i=0)^(m-1) 2^i x_i$. Logarithms are binary. A program is a finite acyclic graph with source and accepting sink. An edge is free or tests a specified value of one input bit. Acceptance means that some consistent source-to-sink path makes at most $T$ tests. Other paths may be longer. Write $S$ for the logarithm of the number of nodes.

For integers $L,H$ with $1<=L<=2H L<=m$, let $Q_L$ choose a distance uniformly in $[L,2H L]$ and flip a uniform set of that many bits. The transition probabilities are symmetric, and every row and column sums to one. For a set $E$, write $Q_L E(x)$ for the probability of landing in $E$ starting at $x$.

*Theorem 1.* Fix $K>=1$. There are an integer $H>=1$ and constants $c,sigma>0$, with $2H c<=1$ and $sigma<1/6$, for which the following holds for all sufficiently large $m$. Let $d=floor(sigma m)$ and let $D$ consist of numbers having a prime divisor in $(2^(d-1),2^d]$. Write $P$ for the accepted primes and $E$ for the accepted members of $D$. If $T<=K m$ and $S+ceil(lg m)<=L<=c m$ with $L$ integral, then
$ abs({x in P : Q_L E(x)<2^(-4H L)}) < 2^(m-L). $
Consequently $abs(E)>=2^(-4H L)(abs(P)-2^(m-L))$.

The last assertion follows by summing over $P$ and using the column sums. Taking $L=ceil(S)+2ceil(lg m)$ proves the assertion in the abstract by the prime number theorem [2]. With $S=o(m)$ the same choice gives $2^(m-o(m))$ accepted composites whenever a fixed positive fraction of primes is accepted.

*Corollary 2.* Let a random seed select a program satisfying the same bounds. Let $rho$ be the density of primes in the cube, $alpha$ their mean acceptance probability, and $beta$ the maximum acceptance probability on $D$. Then
$ beta >= 2^(-4H L) (alpha-2^(-L)/rho). $
Indeed, for each seed sum the local bound over all primes, counting an unaccepted prime as contributing zero to its lower bound. Average over seeds. At each prime the expected probability of hitting an accepted member of $D$ is at most $beta$, since the kernel is independent of the seed. Divide by the number of primes. Thus exponentially small soundness error at constant completeness forces exponential size. The bound decreases with $L$ and leaves constant soundness error open.

*Comparison.* Beame, Saks, Sun and Vee [3] treat distributions over deterministic programs. For primality the corresponding bounded-error tradeoff in [4] is $Omega(m sqrt(R)/(lg R)^(3/2))$ tests at log-width $s=o(m)$, $R=lg(m/s)$. Here each seed may have many accepting witnesses. Jukna [5, Theorem 1] gives an exact nondeterministic bound over fields of size at least $2^(3K+10)$ for a code problem. The Boolean argument in [1] yields a wholly accepted rectangle, which suffices for exact rejection. To bound errors one must also control how different rectangles reuse the same false acceptances.

= Restricting to a logarithmic neighborhood

Fix the constants of [1, Lemma 3] for $K$. Thus there are $r=q^2$ segments, at most $D_0=O_K(1)$ red segments, and constants $eta,gamma>0$. With $M$ live bits let
$ ell=floor(eta M/4), quad a=floor(gamma ell), quad b=ceil(2^14 a lg(e M/a)), quad epsilon=3D_0(K+1)/r. $
Here $e$ is the base of natural logarithms. Choose $q$ large enough that eventually $b<=M/8$, $6epsilon b<=a/1024$ and $6epsilon<1/2048$, as in [1, §4]. Both $a$ and $b$ are positive constant fractions of $M$. Fix an integer $t_*$ bounding $ceil(b/a)$ for all sufficiently large $M$, and set $sigma=1/(64t_*)$.

Suppose the theorem is false for this $sigma$. For each integer $j>=2$ take $H=j^2$, $c=j^(-3)$ and choose a counterexample with $m$ arbitrarily large, increasing with $j$. Mark the exceptional primes in Theorem 1. Append a compulsory scan of all bits to every accepting path. Choose one path per mark, then fix its test count and the vertices at $r-1$ cuts dividing the tests as evenly as possible. Retain a largest class $H_0$. Its deficiency satisfies
$ d_0=m-lg abs(H_0) <= L+lg(K m+1)+(r-1) lg(2^S+m+1)=O_K(L). $
For each segment order its consistent paths with the prescribed endpoints and test count. The index of the first path agreeing with the input, or a default, is a decision list of width at most $w=ceil((K+1)m/r)+1$. These segment choices concatenate on $H_0$. The appended scan ensures that every bit is tested.

*Lemma 3.* There is a retention probability $p in [j L/m,j^2 L/m]$ with the following property. Choose $x$ uniformly from $H_0$ and a live set $F$ by independent retention with probability $p$, independently of $x$. With probability bounded below by a positive constant depending only on $K$, we have $p m/2<=M=abs(F)<=2p m$ and the following data exist:

+ A coloring as above and a set $A subset.eq F$ of size $a$ untouched by the white segments of $x$.
+ At least $2^(a-o(M))$ assignments on $A$ which, with the other digits of $x$ fixed, retain those white segments and admit red segments reading at most $epsilon M$ live positions in total, counting distinct positions.

*Proof.* We detail the change of scale from [1, Lemmas 2–4]. For a tuple $I$ of segment labels let $f_I(p)$ equal the entropy of the live bits conditional on $F$, the frozen values and the labels, divided by $p m$. The derivative with respect to $ln p$ equals the conditional total correlation divided by $p m$ [1, Lemma 2]. Here total correlation is the sum of marginal entropies minus joint entropy. Since $0<=f_I<=1$, summing over the fixed $2^r$ tuples and averaging on a logarithmic interval of length $ln j$ gives one $p$ with total mean correlation $o(p m)$.

The expected unlabeled deficiency is at most $d_0=o(p m)$. The live count is $(1+o(1))p m$ with probability tending to one. Conditional on the original input, the selected terms have fixed supports, so the probability that any meets more than $W=ceil(2p w)$ live positions is $o(1)$ by binomial tails. By Markov, with probability tending to one over the live set and frozen values, all three normalized errors tend to zero. In each such restriction the remaining marked law is uniform on a set of density $2^(-o(M))$. As in [1], discard terms wider than $W$ and compress the restricted lists by [6, Theorem 1.1] with uniform error $2^(-W)$. Since $W=Theta_K(M)$, the error on the marked law vanishes. Encoding exceptional labels by the live input costs $o(M)$ bits in expectation. The sum of the segment entropies is therefore $O_K(M)$ with the same constants as in [1].

These are precisely the hypotheses used in the proof of [1, Lemma 3]: for one coloring a positive fraction of marked inputs have $ell$ positions with minority probability greater than $gamma$ given the white labels. No white segment tests such a position. In each such label class compare the true law with the product of its marginals on all live bits. At each of the $ell$ qualifying positions independently use a fair bit with probability $2gamma$ and the residual Bernoulli law otherwise. Retain the first $a$ fair positions. Under the product law, shortage has probability $2^(-Omega(M))$; conditional on the mask and exterior the retained bits are uniform. The probability of sampling a good class member with fewer than $2^(a-tau M)$ good completions is at most $2^(-tau M)$, where good means satisfying the width bound. Transfer the mask by its conditional law given the string. The mean divergence remains the conditional total correlation. The binary relative entropy inequality $Pr_P(G)<= (1+D_("KL")(P||Q))/lg(1/Pr_Q(G))$ transfers these exceptions with error $o(1)$ by taking $tau$ tending to zero sufficiently slowly. This proves the lemma. #endproof

= Keeping the original column

Fix $F$ of typical size and draw a uniform $b$-subset $B$ of $F$. For each coloring, each $a$-subset $A$ of $F$ disjoint from $B$, and each assignment $z$ outside $A union B$, define $U$ to consist of *all* assignments on $A$ for which the red segments can be completed consistently while avoiding $B$. The paths must have the fixed endpoints and lengths. In particular, $U$ depends on $z$ but not on the column $v$ on $B$. This last independence would fail if we used only the variations supplied by Lemma 3.

Let $cal(P)$ be the primes of the specified bin, $J=abs(cal(P))$, and write
$ R(N)=J^(-1) sum_(l in cal(P)) (l bold(1)_(l divides N)-1), quad t=ceil(b/a). $
For $t$ rows $u_i$ on $A$ and a column $v$ on $B$, form the matrix $T_z((u_i),v)=product_(i=1)^t R(N(u_i,v,z))$. Let $L_z=2^(-(t a+b)/2) norm(T_z)_"op"$.

*Lemma 4.* Uniformly in a typical $F$ and a fixed $B$, the fraction of uniform cube inputs for which some coloring and disjoint $A$ satisfy
$ abs(U)>=2^(255a/256), quad abs(ex_(u in U) R(N(u,x_B,z)))>1/2 $
is at most $2^(-b/128)$ for large $j$.

*Proof.* At fixed positions and uniform $z$, the fourth moment calculation of [1, Lemma 5] with one copy gives
$ ex_z L_z^4 <= 2^(O(t lg m))(2^(-b/8)+2^(b-d)). $
In that calculation the two frequency windows require $16t d<=m$; the other estimate counts prime factors of differences below $2^m$. Both apply to this bin. Here $b=o(m)$ and $b/lg m$ tends to infinity since $p m>=j L$. Thus Markov at $2^(-b/64)$ costs at most $2^(-b/16+o(b))$. On the remaining exteriors contract the matrix against the indicator of $U^t$. Its squared Euclidean norm is $abs(U)^t$, so
$ ex_v abs(ex_(u in U) R(N(u,v,z)))^(2t) <= L_z^2 (2^a/abs(U))^t <= 2^(-3b/128). $
We used $t a<=2b$. The conditional fraction of bad columns is at most $2^(2t-3b/128)$. The number of choices costs at most $2^r binom(M,a)<=2^(r+b/2^14)$. This proves the estimate. #endproof

Under the marked law the probability in Lemma 4 increases by at most $2^(d_0)$, still leaving a bound $2^(-b/256)$ for large $j$. This change of law is made with $F,B$ fixed, before selecting the coloring or $A$. Markov over $B$ shows that for all but a vanishing fraction of the pairs in Lemma 3, the fraction of bad choices of $B$ is at most $2^(-b/1024)$.

For each such pair fix the variations from Lemma 3. Each variation reads every bit of $A$ in red by the scan. Its red support avoids the random $B$ with probability at least $(1-2epsilon)^b>=2^(-6epsilon b)$ by sampling without replacement. Subtract the bad fraction and average. Some good $B$ is disjoint from $A$ and leaves at least $2^(a-o(M)-6epsilon b-1)>=2^(255a/256)$ rows in $U$. Every row of $U$ is accepted at the original column: combine its red segments with the white segments of $x$, which avoid $A$, and remove the scan.

= Counting distinct errors

The mean of $R$ at this column is at least $-1/2$. As $J$ is of order $2^d/d$ by [2], the mean number of prime divisors from the bin is at least $J/(2 dot 2^d)=Omega(1/m)$. Each integer has at most $(m+1)/(d-1)=O_K(1)$ such divisors. At least $Omega_K(abs(U)/m)$ distinct rows therefore lie in $E$. Removing all rows at distance less than $a/4$ from the anchor costs at most $2^(h_2(1/4)a)$, where $h_2$ denotes binary entropy. This is negligible as $a/lg m$ tends to infinity.

To sample $Q_L$, first draw $F$ as above. Given a distance $i$, flip a uniform $i$-subset of $F$ if $i<=M$, and otherwise a uniform $i$-subset of all positions. By permutation symmetry this has the stated unconditional law. Each surviving row is at distance in $[L,2H L]$, since $a/L$ tends to infinity and $M<=2H L$. Even one such row has conditional probability at least $1/(2H L dot 2^M)>=2^(-3H L)$. A positive constant fraction of the joint marked-input and live-set experiment supplies such a row. Hence the mean hit probability over the marks exceeds $2^(-4H L)$, contradicting the definition of the marks. #endproof

= Formal proofs

`LocalProgram.lean` and `LocalCuts.lean` define the acyclic program, cut its paths, and prove the splicing rule. `LocalKernel.lean` gives the row and column bounds for the distance kernel. `LocalPrimes.lean` supplies an elementary lower bound on the prime count. `LocalMoment.lean` derives column control from a fourth moment of the unrestricted tensor, and `LocalTransfer.lean` uses this control to bound the exceptional anchors.

`SparseVariations.lean` proves the density of restrictions with many feasible row variations. `TraceTransport.lean` identifies the fourth trace under bit flips with the lifted fourth trace for absolute assignments, including the factor $2^(4t)$ from the normalization. `LocalFourth.lean` applies the one-copy moment estimate.

`FalseAcceptance.lean` proves Theorem 1 (`local_bound`), the inverse-polynomial bounds (`false_acceptance` and `random_seed`) and the $2^(m-o(m))$ count (`subexponential_size`). When the program accepts at least a $1/k$ fraction of primes, the exceptional fraction among accepted primes is at most $6k/m$.

= References
#let ref(n, body) = block(breakable: false)[#n. #body]
#ref(1)[_Exponential size for linear-time nondeterministic Boolean branching programs testing primality._ Lemmas 2–5.]
#ref(2)[D. Zagier. #link("https://doi.org/10.2307/2975232")[Newman's short proof of the prime number theorem.] _American Mathematical Monthly_ 104 (1997), 705–708.]
#ref(3)[P. Beame, M. Saks, X. Sun and E. Vee. #link("https://homes.cs.washington.edu/~beame/papers/randomts.pdf")[Time-space trade-off lower bounds for randomized computation of decision problems.] _JACM_ 50 (2003), 154–195.]
#ref(4)[_Superlinear randomized branching-program time for bounded divisibility and primality._ Theorem 1.]
#ref(5)[S. Jukna. #link("https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf")[A nondeterministic space-time tradeoff for linear codes.] Theorem 1.]
#ref(6)[S. Lovett, K. Wu and J. Zhang. #link("https://arxiv.org/abs/1909.10658")[Decision list compression by mild random restrictions.] Theorem 1.1.]
