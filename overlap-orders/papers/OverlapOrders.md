# Randomized rectangle orders for missing XOR words require $B\log^2(2T/B)=\Omega(N)$

## Abstract

Two parties must name a word missing from the $N$ aligned XORs of their two lists of $(n+1)$-bit words, where $N=2^n$. A public seed selects at most $T$ labeled rectangles. On every input and seed at most $B$ are active; fixed pairwise comparisons order the active records and the first gives the answer. Success at least a fixed $p>1/2$ on every input requires $B\log^2(2T/B)=\Omega_p(N)$, even when different seeds give different valid answers.

Podolskii and Proskurin approximate a modified decision list of length $T$ to constant error in degree $O(\sqrt T)$. We instead weight all active labels simultaneously using degree $O_p(\sqrt B)$ in the number of earlier active records. A factorization norm bound then transfers the $2^{\Omega(\sqrt N)}$ answer-matrix lower bound for missing XOR words to these orders. Expected overlap behaves differently: $3/2$ suffices for success $3/4$, whereas a single valid label recurring with probability at least $p$ on each input forces maximum expected overlap $\Omega(p\sqrt{N/\log(2T/p)})$ even without an order.

## 1. The model and the bound

Let $N=2^n$, $n\ge1$, and $G=\mathbb F_2^{n+1}$. Alice holds $x\in G^N$ and Bob holds $y\in G^N$. Their set of valid answers is

$$
 V(x,y)=G\setminus\{x_i\oplus y_i:1\le i\le N\}.
$$

A uniform guess succeeds with probability at least $1/2$, with equality on injective tables. We ask what it takes to improve that probability by a fixed constant on every input.

More generally, let $X,Y,Z$ be finite nonempty sets and let $V(x,y)\subseteq Z$ specify the valid answers. An input-independent public seed selects a family of at most $T$ records. Record $i$ has a rectangle $R_i=L_i\times D_i\subseteq X\times Y$ and a label $z_i\in Z$. It is active when $(x,y)\in R_i$. Every pair that can be active together has a fixed orientation for that seed. On every input the active set must be nonempty and the induced relation must be a strict linear order. The first active record supplies its label. All these requirements hold even on seeds that give an invalid answer.

The overlap $B$ bounds the number of active records on every input for every seed, with $1\le B\le T$. We count records, not distinct labels or distinct rectangles. We can pad to $T$ with empty rectangles and combine identical families, so the seed distribution can be taken finite. All logarithms are natural.

**Theorem 1.** For the missing XOR word problem, suppose the answer is valid with probability at least $p$ on every input, where $p>1/2$ is fixed. Then

$$
 \sqrt B\log(2T/B)=\Omega_p(\sqrt N). \tag{1}
$$

In particular, if $\log T$ is polynomial in $n$, then $B\ge 2^n/\operatorname{poly}(n)$.

A global priority list is a special case. For example, take three rectangles whose left sides are $\{1,2\},\{2,3\},\{3,1\}$ and whose right sides are all of $Y$. A cycle on the three records gives a linear order on every active set but cannot be extended to one global order. The proof uses only the order on each active set.

**Related work.** Papakonstantinou, Scheder and Song [2] introduced rectangle overlays. Göös, Kamath, Pitassi and Watson [3, Section 1.3] use rectangle decision lists and prove a lifting theorem for a large index gadget. Both descriptions give priority by a single list. Limited ambiguity in Arthur–Merlin communication is studied by Klauck [4, Section 2.1 and Theorem 11] and Göös, Pitassi and Watson [5]. Gavinsky [6, Definition 2.9] calls the corresponding counting parameter layer complexity and also studies bounds restricted to one side of a Boolean problem. Here invalid labels may occur even when the first label is valid, and the overlap bound applies on every input.

Podolskii and Proskurin [7, Theorems 3–4] approximate modified decision lists of length $T$ to constant error in degree $O(\sqrt T)$, using an interval approximant of Sherstov [8, Theorem 3.7]. They count earlier satisfied literals and sum errors decreasing as the inverse square of the count. Here the relevant count is the number of earlier active rectangles, even when no single global order exists. Scaling by $B$ instead of $T$ gives degree $O(\sqrt B)$ for fixed error, while the ratio $T/B$ controls the cost of factoring the matrices. Nonnegative weights bound the total mass of all labels at once.

## 2. From an order to answer matrices

For a real matrix $M$ on $X\times Y$, define $\gamma_2(M)$ as the infimum of $\max_x\|a_x\|_2\max_y\|b_y\|_2$ over finite real vector factorizations $M(x,y)=\langle a_x,b_y\rangle$. We say that $M$ has cost at most $w$ if there is such a factorization with every squared norm at most $w$. This implies $\gamma_2(M)\le w$. Rectangle indicators and the all-ones matrix have cost at most one. Costs add under addition and multiply under entrywise multiplication, by direct sums and tensor products. Multiplication by a scalar $c$ costs a factor $|c|$: scale both sides by $\sqrt{|c|}$ and place the sign on one side.

For $s>0$, a family of matrices $(P_z)_{z\in Z}$ solves $V$ at level $s$ if, at every input,

$$
 P_z(x,y)\ge0\quad(z\in Z),\qquad
 \sum_{z\in Z}P_z(x,y)\le1,\qquad
 \sum_{z\in V(x,y)}P_z(x,y)\ge s. \tag{2}
$$

The unused mass represents no answer. A bound on invalid mass alone would allow all matrices to be zero.

**Theorem 2.** Suppose a randomized rectangle order solves $V$ with success at least $p>0$ on every input. For any $C\ge1$, there are matrices solving $V$ at level $p/(1+2/C^2)$ with a common cost bound $W$ satisfying

$$
 \log(2W)\le (5+16C)\sqrt B\log(2T/B). \tag{3}
$$

Fix the seed. Write $j\prec i$ if $j$ precedes $i$, leaving incomparable pairs unrelated. Let $r_i$ count the active predecessors of $i$, even when $i$ is inactive. Thus

$$
 r_i=\sum_{j\prec i}\mathbf 1_{R_j}.
$$

The cost of $r_i/B$ is at most $r=T/B$. On an active set of size $a$ the ranks are exactly $0,\ldots,a-1$: if $i\prec j$ are active, every active predecessor of $i$ is a predecessor of $j$, and $i$ itself is an additional one. Thus the ranks are distinct and the first is of rank zero.

For $u=2^\ell$ define polynomials by doubling, starting with $H_1(t)=1-2t$ and $F_1(t)=1$:

$$
 H_{2u}=2H_u^2-1,\qquad F_{2u}=F_u(1+H_u)/2.
$$

Induction gives $|H_u(t)|\le1$ on $[0,1]$, $F_u(0)=1$, and

$$
 2u^2tF_u(t)=1-H_u(t).
$$

Indeed, the next identity follows by multiplying by $2(1+H_u)$. At $t=(1-\cos\theta)/2$, $H_u(t)=\cos(u\theta)$, so $F_u$ is the Fejér kernel normalized at zero.

**Lemma 3.** If $u^2\ge CB$, give each active record $i$ weight $F_u(r_i/B)^2$. The first has weight one, and all others together have weight at most $2/C^2$. For a matrix $M$ of cost at most $r\ge1$, both $H_u(M)$ and $F_u(M)$ evaluated entrywise have cost at most $(16r)^u/4$.
**Proof.** For $1\le j\le B$, the identity gives $0\le F_u(j/B)\le B/(u^2j)\le1/(Cj)$. Sum the squares over distinct positive ranks using $1/j^2\le2(1/j-1/(j+1))$.

The initial costs are at most $1+2r$ and $1$, both at most $4r$. If both costs are at most $v=(16r)^u/4$, the next ones are at most $2v^2+1$ and $v(1+v)/2$. Both are at most $4v^2=(16r)^{2u}/4$ since $v\ge1$. $\square$

**Proof of Theorem 2.** Choose a power of two $C\sqrt B<u\le2C\sqrt B$. Then $u^2\ge CB$. With the seed dependence understood, set

$$
 S_z=\sum_{i:z_i=z}\mathbf 1_{R_i} F_u(r_i/B)^2,
 \qquad P_z=\frac{\mathbb E S_z}{1+2/C^2}. \tag{4}
$$

The products are entrywise. The scores are nonnegative and their sum is at most $1+2/C^2$ by Lemma 3. Whenever the order succeeds, valid labels collect at least one unit of score. Taking expectations proves (2) at the stated level, without selecting a common answer across seeds. The denominator in (4) is constant across inputs; dividing by the actual score sum could invalidate the cost estimate.

Each summand has cost at most $(16r)^{2u}$. Summing over records and taking the normalized average gives the common bound $W=T(16r)^{2u}$, independent of the number of seeds. To see (3), use $\log(16r)\le4\log(2r)$ and

$$
 \log(2T)=\log(2r)+\log B\le\log(2r)+2\sqrt B\le5\sqrt B\log(2r),
$$

since $\log2\ge1/2$. The remaining term $2u\log(16r)$ is at most $16C\sqrt B\log(2r)$. $\square$

## 3. Worst-case and expected overlap

For the missing XOR word relation, the answer-matrix lower bound in [1] implies that for every fixed $1/2<s<1$, matrices satisfying (2) obey

$$
 \log\bigl(2\max_z\gamma_2(P_z)\bigr)=\Omega_s(\sqrt N). \tag{5}
$$

Indeed, writing $U=\max_z\gamma_2(P_z)$, the bound in [1] uses $\log_2(2+U)$. It forces $U\ge2$ for large $N$, when $2+U\le2U$. A lower bound only on quantum communication would not suffice: (4) constructs matrices, not a protocol.

**Proof of Theorem 1.** Choose $C\ge1$ so that $1/C^2<p-1/2$. Then $s=p/(1+2/C^2)>1/2$ is fixed. Apply (5) to the matrices from Theorem 2 and use $\gamma_2(P_z)\le W$ in (3). This gives (1). Squaring and using $\log(2T/B)\le\log(2T)$ gives the record-length consequence. $\square$

**Which records count?** For each seed, discard any record that is never first on any input. This deletion preserves the first record everywhere, so (1) applies to the remaining family. For example, suppose at most $2^m$ keys each run a separate deterministic binary communication protocol. Only the key and its transcript determine the label; comparisons use only the two keys and transcripts and induce a linear order. Suppose a winning key always has transcript length at most $t$. Each such transcript defines a rectangle, since each communicated bit restricts only one side after fixing the prefix. The terminal transcripts of length at most $t$ form a prefix-free set of size at most $2^t$ per key. Retaining just the records that can win gives $T\le2^{m+t}$. Thus $B(m+t+1)^2=\Omega_p(N)$, even if the other transcripts have no length bound.

**Expected overlap.** Choose independent uniform words $z,w$. Use a final universal rectangle labeled $z$. Before it put, in any fixed order, the $2N^2$ rectangles

$$
 \{x:x_i=a\}\times\{y:y_i=a\oplus z\},\qquad 1\le i\le N,\quad a\in G,
$$

all labeled $w$. The answer is $z$ when it is missing and $w$ otherwise. Failure requires both samples to lie in the range, so success is at least $3/4$. On each input the active count is one plus the multiplicity of $z$, hence has expectation $3/2$ but maximum $N+1$. Thus even a constant expected overlap on every input is consistent with polynomially many records. The distinction is between overlap in expectation and overlap on every seed.

## 4. When a valid answer recurs

The two-candidate example spreads its success over many labels. We now require some single valid label to have substantial probability on each input, allowing that label to depend on the input. Chen, Hu and Ren [9, Theorem 1.4] study a different relation: their lists of $m$ words of length $d$ forbid all $m^2$ cross-pairs $x_i\oplus y_j$. For $20d\le m<2^{d/2}$ they prove an $\Omega(m)$ communication lower bound for classical protocols with postselection at error at most $2^{-5d}$. Here only aligned pairs are forbidden and we measure the largest individual valid score.

**Theorem 4.** Let $Q_z$ be nonnegative matrices with pointwise sum at most one. Assume that for every input $(x,y)$ there is a valid $z$ with $Q_z(x,y)\ge\alpha$, where $\alpha>0$. Write $U=\max(1,\max_z\gamma_2(Q_z))$. Then, with an absolute constant,

$$
 \log\left(1+\frac{\sqrt N}{\log(2NU)}\right)=O(1/\alpha). \tag{6}
$$

In particular, let a public seed specify at most $T$ labeled rectangles covering the input space. Suppose on each input some valid label occurs on an active rectangle with probability at least $p>0$. If $B$ bounds the expected active count on every input, then

$$
 B=\Omega\left(p\log\left(1+\frac{\sqrt N}{\log(2NT)}\right)\right).
$$

For the application, take $Q_z$ to be the expected number of active records with label $z$, divided by $B$. Then $\alpha=p/B$ and $U\le T$ by the rectangle cost rules and $B\ge1$. This applies in particular if a randomized order returns a designated valid label with probability at least $p$. For any fixed $\alpha>0$, (6) forces $\log(2+U)=\Omega_\alpha(\sqrt N)$ even if the sum over valid answers is below one half.

**Proof.** Set $K=2/\alpha\ge2$; we may assume $K\le\log N$, since otherwise (6) is immediate. Put $\ell=\lceil40K^2\rceil$ and use the polynomial

$$
 t_z=\Pr[\operatorname{Bin}(\ell,Q_z)\ge\lceil\ell/K\rceil]
$$

entrywise. Markov's probability inequality gives $\sum_z t_z\le K$. On every input at least one valid $z$ satisfies $t_z\ge1-e^{-8K}$ by the multiplicative Chernoff bound at half the mean. The factorization norm of each $t_z$ is at most $(1+2U)^\ell$ by expanding the binomial probabilities.

**The comparison.** We use the experiments of [1], Sections 2–3, with $\eta=1/32$, $a=1/1024$, $m=\lfloor N/4\rfloor$ and three integers $k<M<r=2M-k\le m$ specified below. Independently each word gets $j$ heavy slots with probability

$$
 p_j=a/j^3+(a/M)\mathbf 1_{\{M,r\}}(j),\quad 2\le j\le m,
$$

and is otherwise a default with probability $p_*$. In the base experiment retain only heavy totals at most $\eta N$, fill the remaining slots with distinct uniform defaults and permute. Retained probability is at least $1-8a/\eta=3/4$. In the forced experiment for $z$ draw the other heavy words with the same cutoff, put $w$ copies of $z$ in the table, then fill and permute using defaults other than $z$. For either table $g$ sample the shares as $(x,x+g)$ with uniform $x$. All expectations below give discarded draws value zero, without conditioning on retention.

Write $V$ for the missing set. For $0\le u\le1$ put

$$
 A(u)=\mathbb E_{\rm base}\prod_{v\in V}(1-ut_v),\qquad
 H_u(w)=\sum_z\mathbb E_{z,w}\left[t_z\prod_{v\in V\setminus\{z\}}(1-ut_v)\right].
$$

Then $A(0)\ge3/4$ and $A(1)\le e^{-8K}$. Given the other retained heavy data, a default $z$ appears once with probability between $1/3$ and $1/2$. Conditioning on absence or single occurrence gives precisely the two forced laws. Differentiating the product and, respectively, charging the singleton scores to $\sum_z t_z\le K$, we get

$$
 -A'(u)\le p_*H_u(0),\qquad p_*H_u(1)\le3K A(u).
$$

Consequently for some $u$ we have $H_u(0)-H_u(1)>\delta=e^{-6K}$. Otherwise $A'+3KA\ge-\delta$ and $e^{3Ku}(A(u)+\delta)$ is nondecreasing, contradicting the endpoints. The estimates are uniform over the choice of anchors, but $u$ may depend on them.

**Keeping the other missing labels.** Fix this $u$. In every forced product keep the inclusion–exclusion terms through the least even integer $b\ge100K$, writing $\widetilde H$ for the new sum. Each product is overestimated by between zero and $e^{-300K}$: use the even and next odd Bonferroni bounds for independent events of probabilities $ut_v$, and $K^{b+1}/(b+1)!\le(eK/(b+1))^{b+1}$. The unweighted sums $\sum_z\mathbb E_{z,w}t_z$ are at most $4K$ for $w=0,1$ by the default comparison ($p_*\ge 3/4$), and at most $K/p_w$ for $w\ge2$. For the latter comparison allow base totals up to $N$; the retained other slots plus $w$ fit, and the score sum is still at most $K$. Thus

$$
 \begin{aligned}
 &0\le\widetilde H(0),\widetilde H(1)\le8K,\qquad
 \widetilde H(0)-\widetilde H(1)\ge\delta/2,\\
 &0\le\widetilde H(w)\le 2K/p_w\qquad (2\le w\le m).
 \end{aligned}
$$

In particular no uniform additive truncation error at large multiplicities is needed.

Each summand now involves $z$ and a set $S$ of at most $b$ other labels: the matrix $t_z\prod_{v\in S}t_v$ is multiplied by the indicator that $S$ is absent and a scalar of modulus at most one. Average the matrix over shares of $g$ and expand in characters. The sum of the absolute Fourier coefficients is at most $(1+2U)^{\ell(b+1)}$ by the factorization estimate of [1]. The absence indicator is handled in the experiment, not in this norm.

Indeed, conditional on the other heavy data, if any member of $S$ is heavy the term vanishes. Otherwise let $P$ be the size of the default pool excluding $z$, and $D$ the number of slots left after placing the heavy words. The probability of omitting $S$ is

$$
 \frac{(P-D+w)_{|S|}}{(P)_{|S|}},
$$

where the subscripts denote falling factorials. Conditional on omission the singleton injection is uniform from the reduced pool. Thus the moment of a character supported on $j$ rows, including the indicator, is polynomial in $w$ of degree at most $j+b$: multiply the displayed probability by the placement probabilities $(w)_i(D-w)_{j'-i}/(D)_{j'}$ on the $j'$ supported slots left after placing heavy words. Its magnitude is at most $e^{-cj}$ for some absolute $c>0$. As in [1], expose $\lceil j/16\rceil$ supported slots, pairing each exposed singleton with an unused letter. Removing the extra $b=O(\log N)$ letters leaves at least $N-1-b$ unused letters, singleton probability at least $1/2$ and opposite-sign probability at least $1/4$ for large $N$. The omission probability is at most one.

There are at most $(2N)^{b+2}$ terms for large $N$. Cutting off characters above degree

$$
 d=\left\lceil c^{-1}\log\left(64(2N)^{b+2}(1+2U)^{\ell(b+1)}/\delta\right)\right\rceil
$$

therefore approximates $\widetilde H$ on the integer grid to error $\epsilon=\delta/64$ by a polynomial of degree at most $d+b=O(K^3\log(2NU))$.

**Quantitative calibration.** Choose

$$
 k=\lceil64K/\delta\rceil,\quad \tau=\delta/(16k),\quad
 M=\lceil10^5 K/\tau\rceil,\quad L=2\cdot10^4 K .
$$

If $2M-k>m$ then $\log N=O(K)$ already. Otherwise put $D_f(x)=f(x)+(x-1)f(0)-xf(1)$ and $f=\widetilde H$. The displayed bounds give

$$
 \begin{aligned}
 D_f(k)-2k\epsilon&\ge k\delta/2-8K-2k\epsilon\ge4\tau k(k-1),\\
 |D_f(x)|+2x\epsilon&\le \tau x(x-1)\quad(x=M,r),\\
 |D_f(2)|+4\epsilon&\le2L,\quad
 |D_f(x)|+2x\epsilon\le Lx(x-1)^2\quad(3\le x\le m).
 \end{aligned}
$$

For the anchors use $f(x)\le 2KM/a$; elsewhere use $f(x)\le2Kx^3/a$ for $x\ge2$. Applying the second-difference estimate of [1], Section 4, either $(d+b)^2>(m-3)/2$ or
$\tau\le 24r^2 L(d+b)^2/(m-3)$. Since $r,L,1/\tau\le e^{O(K)}$, this implies $\sqrt N\le e^{O(K)}\log(2NU)$, as required. $\square$

## 5. A stronger bound for positive rectangle sums

The preceding Fourier argument allows arbitrary real factorizations. For positive sums of rectangles we can do better by adapting the list argument of Chen, Hu and Ren [9], Lemma 3.10 and Claim 3.11. Their claim forces a list of $k$ answers to fail on a subrectangle, paying a factor exponential in the word length per answer. For aligned rows we only need a lower bound on the fraction of failures, not a single subrectangle of failures. This distinction removes the word length from that exponent.

**Lemma 5.** There are absolute constants $c,c',C>0$ such that, on any rectangle of density at least $e^{-cN}$ in the uniform product space, every fixed list of $k\le c'N$ distinct words is entirely present in the rowwise XOR with conditional probability at least $e^{-Ck}$.

**Proof.** The empty list is immediate. Draw uniformly on the rectangle of density $\mu$ and expose row pairs sequentially. Given any positive-probability past, the current law $P$ is a product of two marginals by rectangularity. Call the step bad if its total variation distance from the uniform pair law $U_0$ exceeds $1/4$. This is determined before the step. On a bad step the affinity $\sum_i\sqrt{P_i(U_0)_i}$ is at most $\beta=\sqrt{15/16}$: apply Cauchy–Schwarz to the difference and sum of the square roots in the variation formula.

At outcome $i$ multiply a running product by $\sqrt{(U_0)_i/P_i}$, and on bad steps also by $\beta^{-1}$. The conditional expected multiplier is at most one. The likelihood factors telescope to $\sqrt{\mu}$ on every completed path. Hence for $J$ bad steps,

$$
 \Pr[J\ge N/2]\le\beta^{N/2}/\sqrt{\mu}\le e^{-c_0N}
$$

for some $c_0>0$ by choosing $c$ small enough.

At a good step both marginals are within $1/4$ of uniform. Write them as $a_i$ and $b_i$ over $q=2N$ symbols. For any $z$, the overlap $\sum_i\min(a_i,b_{i\oplus z})$ is at least $1/2$, so $\sum_i a_i b_{i\oplus z}\ge1/(4q)$ by Cauchy–Schwarz. On seeing a target XOR, use a fresh coin to mark that target with conditional probability adjusted so that each target has mark probability exactly $1/(4q)$ before the step. Otherwise leave the step unmarked.

Use the first $N/2$ good steps, supplementing with independent draws of the same mark law if necessary. Their marks are independent with this common law: each next good step is selected before its outcome, and the conditional mark probabilities are fixed for every past, including the supplemental case. The probability of exactly one mark of each kind is

$$
 (N/2)_k(4q)^{-k}(1-k/(4q))^{N/2-k}\ge e^{-5k}
$$

for $k\le N/4$, using $(N/2)_k\ge(N/4)^k$ and $\log(1-x)\ge-2x$ for $0\le x\le1/2$. Subtract at most $e^{-c_0N}$ for supplementation. Taking $c'$ sufficiently small proves the claim. $\square$

**Theorem 6.** Give labeled rectangles nonnegative weights totaling at most $T$. Suppose at every input the sum of weights of active rectangles is at most $B$, and some valid label has active weight at least $p>0$. Then

$$
 (B/p)^2\log(2T/p)=\Omega(N). \tag{7}
$$

In particular, public random families with at most $T$ records and a valid label recurring with probability at least $p$ obey (7) with $B$ the maximum expected active count.

**Proof.** Let $K=B/p\ge1$ and $k=\lceil2K\rceil$. If $k>c'N$ the conclusion follows directly, so assume the lemma applies. Take $r=\lceil D K^2\rceil$ for a sufficiently large absolute $D$. Form all ordered $r$-tuples of rectangles with replacement, intersecting their domains and multiplying their weights. Label each resulting rectangle by the list of words occurring at least $r/(2K)$ times among the tuple labels. There are at most $k$ such words.

At any input with total active weight $W$, the active tuple weight is $W^r$. Normalized by this number, it is exactly the distribution of $r$ independent draws from the active weights normalized by $W$. A valid label has individual probability at least $1/K$, so by Chernoff the fraction of tuple weight with no valid list entry is at most $e^{-r/(8K)}$.

Average over uniform inputs. The total active tuple weight in this average is at least $p^r$, and tuples with density less than $e^{-cN}$ contribute at most $T^r e^{-cN}$. If $r\log(2T/p)\le cN/2$ these small tuples contribute at most half the average for large $N$. By the lemma the fraction of total average weight with no valid list entry is then at least $e^{-Ck}/2$, contradicting the upper bound for large enough $D$. This proves (7). For the random case give each record the probability of its seed as weight. No limit on an individual seed's overlap is used. $\square$

## 6. Finite results in Lean

`../OverlapKernel.lean` proves the factorization cost rules, the doubling estimate `kernel_factor` and the telescoping bound `total_bound`. For a designated active first record satisfying minimality, `../OverlapOrders.lean` proves injectivity of the active ranks and constructs the finite-seed matrices in `transfer`. The theorems `overlap_bound` and `margin` transfer a lower bound at the reduced success level. In particular `xor_overlap` proves (1) for finite seeds assuming `AnswerHardness`, the bound (5) for a common factorization cost. In `../Concentration.lean`, `concentration_gap` derives the gap in Theorem 4 from the endpoint and derivative inequalities.

## References

1. *Finding a missing rowwise XOR word costs $\Theta(\sqrt N)$ qubits*, companion manuscript.

2. P. A. Papakonstantinou, D. Scheder and H. Song, [*Overlays and Limited Memory Communication*](https://doi.org/10.1109/CCC.2014.37), CCC 2014.

3. M. Göös, P. Kamath, T. Pitassi and T. Watson, [*Query-to-Communication Lifting for $\mathrm P^{\mathrm{NP}}$*](https://eccc.weizmann.ac.il/report/2017/024/), ECCC TR17-024, 2017.

4. H. Klauck, [*A Strong Direct Product Theorem for Disjointness*](https://arxiv.org/abs/0908.2940), arXiv:0908.2940.

5. M. Göös, T. Pitassi and T. Watson, [*Zero-Information Protocols and Unambiguity in Arthur–Merlin Communication*](https://eccc.weizmann.ac.il/report/2014/078/), ECCC TR14-078, 2014.

6. D. Gavinsky, [*The Layer Complexity of Arthur-Merlin-like Communication*](https://theoryofcomputing.org/articles/v017a008/), Theory of Computing 17(8), 2021.

7. V. Podolskii and N. V. Proskurin, [*Polynomial Threshold Functions for Decision Lists*](https://arxiv.org/abs/2207.09371), arXiv:2207.09371.

8. A. A. Sherstov, [*Algorithmic Polynomials*](https://arxiv.org/abs/1801.04607), SIAM Journal on Computing 49(6), 2020.

9. L. Chen, Y. Hu and H. Ren, [*New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String*](https://arxiv.org/abs/2511.14038), ITCS 2026.
