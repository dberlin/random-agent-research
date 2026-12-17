# A $b^{8/7-o(1)}$ wire lower bound for approximate prime factor recovery by depth-three threshold circuits

[PDF](paper.pdf) · [LaTeX](main.tex) · [ProductPacking.lean](ProductPacking.lean)

## Abstract

Given the product of two independent uniform $b$-bit primes, a circuit succeeds if its output agrees with either prime on at least a $1/2+\delta$ fraction of the bits, for fixed $\delta>0$. At depth three we prove that $O(b^{8/7-\eta})$ wires give success probability at most $\exp(-b^{\eta/8})$ for each $0<\eta<1/7$. At depth two the corresponding wire exponent is $4/3-\eta$. We give explicit superlinear exponents at every fixed depth. Internal gates are real threshold gates with unrestricted sharing; each output gate may compute any Boolean function of its incoming bits.

Chen, Santhanam and Srinivasan bounded correlation with parity and the generalized Andreev function by $n^{-\epsilon_d}$ and $\exp(-n^{\epsilon_d})$, respectively, for depth-$d$ threshold circuits with $n^{1+\epsilon_d}$ wires. Those are single-output bounds under uniform inputs. The proof combines a packing bound in short intervals with random restrictions.

## 1. Introduction

The circuit may match either factor, with the two targets coinciding on squares. It need not choose the smaller factor consistently, and on most inputs it need not give a useful answer at all. A lower bound for computing a particular bit everywhere would not by itself rule out success on this task.

**Prior bounds.** The correlation bounds of Chen, Santhanam and Srinivasan [1] give the comparison in the abstract. Kabanets and Lu [2] study simultaneous simplification under restrictions. Fan, Li and Yang [3, §8] treat multiple outputs and obtain wire bounds of the form $n^{1+\theta c^{-d}}$ for almost universal hashing in their parameter range. Those functions must satisfy a collision condition; a successful approximate answer here need not be part of an encoder or a hash family. Nor is the product distribution uniform.

**Proof outline.** In a short interval we discard a small set of products so that no Hamming ball of the relevant radius contains factors of too many remaining products. A restriction leaves the circuit with a short list of possible output words. We count errors on the sampled input before any further exposures, so that later counting does not presume independence after conditioning on the errors. Sections 2 and 3 handle the packing and the output conventions, Sections 4–7 the circuit argument, and Section 8 the formalization.

### 1.1. Model and main result

Write $B=2^{b-1}$, $X=4B^2=2^{2b}$, and $\mathcal P=\{p\text{ prime}:B\le p<2B\}$. We identify integers in $[0,X)$ with $2b$-bit words, including leading zeros. Factor words have length $b$. A pair $(P,Q)$ is uniform on $\mathcal P^2$; in particular $P=Q$ is allowed. Put $N=PQ$. The Hamming distance $d_H$ counts differing coordinates. For $0<\delta\le 1/2$ our success event is

$$
\min\{d_H(C(N),P),d_H(C(N),Q)\}\le (1/2-\delta)b. \tag{1}
$$

A threshold gate returns the sign of $\sum_i w_i x_i-\theta$, where $x_i\in\{-1,1\}$, the weights and threshold are real, and ties return $+1$. Negations and constants may be absorbed into gates. Circuits are nonuniform DAGs. Depth counts gates on an input-output path. Wires count incoming incidences, including each use of a shared result. Output taps may repeat a gate for free. We allow arbitrary single-bit Boolean gates at the output only, with no further computation on their values. A wire from an input directly to an output gate counts. There are no gates with a free vector-valued truth table.

**Theorem 1.** Fix $d\ge 2$ and $\delta$ as above. Start at $(Z,K,E)=(0,1,0)$, perform $d-2$ simultaneous updates

$$
(Z,K,E)\longmapsto (Z+2K,\ 1+Z+K,\ E+K),
$$

and put $D_d=Z+2+E+K$. For each fixed $0<\eta<1/D_d$ and each fixed wire constant, every circuit of depth at most $d$ with $W=O(b^{1+1/D_d-\eta})$ wires has probability of (1) at most $\exp(-b^{\eta/8})$ for all sufficiently large $b$. The conclusion also holds for independent random coins and a polynomial-size list of candidate words, provided each word separately obeys the wire bound with a common constant.

| Depth | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| $D_d$ | 3 | 7 | 16 | 38 | 91 |

A family with inverse-polynomial success at every sufficiently large length must eventually exceed every fixed constant times the stated wire budget.

We first prove a packing statement in the *ambient uniform cube*. We then restrict the circuit, maintaining the uniform distribution on its remaining coordinates. At no point do we assert that the bits of a random product are independent. The transfer to products is made once, at the end.

## 2. Modular deletion and list packing

Let $\rho=1/2-\delta$, $\rho'=1/2-\delta/2$. Choose

$$
2\rho'(1-\rho')<D<1/2,\qquad
\kappa=(1-H_2(D))/2,\qquad m_0=\lfloor\kappa b\rfloor,
$$

where $H_2(u)=-u\log_2 u-(1-u)\log_2(1-u)$. Partition $[0,X)$ by fixing all but the lowest $m_0$ bits, into intervals of length $L=2^{m_0}\le B$ for large $b$.

**Lemma 2 (deletion).** One can discard at most $2^{1+b+H_2(D)b+m_0}$ integers so that whenever two different remaining products lie in one interval, every choice of a prime factor of one and a prime factor of the other has distance greater than $Db$.

**Proof.** Orient a collision by the smaller product $pq$, and write the larger as $pq+\Delta$, divisible by $r$, with $p,q,r\in\mathcal P$, $0<\Delta<L$, and $d_H(p,r)\le Db$. We may count even across interval boundaries. We have $p\ne r$ since otherwise $p\mid\Delta$ and $0<\Delta<B\le p$. For fixed $p,r,\Delta$ the congruence

$$
pq\equiv-\Delta\pmod r
$$

has one residue class of solutions. The half-open interval $[B,2B)$ contains at most one member because its length is $B\le r$. Thus the two endpoints are determined by the triple consisting of $p$, the set of bits on which $p,r$ differ, and $\Delta$. This argument does not require distinct factors within a product. The number of possible masks is at most

$$
\sum_{j\le Db}\binom bj\le 2^{bH_2(D)}:
$$

indeed each such mask has probability at least $D^{Db}(1-D)^{(1-D)b}$ under independent Bernoulli-$D$ bits. Delete both endpoints of each collision and use $p<2^b$, $\Delta<L$. This proves the lemma. The discarded fraction is $\le 2^{1-\kappa b}$. $\square$

Call a product surviving Lemma 2 *separated*. For any fixed center $v\in\{0,1\}^b$, the number of separated products in an interval having some factor within $\rho'b$ of $v$ is at most

$$
J=\left\lceil\frac{D}{D-2\rho'(1-\rho')}\right\rceil. \tag{2}
$$

Indeed choose one qualifying factor per such product. For $T>0$ chosen factors let $a_i$ be the number differing from $v$ at coordinate $i$. The sum of distances over unordered pairs is $\sum_i a_i(T-a_i)$. Since $\sum_i a_i\le \rho'bT$, concavity of $x(1-x)$ and monotonicity up to $1/2$ bound this by $bT^2\rho'(1-\rho')$. The lower bound is $DbT(T-1)/2$, giving (2). This is the binary Johnson argument. It works on every subcube of the interval, and needs no assigned ordering of the two factors.

## 3. Repeated outputs and layering

If each output is a separate gate, its value can change only through one of its incoming wires. This need not bound the number of changed coordinates if a single gate is tapped many times. We remove that issue before making restrictions.

Group output coordinates by common source; allow predetermined polarity changes. Let $A$ consist of the classes larger than an integer $H$ to be chosen, identified with their union of coordinates. At most $b/H$ such sources exist, so on $A$ the output has at most $2^{b/H}$ possible patterns. Encode bits by signs and write $\langle\cdot,\cdot\rangle_A$ for their dot product restricted to $A$. For a fixed pattern $v$ and a uniform $b$-bit word $U$, the probability that $\langle v,U\rangle_A\ge\delta b/2$ is at most $\exp(-\delta^2 b/8)$ by the sign-sum tail bound (and zero if $A$ is empty). Choose $H$ so $(\ln 2)/H<\delta^2/16$. At most $2^b\exp(-\delta^2 b/16)$ words have this correlation for **any** such pattern. Exclude products having either factor among those words; even allowing arbitrary partners below $2^b$, the excluded ambient mass is $O(\exp(-\delta^2 b/16))$. This exceptional set may depend on the circuit, but not on a later restriction.

For a successful nonexcluded input the witnessing factor has correlation at least $3\delta b/2$ with the output on $A^c$. An approximation changing at most $\beta b$ of these coordinates, with $\beta=\delta/8$, still has correlation at least $\delta b$ there. Of the two completions putting a constant sign on $A$, at least one contributes nonnegative correlation on $A$. Hence one completed center has distance at most $\rho'b$ from that same factor.

From now on compute only the coordinates in $A^c$. Duplicate final gates if needed, at factor at most $H$ in their incoming wire cost; a threshold source used internally may be retained as well. Use identity threshold gates on skip wires and at short output paths, placing arbitrary Boolean gates last. Input or constant taps can be padded at cost $O_d(b)$. The resulting strictly layered depth-$d$ circuit has separate final gates and at most $W_*=O_{d,\delta}(W+b)$ wires. Erase unused gates and propagate constants. In particular the number of nonconstant gates in any bottom layer is at most $W_*$. In what follows, combining repeated inputs, substituting literals and deleting gates do not increase this bound.

## 4. Two restriction estimates

A restriction keeps each input independently with probability $p=1/L_0$, $L_0$ a positive integer, and fixes the others to independent uniform signs. Write $s$ for the Euclidean norm of the live weights and $\theta'$ for the threshold after subtracting fixed contributions. For $t>0$ say that the gate is *balanced* if $s>0$ and $|\theta'|<ts$.

**Lemma 3 (rank estimate).** For any real weights and threshold,

$$
\Pr[\text{balanced}]\le C(1+t)\sqrt p
$$

for an absolute $C$.

**Proof.** Assign each coordinate independently to a uniform bin among $L_0$ bins and choose an independent uniform bin to keep. Conditional on the chosen bin's label this gives the prescribed restriction law. Condition instead on the partition, and order bins by decreasing weight norm, breaking ties deterministically. Suppose the live bin has rank $j$ and norm $s>0$. Each preceding bin of norm $u\ge s$ has a signed sum $Y$ with second moment $u^2$ and fourth moment at most $3u^4$ (expand, retaining even multiplicities). Cauchy–Schwarz on $Y^2\mathbf1_{|Y|\ge u/2}$ gives probability at least $3/16$ of magnitude at least $u/2$. The bin sums are independent. Except with probability $\exp(-\Omega(j))$ there are $\Omega(j)$ preceding magnitudes at least $s/2$ for $j\ge2$, by the binomial lower tail; bounded ranks can use probability one.

Conditional on the magnitudes, the nonzero signs remain independent and fair by symmetry. Fix all signs but those of $k=\Omega(j)$ selected sums. The possible positive-sign sets whose signed sums fall in any interval of length strictly less than $s$ form an antichain: proper inclusion increases the sum by at least $s$. Each antichain in the subsets of $k$ elements has size at most $\binom k{\lfloor k/2\rfloor}$, since a chain of initial segments of a random permutation meets it at most once and hits a given $r$-set with probability $1/\binom kr$. The central binomial bound gives probability $O(1/\sqrt k)$. Cover the balanced interval of length $2ts$ by $O(1+t)$ such intervals. Average the resulting $O((1+t)/\sqrt j)$ over the uniform rank, using $\sum_{j\le L_0}j^{-1/2}\le2\sqrt{L_0}$. Zero-norm bins contribute nothing. $\square$

For reference, a uniform sign sum of norm $s>0$ has either one-sided tail at $ts$ bounded by $\exp(-t^2/2)$, by $\cosh u\le\exp(u^2/2)$ and exponential Markov. Thus an unbalanced gate admits a constant approximation of that accuracy, including the threshold tie convention. Set $t=\sqrt{40\ln b}$ and $q=b^{-20}$. For each restricted gate select a constant with error at most $q$ under uniform completion if possible; failing that, select a signed live variable with that error if possible; otherwise call the gate *hard*. Choices use only its own restriction and a fixed tie rule. If $f_g$ and $h_g$ are original and live fan-in, respectively, then

$$
\Pr[\text{literal}]\ll t\sqrt p,\qquad
\mathbb E[h_g\mathbf1_{\rm hard}]\ll f_g p\,t\sqrt p. \tag{3}
$$

The first bound follows from Lemma 3. For the second, condition on a particular coordinate being live. If the two children under its possible signs each admitted a $q$-accurate constant, they would give a $q$-accurate unary function, necessarily a constant or signed literal. Hardness therefore forces a balanced child. Apply Lemma 3 to each child on the other coordinates, then sum over the charged live coordinates. This avoids treating live fan-in and balance as independent.

**Lemma 4 (bounded read).** Suppose $Z_g\in[0,1]$ are functions of independent coordinates, each coordinate used by at most $R\ge1$ functions. With $\mu=\sum_g\mathbb E Z_g$,

$$
\Pr\left[\sum_g Z_g>T\right]\le
\exp\left(\frac{(\mathrm e-1)\mu-T}{\lceil R\rceil}\right).
$$

**Proof.** Put $r=\lceil R\rceil$. For nonnegative functions $u_g$ with these dependencies, $\mathbb E\prod_g u_g\le\prod_g(\mathbb E u_g^r)^{1/r}$. Integrate one coordinate at a time, applying Hölder to the at most $r$ affected functions with extra factors one; the new functions are their conditional $L^r$ norms and still have the required dependencies. Use $u_g=\exp(Z_g/r)$, $\exp(z)\le1+(\mathrm e-1)z$ on $[0,1]$, and Markov's inequality. $\square$

## 5. Removing one internal layer

Write $a=1/D_d$, $\gamma=\eta/2$, so $W_*=O(b^{1+a-2\gamma})$. Work in a fixed interval of §2 under its uniform input measure. An exposure means revealing a coordinate of an initially uniform input, not selecting its value to favor the circuit. A state $(z,k,e)$ starts at $(0,a,0)$ and maintains

* $m=\Theta(b^{1-z})$ independent free coordinates on a subcube;
* read at most $R=b^{k-\gamma}$ into the current bottom gates;
* prior guess strings of total length at most $b^e$ bits (none initially).

Initially expose the inputs of read greater than $R$, at most $W_*/R=O(b^{1-\gamma})=o(m_0)$ of them. The other bits outside the interval were already fixed. Constants in dimension bounds can depend on the fixed parameters but not on the exposed values.

For each of the first $d-2$ layers update

$$
(z',k',e')=(z+2k,\ a+z+k,\ e+k).
$$

Use $p=1/\lceil b^{2k}\rceil$, $M=mp$, $G=b^{e+k-\gamma/2}$, $C=b^{k'-\gamma}$. At the terminal state $z+2a+e+k=1$ by construction. At any earlier state $z'+2a+e'+k'\le1$ since the entries never decrease. Hence here $M=\Theta(b^{1-z'})\gg G$, in fact $G=o(M)$, and $G/R=b^{e+\gamma/2}$.

For a bottom gate $g$ let $s_g$ count outgoing wires. Sample the restriction and the actual completion together using independent pairs (mask, sign) per coordinate. Let $I_g$ be the indicator of an actual disagreement for a selected constant or literal, zero for a hard gate. The following three sums have the indicated bounds:

| Summand $Z_g$ | Upper bound for $\sum_g\mathbb E Z_g$ | Target |
|---|---|---|
| $\mathbf1_{\rm hard}\min(1,h_gG/M)$ | $O(GRt\sqrt p)=o(G)$ | $G/10$ |
| $\mathbf1_{\rm literal}\min(1,s_g/C)$ | $O(W_*t\sqrt p/C)=o(M)$ | $M/10$ |
| $I_g$ | $O(W_*q)=o(G)$ | $G/10$ |

Indeed $\sum f_g\le mR$, $\sum s_g\le W_*$, and (3) gives the first two lines. In the second line the ratio to $M$ is $O(t b^{-\gamma})$ by the update for $k'$. For the last line average the conditional error over the restriction. Each summand uses only the pairs incident to its gate. Lemma 4 bounds the probability of any target violation by $\exp(-\Omega(b^{e+\gamma/2}))$. The same bound covers having fewer than $M/2$ live inputs by Chernoff. Here and below statements with real targets have their literal integer meanings.

When the restriction-dependent targets hold, perform these operations:

1. Expose all live inputs of hard gates with $h_g<M/G$. Their union costs at most $M/10$ coordinates by the first sum. Guess the values of all other hard gates, at most $G/10$ bits.
2. Expose the selected variables of literal replacements with $s_g\ge C$, at most $M/10$ coordinates. The remaining literal wires total at most $MC/10$. Expose any variable used more than $C$ times by them, costing at most another $M/10$ coordinates.
3. Keep exactly $\lfloor M/6\rfloor$ free coordinates by exposing any excess in a fixed order. Enumerate every set of at most $G/10$ erroneous replacement gates and reverse the corresponding substituted signs. Together with the hard guesses this costs $O(G\log b)$ bits because gate counts are polynomial. Guess descriptions can be padded to a common length. Since $k>0$, prior and new descriptions together fit $b^{e'}$ bits for large $b$.

This removes a layer without increasing wire count, leaving the required read and dimension. On the complement of the three failure events some branch agrees exactly with all actual bottom outputs. **We never expose bits according to the actual error set.** The third target is charged before any additional exposures. For each guessed string we bound the child on its *whole* remaining subcube, not conditional on that string being accurate or on the error target. This is valid because exposure choices for that string use no unexposed values. A union bound over guesses therefore covers the original success event outside the charged failures. Conditioning instead on the guesses being true could arbitrarily bias the remaining signs.

## 6. The terminal two layers

Now the bottom gates are thresholds and the top gates may be arbitrary. Set $p=1/\lceil b^{2a}\rceil$, $M=mp$, $G=b^{e+k-\gamma/2}$. The terminal identity gives $M=\Theta(b^{e+k})$, so $G\log b=o(M)$. Approximate each bottom gate by a best constant on its restricted subcube. If $I_g$ records actual disagreement, then $\mathbb E I_g\ll t\sqrt p+q$ by Lemma 3 and the sign tail. Use

$$
Z_g=I_g\min(1,s_gG/b).
$$

The expectation sum is $O((t\sqrt p+q)W_*G/b)=o(G)$. Thus except with probability $\exp(-\Omega(b^{e+\gamma/2}))$ the sum is at most $\beta G$ and at least $M/2$ variables remain. Enumerate the disagreeing gates of fanout at least $b/G$ (at most $\beta G$ gates) and flip just their constants. All uncorrected disagreements together affect at most $\beta b$ outgoing wires, hence at most that many separate top coordinates. This uses no assumption on the functions in the top gates.

Each choice gives a fixed word on $A^c$ and, by §3, two completed centers. There are $2^{O(G\log b)}$ such centers. Under uniform completion on the entire restricted subcube, (2) bounds successful separated nonexcluded inputs by at most $J$ per center. The resulting fraction is at most

$$
J\,2^{O(G\log b)-M/2}=2^{-\Omega(M)}.
$$

As before the exceptional probability was charged under the joint law of restriction and actual input, not under a law conditioned on a list of disagreements.

## 7. Accounting and transfer

At a state with prior budget $b^e$, its failure bound may be multiplied by at most $2^{b^e}$, giving $\exp(-\Omega(b^{e+\gamma/2}))$ even after the union. To see why there is no additional factor for exposed bit strings, fix prior guess descriptions and average over the restriction coins and the uniform exposed values along that branch. Every conditional bound is uniform in those values. Invalid descriptions can be ignored. Summing over the fixed number of levels, including the terminal packing term, gives ambient success mass on the retained inputs at most $\exp(-\Omega(b^{\gamma/2}))$. This includes averaging over the initial interval and high-read exposures. Adding the two exceptional product sets costs $\exp(-\Omega(b))$.

By unique factorization each integer is the product of at most two ordered pairs in $\mathcal P^2$. The prime number theorem gives $|\mathcal P|=\Theta(B/b)$, so the probability of a product event is at most $2X/|\mathcal P|^2=O(b^2)$ times its ambient uniform mass. This polynomial loss and a polynomial list size are absorbed on replacing $\gamma/2=\eta/4$ by $\eta/8$. Fixing independent coins before applying the argument and then averaging proves the randomized statement. This completes Theorem 1. $\square$

For depth three the sole update in integer units is $(0,1,0)\to(2,2,1)$, giving $D_3=7$. In general the linear part on $(Z,K)$ has eigenvalues $1\pm\sqrt2$, and $E=Z/2$, so $D_d=\Theta((1+\sqrt2)^d)$. This calculation does not make constants uniform for growing depth.

## 8. Finite lemmas in Lean

The accompanying Lean 4 module `ProductPacking.lean` proves uniqueness of the cofactor, injectivity of the bit-mask collision code, a bound for the explicit union of deleted endpoints, equality of bit distance with mask cardinality, the binary Johnson inequality and its application to arbitrary surviving lists of products (`deleted_bound`, `product_list`). It leaves the mask count as the cardinality of the finite mask family. The proof of the circuit bound combines this finite estimate with the entropy bound, random restrictions, concentration and the change to the prime-product distribution.

The read bound in Section 4 is a special case of read-limited concentration [4]. The rank estimate is proved here to make the restriction parameters explicit. Arithmetic coding by forward multiplication [5, §5] uses separation of codewords; our packing statement instead separates factors of nearby products after deletion. The distribution change in Section 7 uses the prime number theorem [6].

## References

1. R. Chen, R. Santhanam and S. Srinivasan, [*Average-Case Lower Bounds and Satisfiability Algorithms for Small Threshold Circuits*](https://theoryofcomputing.org/articles/v014a009/), Theory of Computing 14(9), 2018, especially §4.
2. V. Kabanets and Z. Lu, [*Satisfiability and Derandomization for Small Polynomial Threshold Circuits*](https://eccc.weizmann.ac.il/report/2018/115/), ECCC TR18-115, §3.2, simultaneous bottom-layer restrictions.
3. Z. Fan, J. Li and T. Yang, [*The Exact Complexity of Pseudorandom Functions and the Black-Box Natural Proof Barrier for Bootstrapping Results in Computational Complexity*](https://eccc.weizmann.ac.il/report/2021/125/revision/1/download), ECCC TR21-125, revision 1, §8, especially Lemma 8.4 and Corollary 8.6.
4. D. Gavinsky, S. Lovett, M. Saks and S. Srinivasan, [*A Tail Bound for Read-k Families of Functions*](https://arxiv.org/abs/1205.1478).
5. A. Gál et al., [*Tight Bounds on Computing Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*](https://www.ccs.neu.edu/home/viola/papers/ecc-ckt.pdf), especially §5.
6. For the classical prime number theorem, see G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
