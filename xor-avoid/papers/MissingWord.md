# Finding a missing rowwise XOR word costs $\Theta(\sqrt N)$ qubits

## Abstract

Alice and Bob each hold $N=2^n$ words of $n+1$ bits. They must output any word absent from the $N$ XORs of corresponding entries. For every fixed $1/2<s<1$, success at least $s$ on every input costs $\Theta_s(\sqrt N)$ qubits. The lower bound allows arbitrary prior entanglement. More generally, any family of nonnegative answer matrices with pointwise sum at most one and valid mass at least $s$ has a member of factorization norm $2^{\Omega_s(\sqrt N)}$. A uniform guess has worst-case success $1/2$.

For testing a candidate, the symmetric composition bounds of Chakraborty et al. and Suruga give $O(\sqrt N\log N)$ qubits by charging exact equality on each word. We obtain $O_s(\sqrt N)$ for the search problem, including the cost of preparing the entanglement, by combining noisy equality tests with a distributed reflection. For the lower bound we vary the number of occurrences of a proposed answer and use two specially weighted multiplicities to force a polynomial degree of $\Omega_s(\sqrt N)$.

## 1. The problem and the bounds

Let $N=2^n$, $G=\mathbb F_2^{n+1}$, $q=|G|=2N$, and $X=G^N$. Alice receives $x\in X$ and Bob receives $y\in X$. An answer $z\in G$ is valid if $x_i+y_i\ne z$ for every $i$. Addition is bitwise XOR. We count communication, not local computation. One party may announce the answer; making it known to both adds at most $n+1$ bits. No particular missing word is prescribed.

For a real matrix $P$ let $\gamma_2(P)$ be the infimum of $\max_x\|a_x\|_2\max_y\|b_y\|_2$ over factorizations $P(x,y)=\langle a_x,b_y\rangle$. We use logarithms to base two unless indicated otherwise.

**Theorem 1.** Fix $1/2<s<1$. Suppose $P_z:X\times X\to[0,1]$ satisfy, on every input,

$$
 \sum_{z\in G}P_z(x,y)\le1,\qquad
 \sum_{z\notin\{x_i+y_i:1\le i\le N\}}P_z(x,y)\ge s.
$$

Then $\max_z\log(2+\gamma_2(P_z))=\Omega_s(\sqrt N)$. In particular a quantum protocol with success at least $s$ requires $\Omega_s(\sqrt N)$ qubits, even with prior entanglement. Conversely $O_s(\sqrt N)$ qubits suffice without prior entanglement or shared randomness.

The threshold matters: a uniformly random word succeeds with probability at least $1/2$ and has constant answer matrices. The theorem allows aborts and does not require that the answer distribution depend only on $x+y$. The communication lower bound follows by testing whether the protocol output equals $z$: the acceptance matrix of a $c$-qubit protocol has factorization norm at most $2^c$ by Linial and Shraibman [1], Lemma 10.

For a proposed $z$, testing whether $x_i=y_i+z$ for some $i$ is the exists-equal problem of Sağlam and Tardos [2]. It is the OR of $N$ equality tests on $(n+1)$-bit words. For symmetric outer functions, Chakraborty et al. [4, Theorem 1.2] and Suruga [5, Theorem 1] bound communication by the product of the outer quantum query cost and the inner exact communication cost, up to constants. Using $O(\sqrt N)$ queries for OR and exchanging a word for exact equality gives $O(\sqrt N\log N)$ qubits for this test. A constant number of random proposals suffices for fixed $s$. Sections 5 and 6 replace exact word comparisons during amplification by noisy fingerprints. The analysis combines bounded-error search [3] with distributed amplification [4, Section 3], controlling the component of the reflection along a fresh entangled seed.

A different missing-string relation studied by Chen, Hu and Ren [8, Theorem 1.4] forbids all $m^2$ cross-pairs of two lists of $m$ words of length $d$. They prove an $\Omega(m)$ communication bound for classical protocols with postselection at error at most $2^{-5d}$ when $20d\le m<2^{d/2}$. Here only aligned pairs are forbidden and the error can be any fixed constant below one half and above zero.

## 2. A family of multiplicity experiments

Write $F_z(g)=\mathbb E_x P_z(x,x+g)$ with $x$ uniform on $X$. The two inequalities of Theorem 1 still hold for $F_z$ on each $g$, with the set of entries of $g$ as the forbidden set. Put $m=\lfloor N/4\rfloor$. Choose constants $0<\eta<1/16$ and $a>0$ small compared with $s-1/2$, in that order. Two fixed integers $3\le k<M$ will be chosen below; put $r=2M-k$ and take $N$ large enough that $r\le m$.

Independently for each word choose a heavy multiplicity $j$, $2\le j\le m$, with probability

$$
 p_j=\frac{a}{j^3}+\frac{a}{M}\,\mathbf 1_{\{M,r\}}(j).
$$

Otherwise call the word a default, with probability $p_*=1-\sum_jp_j$. A default contributes zero heavy slots. The expected number of heavy slots per word is at most $4a$, since $r<2M$. In the base experiment, if the total $R$ of heavy slots is at most $N$, fill the remaining $N-R$ slots with distinct uniformly sampled defaults, then permute all slots uniformly. Discard larger totals without renormalizing. In particular $\Pr[R\le\eta N]\ge1-8a/\eta$.

For each $z$ perform a separate experiment: sample only the other words' heavy multiplicities, retaining totals $R'\le\eta N$. Force exactly $w$ copies of $z$ and fill the remaining $N-R'-w$ slots by distinct uniform defaults other than $z$. Permute uniformly. Let $h_z(w)$ be the expectation of $F_z$ with discarded draws contributing zero, and set $H(w)=\sum_z h_z(w)$ for $0\le w\le m$.

**Lemma 2.** For constants independent of $k,M,N$, we have $0\le H(0),H(1)\le C$, $H(0)-H(1)\ge g>0$, and

$$
 0\le H(w)\le w^3/a\quad(2\le w\le m),\qquad H(M),H(r)\le M/a.
$$

**Proof.** Condition on the other heavy words, numbering $h$ and occupying $R'$ slots. When $z$ is a default, its chance of appearing once is $u=(N-R')/(2N-h)$. On retained draws $(1-\eta)/2\le u\le1/2$, since $h\le R'$. Conditioning on presence or absence gives precisely the corresponding forced experiment. Every absent word in a base draw with $R\le\eta N$ is a retained default. Summing its score, and separately summing singleton scores, gives

$$
 s(1-8a/\eta)\le p_*\frac{1+\eta}{2}H(0),\quad
 p_*\frac{1-\eta}{2}H(1)\le1-s,\quad
 p_* H(0)/2\le1.
$$

The first two separate the scores by a positive constant for the stated choices. For $w\ge2$ the event that $z$ is heavy of multiplicity $w$ and the other total is retained has the forced law with weight $p_w$. Each corresponding answer is invalid. Hence $p_w H(w)\le1-s$, proving both bounds. $\square$

## 3. Fourier truncation

Use characters $\chi_i$ on $X$, with the index $i$ itself in $X$, and let $d_i$ count its nonzero rows. Fourier coefficients use the uniform probability measure. For a factorization of $P_z$, averaging over the two independent shares in the Fourier transform gives

$$
 \widehat F_z(i)=\langle\widehat a(i),\widehat b(i)\rangle,
 \qquad \sum_i|\widehat F_z(i)|\le\gamma_2(P_z).
$$

Indeed $\chi_i(x+y)=\chi_i(x)\chi_i(y)$, and Cauchy–Schwarz and Parseval bound the sum by the product of the two maximum vector norms. One may equivalently use the matrix $W_{ix}=\chi_i(x)/|X|$: its column Gram matrix is $I/|X|$, and the joint probability of the shares in a forced experiment is $\sum_i W_{ix}W_{iy}t_{zi}(w)$, where $t_{zi}$ is the unnormalized expectation of $\chi_i(g)$ in that experiment.

**Lemma 3.** On the integer grid $0\le w\le m$, $t_{zi}(w)$ agrees with a polynomial of degree at most $d_i$ and has absolute value at most $\exp(-c d_i)$ for an absolute $c>0$ and all sufficiently large $N$.

**Proof.** First fix the retained heavy data and place their slots uniformly. Suppose $b$ of the supported positions remain among $D=N-R'$ available positions. The probability that exactly a prescribed subset of $j$ of these $b$ positions receives $z$ is

$$
 \frac{(w)_j(D-w)_{b-j}}{(D)_b},\qquad (x)_j=x(x-1)\cdots(x-j+1).
$$

The other supported positions receive a uniform injection from the default pool, independently of $w$ given the pattern. This proves the degree bound after averaging, including patterns of probability zero.

For decay, fix the heavy multiplicities but not their positions. Reveal the types (heavy, forced, singleton) of $b_0=\lceil d_i/16\rceil$ specified supported positions in order. At each step the conditional probability of a singleton is at least $1/2$ for large $N$: there were at least $(1-\eta-1/4)N$ singletons. For every singleton so exposed pair its slot with a distinct unused slot in a uniform permutation of the default pool. There are at least $N-1$ unused slots. Reveal these pairs first, as unordered pairs of letters, then fill all other slots. The orientations are independent fair coins. For each pair, a disagreement of the nontrivial character at its supported position makes the conditional expectation zero, since the other slot is unused.

The initial alphabet has $N$ letters of each sign for every nontrivial row character. The exclusion of the heavy words and $z$, and the exposure of earlier pairs, remove at most $\eta N+1+2b_0$ letters. Thus, given the first letter of a new pair, the probability of a different sign on the second is at least $1/4$. Equivalently expose each type and, for a singleton, its pair before moving to the next type; the type permutation and the permutation of defaults are independent. The chance of no cancellation is at most $(1-1/8)^{b_0}$. This bound survives averaging and discarding. For $d_i=0$ use the mass bound one. $\square$

Set $G_0=\max_z\gamma_2(P_z)$. Truncating the expansion $H(w)=\sum_{z,i}\widehat F_z(i)t_{zi}(w)$ to $d_i\le d$ gives a polynomial $P$ of degree at most $d$ with

$$
 |P(w)-H(w)|\le qG_0\exp(-cd) \qquad(0\le w\le m, w\text{ integral}).
$$

## 4. Three calibration points

The polynomial need not approximate a Boolean function. We use the two added atoms in the multiplicity law to control its curvature. For any function $f$ on the grid write

$$
 D_f(x)=f(x)+(x-1)f(0)-xf(1).
$$

Choose $0<\epsilon<g/8$. For fixed $k$ large enough in terms of $C,g$ we have $D_H(k)-2k\epsilon\ge kg/2$. Choose $\tau>0$ with $4\tau k(k-1)\le kg/2$. Next choose $M$ sufficiently large that

$$
 |D_H(x)|+2x\epsilon\le \tau x(x-1)\qquad(x=M,r).
$$

This is possible since the left side is $O(M/a)$ at both points. All earlier choices are uniform in $M$. By Lemma 2 a constant $L>0$ suffices for

$$
 |D_H(2)|+4\epsilon\le2L,\qquad
 |D_H(x)|+2x\epsilon\le Lx(x-1)^2\qquad(3\le x\le m).
$$

**Lemma 4.** Any polynomial $P$ approximating $H$ to error at most $\epsilon$ on the grid has degree $\Omega_s(\sqrt N)$.

**Proof.** Successive divisions at $0,1,2$ give

$$
 D_P(x)=x(x-1)R(x),\qquad R(x)=b+(x-2)Q(x),
$$

where $Q$ has degree at most $d=\deg P$. For $x\ge1$ the perturbation of $D_H(x)$ is at most $2x\epsilon$. Thus $|b|\le L$, $|Q(x)|\le Lx/(x-2)\le3L$ on the integer grid from 3 to $m$, and

$$
 R(k)\ge4\tau,\qquad |R(M)|,|R(r)|\le\tau.
$$

If $d^2>(m-3)/2$ we are done. Otherwise let $U$ be the maximum of $|Q|$ on the real interval $[3,m]$. Markov's polynomial inequality [6], Theorem 6, bounds the maximum derivative magnitude by $2d^2 U/(m-3)$. Comparing a maximizing point to a nearest integer gives $U\le3L+d^2U/(m-3)$, hence $U\le6L$. In particular $Q$ is Lipschitz there with constant $\lambda=12Ld^2/(m-3)$.

Since $k+r=2M$, the constant and affine terms cancel in the second difference:

$$
 \begin{aligned}
 \tau&\le R(k)-2R(M)+R(r)\\
 &=(k-2)(Q(k)-Q(M))+(r-2)(Q(r)-Q(M))\\
 &\le (k-2)\lambda(M-k)+(r-2)\lambda(r-M).
 \end{aligned}
$$

All three points are fixed independently of $N$. This forces $d^2=\Omega_s(N)$. $\square$

Taking $d=\lceil c^{-1}\ln(q(2+G_0)/\epsilon)\rceil$ in the truncation proves the norm lower bound, since $\log q=o(\sqrt N)$.

### A discrete proof of the grid estimate

Square-spaced interpolation nodes give the same grid obstruction using only integer evaluations. Fix a positive integer $h$ so large that $\lambda=48L/h$ makes the last upper bound in Lemma 4 strictly less than $\tau$. If $2h(d+1)^2>m-3$ we already have the required degree bound for large $N$. Otherwise, from each grid point $x$ between 3 and $m$ we can fit $x+a j^2$ in the grid for $1\le j\le d+1$, taking $a=h$ or $-h$ toward the longer side.

For a second grid point $y$, if $|x-y|\ge h/2$ the estimate $|Q(x)-Q(y)|\le\lambda|x-y|$ follows from $|Q|\le3L$. Otherwise write $Q(z)-Q(y)=(z-y)V(z)$ and set $D=d+1$ and $P_*(t)=hV(x+at^2)$. This polynomial has degree less than $2D$. For $1\le |j|\le D$ integral, $|x+aj^2-y|\ge hj^2/2$, so $j^2|P_*(j)|\le12L$. The centered difference

$$
 \sum_{j=-D}^D(-1)^{D-j}\binom{2D}{D+j}P_*(j)=0
$$

has its largest absolute coefficient at zero. Dividing by it gives $|P_*(0)|\le24L\sum_{j=1}^D j^{-2}\le48L$, where $j^{-2}\le2/j-2/(j+1)$. This proves the desired grid estimate with no appeal to a continuous extension.

## 5. Testing a proposed word

An ordinary quantum search can accumulate error if every exact equality test is replaced by a noisy one. For a fixed candidate $z$ the two local labels are $(i,x_i)$ and $(j,y_j+z)$. Equality certifies a hit and includes the requirement $i=j$. We will always verify a measured hit exactly. Initially the parties share $n$ EPR pairs, the maximally entangled state $N^{-1/2}\sum_i |i,i\rangle$. All entanglement costs are accounted for below.

For $h$ fingerprint bits use $h$ fresh shared uniform binary linear forms on the labels. Sharing the seed coherently means using one EPR pair per random bit, controlling the local computation by the local half in the computational basis. Alice sends her $h$ evaluations and Bob sets a flag for equality with his evaluations. All computation is reversible and work registers may be retained. Equal labels always pass; for any distinct labels the squared norm passing is $2^{-h}$. This remains true as an upper bound on the total false mass of any superposition independent of the fresh seed, since the two index registers are retained. In a recheck the new flag requires both the old flag and fingerprint agreement.

**Lemma 5.** Suppose the specified starting state $|\psi\rangle$ consists of $\ell$ EPR pairs and locally zero workspace. Put $R=2|\psi\rangle\langle\psi|-I$. For any positive integer $h$ and $0<\xi<1$, there is a distributed unitary using $O(h+1)$ qubits of communication and a fresh seed of $O(\log(\ell+2)+\log(1/\xi)+h)$ EPR pairs whose compression to the initial seed state differs in operator norm by at most $2\xi$ from

$$
 (1-2^{-h})R+2^{-h}I.
$$

Temporary clean local work used for this operation is restored.

**Proof.** For a tensor Pauli $P$ on $\ell$ qubits, test the $+1$ eigenspace of $P\otimes\overline P$. These bilateral operators commute, even if their local factors anticommute. A common basis consists of the $4^\ell$ Bell states obtained by applying a Pauli to one side of the given EPR pairs. The intended vector passes every test. Every other Bell vector passes exactly half of the possible tests: the sign is its Pauli commutation character, and multiplication by an anticommuting Pauli interchanges the signs.

Choose a list of $h$ independent tests. On zero workspace give phase $+1$ if all pass and $-1$ otherwise. On the orthogonal workspace sector use phase $+1$ only if $h$ extra independent shared seed bits are all zero. The mean phase off the specified vector is $-1+2\cdot2^{-h}$, giving the stated ideal compression. The local zero predicates are combined coherently. For each bilateral test Alice computes the local eigenbit coherently, sends it to Bob to XOR with his local eigenbit into a clean target, receives it back and uncomputes it. Bob also uncomputes his local eigenbit. This extracts the joint eigenbit without retaining the local ones. Extract the joint bits sequentially, apply the phase and reverse the extraction. These operations take constant communication per test.

For a shorter seed, fix a table of $J$ lists, with $J$ a power of two of order $(\ell+1)/\xi^2$ times a sufficiently large absolute constant. Independent sampling, Hoeffding's inequality [7] and a union bound over the Bell basis give a table whose pass fractions are within $\xi$ of their means on every basis vector. Use a coherent shared uniform table address and the extra $h$ bits. Compression, that is, taking the matrix element between the initial seed bra and ket, averages the phase operators. Simultaneous diagonality gives the operator norm estimate. The table is fixed by the parameters alone and can be found by exhaustive local search. No measurement or postselection on the seed is performed. $\square$

## 6. Noisy amplification and communication

Let $A_0$ be the first fingerprint test with ten bits. For $A_j$ denote its specified starting state by $|\psi_j\rangle$, and let $u_j$ be the norm in the true flagged subspace, $b_j$ the squared norm in the false flagged subspace and $p_j=u_j^2+b_j$ the total flag probability. In this section these probabilities are unrelated to the multiplicity law. If a hit exists, $u_0\ge1/\sqrt N$.

Apply $A_j$, flip the flag sector's phase, apply $A_j^\dagger$, perform Lemma 5 on the old starting registers with $h=j+10$, $\xi=N^{-3}$, and apply $A_j$ again. Finally recheck with $j+11$ fresh fingerprint bits. This defines $A_{j+1}$. All old seeds belong to the old starting registers; the seed used for the new reflection is not touched by the last copy of $A_j$. In particular the recursive calls reuse the same old registers, not three separate starting states.

Write $e_j=2^{-j-10}$. For the exact reflection, the projection back onto the flagged subspace after amplification is the old flagged vector multiplied by $3-4p_j$: the overlap of the phase-flipped state with the old state is $1-2p_j$. With the identity in place of the reflection the factor is $-1$. Projecting analytically onto the initial fresh seed gives the convex combination of those amplitudes, with norm error at most $2\xi$. Orthogonal components cannot reduce the true norm, and a recheck never discards equal labels. Thus

$$
 u_{j+1}\ge (3-4(p_j+e_j))u_j-2\xi,\qquad b_j\le2^{-j-10}.
$$

The two index registers need not agree after an imperfect reflection. This is why the equality test includes the indices.

Take $K=\lceil\log_9 N\rceil+1$. If $\sum_{j<K}u_j^2<1/16$, the losses $l_j=4(p_j+e_j)/3$ sum to at most $1/2$, since $\sum_{j<K}(b_j+e_j)\le1/16$. The recurrence implies by induction

$$
 u_K\ge3^K\left(\left(1-\sum_{j<K}l_j\right)u_0-\xi\right)+\xi.
$$

Indeed, on multiplying the corresponding bound for $j$ by $3(1-l_j)$ and subtracting $2\xi$, the two surplus terms are $3^{j+1}l_j u_0\sum_{i<j}l_i$ and $3(3^j-1)l_j\xi$, both nonnegative. The displayed bound exceeds one for all sufficiently large $N$ when a hit exists. Hence running independent copies of $A_0,\ldots,A_{K-1}$ and verifying each flagged pair exactly finds a hit with probability at least $1-\exp(-1/16)$. Small sizes can be handled by exchanging the lists.

Excluding seed preparation, $C_{j+1}\le3C_j+O(j+1)$, so the communication summed over all lengths is $O(3^K)=O(\sqrt N)$. Final verification costs $O(\log^2 N)$ in total. The number $\ell_j$ of initial EPR pairs for $A_j$ starts at $O(\log N)$ and increases by $O(\log(\ell_j+2)+(j+1)\log N)$ per level. Consequently $\ell_K=O(\log^3 N)$, and preparing every required start from scratch costs $O(\log^4 N)$ qubits, which is absorbed by $O(\sqrt N)$.

Finally Alice proposes a constant number $L_s$ of independent uniform words, sending them to Bob. With probability at least $1-2^{-L_s}$ at least one is absent. Repeat the hit test independently a constant number of times per candidate so that the probability of overlooking any present candidate is at most $(1-s)/2$. Take $2^{-L_s}\le(1-s)/2$ and return the first candidate with no verified hit, or abort if there is none. This proves the upper bound of Theorem 1.

## 7. Finite results in Lean

In `../Spectrum.lean`, `diagonalize` and `spectral_budget` derive the kernel identity and coefficient budget from column orthogonality and bounds on average factor energies. The file also bounds the degree and error of truncation. `grid_gap` in `../GridGap.lean` proves the second-difference obstruction, and `square_smooth` in `../SquareGrid.lean` proves the discrete Lipschitz estimate. Given the calibration inequalities, separation and room for the grid nodes, `planted_bound` in `../MissingWord.lean` gives $\epsilon<qG_0\rho$ for tail bound $\rho$. The lemma `calibration` compares the scores at zero and one.

In `../Amplification.lean`, `compressed_gain`, `success` and `communication` derive the scalar gain, accumulated success and cost bounds from the amplification recurrences.

## References
1. N. Linial and A. Shraibman, [*Lower Bounds in Communication Complexity Based on Factorization Norms*](https://www2.mta.ac.il/~adish/Pubs/Papers/ccfn.pdf), Lemma 10.

2. M. Sağlam and G. Tardos, [*On the communication complexity of sparse set disjointness and exists-equal problems*](https://arxiv.org/abs/1304.1217), arXiv:1304.1217.

3. P. Høyer, M. Mosca and R. de Wolf, [*Quantum Search on Bounded-Error Inputs*](https://arxiv.org/abs/quant-ph/0304052), Section 2.

4. S. Chakraborty, A. Chattopadhyay, P. Høyer, N. S. Mande, M. Paraashar and R. de Wolf, [*The Role of Symmetry in Quantum Query-to-Communication Simulation*](https://arxiv.org/abs/2012.05233), Theorem 1.2 and Section 3.

5. D. Suruga, [*Matching upper bounds on symmetric predicates in quantum communication complexity*](https://arxiv.org/abs/2301.00370), Theorem 1.

6. M. Bun and J. Thaler, [*Approximate Degree in Classical and Quantum Computing*](https://people.cs.georgetown.edu/jthaler/adegFnT.pdf), Theorem 6.

7. W. Hoeffding, [*Probability Inequalities for Sums of Bounded Random Variables*](https://doi.org/10.1080/01621459.1963.10500830), J. Amer. Statist. Assoc. 58 (1963), 13–30.

8. L. Chen, Y. Hu and H. Ren, [*New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String*](https://arxiv.org/abs/2511.14038), ITCS 2026, Article 37.
