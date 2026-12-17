# Predicting prime factor bits on input-dependent positions requires superlinear wires in bounded-depth threshold circuits

[PDF](paper.pdf) · [LaTeX](main.tex) · [AlignedCells.lean](AlignedCells.lean) · [SignedDigits.lean](SignedDigits.lean)

## Abstract

A depth-$d$ threshold circuit receives the product of two independent uniform $b$-bit primes. It chooses which positions to predict and may abstain elsewhere. If it predicts $t>0$ bits, we bound the probability that its agreement with either factor exceeds $t/2$ by at least $\sqrt{Rt}$. For every fixed $d$, some $C,\epsilon,c>0$ give a bound of $\exp(-R^c)$ for circuits with at most $bR^\epsilon$ wires whenever $(\log b)^C\le R\le b$. In particular, $R=b^\alpha$ with $0<\alpha<1$ gives a superlinear wire bound even though the required fractional advantage on a full word tends to zero.

For comparison, Chen, Santhanam and Srinivasan proved correlation at most $\exp(-n^{\epsilon_d})$ for the generalized Andreev function against depth-$d$ threshold circuits with $n^{1+\epsilon_d}$ wires. Their test is one fixed Boolean function. Here both the tested coordinates and their number may depend on the input. The main arithmetic estimate bounds mean-square discrepancy for weighted prime divisibility by $O(b(8/9)^s)$ on cells with a fixed set of $s$ nonadjacent free binary positions. Simply restricting an ambient translation estimate to the cell anchors gives only $O(b)$.

## 1. Introduction

An output that predicts a few easy positions can have perfect agreement without saying much about a factor. For instance, the first and last bits of every sufficiently large prime of a given bit length are one. We therefore measure excess agreement relative to the square root of the number of predictions. The comparison factor must be the same for all reported positions, but the circuit chooses the positions after seeing the product.

**Prior bounds.** The large sieve of Montgomery and Vaughan [1] concerns separated frequencies. Our additional constraint is that each average runs through the completions of a binary pattern, and the starting points of these averages are themselves restricted. The distinction costs a factor $2^s$ in a direct application of the ambient bound. Section 3 replaces that loss by a three-point averaging argument.

For sparse threshold circuits, Chen, Santhanam and Srinivasan [2] establish the single-output benchmark above. Kabanets and Lu [3] study simultaneous restrictions, and Fan, Li and Yang [4, §8] give multi-output restriction and hashing results. None of these bounds concerns a variable-size selection of positions in one of two possible words. In the companion manuscript on depth-three recovery, the exponent $8/7-\eta$ applies to full words and fixed advantage, with arbitrary output gates. Here the gate model is narrower, but the success test permits erasures and vanishing advantage.

**Proof outline.** Sections 2–4 bound all prediction masks on each good cell for a fixed set of free input digits. Sections 5–7 ensure that the restriction process needs only a controlled collection of such sets. The distinction between free input digits and predicted output digits is essential: the former cannot be chosen arbitrarily from the observed input. Sections 8 and 9 state the limitations and the precise Lean coverage.

### 1.1. Model and main result

Write $B=2^{b-1}$, $X=4B^2=2^{2b}$ and $\mathcal P=\{p\text{ prime}:B\le p<2B\}$. Bits are numbered from zero, least significant first; $x_i$ denotes bit $i$ of $x$, with leading zeros as needed. Logs are natural. Independently draw $P,Q$ uniformly from $\mathcal P$ and let $N=PQ$. A prediction is a vector $z\in\{-1,0,1\}^b$ with $t=|\operatorname{supp}z|$. Zero denotes erasure. Its score against a word $p$ is

$$
Z_z(p)=\sum_{i=0}^{b-1}z_i(-1)^{p_i}.
$$

The model is a nonuniform directed acyclic circuit on the $2b$ bits of $N$, with arbitrary real threshold gates. A gate takes the sign of an affine linear form on signs, with ties positive. Depth is the maximum number of gates on a path; wire count is the sum of incoming incidences. Gates may be shared and output taps may repeat for free. Each of the $b$ ternary coordinates is decoded by a fixed map of two output bits (for example a presence bit and a sign bit); no further computation is free.

**Theorem 1.** For every fixed integer depth $d\ge1$ there exist $C,\epsilon,c>0$ such that, for sufficiently large $b$ and every real $(\log b)^C\le R\le b$, every such circuit of depth at most $d$ with at most $bR^\epsilon$ wires satisfies

$$
\Pr\left[t>0,\quad \max_{p\in\{P,Q\}} Z_{z(N)}(p)\ge2\sqrt{Rt}\right]\le \exp(-R^c). \tag{1}
$$

Here $t$ is itself a function of $N$. Independent coins and polynomial lists are permitted, with the wire bound per list entry. A prediction that agrees with one factor on a fraction $1/2+\delta$ of its selected positions has score $2\delta t$ there. Thus (1) includes the event $\delta^2 t\ge R$ with positive advantage. In particular $R=b^a$ with $0<a<1$ gives a superlinear wire budget and a stretched-exponential success bound. On all $b$ bits the sufficient advantage is $b^{-(1-a)/2}$. For $R>b/4$ the event is impossible; the full interval in the statement is convenient for estimates.

The proof first counts *uniform integers* having any divisor in $\mathcal P$ with a large score. It never conditions uniform bits on the event of being a prime product. The arithmetic estimate is for each fixed set of live digits, not simultaneously for all such sets. This distinction drives the circuit argument.

## 2. An ambient translation estimate

Let $S\subseteq\{0,\ldots,b-3\}$ contain $s$ positions with no two consecutive. Write

$$
T_S=\left\{\sum_{i\in S}u_i2^i:u_i\in\{0,1\}\right\},\qquad
U_S=\left\{\sum_{i\in S}v_i2^i:v_i\in\{-1,0,1\}\right\}.
$$

Let $H_S$ be the integers in $[0,X)$ with the bits in $S$ zero. The sets $h+T_S$ for $h\in H_S$ partition the interval without carries; call them aligned cells. Signed sums in $U_S$ are distinct: at the highest differing position $i$, smaller positions can compensate by at most $2\cdot 2^i\sum_{j\ge1}4^{-j}<2^i$. Their diameter is at most $2\cdot2^{b-3}\sum_{j\ge0}4^{-j}=2B/3<B$. Thus they are also distinct modulo every $p\in\mathcal P$.

For arbitrary real $|g(p)|\le1$ define on *all* integers

$$
F_g(n)=\sum_{p\in\mathcal P}g(p)\left(\mathbf1_{p\mid n}-1/p\right).
$$

The extension beyond $[0,X)$ permits signed shifts. The convention at $n=0$ is the ordinary divisibility relation.

**Lemma 2 (ambient estimate).** For all real weights $w$ on $U_S$,

$$
\sum_{0\le n<X}\left|\sum_{u\in U_S}w(u)F_g(n+u)\right|^2
\ll bX\sum_{u\in U_S}|w(u)|^2. \tag{2}
$$

**Proof.** Put $e(x)=\exp(2\pi\mathrm i x)$. Summing the roots of unity gives a Fourier expansion with frequencies $\alpha=a/p$, $p\in\mathcal P$, $1\le a<p$, and coefficients

$$
c_{a/p}=\frac{g(p)}p\sum_u w(u)e(au/p).
$$

All fractions are reduced and distinct. Their circular distances are at least $1/X$, since any nonzero difference modulo one of two such fractions has denominator at most the product of the denominators, less than $X$. The Gram matrix of the functions $e(\alpha n)$ over the interval has diagonal $X$; its other entries have magnitude at most $1/(2\|\alpha-\alpha'\|)$ by the geometric sum, with $\|x\|$ distance to the nearest integer. In either direction from a fixed frequency, the $j$-th neighbor out to distance $1/2$ lies at distance at least $j/X$. Hence each absolute row sum is $O(X\log X)=O(bX)$. The inequality $2|uv|\le |u|^2+|v|^2$ bounds the quadratic form by this maximum row sum times $\sum |c_\alpha|^2$.

For a fixed $p$, adjoining $a=0$ to the squared sum and using orthogonality modulo $p$ gives

$$
\sum_{a=1}^{p-1}|c_{a/p}|^2\le\frac{|g(p)|^2}{p}\sum_u|w(u)|^2.
$$

Here distinctness modulo $p$ eliminates all cross terms. Finally $\sum_{p\in\mathcal P}1/p\le |\mathcal P|/B\le1$. This proves (2), a logarithmic-loss version of the large-sieve argument; no distribution theorem for primes is used. $\square$

## 3. From translations to aligned cells

**Theorem 3 (aligned estimate).** Uniformly in $g$ and $S$ as above,

$$
\frac1{|H_S|}\sum_{h\in H_S}\left|2^{-s}\sum_{u\in T_S}F_g(h+u)\right|^2
\ll b(8/9)^s. \tag{3}
$$

Simply applying (2) with the uniform binary weights and discarding the nonanchors loses all exponential improvement: anchors are only a $2^{-s}$ fraction of the interval. We prove an operator transfer retaining an exponential gain.

For a stride $d$ put $A_dF(x)=(F(x)+F(x+d))/2$ and define the filters

$$
P_dF(x)=\frac{F(x-d)+4F(x)+F(x+d)}6,\qquad
M_dF(x)=\frac{-F(x-d)+F(x+d)}6.
$$

The cancellation identity is

$$
2A_dF(x)=P_dF(x)+P_dF(x+d)+M_dF(x)-M_dF(x+d). \tag{4}
$$

The squared coefficient norms of $P_d,M_d$ are $1/2,1/18$. For any real $u,v,w,z$,

$$
\left(\frac{u+v+w-z}2\right)^2\le
\frac23(u^2+v^2)+2(w^2+z^2). \tag{5}
$$

Indeed use $(a+b)^2\le(4/3)a^2+4b^2$ and $(u\pm v)^2\le2(u^2+v^2)$. These constants matter: the resulting factor is strictly smaller than $1/2$ for *sums* of squared cell averages.

**Proof of Theorem 3.** More generally suppose a signal $F$ satisfies (2) with right side $K\sum w(u)^2$. Write $A_S=\prod_{i\in S} A_{2^i}$; all filters commute by translation invariance. We claim

$$
\sum_{h\in H_S}|A_SF(h)|^2\le (4/9)^s K. \tag{6}
$$

For $S=\varnothing$ use weight one at zero. For $i\in S$ take $d=2^i$ and $S'=S\setminus\{i\}$. Each of $P_dF,M_dF$ satisfies the ambient hypothesis for $S'$ with constants $K/2,K/18$, respectively: tensor the smaller signed weights with the filter at stride $d$ and use the squared norms above. The translates $H_S$ and $H_S+d$ are disjoint, with union $H_{S'}$. Apply (4) and (5) to $A_{S'}F$, sum on $H_S$, commute the filters, and apply induction. The result is at most

$$
(4/9)^{s-1}\left(\frac23\cdot\frac K2+2\cdot\frac K{18}\right)=(4/9)^s K.
$$

This proves (6). Now $|H_S|=X/2^s$, $K=O(bX)$ by Lemma 2, and $A_SF$ is the desired binary average. $\square$

## 4. One good cell controls all masks

Let $s_0=\lfloor R^{1/3}\rfloor$ and suppose $s_0/2\le s\le s_0$. Write $\lambda=\log(9/8)$ and

$$
r=\left\lfloor\frac{\lambda s}{32\log b}\right\rfloor,\qquad
\tau=\exp(-\lambda s/8).
$$

We use $C$ sufficiently large so $s/\log b\to\infty$ and $r\ge1$. For each set $J$ of at most $2r$ bit positions in a factor word use the Walsh sign $g_J(p)=\prod_{i\in J}(-1)^{p_i}$, including the empty product. Call an anchor good if $|A_S F_{g_J}(h)|\le\tau$ for every such $J$. At most $b^{2r+1}$ tests are needed. By (3) and the second-moment inequality the fraction of bad anchors is

$$
\ll b^{2r+2}\exp(-3\lambda s/4)=\exp(-\Omega(s)). \tag{7}
$$

**Lemma 4.** At a good anchor, for each fixed ternary vector $z$ of support size $t>0$, the fraction of integers in the cell with **some** $p\in\mathcal P$ dividing the integer and $Z_z(p)\ge\sqrt{Rt}$ is at most $\exp(-\Omega(s\log R/\log b))$. The estimate is uniform in $z$.

**Proof.** Expand $Z_z^{2r}$ as a sum of $t^{2r}$ terms, each a signed Walsh sign on at most $2r$ positions after even powers cancel. Applying the good-anchor condition termwise gives

$$
2^{-s}\sum_{u\in T_S}\sum_{\substack{p\in\mathcal P\\p\mid h+u}} Z_z(p)^{2r}
\le \sum_{p\in\mathcal P}\frac{Z_z(p)^{2r}}p+t^{2r}\tau
\le 2(2rt)^r+t^{2r}\tau. \tag{8}
$$

For the second inequality use nonnegativity, $p\ge B$, and enlarge to all $2^b$ binary words. The resulting measure is twice uniform. In the uniform moment only tuples with even multiplicities contribute. Each admits a pairing of its $2r$ positions; there are $(2r-1)!!\le(2r)^r$ pairings and at most $t^r$ labelings per pairing. A qualifying integer contributes at least $(Rt)^r$ to its inner sum. Division gives at most

$$
2(2r/R)^r+(t/R)^r\tau.
$$

Since $r\le R^{1/3}$, for large $R$ the first term is $\exp(-\Omega(r\log R))$. The second is at most $\exp(r\log b-\lambda s/8)\le\exp(-3\lambda s/32)$. This proves the assertion. $\square$

Combining (7) and Lemma 4, for **fixed** $S$, a different prediction can be chosen at every anchor and the same bound holds for the fraction of the whole cube. Zero support is counted as failure. This does not assert that one may choose $z$ after seeing the live bits at an anchor. Nor may we simply union-bound over all choices of $S$.

## 5. Restriction tools

We give both estimates used below to make the restrictions independent of any specific published single-gate lemma. Bits not yet exposed in a uniform cube are independent signs. An independent restriction keeps a coordinate with probability $p=1/L$ for an integer $L$ and otherwise reveals its sign. A threshold gate with remaining weight norm $u$ and residual threshold $\theta'$ is called balanced when $u>0$ and $|\theta'|<Tu$.

**Lemma 5.** The chance of balance is $O((1+T)\sqrt p)$, uniformly in real weights. On every restriction where balance fails, some constant errs on at most $\exp(-T^2/2)$ of uniform completions.

**Proof.** Assign coordinates independently and uniformly to $L$ bins. Keep one uniform random bin and expose the other signs. Given the kept label the mask has the specified independent law. Given instead the partition, rank bins by decreasing norm, with fixed tie-breaking. At live rank $j$ of norm $u>0$, each earlier bin has norm $v\ge u$. Its signed sum $Y$ satisfies $\mathbb E Y^2=v^2$ and $\mathbb E Y^4\le3v^4$ by expansion. Since $\mathbb E[Y^2\mathbf1_{|Y|\ge v/2}]\ge3v^2/4$, Cauchy–Schwarz gives probability at least $3/16$ of magnitude at least $u/2$. These events are independent across bins. By the binomial lower tail, except with probability $\exp(-\Omega(j))$, at least a constant times $j$ magnitudes qualify (use the trivial bound for bounded $j$).

Conditional on magnitudes the nonzero signs are independent fair signs. Fix all but the $k=\Omega(j)$ qualifying ones. Positive-sign sets producing sums in an interval shorter than $u$ form an antichain: strict inclusion increases the sum by at least $u$. A random permutation's chain of initial segments hits at most one member, and hits each given $l$-set with probability $1/\binom kl$. Hence the antichain has size at most $\binom k{\lfloor k/2\rfloor}=O(2^k/\sqrt k)$. Cover the interval of length $2Tu$ by $O(1+T)$ shorter intervals. Averaging $O((1+T)/\sqrt j)$ over the uniform rank gives the claim; a zero live norm is constant. For the error bound use the one-sided sign tail, from $\cosh x\le\exp(x^2/2)$ and exponential Markov, on the side opposite the chosen constant. $\square$

**Lemma 6.** For $Y_g\in[0,1]$ depending on independent coordinates, each coordinate read by at most $K$ of them, put $\mu=\sum_g\mathbb E Y_g$. Then

$$
\Pr[\sum_g Y_g>u]\le\exp(((\mathrm e-1)\mu-u)/\lceil K\rceil).
$$

**Proof.** Put $k=\lceil K\rceil\ge1$. Repeated Hölder, one coordinate at a time on the at most $k$ affected factors (padding with ones), gives $\mathbb E\prod f_g\le\prod(\mathbb E f_g^k)^{1/k}$ for nonnegative functions with these dependencies. Apply this to $\exp(Y_g/k)$ and use $\exp(y)\le1+(\mathrm e-1)y$ on $[0,1]$, followed by Markov. $\square$

We also use elementary sampling estimates. A sum of independent indicators of mean $m$ lies between $m/2$ and $2m$ except with probability $2\exp(-\Omega(m))$, by the exponential moment bound $\mathbb E\exp(tY)\le\exp((\exp(t)-1)m)$ with $t=\pm\log2$. The same upper-tail argument works for sequential indicators with conditional probabilities bounded by $a$, using $m=a$ times the number of draws and iterating conditional expectations. In particular it controls the number of marked elements even when the sampling rule depends on earlier draws.

## 6. Keeping the candidate digits independent of the input

We reduce through **all** threshold layers to literals. Stopping at one layer and bounding varying output coordinates by input fanout would be invalid when a single output gate can be tapped repeatedly. The candidate inputs at each layer form a *reservoir*: an input-independent set containing both unexposed coordinates and a small number of already exposed coordinates, called dummies. Membership in the dummy set may depend on the exposure history.

Take $A=128$, and set

$$
e_j=A^{-(2j+1)}\quad(0\le j\le d),\qquad D_j=Ae_j\quad(1\le j\le d),
\quad \epsilon=e_d/2,\quad C=100/e_d,\quad \xi=R^{-e_d/4}.
$$

These conservative choices make $\log b\le R^{e_d/100}$. Layer the DAG by identity gates on short paths and skip wires, counting the $2b$ output taps in the static budget even though they are free in the model. This gives a budget $W_*=O_d(bR^\epsilon+b)$. Erase unused gates. Use all even positions among $0,\ldots,b-3$ as the initial reservoir of size $n_d\asymp b/2$, and expose all other bits. Define

$$
n_{j-1}=\lfloor n_jR^{-2D_j}\rfloor\qquad (d\ge j\ge1).
$$

We have $n_0\gg bR^{-2\sum_{j=1}^dD_j}\gg R^{0.99}$ since $\sum D_j<1/1000$ and $R\le b$. Floors cost bounded factors. Throughout $W_*\le n_jR^{e_j}$: initially by exponent slack, then by $e_{j-1}=A^2e_j>2D_j+e_j$.

**Static wiring convention.** Each layer has a fixed set of potential incidences. A zero coefficient may occupy a potential wire, and a constant can be absorbed into a gate's threshold. We count distinct static input positions at a gate, combining parallel coefficients, even if their sum is zero. The static wires and all reservoir choices will depend only on the original topology and random coins, not on values, balance decisions, approximation correctness or guesses. Thresholds and actual coefficients can depend on exposed values and guesses. With a fixed guessed bit string, the exposure process only looks at queried bits. The remaining nondummies are therefore independent uniform signs given the transcript, without conditioning on guess correctness. When a structural budget is exceeded we charge a failure and may abort that branch; static choices can always be made without consulting such aborts.

### 6.1. One stage

At depth $j$ abbreviate $n=n_j$, $e=e_j$, $D=D_j$, $G=R^D$. Maintain at most $O_d(\xi n)$ dummies, initially none. Keep the $\lfloor n/2\rfloor$ positions of smallest static read, with deterministic ties, exposing the others. Each kept position meets at most $3R^e$ bottom gates. Mark each kept position independently with probability

$$
p=1/\lceil R^{D/2}\rceil,
$$

let $I$ be the marked set and expose all unmarked coordinates. This marking includes dummies. Except with probability $\exp(-\Omega(pn))$, $|I|\ge pn/5$ and $|I|\le 2pn$. With failure at most $\exp(-\Omega_d(\xi pn))$ the inherited marked dummies number $O_d(\xi pn)$, by the same moment bound with an upper bound on the mean. All exposure rules below operate under the law just described, not conditioned on these estimates holding.

Use static fan-in $f_g$ among the cheap half *before* marking. A bottom gate is large if $f_g\ge G$, small otherwise. Let $h_g$ count its marked static positions, including dummies. Use Lemma 5 on the actual unknown inputs of each large gate, taking $T=R^{2e}$. After the initial cheap-half exposure the other known contributions are constants. Uniformly in them,

$$
\Pr[\text{balanced}]\ll (1+R^{2e})R^{-D/4}\le R^{-20e}.
$$

For large gates $pf_g\ge1$ eventually, so $\mathbb E h_g^2\le (pf_g)^2+pf_g\le2(pf_g)^2$. This second moment and Cauchy–Schwarz suffice even though $h_g$ and balance may be correlated. Define

$$
Y_g=\mathbf1_{\rm balanced}\min(1,h_gG/(pn)).
$$

Then $\sum_g\mathbb E Y_g\le 2G R^{-10e}W_*/n\le2G R^{-9e}$. The independent underlying variables are the marks and the actual unknown signs at each cheap position. Each position is read at most $3R^e$ times. By Lemma 6,

$$
\Pr\left[\sum_g Y_g>G R^{-2e}\right]\le\exp(-\Omega(R^{D-3e})). \tag{9}
$$

For balanced large gates with $h_g<pn/G$ expose all marked neighbors, marking those positions as dummies rather than removing them from $I$. By (9) the union costs at most $pn R^{-2e}$ new dummies. For every other balanced large gate guess its value; at most $G R^{-2e}$ guesses suffice. Use gate order and a padded string of $\lceil G\rceil$ bits, so the identities of guessed gates need not be encoded: the exposure transcript determines them. Replace unbalanced large gates by constants. The probability **any** of those substitutions errs on the actual completion is at most

$$
W_*\exp(-R^{4e}/2)\le\exp(-\Omega(R^{e})). \tag{10}
$$

Charge this under the uniform completion law immediately after marking and exposing unmarked positions, before making additional queries. Later restrictions need not preserve the conditional error. Guessed, evaluated and approximated large gates all become constants on their respective branches. Their outgoing incidences are removed independently of which case occurred.

### 6.2. Small gates and the next static reservoir

On $I$ join two positions if they share a static small gate. This graph is independent of the exposed values and guesses. Its maximum degree is at most $3R^{e+D}$. Select $n'=n_{j-1}$ vertices greedily, each time uniformly among the remaining vertices and deleting the selected vertex and its neighbors from further consideration. When $|I|\ge pn/5$, this procedure always has at least $|I|/2$ choices available before each draw, for large $R$, since

$$
\frac{n'(1+3R^{e+D})}{pn}=O(R^{e-D/2})=o(1).
$$

If the size condition fails, register a failure and no successful path is counted through that restriction. Otherwise the sampled set is independent in the graph. Before sampling, the inherited and new dummies together have fraction $O_d(\xi)$ in $I$, outside the charged failures, because $R^{-2e}\le\xi$. At each greedy draw, conditional on previous draws, the chance of a dummy is at most twice that initial fraction. The sequential indicator estimate shows that at most $O_d(\xi n')$ dummies are selected except with probability $\exp(-\Omega_d(\xi n'))$. Constants can increase by fixed factors per level since $d$ is fixed. No dummy information is consulted by the sampling rule.

Expose everything outside this next reservoir that remains unknown. Each small gate has at most one static neighbor left. It is constant or a signed literal of that neighbor. Route outgoing incidences from that neighbor even when the gate has become constant, in which case use zero coefficients and the appropriate threshold adjustment. If there is no static neighbor the gate is constant on every branch. This produces the next static topology with no increase in wires. At the final removal, store instead a constant or signed literal for each output tap, retaining its possible static neighbor for read accounting. This completes the step even for a gate used at many outputs.

### 6.3. Failure accounting and the terminal sample

For any fixed prefix of guesses, all the stage estimates hold after averaging over earlier transcripts. Previous approximation errors are **not** used to prune the exposure law. Structural aborts depend only on queried data and masks. For stage $j$ there are at most $\exp(O_d(R^{D_{j+1}}))$ earlier guess strings if $j<d$, and just one if $j=d$. Since $D_{j+1}=e_j/A$, these factors are absorbed by each failure estimate: (9), (10) and the sampling bounds are all at most $\exp(-\Omega_d(R^{e_j}))$ before that union. Consequently the probability of any charged failure, over a uniform input and the independent restriction coins, is $\exp(-\Omega_d(R^{e_d}))$. Outside the failures an actual input can follow the branch guessing every needed value correctly; no search procedure for finding the branch is required.

At depth zero the $2b$ bit taps are constants or literals, with a static map of possible incidences. Sample $s_0$ positions without replacement among the cheapest half of the $n_0$ reservoir positions by this map, obtaining $S_0$, and expose the rest. This is again independent of input values and guesses. At most $O(s_0 R^{e_0})=o(R)$ bit taps, and hence at most this many ternary coordinates, can vary, since each sampled position has static read at most $3R^{e_0}$. A repeated tap is counted each time. The dummy fraction in the cheap half is $O_d(\xi)$; the sequential tail estimate gives at most $O_d(\xi s_0)$ sampled dummies except with probability $\exp(-\Omega_d(\xi s_0))$. This bound absorbs the union over all $\exp(O_d(R^{D_1}))$ complete guess strings.

## 7. The final cells and the distribution change

Fix the static coins, hence the common set $S_0$, on any structurally viable choice of those coins. For a fixed guess string let $F\subseteq S_0$ be the final nondummy set. Except on the charged events, $|S_0\setminus F|\le O_d(\xi s_0)$. We may now union-bound over these possible omissions, **not** over all subsets of the original input. The total count of guess strings and admissible $F$ is at most

$$
\exp\left(O_d(R^{D_1}+\xi s_0\log R)\right)
=\exp\left(o(s_0\log R/\log b)\right). \tag{11}
$$

Indeed sum the binomial coefficients for the omitted positions, or bound each choice of $l$ omissions by $s_0^l$; use $\log b\le R^{e_d/100}$, $\xi=R^{-e_d/4}$ and $D_1=1/A^2$.

For fixed guesses and $F$, group inputs by all bits outside $F$. If a group is reached with that nondummy set, changing only the bits of $F$ cannot alter the exposure transcript: by induction each next queried position is determined by the same earlier answers and fixed coins, and no position of $F$ is queried on the original path. Do not assert that the guesses remain correct on the whole group. Instead use the predicted word on that branch even at completions on which the branch would be incorrect. Erase every ternary coordinate that could vary through a sampled tap. On the resulting aligned $F$-cell this gives a **fixed** ternary vector. Unreached cells can be assigned the zero vector.

If (1) holds on a correctly guessed, error-free branch, then $t\ge 4R$ since the score is at most $t$. Erasing $o(R)$ coordinates leaves $t'>0$ and score at least $2\sqrt{Rt}-o(R)\ge\sqrt{Rt'}$ against the same factor. All positions of $F$ are nonadjacent and low enough for Theorem 3, and $|F|\ge s_0/2$. Lemma 4 and (7) therefore bound the ambient fraction for each pair of fixed guesses and $F$ by $\exp(-\Omega(s_0\log R/\log b))$. This uses the entire cell as an upper bound even if success only occurred on some completions. Applying (11), then averaging over coins and adding the charged failures, bounds the uniform input mass by

$$
\exp(-\Omega_d(R^{e_d}))+\exp(-\Omega_d(\xi s_0))+
\exp(-\Omega_d(s_0\log R/\log b)).
$$

For the original product law, the prime number theorem gives $|\mathcal P|=\Theta(B/b)$, and unique factorization gives multiplicity at most two for ordered pairs. Hence ambient mass need only be multiplied by $2X/|\mathcal P|^2=O(b^2)$. Polynomially many predictions cost another polynomial factor by a union bound, and independent random coins can be fixed and averaged. Since $\log b\le R^{e_d/100}$, all these losses leave (1), for example with $c=e_d/4$. This proves Theorem 1. $\square$

## 8. Limits of the assertion

The mean-square estimate averages over aligned cells with the set of positions fixed in advance. Its tests control the full collection of *fixed-per-cell* masks by moment expansion; they do not assert that the factors are uniformly distributed in short intervals. The cofactor in (8) need not be prime. Primality of both factors enters the change of distribution, not the circuit restriction.

The circuit result is not a single-bit unpredictability statement. The high and low bits of a sufficiently large $b$-bit prime are both one. Even on many bits the scale matters: independent random signs have score fluctuations of order $\sqrt t$, so bounded $R$ cannot generally give a vanishing success bound at that scale. The exponents in §6 are chosen for slack rather than optimization.

## 9. Finite lemmas in Lean

The Lean 4 module `SignedDigits.lean` proves a magnitude bound for signed sums of descending nonadjacent digits and uniqueness even modulo every integer at least $2^{b-1}$ (`unique_mod`, with $m=b-1$). The separate module `AlignedCells.lean` gives a ternary-tree definition of weighted translates and proves the arbitrary-length transfer (6), its normalized form `aligned_mean` and the simultaneous exceptional-set estimate `bad_cells`. `Binary.tiling` and `Binary.binary_mean` implement the binary tiling for any split of the powers of two into fixed and free strides, with the anchors constructed by adding subsets of the fixed strides to zero.

In these statements `Ambient` is the **unrestricted translation inequality** on the ambient domain, not an estimate for aligned cells. The formal proof starts from this hypothesis. The Fourier estimate (2), Walsh moments and circuit lower bound are proved in Sections 2–7.

Section 5 includes the bounded-read tail argument [5] to specify the loss from overlapping inputs. Section 7 uses the prime number theorem [6] only after all exceptional sets have been counted under the uniform law.

## References

1. H. L. Montgomery and R. C. Vaughan, [*The large sieve*](https://doi.org/10.1112/S0025579300004708), Mathematika, 1973.
2. R. Chen, R. Santhanam and S. Srinivasan, [*Average-Case Lower Bounds and Satisfiability Algorithms for Small Threshold Circuits*](https://theoryofcomputing.org/articles/v014a009/), Theory of Computing 14(9), 2018, §4.
3. V. Kabanets and Z. Lu, [*Satisfiability and Derandomization for Small Polynomial Threshold Circuits*](https://eccc.weizmann.ac.il/report/2018/115/), ECCC TR18-115, §3.2.
4. Z. Fan, J. Li and T. Yang, [*The Exact Complexity of Pseudorandom Functions and the Black-Box Natural Proof Barrier for Bootstrapping Results in Computational Complexity*](https://eccc.weizmann.ac.il/report/2021/125/revision/1/download), ECCC TR21-125, revision 1, §8.
5. D. Gavinsky, S. Lovett, M. Saks and S. Srinivasan, [*A Tail Bound for Read-k Families of Functions*](https://arxiv.org/abs/1205.1478).
6. G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008, for the classical prime number theorem.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
