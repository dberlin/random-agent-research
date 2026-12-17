# A superlinear time bound for polynomial-size nondeterministic Boolean branching programs testing primality

[PDF](paper.pdf) · [LaTeX](main.tex) · [GrowingBudget.lean](GrowingBudget.lean)

## Abstract

To accept the $n$-bit primes while rejecting numbers having a prime factor at most $2^{\lfloor n/6\rfloor}$, polynomial-size nondeterministic Boolean branching programs need

$$
 \Omega\!\left(n\,\frac{\log\log n}{(\log\log\log n)^2}\right)
$$

bit tests. Only one short witness is needed per prime. At a deadline of $Kn$ tests we give a lower bound of $n2^{-2^{O(K\log^2(2K))}}$ on log size plus log inverse acceptance density. The fixed-$K$ Boolean bound for this problem gives $\Omega_K(n)$ without a rate in $K$. Jukna's nondeterministic linear-code bound uses an alphabet of size at least $2^{3K+10}$; Cook, Edmonds, Medabalimi and Pitassi treat semantic read-once over three symbols. We obtain the rate for bit tests by propagating conditional minority probabilities through a binary tree of path segments. The two child costs enter additively, so a coordinate is charged only at the nodes that must be opened.

## 1. Deadlines and the quantitative statement

All logarithms are binary unless denoted by $\ln$. A program is a finite directed acyclic graph with source and accepting sink. An edge either requires a specified value of one bit or is free. Acceptance by time $T$ means existence of a consistent source-to-sink path with at most $T$ tests. Write $S$ for the logarithm of the number of nodes, $\rho>0$ for the density accepted by the deadline and $D_0=S+\log(1/\rho)$. Neither individual read counts nor the number of accepting paths are bounded. For $m=n-1$ write

$$
 N(x)=2^m+\sum_{j=0}^{m-1}2^jx_j,\qquad x\in\{0,1\}^m.
$$

**Theorem 1.**
For all sufficiently large $m$, uniformly in $K\ge1$ and $T\le Km$, suppose no input accepted by time $T$ has a prime divisor at most $2^{\lfloor n/6\rfloor}$. Set

$$
 k=\lceil K+1\rceil,\quad D=2^{14}k,\quad s=8\lceil\log D\rceil,\quad r=2^s,\quad H=128D(s+1)^2.
$$

Then $D_0\ge m2^{-2^{15H}}$. For polynomial-size programs accepting all primes this gives the time bound in the abstract.

The fixed-budget theorem of [1, Theorem 1] gives $D_0\ge c_Km$ for fixed $K$. Its proof extracts an accepted product by deleting a small set of segments and then applies a lifted divisibility test. We retain these two steps, giving the estimates for growing parameters below. The change is to control only dyadic groups with few deletions and to compare each such group with its two children. The resulting extraction also applies without arithmetic.

**Lemma 2 (Quantitative rectangle).**
Suppose $1\le D_0<m2^{-2^{15H}}$ with the same deadline and parameters but no divisibility condition. For all sufficiently large $m$ there is a number

$$
 p\in[u,\sqrt u],\qquad u=2^{-2^{12H}},
$$

such that the following holds for any prescribed exceptional set of cube density at most $2^{-2^{-4H}pm}$. There are disjoint sets $A,B$ of sizes $a,b$ and an exterior assignment taken from a point outside the exceptional set such that

$$
 m^{9/10}\le 2^{-3H}pm\le a\le b\le 2pm,\qquad b/a\le 2^{17}H.
$$

With this exterior the program accepts by the deadline a product $U\times V$ on $A,B$ with $|U|\ge2^{255a/256}$ and $|V|\ge2^{255b/256}$.

**Comparison of models.**
Jukna [2, Theorem 1 and Lemma 1] obtains size $2^{\Omega(m/(K^2 4^K))}$ for a universal linear-code problem on $m$ field symbols, with separate freely testable matrix entries and field size at least $2^{3K+10}$. His rectangle estimate charges the choice of both coordinate sets. The ternary result of [3] concerns semantic read-once, and [4, Section 8(b)] distinguishes the Boolean question. The randomized Boolean bounds of [5] concern distributions of deterministic programs, where each execution is determined after the coins are fixed. Here acceptance is existential even after all graph data are fixed. A semantic read-$k$ bound on witnessing paths implies a $km$ deadline, not conversely.

## 2. A restriction for groups with deletions

We prove Lemma 2. Its hypothesis implies $\log m>2^{15H}$. Thus $H\le(\log\log m)/15$, $r\le2^H$, and throughout the indicated interval

$$
 \log(1/p)\le(\log m)^{4/5},\qquad 2^{-3H}pm\ge m^{9/10}
$$

for large $m$. All subsequent estimates are uniform under these conditions.

Mark one witnessing path per accepted input and prepend a scan of the $m$ bits, ignoring its answers. Retain a most frequent choice of total test count and of cut nodes dividing that count into $r$ parts as equal as possible, in a fixed order. Cut immediately after a test, keeping trailing free edges in the last part. The set $H_0$ retained has deficiency

$$
 d_0=m-\log|H_0|\le\log(1/\rho)+\log(T+1)+(r-1)\log(2^S+m)
 \le m2^{-2^{14H}}.
$$

Indeed the first bound is at most $rD_0+O(r\log m)$; the second follows from $r\le2^H$ and $\log m>2^{15H}$. In each segment order the internally consistent paths with its endpoints and test count. Take the first consistent path, with a special default elsewhere. Its index $L_i$ is the first satisfied term of a decision list of width at most $w=\lceil km/r\rceil$ after repeated literals are removed. On $H_0$ there are no defaults. These new choices concatenate and still include the scan. Write $L_I=(L_i:i\in I)$.

Index the $r$ leaves of a complete binary tree by the segments, and identify a node with its leaf set. We require control only for

$$
 \mathcal F=\{V\setminus R: V\text{ a node}, R\subseteq V, |R|\le D\}.
$$

Padding a sorted list of deletions to length $D$ gives $|\mathcal F|\le2r(r+1)^D\le2^H$. For a vector $X$ write $\operatorname{TC}(X\mid L)=\sum_j H(X_j\mid L)-H(X\mid L)$, where $H(\cdot)$ denotes entropy in bits, distinct from the integer $H$. This equals the average relative entropy from the conditional law to the product of its marginals.

**Lemma 3.**
For some $p$ as in Lemma 2, after the exceptional set is specified one can fix all but $M\in[pm/2,2pm]$ coordinates so that the uniform law $X$ on the remaining marked inputs satisfies, with $\xi=2^{-8H}$,

$$
 M-H(X)\le\xi M,\quad \sum_{I\in\mathcal F}\operatorname{TC}(X\mid L_I)\le\xi M,
 \qquad H(L_i)\le128kM/r.
$$

The exceptional set has probability at most $\xi$. Except with probability at most $\xi$, every selected segment tests at most $8kM/r$ distinct live positions.

**Proof.**
Use the restriction identity of [1, Lemma 2], the normalized form of the erasure-channel entropy derivative [8, Theorem 1 and Section III] with the label as auxiliary observation. Independently of $X^0$ uniform on $H_0$, retain each position in $F$ with probability $p$. Write $Z=(F,X^0_{\bar F})$ and $B_I=pm-H(X^0_F\mid Z,L_I)$. Differentiation of the multilinear average over live sets gives

$$
 B_I-p B_I'=\operatorname{TC}(X^0_F\mid Z,L_I),
$$

where marginal entropies are summed over the realized live set. In fact the gain from adding coordinate $j$ is its conditional entropy given the new frozen bits and labels. Multiplication by $p$ weights that gain by the probability of being live. As $0\le B_I/(pm)\le1$, integration of the normalized correlation against $dp/p$ costs at most one per group. The interval has logarithmic length $(\ln 2)2^{12H-1}$, so some $p$ gives a summed mean correlation at most $4\cdot2^{-11H}pm$.

The mean deficiency without labels is at most $d_0$ by the chain rule, and the exceptional probability is at most $2^{d_0-2^{-4H}pm}$. The paths were selected before sampling $F$, so the probability that any selected path exceeds $W=\lceil2pw\rceil$ live positions is at most $r\exp(-pw/3)$ by a binomial tail. The probability $M$ is outside the stated range is at most $2\exp(-pm/12)$. Since $d_0/(pm)\le2^{-2^{14H}+2^{12H}}$, Markov's inequality applied to the conditional means, with thresholds $\xi pm/2$ for the two entropy costs and $\xi$ for each failure probability, gives a common restriction. Here $kM/r\le W\le8kM/r$.

After fixing the exterior, discard impossible terms. A surviving term tests only live bits. The selected term in each list has live width above $W$ with probability at most $\xi$. In place of the decision-list compression estimate of [6], apply the selected-width inequality of [9, Theorem 6] directly to the marked law. Since $1\le kM/r$, $\xi M\le kM/r$ and $\log 3<2$,

$$
 H(L_i)\le M-H(X)+2W\log 3+1+\xi M\le35kM/r.
$$

$\square$

## 3. An additive bound for conditional uncertainty

For each coordinate $j$ let $b_{I,j}$ be the minority probability of $X_j$ given the realized label $L_I$. Define the score

$$
 c_{I,j}=\min\{H,\lceil\log(1/b_{I,j})\rceil\},
$$

with score $H$ for zero minority. Sample $j$ uniformly and independently of $X$. We suppress $j$ in subscripts when convenient.

**Lemma 4.**
With probability greater than $7/8$ the following holds simultaneously at every internal node $V$ with children $V_1,V_2$, for every $R\subseteq V$ of size $t\le D$. For $I=V_1\setminus R$ and $J=V_2\setminus R$,

$$
 c_{I\cup J}\le c_I+c_J+16(t+1)s.
$$

**Proof.**
Fix the node and deletions, and fix scores $v,w'$ for the two children. Write $\lambda=16(t+1)s$ and $l=v+w'+\lambda$. We need only consider $l<H$. Let $P=I\cup J$, and let $E$ consist of all positions with these two child scores and parent score greater than $l$. The set $E$ is determined by $L_P$. Write $\alpha=\mathbb E|E|/M$, assumed positive. Form $Y$ by independently flipping positions in $E$ with probability $\delta=2^{-H-1}$. Write $\Delta_Q=H(Y\mid L_Q)-H(X\mid L_Q)$, keeping labels of the original input.

We detail the channel estimates, adapting [1, Lemma 3]. With $h_2$ binary entropy and $Z'=X\oplus Y$, the chain rule and concavity give

$$
 H(X)-H(Y)=H(Z'\mid Y)-H(Z'\mid X)
 \le M[h_2(\delta\alpha)-\alpha h_2(\delta)]
 \le\delta\alpha M\log(e/\alpha).
$$

The last inequality uses $x\log(1/x)\le h_2(x)\le x\log(e/x)$. In a child cell, if a coordinate can flip, its original minority is at least $2^{-v}$ for child $I$. The absolute derivative of binary entropy at the original parameter is at most $v$. Its change of parameter is at most $\delta\Pr(j\in E\mid L_I)$. The concave tangent bound and subadditivity therefore give

$$
 \Delta_I+\Delta_J\le 2\xi M+(v+w')\delta\alpha M.
$$

Since $H(L_Q\mid Y)=\Delta_Q+H(X)-H(Y)$, subadditivity for the two labels gives $\Delta_P\le\Delta_I+\Delta_J+H(X)-H(Y)$.

In a parent cell the channel is a product channel. Relative entropy contracts under it by the log-sum inequality, and the product of marginals maps to the product of the new marginals. Hence $\Delta_P$ is at least the sum of marginal entropy gains averaged over cells. Each flipped coordinate has $b<2^{-l}$ and gains

$$
 h_2(b+\delta(1-2b))-h_2(b)\ge\delta(l-4).
$$

Indeed the new minority is at most $2^{1-l}$, so the derivative is at least $l-2$ throughout and the interval has length at least $\delta(1-2^{1-l})$. Combining the bounds yields

$$
 (\lambda-4-\log(e/\alpha))\alpha\le2\xi/\delta.
$$

If $\alpha\ge2^{-\lambda/2}$, the left side is at least $(\lambda/2-6)2^{-\lambda/2}$, greater than $2^{2-7H}$ since $16\le\lambda<H$. Thus $\alpha<2^{-\lambda/2}$. Summing over scores, nodes and masks costs at most

$$
 2rH^2\sum_{t=0}^D r^t2^{-8(t+1)s}<1/8,
$$

using $H\le r$ and $r=2^s$.
$\square$

Call a node $V$ an owner of a pair $(X,j)$ if $b_{V,j}\le1/4$, before deletions. With $\kappa=1-h_2(1/4)>1/8$, the mean number of coordinates owned by $V$ is at most $(M-H(X)+H(L_V))/\kappa$ by summing marginal deficiencies. At each depth the nodes partition the leaves, so Lemma 3 bounds the expected owner count per pair by $(128k+r\xi)/\kappa<1024k$ (using $\kappa>0.18$). By Markov, the probabilities of more than $D$ leaf owners or more than $D(s+1)$ total owners are each at most $1/16$. The empty label has minority at most $1/4$ on at most a $\xi/\kappa$ fraction of coordinates. Hence at least half the pairs satisfy the bounds, have empty-label minority above $1/4$, and satisfy Lemma 4.

For each such pair delete exactly its owning leaves, calling their set $R$. Starting at the root, stop at every leaf and at any unowned node disjoint from $R$. Every stopped score after deletion is at most two, including a deleted leaf. Each expanded node is an owner or an ancestor of a deletion. Thus at most $2D(s+1)$ nodes expand, and the sum of their deletion counts is at most $Ds$. Summing the merge inequality, using one more tip than expansions, gives

$$
 c_{[r]\setminus R}\le 2(2D(s+1)+1)+16s(2D(s+1)+Ds)<H.
$$

There is no multiplier on either child score. Among at most $(r+1)^D$ choices, fix a single $R$ for which at least an $\eta=2^{-H}$ fraction of all pairs succeed. With $W_0=[r]\setminus R$ and $\gamma=2^{-H}$, those pairs satisfy $b_{W_0,j}>\gamma$. In particular at least $\eta/2$ of the inputs have $\ell=\lfloor\eta M/4\rfloor$ or more such positions. No selected path in $W_0$ tests them, since its index would determine their value.

## 4. Two independent sets of variations

We give the losses in the asymmetric construction of [1, Lemma 4]. Call the segments of $R$ red and the others white. Call an input good if its red paths together test at most $\epsilon M$ live bits, where $\epsilon=8Dk/r$. All but a $\xi$ fraction are good. Set

$$
 a=\lfloor\gamma\ell\rfloor,\qquad b=\lceil2^{14}a\log(eM/a)\rceil.
$$

For large $m$, $2^{-2H}M/8\le a\le2^{-2H}M/4$, so $a\ge2^{-3H}pm$, $b/a\le2^{17}H$ and $b\le M/8$. Moreover $6\epsilon<1/2048$ and $6\epsilon b\le a/1024$: substitute $r\ge D^8$, $k=D/2^{14}$ and $H=128D(s+1)^2$.

In each eligible white-label cell select the first $\ell$ qualifying coordinates. Under the product $Q$ of the cell marginals, a selected bit of mean $z$ can be generated as a fair bit with probability $2\gamma$, and otherwise as a bit of mean $(z-\gamma)/(1-2\gamma)$. Do this independently. If possible use the first $a$ fair positions as $A$. Given the mask and outside bits, the string on $A$ is uniform. Shortage of fair positions has probability at most $e^{-a/4}$. The probability of drawing a good member of this cell with fewer than $2^{a-a/1024}$ good completions in the cell on $A$ is at most $2^{-a/1024}$ by counting. Combined these cost at most $2^{-a/2048}$.

Attach the mask to the actual cell law by the same conditional distribution given the string. This leaves relative entropy to the augmented product law unchanged. For an event of $Q$-probability $q$, its probability under $P$ is at most $(1+D_{\rm KL}(P\|Q))/\log(1/q)$ by projecting to the event indicator. Averaging over eligible cells with their original masses, the two failures thus cost at most $2048(1+\xi M)/a<2^{-4H}$. Dropping nongood inputs, at least $\eta/4$ of the marked inputs succeed. Fix a successful mask $A(x)$ at each. The white paths avoid it and, on every good completion, the scan forces the red paths to test all of it.

Choose a uniform $b$-subset $B$ of the $M$ live positions independently. For each $B$ classify successful inputs by $(A(x),x_{\bar B})$. The fraction of all marked inputs that succeed but lie in a class of size below $2^{b-b/512}$ is at most

$$
 \binom Ma 2^{M-b}2^{b-b/512}2^{-M+\xi M}\le2^{-31b/2^{14}+\xi M}.
$$

By Markov the fraction with conditional failure probability above $2^{-b/1024}$ is at most $2^{-15b/2^{14}+\xi M}<\eta/8$. Choose a successful anchor outside this last set and the prescribed exception. For each of its good completions, sampling without replacement misses all red queries with probability at least $(1-2\epsilon)^b\ge2^{-6\epsilon b}$. Subtracting the conditional failure probability and averaging produces a nonfailing $B$ with at least $2^{a-a/1024-6\epsilon b-1}\ge2^{255a/256}$ surviving assignments. The scan implies $A\cap B=\varnothing$.

Use the whole anchor class for the other side. Its white paths avoid the common $A$. Concatenating red segments of a survivor with white segments of a class member respects every test of the mixed input: the red paths miss $B$ and the white paths miss $A$. Counts and endpoints are common. Removing the scan proves Lemma 2.

## 5. Uniformity of the divisibility estimate

We prove the growing-parameter version of [1, Lemma 5]. In the entire argument, including the final union bound, use only integer size pairs satisfying both restrictions from Lemma 2:

$$
 2^{-3H}pm\le a\le b\le 2pm,\qquad b/a\le 2^{17}H.
$$

The second restriction controls the number of row copies even when the endpoints of the first range are far apart. For each such pair set

$$
 t=\lceil b/a\rceil,\quad h=\lceil512\log(e2^{4H}/p)\rceil,\quad d=\lfloor m/(16th)\rfloor,\quad P=2^d.
$$

Then $t\le2^{18}H$, $h=O(\log(1/p))$, $th=O(\log^2 m)$ and $128th^2p<1$ since $\log(1/p)\ge2^{12H-1}$. In particular $d\ge2hb$ using $b\le2pm$. Let $\mathcal P$ be the primes in $(P/2,P]$, $J=|\mathcal P|\gg P/d$ by the prime number theorem [7], and

$$
 K_0(N)=J^{-1}\sum_{q\in\mathcal P}(q\mathbf1_{q\mid N}-1).
$$

For disjoint positions $A,B$ and exterior $z$ form the real matrix

$$
 T_z((u_1,\ldots,u_t),v)=\prod_{i=1}^t K_0(N(u_i,v,z)),\qquad
 L_z=2^{-(ta+b)/2}\|T_z\|_{\rm op}.
$$

Rows use $t$ independent copies of the $A$ assignment, columns one $B$ assignment.

**Lemma 5.**
For uniform $z$ and fixed positions,

$$
 \mathbb{E}_z L_z^{4h}\le2^{O(th\log m)}(2^{-hb/8}+2^{b-d})
$$

with an absolute implied constant.

**Proof.**
Bound the fourth power of the normalized norm by the trace of the squared normalized Gram matrix. This is the mean of the product of the four entries on two independent uniform rows and two independent uniform columns. Take $h$ copies with independent row and column choices sharing $z$. Expand each centered test as the sum of the nontrivial additive characters modulo its prime, divided after summation over primes by $J$. There are $l=4th$ frequency positions $\beta_i=k_i/q_i$, $1\le k_i<q_i$. Since the entries are real one may use positive signs throughout. For a digit set $E$ put $g_E(v)=\prod_{j\in E}|\cos(\pi2^jv)|$. Averaging the digits and taking absolute values yields the exterior factor $g_Z(\Delta)$ for $Z=\overline{A\cup B}$ and $\Delta=\sum_i\beta_i\pmod1$. Each copy also has $2t$ factors $g_A$ on the sums of frequency pairs sharing one row coordinate across columns, and two factors $g_B$ on sums within a column.

Partition positions by equality of primes in at most $l^l$ ways. For $c$ groups and a given $\Delta$, multiplying by the product of distinct primes and reducing modulo each shows that every group numerator sum is fixed modulo its prime. For $\Delta\ne0$ at least one specified prime of its reduced denominator must occur. There are at most $cP^{c-1}$ prime choices and $P^{l-c}$ numerator choices. The possible distinct frequencies $\Delta$ have odd denominators at most $P^l$, so after multiplication by any power of two they remain distinct and separated on the circle by at least $P^{-2l}$.

Here is the two-window estimate used in [1, Section 5]. Use two disjoint windows of $2ld$ consecutive digits, possible since $4ld\le m$. In a window starting at $j_0$, shift frequencies by $2^{j_0}$ and put $Q=P^{2l}$. The factor from its $z_0$ exterior digits is the modulus of a trigonometric polynomial $f$ with $2^{z_0}$ coefficients $2^{-z_0}$ at distinct integers in $[0,Q)$. Around each shifted frequency take a disjoint interval of length $1/Q$. The value of $|f|^2$ at its center is bounded by the interval mean plus the integral of $2|ff'|$ there. Summing and using Parseval gives at most $(1+4\pi)Q2^{-z_0}$, since $\|f'\|_2\le2\pi Q\|f\|_2$. Cauchy–Schwarz across windows now gives $\sum_{\Delta\ne0}g_Z(\Delta)\ll2^{(a+b)/2}$. Dividing by $J^l$ bounds this contribution by $2^{O(l\log m)}2^b/P$.

When $\Delta=0$ no group is a singleton. Call a prime bad for $E=A$ or $B$ if two independent uniform subset sums of its digit weights agree modulo that prime with probability greater than $2^{1-|E|}$. Identical subsets contribute $2^{-|E|}$; a nonzero difference below $2^m$ has at most $m/(d-1)$ prime divisors in the bin. Thus at most $(2^a+2^b)m/(d-1)$ primes are bad. Prescribing such a prime in a group again costs at most $2^{O(l\log m)}2^b/P$. For any remaining prime and real $v$, orthogonality applied to the squared modulus of the subset-sum transform bounds the mean square over all residues by the collision probability (the shift adds phases of modulus one). Thus

$$
 \frac1{q-1}\sum_{k=1}^{q-1}g_E(k/q+v)\le2^{1-|E|/2}.
$$

Choose one uniform pivot in each group, independently. Its numerator is determined by the others. In a copy with at least $t$ row pairs not forming whole two-element groups, retain such pairs if both endpoints are nonpivots. Each is retained with probability at least $1/4$: in a common group of size $j\ge3$ the probability is $(j-2)/j$, and in different groups the probabilities multiply. Their expected weight at $a$ per pair is at least $ta/4\ge b/4$. In every other copy there is a row pair forming a whole two-element group. Select one such pair and retain only the column factor containing its free endpoint, of weight $b$. Fix pivots retaining total weight at least $hb/4$.

Drop all other factors and allow solved pivots to vanish. Free numerators range independently over nonzero residues. Average the retained columns first: each has a private free numerator whose pivot lies in the discarded opposite column, so it enters no other retained factor. The surviving row pairs involve only disjoint free numerators. The displayed estimate saves a factor at most $2^{2th-hb/8}$. There are at most $P^c$ prime assignments and $P^{l-c}$ free choices per partition. With $J^{-l}$ and the partition count the remaining overhead is $2^{O(l\log m)}$, as asserted.
$\square$

**Proof of Theorem 1.**
The accepted set is proper, hence a nonempty accepting graph needs at least two nodes. If the bound fails, apply Lemma 2 with the following exception defined after $p$ is given. For fixed positions Markov's inequality and Lemma 5 give $\Pr(L_z>2^{-b/64})\le2^{-hb/32}$, since $d\ge2hb$ and $th\log m=o(b)$. The number of position choices is at most $(em/a)^{a+b}\le2^{hb/256}$. Union over them and the at most $(m+1)^2$ size pairs satisfying both restrictions costs at most $2^{-2^{-4H}pm}$ using $b\ge2^{-3H}pm$. Exclude these inputs.

On the extracted product, $K_0=-1$ because $d\le m/16$ and every prime in the bin is forbidden. Testing the matrix against indicators of $U^t$ and $V$ gives

$$
 L_z\ge2^{-(ta+b)/512}\ge2^{-3b/512}>2^{-b/64},
$$

contrary to the chosen exterior. Finally the prime number theorem gives density $\gg1/n$ for primes. For polynomial size, $D_0=O(\log m)$, so $15H\ge\log\log m-O(1)$. As $H=O(K\log^2(2K))$, taking $K=\max(1,T/m)$ yields the time bound. If the leading bit is queried, first copy states by test count up to the deadline, then hardwire it, keeping only paths that met the original deadline. This costs a polynomial factor in the relevant range $T\le n^2$; larger times already suffice.
$\square$

## 6. Formal proofs

[FirstHit.lean](FirstHit.lean) constructs the segment lists from a common cut. [GroupScale.lean](GroupScale.lean) proves the simultaneous mean correlation estimate for the family of node labels with deletions. [RestrictedLabels.lean](RestrictedLabels.lean) bounds the entropy of a selected label after fixing the exterior; the error depends on the probability that its live support exceeds the cutoff. The pruning, common deletion mask, fair-coordinate decomposition and rectangle count are proved for finite sets.

[FormalEntropy.lean](FormalEntropy.lean) proves the simultaneous restricted-law estimate and the rectangle lemma. [LiftedMoment.lean](LiftedMoment.lean) proves the fixed-position trace moment of Section 5. [Superlinear.lean](Superlinear.lean) combines these estimates in `size_density` and `superlinear`. The latter proves the full-input time bound with constant $10^{-14}$ for every fixed polynomial size exponent.

## References
1. *Exponential size for linear-time nondeterministic Boolean branching programs testing primality*. Companion manuscript, `../linear-semantic-bounds/paper.pdf`, Theorem 1 and Lemmas 2–5.
2. S. Jukna. [A nondeterministic space-time tradeoff for linear codes](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf). Information Processing Letters 109 (2009), 286–289.
3. S. Cook, J. Edmonds, V. Medabalimi and T. Pitassi. [Lower bounds for nondeterministic semantic read-once branching programs](https://doi.org/10.4230/LIPIcs.ICALP.2016.36). ICALP 2016, Article 36.
4. Y. Li and P. McKenzie. [Perspective on complexity measures targeting read-once branching programs](https://arxiv.org/abs/2305.11276). Information and Computation 301 (2024), 105230.
5. P. Beame, M. Saks, X. Sun and E. Vee. [Time-space trade-off lower bounds for randomized computation of decision problems](https://homes.cs.washington.edu/~beame/papers/randomts.pdf). J. ACM 50 (2003), 154–195.
6. S. Lovett, K. Wu and J. Zhang. [Decision list compression by mild random restrictions](https://arxiv.org/abs/1909.10658). arXiv:1909.10658.
7. D. Zagier. [Newman's short proof of the prime number theorem](https://doi.org/10.2307/2975232). American Mathematical Monthly 104 (1997), 705–708.
8. C. Méasson, A. Montanari, T. Richardson and R. Urbanke. [The generalized area theorem and some of its consequences](https://web.stanford.edu/~montanar/RESEARCH/FILEPAP/gatpap.pdf). IEEE Transactions on Information Theory 55 (2009), 4793–4821.
9. [*Selecting a low-correlation restriction without summing over all label sets*](../restriction-envelope/Paper.pdf). Companion manuscript, Theorems 2 and 6.

## Reproduction

Run `tectonic main.tex` for `main.pdf` (distributed as [paper.pdf](paper.pdf)). With `../restriction-envelope` in place, run `lake exe cache get` and `lake build` here. The deadline theorems are in namespace `GrowingBudget`.
