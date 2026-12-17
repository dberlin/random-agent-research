# Success below $2^{-n^{1/6}}$ for approximate prime factor recovery in $\mathrm{AC}^0[p]$

[PDF](paper.pdf) · [LaTeX](main.tex) · [ModularFactorBounds.lean](ModularFactorBounds.lean)

## Abstract

Let $N$ be uniform among $n$-bit semiprimes whose smaller prime factor has $k=\lfloor n^{1/3}\rfloor$ bits. Fix $\epsilon>0$, a prime $p$ and a depth $d\ge2$. To agree with the smaller factor on at least a $1/2+\epsilon$ fraction of its bits with probability at least $2^{-n^{1/6}}$, an $\mathrm{AC}^0[p]$ circuit needs $\exp(\Omega(n^{1/(6(d-1))}))$ gates. For success $n^{-A}$, even exact recovery of just $\lceil(A+5)\log_2 n\rceil$ prescribed bits requires $\exp(\Omega((n^{1/3}/\log n)^{1/(d-1)}))$ gates. The circuit receives only the binary digits of $N$.

Allender's worst-case exclusion of the indexed factorization language from $\mathrm{AC}^0[p]$ uses divisibility by 3 or 5. Allender, Saks and Shparlinski proved size $\exp(\Omega(n^c))$ for some $c>0$ at fixed depth for exact primality, square-freeness and GCD. Neither test requires an answer on just a small fraction of a semiprime promise. Here a random substitution of literals makes one Hamming layer sample multiples of a hidden prime, while on every other layer the input is nearly independent of that prime.

## 1. The promise and the bounds

Let $0<\alpha<1$, $k=\lfloor n^\alpha\rfloor$, and write

$$
 I_n=[2^{n-1},2^n)\cap\mathbb Z,\qquad
 P_k=\{r\in I_k:r\text{ prime}\},\qquad
 S_n=\{rq\in I_n:r\in P_k,\ q\text{ prime}\}.
$$

For all sufficiently large $n$, $q>r$ and $N\in S_n$ determines $r$ uniquely. All probabilities of recovery below use the uniform distribution on the distinct integers in $S_n$. The prime number theorem gives

$$
 |P_k|=\Theta(2^k/k),\qquad |S_n|=\Theta(2^n/(nk)). \tag{1}
$$

Indeed, for each $r$, the possible $q$ lie in $[2^{n-1}/r,2^n/r)$, with $\Theta(2^n/(rn))$ primes uniformly in $r$. We use no estimate for primes in progressions of modulus $r$.

Circuits are nonuniform directed acyclic graphs with unbounded fan-in AND, OR and $\mathrm{MOD}_p$ gates, the last testing whether the sum is zero modulo the fixed prime $p$. Constants and complemented wires are free. Depth counts gates on a path and size $S$ counts gates, with arbitrary sharing and output taps. The input is the ordinary $n$-bit word, most significant bit one. There is no condition on answers outside $S_n$. The bounds include independent random coins: fixing them can only increase the average success for some choice. Unless subscripted, logarithms are natural. All asymptotic constants may depend on fixed parameters.

**Theorem 1.** Fix $d\ge2$, $0<\epsilon\le1/2$ and $0<\alpha<1$. Let $0<\delta=\delta_n\le1$ and $u=\log_2(n^4/\delta)$, where $u=o(\min\{k,\sqrt{n/k}\})$. If a depth-at-most-$d$ circuit gives a $k$-bit word agreeing with $r$ in at least $(1/2+\epsilon)k$ positions with probability at least $\delta$, then

$$
 S\ge\exp\!\left(\Omega\!\left(
       \left(\frac{\sqrt{n/k}}{u}\right)^{1/(d-1)}\right)\right). \tag{2}
$$

The bound also holds if the circuit supplies two such words and either can witness success.

**Corollary.** For fixed $A\ge0$, success $n^{-A}$ in recovering exactly any prescribed $\ell=\lceil(A+5)\log_2 n\rceil$ distinct bit positions of $r$ requires

$$
 S\ge\exp\!\left(\Omega\!\left((\sqrt{n/k}/\log n)^{1/(d-1)}\right)\right).
$$

For $0<\beta<\min\{\alpha,(1-\alpha)/2\}$, success $2^{-n^\beta}$ in Theorem 1 requires $S\ge\exp(\Omega(n^{((1-\alpha)/2-\beta)/(d-1)}))$. In particular take $\alpha=1/3$, $\beta=1/6$ to obtain the bound in the title for polynomial-size families.

Returning both factors in either order, in two zero-padded binary words, implies the two-word condition by taking the low $k$ bits of each. We do not require a circuit that outputs only the larger prime to supply the smaller one.

**Prior bounds.** Allender [1, § 5] considers the language asking for a bit of the ordered factorization of an arbitrary integer. Spacing input bits two or four positions apart turns counting modulo 3 or 5 into divisibility by that prime. Allender, Saks and Shparlinski [2, Theorem 1 and Corollary 2] reduce majority to exact arithmetic predicates by constant-depth oracle circuits. Their primality test in the reduction uses random translates and a prime-density estimate in progressions. For comparison, Green [3, Theorem 1] bounds correlation with the Möbius function on the entire cube by $O(\exp(d\log n-cn^{1/(6d)}))$ for depth $d$, size at most $n^d$, without modular gates. On $S_n$ the Möbius function is identically one. The issue here is to distinguish a rare correct answer from arbitrary answers outside the promise.

## 2. Random literal substitutions

Partition the bits below the leading one into $m+1$ contiguous blocks of lengths $L_i$, $0\le i\le m$. We may also fix the lowest bit to one and partition only the intervening bits. Write $C$ for the value of the fixed ones, $s_i$ for the low position of block $i$, and $w_i=2^{s_i}$. Thus the ambient set $I$ is either $I_n$ or its odd members, and $T=|I|=\prod_i 2^{L_i}$.

**Lemma 2 (block projection).** Let $R$ be odd, $1<R\le\min_i 2^{L_i}$, and let $a,z$ be residues modulo $R$. There is a distribution of projections from $m$ Boolean variables to the $n$ input bits, each bit a constant or a possibly negated variable, for which

$$
 N(x)\equiv z+a|x|\pmod R. \tag{3}
$$

At fixed $x$ the output is uniform on this residue class inside a product of truncated block intervals. Its total variation distance from uniform on the class inside $I$ is $O(\sum_i R2^{-L_i})$.

**Proof.** Put $J_i=\lfloor 2^{L_i}/R\rfloor$ and retain the integers in $[0,RJ_i)$ in block $i$. For each weighted contribution $v\bmod R$ the $J_i$ possible blocks are

$$
 B_i(v,j)=[w_i^{-1}v]_R+Rj,\qquad 0\le j<J_i,
$$

where brackets give the least nonnegative residue. Choose independent uniform $j_i$ in these ranges and independent uniform $b_1,\ldots,b_m$ modulo $R$. Set

$$
 v_0=z-C-\sum_{i=1}^m b_i,\qquad v_i=b_i+a x_i\quad(1\le i\le m),
 \qquad N=C+\sum_{i=0}^m w_i B_i(v_i,j_i).
$$

The pivot block 0 is fixed. Each remaining block selects between two fixed words, using the same $j_i$ in both. There are no carries between blocks. Summing gives (3).

For fixed $x$, translation of the $b_i$ makes $(v_1,\ldots,v_m)$ uniform, and $v_0$ is uniquely determined by (3). Hence every retained integer in the class is equally likely. Each class has exactly $\prod_i(RJ_i)/R$ retained values, compared with $T/R+O(1)$ before truncation since the stride of $I$ is coprime to $R$. The deleted fraction is $O(\sum_i R2^{-L_i})$ by $RJ_i>2^{L_i}-R$. This is the claimed distance. $\square$

For the semiprime application let $m$ be the largest odd integer at most $\lfloor(n-1)/(2k)\rfloor-1$, and use $L_i\ge2k$, distributing spare positions arbitrarily. Thus $m=\Theta(n/k)$ and $m<r$ for all $r\in P_k$. For a target weight $0\le t\le m$, pick $r$ uniformly from $P_k$, take $R=r$, choose $a$ uniform modulo $r$ including zero, and put $z=-at$. Do not fix the lowest bit. For each fixed $x$:

* If $|x|=t$, the law given $r$ is within $O(m2^{-k})$ of uniform on the multiples of $r$ in $I_n$.
* If $|x|\ne t$, multiplication by $|x|-t$ permutes the field. All retained classes have equal size, so given $r$ the mixture is exactly uniform on the whole retained box. It is within $O(m2^{-k})$ of uniform on $I_n$.

In the second case the comparison law for $(r,N)$ is a product. Exact independence in the actual experiment is unnecessary: the truncated box can depend on $r$.

## 3. The polynomial estimates

We record the degree accounting explicitly because treating all output bits as simultaneously correct would cost an extra factor. We use the polynomial method of Razborov and Smolensky [4, 5, 6]; see also Rossman and Srinivasan [7, §§ 1.1, 3] for the depth convention and the case $p=2$.

**Lemma 3 (one output at a time).** For fixed $0<\eta<1$, a single output of a depth-at-most-$d$, size-$S$ circuit has a random polynomial over $\mathbb F_p$ of degree

$$
 D=O_{p,d,\eta}((\log(S+2))^{d-1}) \tag{4}
$$

that is Boolean on the cube and errs with probability at most $\eta$ at each fixed input. Different outputs may use separate polynomials.

**Proof.** For OR on a vector $v$ take $h$ independent uniform linear forms $F_j$ over the field and use

$$
 1-\prod_{j=1}^h(1-F_j(v)^{p-1}).
$$

It is zero at zero and misses a nonzero vector with probability $p^{-h}$. Complement inputs and output for AND, and use $1-(\sum_i v_i)^{p-1}$ for $\mathrm{MOD}_p$. Approximate each strict ancestor gate to error $\eta/(2(S+1))$, using $h=O_{p,\eta}(\log(S+2))$, but the chosen output gate itself to error $\eta/2$ using constant $h$. A union bound on failures at the true gate inputs suffices, even with sharing. Every gate polynomial returns a bit on Boolean inputs, and there are at most $d-1$ strict ancestors along any path. This proves (4), also covering literal taps. $\square$

**Lemma 4 (majority).** For odd $m$, a random polynomial over any field that computes majority with error at most $1/4$ at each input has degree $\Omega(\sqrt m)$, where degree bounds every draw.

**Proof.** Fix a draw $P$ wrong on at most $2^m/4$ points and write $m=2h+1$. If its degree $e$ is below a sufficiently small constant times $\sqrt m$, then $\sum_{i\le h-e}\binom mi>2^m/4$ by the central binomial estimate. There is a nonzero multilinear polynomial $Q$ of degree at most $h-e$ vanishing at every error, by counting linear constraints. Multilinearize $PQ$ and $(1-P)Q$ on the cube. They have degree at most $h$ and vanish respectively on all weights at most $h$ and all weights at least $h+1$. The values on weights at most $h$ determine every coefficient through degree $h$ by triangular substitution. Complement all variables for the upper half. Both products therefore vanish identically on the cube, contradicting their sum $Q$. $\square$

## 4. Recognizing a rare successful answer

Fix constants $0\le\rho<\theta<1/2$. Suppose a circuit outputs one or two words on the same $\ell$ prescribed positions of $r$, and with probability $\delta$ or more some word has at most $\rho\ell$ errors. Define $H_2(v)=-v\log_2 v-(1-v)\log_2(1-v)$. Assume

$$
 (1-H_2(\theta))\ell\ge\log_2(n^4/\delta),\qquad
 \log(1/\delta)=o(k). \tag{5}
$$

We show that $\ell(\log(S+2))^{d-1}=\Omega(\sqrt{n/k})$.

Apply Lemma 3 separately to each output bit with $\eta=(\theta-\rho)/2$. For each successful input choose a witnessing word. Its expected number of changes is at most $\eta\ell$, so with probability at least $1/2$ it still has at most $\theta\ell$ errors. Averaging gives a single fixed array of Boolean polynomials of degree at most $D$ with this relaxed success on at least a $\delta/2$ fraction of $S_n$. We have not subtracted a constant from $\delta$.

For a trial at weight $t$ use Section 2 and test whether one of these polynomial words is within $\theta\ell$ of the selected bits of the sampled $r$. For any fixed $x$ of weight $t$, in the ideal experiment each successful $N=rq$ is sampled together with its own $r$ with probability

$$
 \frac{1}{|P_k|\,|\{v\in I_n:r\mid v\}|}=\Theta(k/2^n).
$$

By (1) the trial accepts with probability at least $c\delta/n-O(m2^{-k})\ge c'\delta/n$ for constants $c,c'>0$ and large $n$. Only promised inputs were counted.

If $|x|\ne t$, first use the ideal independent law. For fixed $N$, a single output word is close to at most

$$
 2^{k-\ell}\sum_{i\le\theta\ell}\binom{\ell}{i}
 \le 2^{k-(1-H_2(\theta))\ell}
$$

possible $k$-bit strings. The inequality follows by giving error masks the Bernoulli-$\theta$ product measure: each mask counted has mass at least $2^{-H_2(\theta)\ell}$. Dividing by $|P_k|$, allowing two words, and restoring the projection error bounds the trial probability by

$$
 O(k2^{-(1-H_2(\theta))\ell}+m2^{-k}). \tag{6}
$$

No behavior of the circuit on nonsemiprimes was assumed.

For every $t\ge(m+1)/2$ through $m$, make $L=\lceil C_0n/\delta\rceil$ independent trials and take their OR. On a majority input, missing all trials for its own weight has probability at most $\exp(-c'C_0)$, which we take below $1/16$. On a minority input every trial is nonmatching, so by (5) and (6) the error is

$$
 O\!\left(\frac{mn}{\delta}(k\delta/n^4+m2^{-k})\right)=o(1).
$$

For fixed projection coins the trial test is a Boolean function of at most $2\ell$ bits and hence has an exact multilinear polynomial of degree at most $2\ell$ over the field, by summing point indicators. Literal substitution preserves degree. Use the constant-error OR polynomial from Lemma 3 with error at most $1/16$ on the entire trial vector. The resulting random polynomial has degree $O_p(\ell D)$ regardless of the number of trials, and error below $1/4$ at each input. Lemma 4 proves the claim.

## 5. Choosing the output positions

For Theorem 1 take $\rho=1/2-\epsilon/2$, $\theta=1/2-\epsilon/4$. From a full word sample $\ell$ distinct positions uniformly without replacement, the same positions for both words. For each successful input the expected fraction of errors in the restricted witness is at most $1/2-\epsilon$. Thus by Markov's inequality a fraction at least

$$
 c_\epsilon=1-(1/2-\epsilon)/\rho>0
$$

of the samples have error fraction at most $\rho$. Fix positions preserving restricted success at least $c_\epsilon\delta$. Choose

$$
 \ell=\left\lceil\frac{\log_2(n^4/(c_\epsilon\delta))}{1-H_2(\theta)}\right\rceil.
$$

This is $O_\epsilon(u)$ and at most $k$ for large $n$. Apply Section 4 with success parameter $c_\epsilon\delta$ to obtain (2).

For the exact prescribed-bit corollary use $\rho=0$ and a fixed $\theta>0$ small enough that $H_2(\theta)\le1/(A+5)$. Then (5) holds for the stated $\ell$ and $\delta=n^{-A}$. The other assertion follows by substituting $\delta=2^{-n^\beta}$ in (2). $\square$

## 6. A single bit on a different promise

The estimate (6) does not give hardness of one bit on $S_n$. A different promise permits a single-bit test by keeping all other small primes out of the experiment.

**Theorem 5.** Fix $1/2\le\lambda<1$, $y=\lfloor n^\lambda\rfloor$, and let $V_n$ be the squarefree integers in $I_n$ with exactly one prime divisor $r\le2y$, that divisor satisfying $y<r\le2y$. Then $|V_n|/|I_n|=\Theta(1/\log^2 n)$. Predicting the second least significant bit of $r$ on uniform $V_n$ with probability at least $1/2+\epsilon$ for fixed $\epsilon>0$ requires

$$
 S\ge\exp\!\left(\Omega\!\left((\sqrt{n/y}/\log n)^{1/(d-1)}\right)\right).
$$

For $\lambda=1/2$ the numerator is of order $n^{1/4}$; for $\lambda=2/3$ it is of order $n^{1/6}$.

**Proof.** Use $R=\prod_{3\le s\le2y,\ s\text{ prime}}s$ and fix the low and high bits to one. For each prime $r\in(y,2y]$ there are exactly $\varphi(R)/(r-1)$ allowed classes modulo $R$ before imposing squarefreeness: zero at $r$ and nonzero at all other primes dividing $R$. Choose $r$ with weights proportional to $1/(r-1)$. Given $r$, prescribe independent uniform nonzero residues at the other primes. At $r$ use $a_r(|x|-t)$ with $a_r$ uniform nonzero modulo $r$. By the Chinese remainder theorem these prescriptions have the form (3), with slope zero at all other primes.

Use $L_i\ge2\lceil\log_2 R\rceil$ and take $m$ the largest odd integer permitting this partition of $n-2$ bits into $m+1$ blocks. By the prime number theorem $\log R\sim 2y$, so $m\sim (\log 2)n/(4y)<y$ for large $n$. If $|x|=t$, each allowed class has equal probability by the choice of weights. Otherwise $|x|-t$ is nonzero modulo every candidate $r$, and conditional on any $r$ the total residue is uniform on the units modulo $R$. By the equal retained class sizes in Lemma 2, these are uniform laws on the respective retained sets. Removing truncation costs $O(m/R)=o(1)$ in total variation, since each full class has $2^{n-2}/R+O(1)$ odd members of $I_n$.

In a fixed allowed class the fraction also divisible by $r^2$ is at most $1/r+O(R/2^n)$. For any prime $s>2y$ the fraction divisible by $s^2$ is at most $1/s^2+O(R/2^n)$. Indeed the progression has stride $2R$, divisible exactly once by $r$ and coprime to $s$. Sum through $2^{n/2}$ to bound the nonsquarefree fraction by $O(1/y+R2^{-n/2})=o(1)$. The density assertion follows from

$$
 \frac{|V_n|}{|I_n|}=(1+o(1))\frac{\varphi(R)}{2R}
 \sum_{y<r\le2y,\ r\text{ prime}}\frac{1}{r-1}
$$

by Mertens' product theorem and the prime number theorem [8].

Apply Lemma 3 with error $\epsilon/4$ and fix a polynomial retaining success $1/2+3\epsilon/4$ or better on $V_n$. Compare its answer with $\mathbf1_{r\equiv3\bmod4}$. In a matching trial agreement has probability at least $1/2+3\epsilon/4-o(1)$. In a nonmatching trial it is at most $1/2+o(1)$: the input distribution does not depend on $r$, and the chosen bit is asymptotically unbiased by the prime number theorem modulo 4 [9], with partial summation for the weights $1/(r-1)$.

For each candidate majority weight use $\lceil C_1\log n\rceil$ independent trials, accepting that weight if the agreeing fraction exceeds $1/2+\epsilon/3$. By the Chernoff bound, choosing $C_1$ large gives error at most $n^{-3}$ per weight. This threshold is a Boolean function of $O(\log n)$ bits, so its exact multilinear degree is $O(\log n)$. As in Section 4, union-bound over weights and approximate the final OR to error $1/16$. Lemma 4 gives $D\log n=\Omega(\sqrt{n/y})$, as required. $\square$

## 7. Model and finite lemmas

The semiprime construction uses $\Theta(k)$ bits per variable. If $k$ is proportional to $n$, it leaves only bounded dimension for the majority argument. The theorem concerns the smaller prime on an unbalanced promise, not balanced semiprimes, and the single-bit theorem has a separate squarefree promise.

The Lean 4 module `ModularFactorBounds.lean` proves the finite arithmetic of Lemma 2. For odd moduli, `block_lt`, `block_residue` and `block_bijective` prove the range, shifted residue and bijection for a truncated block. The lemmas `selected_bijective` and `slice_unique` give the translation and unique preimage of each residue vector on the prescribed slice. For a prime modulus larger than $m$, `offSlice_bijective` proves that the slope and the $m$ independent residues together map bijectively onto all $m+1$ residues when $|x|\ne t$. Finally `number_residue` and `divides_onSlice` verify (3) for $z=-at$ and divisibility at the target weight for the assembled natural number.

## References

1. E. Allender, [*Some Pointed Questions Concerning Asymptotic Lower Bounds, and News from the Isomorphism Front*](https://www.cs.rutgers.edu/~allender/papers/ws.pdf), § 5, Factoring and Cylinders.
2. E. Allender, M. Saks and I. Shparlinski, [*A Lower Bound for Primality*](https://eccc.weizmann.ac.il/report/1999/010/comment/1/download/), Journal of Computer and System Sciences 62 (2001), Theorem 1, Corollary 2 and § 3.
3. B. Green, [*On (not) computing the Möbius function using bounded depth circuits*](https://arxiv.org/abs/1103.4991), Theorem 1.
4. A. A. Razborov, [*Lower bounds on the size of bounded depth circuits over a complete basis with logical addition*](https://www.mathnet.ru/eng/mzm4883), Mathematical Notes 41 (1987), 333–338.
5. R. Smolensky, [*Algebraic methods in the theory of lower bounds for Boolean circuit complexity*](https://doi.org/10.1145/28395.28404), STOC 1987, 77–82.
6. R. Smolensky, [*On representations by low-degree polynomials*](https://doi.org/10.1109/SFCS.1993.366874), FOCS 1993, 130–138.
7. B. Rossman and S. Srinivasan, [*Separation of $\mathrm{AC}^0[\oplus]$ Formulas and Circuits*](https://arxiv.org/abs/1702.03625), §§ 1.1, 3, in particular Lemmas 4 and 8.
8. G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008.
9. M. A. Bennett, G. Martin, K. O'Bryant and A. Rechnitzer, [*Explicit bounds for primes in arithmetic progressions*](https://arxiv.org/abs/1802.00085), § 1.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
