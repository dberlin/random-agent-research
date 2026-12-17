# Exact residue matching up to the square root divided by a cubic logarithm

[PDF](paper.pdf) · [LaTeX](main.tex) · [ResidueMatching.lean](ResidueMatching.lean)

## Abstract

Let $X=2^n$. There is a probability measure on the integers in $[X/2,X)$ which agrees exactly with the uniform measure on every residue class modulo every $d\le 2^{-16}\sqrt X/n^3$, yet assigns mass $1-O(n^{-3})$ to the multiples of a single prescribed prime near $\sqrt X$. The remaining mass is supported on multiples of small prime squares. One can instead spread the mass over a band of primes, keeping the density relative to uniform at $O(n)$ and assigning zero mass to every semiprime with a prime factor at most $X^{1/6}$.

Positive quadrature gives a general support bound of order $Q^2$ for moduli through $Q$ but does not specify the nodes. Here the allowed support is prescribed and the residue counts are those of the original interval, including its endpoints. The exponent $1/2$ is sharp: the classical dimension formula for sums of periodic functions puts the threshold for uniqueness at $Q\sim\pi\sqrt{X/6}$. The proof uses a separate correcting progression for each rational frequency. Weighting coefficients by the inverse three-halves power of the denominator makes the resulting system diagonally dominant.

## 1. Matching uniform residues with prescribed support

Let $I=[X/2,X)\cap\mathbb Z$, with uniform probability $U$ and expectation $E$. Take $n$ sufficiently large, and set

$$
 Q=\left\lfloor\frac{\sqrt X}{2^{16}n^3}\right\rfloor,\qquad
 \mathcal P=\{p\text{ prime}: n<p\le 2n\},\qquad
 A=\{N\in I:p^2\mid N\text{ for some }p\in\mathcal P\}.
$$

Two measures match through $Q$ if they agree on $\{N\in I:N\equiv a\pmod d\}$ for every $1\le d\le Q$ and every $a$. The target is the actual interval law, not the idealized value $1/d$.

**Theorem 1.** Let $\mathcal R$ be any nonempty set of primes in $[\sqrt X/2,2\sqrt X]$, and let $b_r\ge0$ sum to one on this set. Define

$$
 H(N)=\sum_{r\in\mathcal R} b_r r\mathbf1_{r\mid N}.
$$

There is a nonnegative density $\nu$ such that $\nu U$ matches $U$ through $Q$. It is supported on $A\cup\{H>0\}$, has $E[\nu\mathbf1_{H=0}]=O(n^{-3})$, and satisfies $\nu\le 4H+O(1/n)$ everywhere. Off $A$ we have $\nu=wH$ for a common function $0\le w\le 4$, equal to $2$ on $[5X/8,3X/4)\cap I$.

**Proof outline.** Smooth the interval law only in an initial approximation. Multiplying by $H$ barely changes its low-denominator moments. Keep some mass on $A$ and correct the residual error there, including the difference between smooth and uniform moments. The sign of the correction is immaterial because its magnitude is smaller than the mass set aside.

For a singleton $\mathcal R=\{r\}$ this gives concentration on $O(\sqrt X)$ multiples of $r$. The measure is not supported exclusively there: the extra support allows exact equality for many more than $\sqrt X$ test functions.

**Comparison.** The finite positive quadrature principle underlying Tchakaloff's theorem [1] represents the moments of a finite-dimensional test space with at most its dimension in nodes. For the periodic space considered here this dimension is at most $\sum_{d\le Q}\varphi(d)=O(Q^2)$. That result need not put the nodes in a prescribed subset. The large sieve [2] bounds mean squares on separated frequencies; it does not give a positive measure with these prescribed zeros. Classical sieve parity examples [3] illustrate the difficulty of distinguishing populations with different numbers of prime factors. Our conclusion is an equality for all residues at once, rather than an asymptotic for divisibility counts. We use it in Section 5 to delimit a signed-test method for branching-program lower bounds [4].

## 2. The initial law

Write $e(t)=\exp(2\pi\mathrm i t)$ and let $\|t\|$ denote distance to the nearest integer. Denote by $F$ the reduced rational frequencies in $\mathbb R/\mathbb Z$ of denominator at most $Q$, with $d(0)=1$. For a function $f$ put $\widehat f(\alpha)=E[f(N)e(-\alpha N)]$. By the finite Fourier expansion of a residue indicator, matching through $Q$ is equivalent to $\widehat\nu=\widehat 1$ on $F$. In particular the zero frequency ensures normalization.

Let $w$ be the density relative to $U$ of the sum of a uniform integer in $[9X/16,13X/16)$ and $n$ independent integers uniform on $\{0,\ldots,J-1\}$, where $J=\lfloor X/(32n)\rfloor$. All summands are independent. The sum stays in $I$, its density is at most two, and the entire central interval in Theorem 1 lies on its plateau of height two. A geometric series gives, for every nonzero frequency of reduced denominator at most $X/(8192n)$,

$$
 |\widehat w(t)|\le\left(\frac1{2J\|t\|}\right)^n\le 2^{-8n}=X^{-8}. \tag{1}
$$

Set

$$
 B(N)=n^{-2}\sum_{p\in\mathcal P}\mathbf1_{p^2\mid N},\qquad
 \nu_0=w\,[B+(1-B)H].
$$

We have $0\le B\le 1/n$, $EB=O(n^{-3})$ by counting multiples, and $B\ge n^{-2}$ on $A$. Thus $\nu_0$ has the desired support and is at least $w/n^2$ on $A$, positive wherever $w>0$ there.

**Lemma 2.** For $v_\alpha=\widehat 1(\alpha)-\widehat{\nu_0}(\alpha)$, define the norm

$$
 |v|_* =\sum_{\alpha\in F} W_\alpha |v_\alpha|,\qquad W_\alpha=(Q/d(\alpha))^{3/2}.
$$

Then $|v|_*=O(Q^2\log(2Q)/X)=O(n^{-5})$.

**Proof.** In $\nu_0-w=w(1-B)(H-1)$ the frequencies from $H-1$ are $j/r$ with $1\le j<r$ and coefficient $b_r$. Their total absolute coefficient mass is at most $2\sqrt X$. The absolute coefficient mass of $1-B$ is at most $1+1/n$. On multiplication by $e(-\alpha N)$ no resulting frequency is zero: the prime $r$ exceeds $Q$ and $2n$, so it cannot cancel against the denominator of $\alpha$ or a reserve square. The denominator is at most $2\sqrt X\cdot 4n^2 Q\le X/(8192n)$. By (1), uniformly on $F$,

$$
 |\widehat{\nu_0}(\alpha)-\widehat w(\alpha)|=O(\sqrt X\,X^{-8}).
$$

The zero-frequency discrepancy between $w$ and $1$ is zero. At all other frequencies the smooth moment is at most $X^{-8}$, whereas $|\widehat 1(\alpha)|\le 1/(X\|\alpha\|)$ by geometric summation. For denominator $d\ge2$ the sum of the latter bound over reduced numerators is $O(d\log(2d)/X)$. Now

$$
 \sum_{d\le Q}(Q/d)^{3/2}d\log(2d)\ll Q^2\log(2Q).
$$

This also absorbs the smooth errors since $\sum_\alpha W_\alpha=O(Q^2)$. $\square$

## 3. The correction on multiples of squares

For each $\alpha\in F$ choose a prime $p=p(\alpha)\in\mathcal P$ not dividing $d(\alpha)$. Such a prime exists: the prime number theorem [5] gives $\sum_{n<p\le2n}\log_e p\sim n$, whereas $\log_e Q\le(\log_e 2)n/2$. Define

$$
 f_\alpha(N)=p^2\mathbf1_{p^2\mid N}e(\alpha N),\qquad
 M_{\beta\alpha}=\widehat{w f_\alpha}(\beta).
$$

**Lemma 3.** The weighted column sum of $M-\mathrm{Id}$ at $\alpha$ is at most $W_\alpha/2$. Consequently $Mu=v$ has a solution with $|u|_*\le2|v|_*$ for every $v$.

**Proof.** The Fourier expansion of $f_\alpha$ consists of the $p^2$ shifts $\alpha+j/p^2$, each with coefficient one. In the entry at $\beta$, each shift that is unequal to $\beta$ costs at most $X^{-8}$ by (1), since the difference has denominator at most $4n^2Q^2\le X/(8192n)$. The weighted sum of all these errors in a column is $O(n^2 Q^2 X^{-8})$.

The shift $j=0$ supplies the identity. Of the other shifts, $p-1$ have reduced denominator $d(\alpha)p$ and $p^2-p$ have denominator $d(\alpha)p^2$, by coprimality. Only shifts still in $F$ contribute. Even retaining the full counts gives a ratio of off-diagonal weight to original weight of at most

$$
 \frac{p-1}{p^{3/2}}+\frac{p^2-p}{p^3}\le p^{-1/2}+p^{-1}.
$$

Together with $W_\alpha\ge1$ this proves the column bound for large $n$. It gives $|(M-\mathrm{Id})u|_*\le |u|_*/2$, so $|Mu|_*\ge |u|_*/2$. Injectivity implies surjectivity in finite dimension. $\square$

The exponent $3/2$ serves two purposes. An exponent greater than one makes the off-diagonal ratio small, while an exponent below two keeps the endpoint error in Lemma 2 summable at the stated scale.

## 4. Proof of Theorem 1

**Proof.** Solve the system in Lemma 3 for the residual in Lemma 2. Put $C=\sum_{\alpha\in F}u_\alpha f_\alpha$. It vanishes off $A$ and satisfies

$$
 \|C\|_\infty\le 4n^2 |u|_* =O(n^{-3}).
$$

The complex function $\nu_0+wC$ has exactly the Fourier moments of $1$ on $F$. As $F$ is closed under negation, its real part $\nu=\nu_0+w\operatorname{Re} C$ does too. On $A$ we have $|C|\le n^{-2}\le B$ for large $n$, and on the complement $C=0$. Hence $\nu\ge0$ everywhere. We have $\nu\le w(H+2B)$, proving the upper bound and $E[\nu\mathbf1_{H=0}]\le4EB$. The correction preserves the claimed formula off $A$. $\square$

**Sharpness of the exponent.** The number of distinct reduced frequencies through $D$ is $L=\sum_{d\le D}\varphi(d)\sim 3D^2/\pi^2$ [6]. This is the dimension appearing in Sun's reconstruction theorem for sums of periodic maps [7, Theorem 1.1 and (1.2)]. The matrix evaluating these frequencies on consecutive integers in $I$ has rank $\min(L,|I|)$: after removing row phases a maximal square submatrix using consecutive columns is Vandermonde. If $L\ge|I|$, matching therefore forces the uniform law. If $L<|I|$, there is a nonzero real vector in the kernel, since the frequencies are closed under negation. Its sum is zero, and adding a sufficiently small multiple to the uniform law preserves positivity. Thus the least $D$ forcing uniqueness is asymptotic to $\pi\sqrt{X/6}$. The threshold for concentration on the prescribed support is a different question; the two bounds leave a polylogarithmic gap.

## 5. A consequence for signed periodic tests

Let $Y$ consist of products in $I$ of two distinct primes of bit length $\lceil n/2\rceil$. Let $D_2$ consist of integers $N\in I$ with $N=pq$ for primes $p\le X^{1/6}$ and $q\ge p$. The two prime factors on this side cannot be equal for large $n$. Neither set intersects $A$.

**Theorem 4.** Let $K$ be any real linear combination of functions of $N\bmod d$, $d\le Q$. If $K\le-1$ on $Y$ and $K\le0$ off $Y\cup D_2$, then

$$
 EK\le -c/n
$$

for an absolute constant $c>0$, with no constraint on coefficients or values on $D_2$.

**Proof.** Use all primes of bit length $\lceil n/2\rceil$ for $\mathcal R$, with equal weights. These lie in the allowed band and there are $\asymp\sqrt X/n$ of them by [5]. No member can divide a product in $D_2$: one factor is too small and the other is at least $X^{5/6}/2$. Thus $\nu=0$ on $D_2$. At most two primes from the band divide an integer in $I$, so $\nu=O(n)$ everywhere. On the central portion of $Y$ we have $\nu=2H\gg n$. This portion has uniform mass $\gg n^{-2}$: for even $n$ take both primes in $2^{\lceil n/2\rceil}(0.80,0.86)$ and for odd $n$ in $2^{\lceil n/2\rceil}(0.56,0.60)$. Both product intervals lie inside the plateau. Remove equal pairs and count unordered pairs using unique factorization. Matching gives $EK=E[\nu K]\le-E[\nu\mathbf1_Y]\le-c/n$. $\square$

The deterministic lower bound of [4] requires rejection of every input with a small divisor, not merely semiprimes with one. For the free digit sets used there, the average normalized operator norm of its signed test is exponentially small in the size of the smaller set. For any fixed pair of free digit sets and a complementary assignment $z$, write $K_z$ for the resulting matrix with $a$ rows and $b$ columns. Testing on constant vectors gives

$$
 |EK|\le E_z\frac{\|K_z\|_{\rm op}}{\sqrt{ab}}.
$$

Theorem 4 rules out that estimate for any global test in the stated periodic span obeying the sign conditions for $D_2$. It does not exclude tests chosen separately on different restrictions, or proofs using the distribution of accepting paths.

## 6. Finite lemmas in Lean

`ResidueMatching.lean` proves the reduced-denominator identity for prime-power shifts. Given the weighted column estimate, the residual identity and a pointwise margin, it proves existence of a nonnegative real density matching all the moments of a conjugation-closed family. It also proves the signed-test implication from exact matching.

## References

1. C. Bayer and J. Teichmann, [*The proof of Tchakaloff's theorem*](https://arxiv.org/abs/math/0502473), Proceedings of the American Mathematical Society 134 (2006), 3035–3040.
2. H. L. Montgomery and R. C. Vaughan, [*The large sieve*](https://doi.org/10.1112/S0025579300004708), Mathematika 20 (1973), 119–134.
3. T. Tao, [*Erdős problem 385, the parity problem, and Siegel zeroes*](https://terrytao.wordpress.com/2024/08/19/erdos-problem-385-the-parity-problem-and-siegel-zeroes/), 2024.
4. *Exponential size for linear-time adaptive branching programs testing bounded divisibility or primality*, companion manuscript, `../adaptive-divisor-bounds/paper.pdf`.
5. D. Zagier, [*Newman's short proof of the prime number theorem*](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.2307/2975232/fulltext.pdf), American Mathematical Monthly 104 (1997), 705–708.
6. G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008, Theorem 330.
7. Z.-W. Sun, [*A local-global theorem on periodic maps*](https://arxiv.org/abs/math/0404137), Journal of Algebra 293 (2005), 506–512.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
