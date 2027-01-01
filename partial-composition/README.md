# Bounded approximate degree composes for partial Boolean functions

[PDF](paper.pdf) · [LaTeX](main.tex) · Lean: [UpperComposition.lean](UpperComposition.lean), [LowerComposition.lean](LowerComposition.lean), [Certificates.lean](Certificates.lean), [ExactComposition.lean](ExactComposition.lean), [UnboundedComposition.lean](UnboundedComposition.lean), [SliceGap.lean](SliceGap.lean) (see Section 8)

## Abstract

For arbitrary partial Boolean functions $f,g$, we prove $b(f\circ g)=\Theta(b(f)b(g))$, where $b$ is constant-error approximate degree with a bound on the entire Boolean cube. For total $f$ and $2^{-\deg(f)}\le\epsilon\le1/3$, we obtain $b_\epsilon(f\circ g)=\Theta(b_\epsilon(f)b(g))$ for ordinary composition. For the upper bound we approximate a coordinatewise smooth rounding of a degree-$d$ polynomial to constant error in degree $O(d)$, uniformly on the whole real cube. For the lower bound we compress the spectral construction of Pednekar and Podder to the two legal output sets. A signed extension of the low-degree moments permits this compression with constant loss. As an application, for each $\epsilon>0$ we obtain partial functions of bounded approximate degree $\Omega(n^{1-\epsilon})$ with a unique constant-width certificate on every legal input, for both outputs. Without the global bound these functions have constant exact degree on the promise. Lifted by Sherstov's pattern matrix method, they give communication problems with unambiguous nondeterministic complexity $O(\log n)$ for both outputs and bounded-error quantum communication complexity $\Omega(n^{1-\epsilon})$. Allowing width $w=\exp(O((\log\log n)^2))$, we obtain linear bounded approximate degree and linear quantum communication complexity, with unambiguous cost $O(w)$. Both output indicators extend to total functions of linear approximate degree computed by polynomial-size monotone circuits of depth $O(\log\log n)$.

Without a global bound, exact degree on the promise composes multiplicatively. Constant-error degree $u$ admits no composition upper bound in terms of the two degrees alone. We prove $u(f\circ g)=\Omega(u(f)^2u(g)/n)$ for every partial outer function on $n$ bits and every partial inner function, and a lower bound for unequal blocks that lets us omit any set of inner degrees at a cost of one outer degree each. Thus $u$ composes multiplicatively up to constants when $u(f)$ is linear in $n$. For the two central layers on $2m-1$ bits the composition degree is within a factor of three of the inner degree at error $1/(6m)$.

The sharp arity-independent bound without a global constraint is $u(f\circ g)=\Omega(u(f)u(g)^{1/3})$, with [matching examples](PromiseCodeMatching.lean). For unequal inner costs the paper gives [adaptive upper bounds](PromiseAdaptiveLogarithm.lean) and [reverse bounds](PromisePriceCombined.lean). The [cumulative witness bound](PromiseSuffixBound.lean) and [matching examples at polynomial arity](PromiseSharpLogs.lean) are formalized in Lean.

## 1. The composition theorem

Write $\mathcal C_n=\{-1,1\}^n$. A partial Boolean function $f$ has domain $\operatorname{dom} f\subseteq\mathcal C_n$ and values in $\{-1,1\}$. Define $b(f)$ as the least degree of a real polynomial $p$ satisfying

$$
 |p(x)|\le1\quad(x\in\mathcal C_n),\qquad f(x)p(x)\ge1/3\quad(x\in\operatorname{dom} f).

$$

After affine recoding this is approximation to error $1/3$ in the $0,1$ convention, with range in $[0,1]$ on the whole Boolean cube. We may multilinearize on the cube without increasing the degree. A multilinear polynomial so bounded is also bounded by one on $[-1,1]^n$, by interpolation in each coordinate.

In $f\circ(g_1,\ldots,g_n)$ the blocks are disjoint. An input is legal precisely when each block is legal for its own function and the resulting output string belongs to $\operatorname{dom} f$. Write $f\circ g$ when the inner functions coincide.

**Theorem 1.**
There are absolute constants $c,C>0$ such that for all partial Boolean functions and $n\ge1$,

$$
 c\,b(f)\min_i b(g_i)\le b\bigl(f\circ(g_1,\ldots,g_n)\bigr)\le C\,b(f)\max_i b(g_i).

$$

In particular $b(f\circ g)=\Theta(b(f)b(g))$. The same bounds hold if illegal blocks are treated as wildcards and an input is accepted into the promise whenever all completions of the wildcards are legal for $f$ and have the same output.

The two bounds face different problems off the promise. In the upper bound a single illegal block can send an inner approximant anywhere in the interval, including the gap between its two legal ranges. In the lower bound a dual witness can charge illegal inputs. Allowing even a small fixed probability of an illegal input in each of many independent blocks would not suffice. We obtain distributions supported exactly on the legal sets.

**Theorem 2.**
For every $0<\epsilon<1$ and all sufficiently large $n$ there is a list of $n^{O_\epsilon(1)}$ conjunctions of width $O_\epsilon(1)$ on $n$ bits, each colored $+1$ or $-1$. On the promise that exactly one conjunction is true, returning its color has bounded approximate degree $\Omega_\epsilon(n^{1-\epsilon})$. There is also an explicit version on $n+O_\epsilon(\log n)$ bits with width $O_\epsilon(\log n)$ and the same degree bound.

Here uniqueness is on the promise: the conjunctions may overlap on illegal inputs. Each true conjunction certifies the output among legal inputs. Their signed sum is exact on the promise, but need not be bounded elsewhere. Section 6 gives fixed-depth compositions with the same separation and states Theorem 2′, an explicit constant-width variant on exactly $N$ bits with a different, self-contained proof; that variant is the form of Theorem 2 that is machine-checked (Section 8). Theorem 2″ trades larger width for linear $b$. A separate construction gives linear quantum query complexity already at logarithmic width, but has sublinear $b$. Section 7 lifts Theorems 2 and 2″ to communication complexity and treats composition without the global bound.

**Related work.**

Sherstov's robustification theorem [1, Theorem 6.2] approximates the values at Boolean corners throughout fixed neighborhoods of those corners. It gives the composition upper bound for total functions. Its stated approximation region leaves a gap in each coordinate. Ben-David, Bouland, Garg and Kothari [2, Theorems 11, 16 and 17] discuss a lower bound of order $b(f)^2b(g)/n$ for partial functions, a Promise-OR lower bound, and robustness obtained from quantum query algorithms. Chakraborty et al. [3, Definition 3.9 and Theorem 2.8] use the global bound above and prove a lower bound of order $\sqrt n\min_i b(g_i)/\log n$ for Promise-OR composed with partial inner functions. Pednekar and Podder [4, Theorem 18] prove the general lower bound for total Boolean functions; their Section 3.2 also treats an inner promise threshold. We use their polynomial filtration, unitary evolution and squarefree extraction. We give the details, including a direct complex-variable estimate for the extraction, to separate the use of global boundedness from the use of the promise. The hardness input for Theorem 2 is Sherstov's large-error DNF theorem [5, Theorem 1.2].

**Changing the margin.**

For any fixed $0<a<1$, an input margin $a$ can be raised to $1/3$ at a constant degree cost while retaining the unit bound. Let $M_k(t)$ be the expected majority of $k$ independent signs of mean $t$, for odd $k$. This is an odd polynomial of degree at most $k$, bounded by one on $[-1,1]$. For $t\ge a$ the probability of a wrong majority is at most $1/(ka^2)$ by the variance bound. Take $k\ge3/a^2$. We write $C_a$ for one such odd integer. Empty promises and constant functions have degree zero; conversely, degree zero forces at most one output.

## 2. Rounding on the whole real cube

**Lemma 3.**
Let $p$ have degree at most $d$ and absolute value at most one on $[-1,1]^n$. If every coordinate of $w\in\mathbb C^n$ has distance at most $\delta$ from $[-1,1]$, then

$$
 |p(w)|\le \exp(d\sqrt{2\delta}).

$$

**Proof.**
Assume $\delta>0$ and put $a=1+\delta=\cosh t$, $t>0$. Each coordinate $x+iy$ satisfies $|x+iy-1|+|x+iy+1|\le2a$ by comparison with a nearest point of the interval. Squaring gives

$$
 (a^2-1)x^2+a^2y^2\le a^2(a^2-1).

$$

Thus $w=u\cosh t+i v\sinh t$ with $u_i^2+v_i^2\le1$. The trigonometric polynomial $p(u\cos\theta+v\sin\theta)$ has order at most $d$ and absolute value at most one for real $\theta$. In $z=e^{i\theta}$, multiplication by $z^d$ gives an ordinary polynomial bounded by one on the unit circle. Apply the maximum modulus principle at $z=e^{-t}$ to get $|p(w)|\le e^{dt}$. Finally $\cosh t\ge1+t^2/2$.

$\square$

**Lemma 4.**
Fix a smooth function $H:[-1,1]\to[-1,1]$. For every $p$ as in Lemma 3, there is a real polynomial $R$ of degree $O_H(d)$ such that

$$
 \sup_{x\in[-1,1]^n}|R(x)-p(H(x_1),\ldots,H(x_n))|\le1/32.

$$

The implied constant is independent of the dimension.

**Proof.**
The assertion is immediate for constants. For $j\ge0$ let $H_j$ be the Chebyshev partial sum through degree $2^j$. The even periodic function $H(\cos\theta)$ has Fourier coefficients $O_H((1+|k|)^{-9})$ by nine integrations by parts. Summing the tail gives $\|H-H_j\|_\infty\le C_H2^{-8j}$. Put $\Delta_j=H_j-H_{j-1}$ for $j\ge1$. All these functions act coordinatewise on vectors.

For a finite $K$ introduce one scalar variable per scale and expand

$$
 F_x(z)=p\left(H_0(x)+\sum_{j=1}^K z_j\Delta_j(x)\right)=\sum_\alpha c_\alpha(x)z^\alpha.

$$

Keep precisely the terms with $\alpha_j\le A d\,4^{-j}$ for every $j$, and evaluate the retained sum at $z=\mathbf 1$. Here $A$ is a fixed constant chosen below. Each retained coefficient has degree in $x$ at most

$$
 d+\sum_{j=1}^K 2^j\alpha_j\le (1+A)d,

$$

since the undifferentiated factors $H_0$ have degree at most one. The result stabilizes as $K$ increases: all sufficiently late exponents must be zero, and the constant term in a new variable is obtained by setting it to zero.

Group discarded terms by the *largest* index $j$ violating the cutoff. For such a group the earlier exponents are unrestricted, so first set $z_1=\cdots=z_{j-1}=1$. This step sums the earlier coefficients before any absolute values are taken. For $\ell\ge j$ take circles of radii $R_\ell=128\cdot 2^\ell$. At these points every argument of $p$ lies within

$$
 \|H_{j-1}-H\|_\infty+\sum_{\ell=j}^K R_\ell\|\Delta_\ell\|_\infty\le C'_H2^{-7j}

$$

of its real value under $H$. By Lemma 3, the modulus of the specialized polynomial is at most $\exp(B_H d\,2^{-7j/2})$. Choose $A\ge B_H/\log 2$, where $\log$ is natural. With $N=\lfloor Ad\,4^{-j}\rfloor+1$ this bound is at most $2^N$.

Cauchy's coefficient estimate now bounds the modulus of the entire group by

$$
 2^N R_j^{-N}\prod_{\ell=j}^K (1-R_\ell^{-1})^{-1}\le 4/R_j.

$$

Indeed the exponent at $j$ is at least $N$, and after taking absolute values the later restrictions can be dropped. The product is at most two since $\sum_{\ell\ge1}R_\ell^{-1}=1/128$. Summing over $j$ costs at most $1/32$. Since $F_x(\mathbf 1)=p(H_K(x))\to p(H(x))$, the stabilized polynomial proves the claim.

$\square$

**Upper bound in Theorem 1.**
Choose a fixed smooth $H$ equal to $\operatorname{sgn}(t)$ for $|t|\ge1/3$, for instance by integrating a nonnegative smooth bump of integral two supported in $(-1/3,1/3)$ and subtracting one. Apply Lemma 4 to a multilinear optimal approximant for $f$. Substitute optimal inner approximants into $R$ and divide by $33/32$. The result is globally bounded by one even if every block is illegal. On a legal input the rounded vector is the exact inner output string. In the wildcard version, the rounded values at unknown coordinates lie in $[-1,1]$, and multilinear interpolation averages the outer approximant over completions with a common correct sign. In either case the margin is at least $(1/3-1/32)/(33/32)=29/99$. Amplification gives the upper bound.

$\square$

## 3. Compressing a spectral witness to the promise

Fix a nonconstant inner function $g$ on $m$ bits and set $r=\lceil b(g)/C_{1/8}\rceil$. Extend $g$ by zero at illegal points. Write $\mathcal P_j$ for restrictions to $\mathcal C_m$ of polynomials of degree at most $j$.

**Lemma 5.**
There are a probability measure $\mu$ supported on $\operatorname{dom} g$ and a real vector $\psi$ on the cube such that

$$
 \psi\perp\mathcal P_{r-1},\qquad \|\mu g-\psi\|_1\le1/8.

$$

**Proof.**
No polynomial in the unit ball of $\mathcal P_{r-1}$ for the cube supremum norm has margin $1/8$ on the promise: amplifying would give degree at most $C_{1/8}(r-1)<b(g)$. By finite-dimensional minimax applied to this compact convex ball and the simplex of legal inputs there is a distribution $\mu$ for which $\langle\mu g,p\rangle\le1/8$ on the ball. Symmetry gives the absolute bound. Extend this linear functional to the full cube function space with the same norm by Hahn–Banach. Its representing vector $E$ satisfies $\|E\|_1\le1/8$, and $\psi=\mu g-E$ has the required orthogonality.

$\square$

Work on $X=\operatorname{supp}\psi$, with the ordinary Euclidean inner product. Set $v=\sqrt{|\psi|}$ and $w=\operatorname{sgn}(\psi)v$ coordinatewise. Let $V_j=v\mathcal P_j$ on $X$, $V_{-1}=0$, and let $\Pi_j$ project onto $V_j\ominus V_{j-1}$. Since $V_m=\mathbb R^X$, the projections resolve the identity. As in the polynomial filtration of [4, Section 4], define

$$
 A=\sum_{j=0}^m (r-j)_+\Pi_j,\qquad 0\preceq A\preceq rI,\quad Av=rv,\quad Aw=0.

$$

The last equality follows from $\langle w,vp\rangle=\langle\psi,p\rangle$ for $p\in\mathcal P_{r-1}$. If $M_p$ denotes multiplication by a polynomial of degree at most $k$, then

$$
 \Pi_a M_p\Pi_b=0\quad\text{for }|a-b|>k.

$$

Indeed $M_p V_b\subseteq V_{b+k}$, and symmetry gives the reverse direction.

**Lemma 6.**
Let $P_+,P_-$ be the coordinate projections onto the two legal output sets in $X$. Then $\lambda=\|P_+AP_-\|\ge5r/18$ in Euclidean operator norm.

**Proof.**
Keep $v_x$ in a vector $p$ precisely when $g(x)=1$ and $\psi_x>0$, and in $q$ precisely when $g(x)=-1$ and $\psi_x<0$. All other entries are zero. Put $s=p+q$, $t=p-q$. Extend $A$ and these vectors by zero off $X$. On the whole cube,

$$
 2v_xs_x-v_x^2-(w_x-t_x)^2\ \ge\ \mu_x-3|\mu_x g(x)-\psi_x|.

$$

At a retained coordinate the left side is $|\psi_x|$; elsewhere it is $-2|\psi_x|$ and the absolute value on the right is $\mu_x+|\psi_x|$. Summation gives a lower bound of $5/8$. Also $\|p\|^2+\|q\|^2\le\|\psi\|_1\le9/8$. Now

$$
\begin{aligned}
 4\langle p,Aq\rangle
 &=\langle s,As\rangle-\langle t,At\rangle\\
 &\ge r\bigl(2\langle v,s\rangle-\|v\|^2-\|w-t\|^2\bigr)\ge 5r/8.
\end{aligned}

$$

For the first term expand around $v$ and use positivity on $s-v$; for the second use $Aw=0$ and $A\preceq rI$. Since $2\|p\|\|q\|\le9/8$ and $\langle p,Aq\rangle\le\lambda\|p\|\|q\|$, the claim follows.

$\square$

Only the cross-block used to choose singular vectors has been compressed. The evolution below uses the original $A$ on $X$, including any illegal coordinates. This preserves the filtration bound.

**Lemma 7.**
There are probability measures $\nu_+,\nu_-$ supported on the respective legal sets and a family of probability measures $\rho_\theta$ on $X$, $\theta\in\mathbb R$, such that

$$
 \nu_z=\rho_0+\frac{z}{2\lambda}\rho'_0\qquad(z\in\{-1,1\}).

$$

For every degree-$k$ polynomial $h$, the expectation $\mathbb E_{\rho_\theta}h$ is a trigonometric polynomial of order at most $k$.

**Proof.**
Take real unit singular vectors $u_+,u_-$ in the two legal subspaces, with $P_+Au_-=\lambda u_+$ and $P_-Au_+=\lambda u_-$. Put

$$
 \xi=(u_+-i u_-)/\sqrt2,\qquad \rho_\theta(x)=|(e^{i\theta A}\xi)_x|^2,\qquad \nu_\pm(x)=u_\pm(x)^2.

$$

Unitarity gives total mass one. At zero the law is $(\nu_++\nu_-)/2$ and its derivative is $u_+(Au_-)-u_-(Au_+)=\lambda(\nu_+-\nu_-)$, with products taken coordinatewise. This identity also holds at illegal points, where both vectors vanish. Finally $\xi^*e^{-i\theta A}M_he^{i\theta A}\xi$ has frequencies $(r-b)_+-(r-a)_+$ only where $\Pi_a M_h\Pi_b\ne0$. These are integers of absolute value at most $|a-b|\le k$.

$\square$

## 4. Recovering the outer approximant

A trigonometric polynomial $T(\theta)=\sum_k t_k e^{i k\cdot\theta}$ has total frequency at most $D$ if every occurring $k\in\mathbb Z^n$ has $\sum_i|k_i|\le D$. For a set $S$ let $\partial_S$ differentiate once in each coordinate of $S$. We use the following estimate in place of the two successive norm estimates in [4, Lemmas 4 and 5].

**Lemma 8.**
If $|T|\le1$ on $\mathbb R^n$ and its total frequency is at most $D$, then for $1\le j\le n$ and $z\in[-1,1]^n$,

$$
 \left|\sum_{|S|=j}\partial_ST(0)\prod_{i\in S}z_i\right|\le (2eD/j)^j.

$$

**Proof.**
First, $|T(\theta)|\le e^{Du}$ when $|\operatorname{Im}\theta_i|\le u$. In the variables $e^{i\theta_i}$ the Laurent polynomial is maximized on the product of boundary circles of the annuli $e^{-u}\le|e^{i\theta_i}|\le e^u$, by applying the maximum modulus principle one variable at a time. Every such point corresponds to $\theta=x+i u\sigma$ for real $x$ and a sign vector $\sigma$. The one-variable polynomial $T(x+t\sigma)$ has order at most $D$, so the circle argument of Lemma 3 gives the estimate at $t=iu$.

Take independent $Y_i=e^{i\phi_i}$ with angular densities $(1+z_i\cos\phi_i)/(2\pi)$. Then $\mathbb E Y_i=z_i/2$ and $\mathbb E Y_i^k=0$ for all integers $k\ge2$. In the entire function $\mathbb E T(tY)$ the coefficient of $t^j$ is exactly $2^{-j}$ times the sum in the assertion, by uniform convergence on compact sets. Cauchy's estimate on $|t|=u$ bounds this coefficient by $e^{Du}/u^j$. Take $u=j/D$; for $D=0$ the claim is immediate.

$\square$

**Lower bound in Theorem 1.**
Assume $b(f)>0$ and $b_* = \min_i b(g_i)>0$, so every sign string has legal block representatives. Let $Q$ be an optimal approximant of degree $D$ for the composition. Apply Lemmas 5–7 separately to each inner function, and write $\lambda_* =\min_i\lambda_i\ge 5b_* /(18 C_{1/8})$. Independently averaging the blocks gives

$$
 T(\theta)=\mathbb E_{X_i\sim\rho^{(i)}_{\theta_i}}Q(X_1,\ldots,X_n).

$$

On real arguments $|T|\le1$ by the global bound. Each monomial factors across the blocks; its block degrees sum to at most $D$, so Lemma 7 gives total frequency at most $D$.

For $z\in\mathcal C_n$ the exact legal average is

$$
 L(z)=\mathbb E_{X_i\sim\nu^{(i)}_{z_i}}Q(X_1,\ldots,X_n)
 =\sum_{S\subseteq[n]}\partial_S T(0)\prod_{i\in S}\frac{z_i}{2\lambda_i}.

$$

Indeed expanding the product of the measures in Lemma 7 differentiates each chosen factor exactly once, as in [4, Lemma 7]. Hence $|L|\le1$ everywhere on the Boolean cube and $f(z)L(z)\ge1/3$ on $\operatorname{dom} f$.

By Lemma 8 at coordinates $z_i\lambda_*/\lambda_i$, the degree-$j$ summand has norm at most $(eD/(j\lambda_*))^j$. Retain degrees at most $k=\lfloor 16eD/\lambda_*\rfloor$. The discarded sum is bounded by $\sum_{j\ge1}16^{-j}=1/15$ uniformly. Divide the truncation by $16/15$ to get a globally unit-bounded polynomial of margin at least $1/4$. Consequently

$$
 b(f)\le C_{1/4}k\le16e C_{1/4}D/\lambda_*.

$$

This proves the lower bound. Enlarging the promise by the wildcard rule cannot decrease bounded approximate degree, so the same lower bound applies there.

$\square$

## 5. Composition at small error

Write $b_\epsilon$ for the same measure with margin $1-2\epsilon$ and the same global bound. In ordinary composition every block is legal whenever small error is required. This permits a sharper estimate near the corners than on the rest of the cube.

**Proposition 9.**
For ordinary composition and $0<\epsilon\le1/3$,

$$
 b_\epsilon\bigl(f\circ(g_1,\ldots,g_n)\bigr)
 \le O\bigl((b_\epsilon(f)+\log(1/\epsilon))\max_i b(g_i)\bigr).

$$

**Proof.**
For $\epsilon\ge1/9$ this follows from Theorem 1 and constant amplification, using a majority long enough to have error at most $1/9$. Suppose $\epsilon<1/9$ and let $p$ be a multilinear outer approximant of degree $d=b_\epsilon(f)$. We modify Lemma 4 to get absolute error $\epsilon$ where all $|x_i|\ge1/3$, while keeping error $1/32$ globally.

First choose smooth $H$ already equal to the sign for $|x|\ge1/6$. We need polynomials $H_j$ of degree at most $8\cdot2^j$ with both

$$
 \|H_j-H\|_\infty=O(2^{-8j}),\qquad
 \sup_{|x|\ge1/3,\ |x|\le1}|H_j(x)-H(x)|=O(\exp(-c2^j))

$$

for an absolute $c>0$. Let $B_NH(x)$ be the expectation of $H$ at the average of $N$ independent signs of mean $x$. This is a polynomial of degree at most $N$. Take

$$
 H_j=\sum_{h=1}^8 a_h B_{h2^j}H,\qquad
 \sum_{h=1}^8 a_h=1,\qquad \sum_{h=1}^8 a_h h^{-k}=0\quad(1\le k\le7),

$$

using the Vandermonde system at the distinct points $1/h$. To check the first bound, Taylor expand $H$ about $x$ through order fifteen. The $k$th centered moment of the average, for $k\ge1$, is a polynomial in $1/N$ starting at power at least $\lceil k/2\rceil$, with uniformly bounded coefficients for fixed $k$. Indeed, in the expanded product each distinct sample index must occur at least twice to survive expectation, and a pattern with $r$ indices has $N(N-1)\cdots(N-r+1)$ assignments before dividing by $N^k$. The sixteenth moment thus bounds the remainder by $O(N^{-8})$, and the weights cancel the lower powers. The second bound follows from Hoeffding's inequality: to change the value of $H$ for $|x|\ge1/3$, the average must deviate from $x$ by at least $1/6$.

In the expansion of $F_x$ retain precisely those terms satisfying, for every $1\le j\le K$,

$$
 \sum_{\ell=j}^K 2^\ell\alpha_\ell\le D+2Ad\,2^{-j}.

$$

The retained degree is at most $8(d+D+Ad)$ by the first constraint, and the polynomial again stabilizes. In a discarded group with largest violation $j$, subtract the next constraint (or use a zero tail at $j=K$) to obtain $\alpha_j>Ad\,4^{-j}$. Earlier indices are still unrestricted. Thus the same global estimate as in Lemma 4 applies with $A$ chosen for these new approximants.

Where all $|x_i|\ge1/3$, we instead apply Cauchy's estimate in all variables simultaneously, with radii $\exp(c'2^\ell)$ for a sufficiently small fixed $c'>0$. The exponential approximation bound makes the sum of the radii times $\|\Delta_\ell\|$ on this region finite. Hence every argument of $p$ stays within a constant distance of the interval, and Lemma 3 bounds the modulus by $\exp(O(d))$. Each discarded term has $\sum_\ell 2^\ell\alpha_\ell>D$. Summing coefficient bounds costs at most

$$
 \exp(O(d)-c'D/2)\prod_{\ell\ge1}(1-\exp(-c'2^\ell/2))^{-1}.

$$

The product converges, so $D=C(d+\log(1/\epsilon))$ with sufficiently large absolute $C$ gives error at most $\epsilon$.

After substituting the inner approximants of margin $1/3$ we have range in $[-33/32,33/32]$ and distance at most $3\epsilon$ from the correct sign on legal inputs. The cubic $V(t)=(3t-t^3)/2$ maps $[-2,2]$ into $[-1,1]$ and $1-V(t)=(1-t)^2(t+2)/2$. By oddness the resulting error from either sign is at most $18\epsilon^2\le2\epsilon$, as required.

$\square$

**Corollary 9′ (small-error composition).**
Fix $A>0$. For ordinary composition on $n\ge1$ blocks let $0<\epsilon\le1/3$, $d=b_\epsilon(f)$ and $\log(1/\epsilon)\le Ad$. Then

$$
 c_A d\min_i b(g_i)\le b_\epsilon\bigl(f\circ(g_1,\ldots,g_n)\bigr)
 \le C_A' d\max_i b(g_i).
$$

In particular $b_\epsilon(f\circ g)=\Theta_A(b_\epsilon(f)b(g))$. For total $f$ all these bounds hold with absolute constants throughout $2^{-\deg(f)}\le\epsilon\le1/3$, where $\deg(f)$ is exact multilinear degree.

**Proof.**
Proposition 9 gives the upper bound with $C_A'=(1+A)K$ for its absolute constant $K$. If $d=0$ or all inner degrees vanish, the composition is constant or empty. If $b_*=\min_i b(g_i)=0$ the lower bound is trivial. Otherwise write $D$ for the degree of the composition and take

$$
 c_A=\min\left\{\frac{c}{81},\frac{5e^{-3A}}{108e C_{1/8}}\right\},
$$

where $c$ is the lower constant of Theorem 1. For $\epsilon\ge1/9$, majority of 81 independent signs of mean equal to a constant-error approximant has wrong-sign probability at most $9/81$ by the variance bound. Thus $d\le81b(f)$ and $D\ge c b(f)b_*$.

Now let $\epsilon<1/9$. Apply the averaging argument of Section 4 to an optimal degree-$D$ approximant. The legal average $L$ is still globally bounded by one, now with margin $1-2\epsilon$. If $D<c_A d b_*$, then for $j\ge m=\lceil d/3\rceil$ we have

$$
 \frac{eD}{j\lambda_*}\le\frac{54e C_{1/8}D}{5d b_*}\le q:=e^{-3A}/2.
$$

By Lemma 8, deleting these degrees changes $L$ uniformly on the Boolean cube by at most $q^m/(1-q)\le e^{-Ad}\le\epsilon$. The truncation therefore lies in $[-2,2]$ and is within $3\epsilon$ of the correct sign on the promise. The cubic $V$ from Proposition 9 restores the unit bound and reduces this distance to at most $18\epsilon^2\le2\epsilon$, in degree at most $3(m-1)<d$, a contradiction.

Finally let $f$ be total. If $d=\deg(f)$ the stated range gives $\log(1/\epsilon)\le d\log 2$. Otherwise choose $d+1$ coordinates of a highest-degree monomial. The alternating sum of $f$ over these coordinates is not identically zero in the remaining variables, since the chosen monomial survives with nonzero coefficient. Fix the remaining signs to make the sum nonzero. Its magnitude is at least two by parity, whereas the same sum for a degree-$d$ approximant vanishes. Thus $2\le 2^{d+1}\cdot 2\epsilon$, so $\log(1/\epsilon)\le(d+1)\log 2\le 2d\log 2$ for nonconstant $f$. Constant outer functions have empty stated range.
$\square$

The inner factor cannot in general be replaced by $b_\epsilon(g)$ in the lower bound. For $k\ge2$ take $f=g=\mathrm{OR}_k$ and $\epsilon=2^{-k}$. The ordinary zero-one error-$\epsilon$ degree of $\mathrm{OR}_k$ is $\Theta(k)$ by [11, Theorem 1 and Section 2.2]. It lower bounds $b_\epsilon$ by affine recoding, and exact degree gives the reverse order. Yet the composition is $\mathrm{OR}_{k^2}$ and has bounded degree $\Theta(k^{3/2})$ at this error by the total case above and $b(\mathrm{OR}_k)=\Theta(\sqrt k)$. For the latter upper bound, rescale an ordinary zero-one error-$1/6$ approximant $p$ to $(2p-1)/(1+2/6)$, using the same estimate for $k\ge3$ and exact degree for $k=2$.

## 6. Isolating and coloring a DNF witness

For a DNF $F=\bigvee_{j=1}^M T_j$ with $M\ge1$, take term indicators $T_j\in\{0,1\}$ and view $F$ as $0,1$-valued. Select indices $H\subseteq[M]$ and assign signs $\sigma_j$ to them. Let $g_{H,\sigma}$ return the color of the unique true selected term, undefined if their number is not one. Write $\deg_\eta(F)$ for ordinary uniform approximation to error $\eta$ on the Boolean cube.

**Proposition 10.**
If the width is at most $w$ and $s_*=\lceil\log_2(2M)\rceil$, then

$$
 \deg_{1/2-1/(288s_*)}(F)\le w+2\max_{H,\sigma} b(g_{H,\sigma}).

$$

**Proof.**
Write $D$ for the maximum. For a fixed selection choose random signs with $\mathbb E\sigma_i\sigma_j=0$ for distinct indices. For each coloring take a globally bounded approximant $p_{H,\sigma}$ of degree at most $D$. Form

$$
 q_H(x)=\sum_{j\in H} T_j(x)\left(\mathbb E_\sigma\sigma_j p_{H,\sigma}(x)\right)^2.

$$

This has degree at most $w+2D$ since each term is a product of affine literal indicators. For each $x$, Bessel's inequality for the orthonormal signs bounds the sum of squared coefficients by $\mathbb E_\sigma p_{H,\sigma}(x)^2\le1$. Thus $0\le q_H\le1$ even with many matches. It vanishes on every false input. If exactly one selected term is true, its coefficient is at least $1/3$ by the margin for every coloring, giving $q_H\ge1/9$.

Choose $s$ uniformly in $\{1,\ldots,s_*\}$ and select each term with probability $2^{-s}$, pairwise independently. For an input with $K\ge1$ true terms use the scale $s=\lceil\log_2(2K)\rceil$. At that scale the number $Z$ of selected true terms has mean $t=K2^{-s}\in[1/4,1/2]$ and $\mathbb E Z(Z-1)\le t^2$. Since $\mathbf 1_{Z=1}\ge Z-Z(Z-1)$, the isolation probability is at least $t-t^2\ge1/8$. Consequently $q=\mathbb E_H q_H$ is zero when $F=0$ and lies in $[\gamma,1]$ when $F=1$, with $\gamma=1/(72s_*)$. The polynomial $(1-\gamma/2+q)/2$ has error at most $1/2-\gamma/4$, as required.

$\square$

**Proof of Theorem 2.**
For every fixed $0<\epsilon<1$, Sherstov [5, Theorem 1.2, with $C=2$] gives explicit polynomial-size constant-width DNFs on $n$ bits with $\deg_{1/2-n^{-2}}(F)=\Omega_\epsilon(n^{1-\epsilon})$. For large $n$, $1/(288s_*)\ge n^{-2}$. Proposition 10 therefore yields a fixed selection and coloring with the claimed degree. This choice is existential.

For the explicit version, label the terms by distinct elements $a_j$ of the field of size $2^{s_*}$, in a fixed binary basis. Include as input the scale $s$, field elements $u,v$, and a binary vector $b$ of length $s_*$. Select $j$ if the first $s$ bits of $u a_j+v$ are zero; color it by $(-1)^{b\cdot a_j}$ using binary coordinates. Declare invalid scales illegal. Under independent uniform $u,v$, any pair of distinct labels has independent uniform images, by invertibility of the two affine equations. Uniform $b$ gives orthogonal signs. Thus the proof of Proposition 10 uses only these seeds. Restricting any approximant for the seeded problem to each seed supplies the family of polynomials used there, so the same lower bound holds. There are only polynomially many seeds: conjoin each selected term with its complete seed assignment. This adds $O_\epsilon(\log n)$ literals and preserves uniqueness on the promise. Field arithmetic can use the first monic irreducible binary polynomial of degree $s_*$, found even by exhaustive trial division in time polynomial in $M$.

$\square$

**Iteration.**

For fixed $h$, compose the fixed-list problem with itself in $h$ levels on $N=n^h$ bits. Theorem 1 gives bounded approximate degree $\Omega_{h,\epsilon}(N^{1-\epsilon})$. Substitute a certificate for the required child sign at each literal, first removing repeated literals and contradictory terms. Each legal input has exactly one matching expanded certificate, by induction. The width is at most $w^h$, so the signed sum of expanded certificates still has constant exact degree on the iterated promise. The promise requires legality throughout the tree, including subtrees not visited by a certificate.

**An explicit constant-width variant (Theorem 2′, machine-checked).**

Put $\mathrm{growth}(h)=(h+13)\cdot2(h+12)$, $s_h=576+128\,\mathrm{growth}(h)^{h+1}$ and $N_h=s_h^{h+9}$. Let $0<\epsilon<1$ and let $h$ be an integer with $h>9/\epsilon$; put $w=(2(h+12)^2)^h$ and $\alpha=2^{-h}$. There is $c=c(h)$ such that for every $N\ge N_h$ an explicit list of at most $N^c$ colored conjunctions of exactly $w$ positive literals on exactly $N$ bits has $b(F_N)\ge\alpha N^{1-\epsilon}$, where $F_N$ returns the color of the unique true conjunction. The signed sum of the conjunctions has degree at most $w$ and equals $F_N$ on the promise. The proof does not use Sherstov's DNF theorem or Proposition 10. It starts from a two-bit seed and applies $h$ hardness-amplification steps. Each step writes the true variables of a low-weight legal input into slots, writes each slot label in base $n^4$ with $h+12$ digits, and shares each digit additively into $2(h+12)$ one-hot groups. A moment-matching correction of the share distributions, found by a Hahn–Banach argument, multiplies the degree by $n$ at each step; here $n$ is the largest integer with $n^{h+9}\le N$. The statement and proof sketch are in [main.tex](main.tex), and the Lean statement is `PartialComposition.Secret.Printed.certificates`.

**Theorem 2″ (linear bounded approximate degree, partially formalized).** Lean proves the [list and degree bounds, circuit construction, direct indexed generation and linear query bounds](LinearExplicit.lean) and the [data-operation bound for a fixed wiring](SweepEmit.lean). The [uniform indexed decoder](UniformInteger.lean) and [circuit generator](UniformCircuit.lean) have polynomial bit-cost bounds.

For every sufficiently large integer $N$, an explicit list on exactly $N$ bits has $2^{O(w)}$ colored conjunctions of $w=\exp(O((\log\log N)^2))$ positive literals each. The unique-match color function satisfies $b(F_N)>2^{-68}N$ and $Q(F_N)=\Theta(N)$, while the signed sum is exact on the promise in degree at most $w$. Each color's OR extends its output indicator to a total monotone function of ordinary approximate degree $\Omega(N)$ with polynomial-size monotone circuits of unbounded fan-in and depth $O(\log\log N)$. The circuits and any indexed term are constructible in time polynomial in $N$; printing the entire list is not.

The proof in [main.tex](main.tex) encodes each slot label by a binary syndrome using $k=\Theta(\log N)$ groups of $q$ bits. A signed correction matches moments through degree $D$ and annihilates degrees below $k/4$. Thus a degree-$L$ polynomial gets no contribution from products with more than $4L/k$ corrected slots. This bounds the extra weight needed by $4Lq$, not $Lkq$. Varying $q$ across $O(\log\log N)$ stages gives linear degree for every large $N$.

**The color of an ordered term (machine-checked).** The ordered addresses form an [injective affine image](AffineRecord.lean) of the index bits. Real labels are zero-based addresses; the dummy gets the first unused label. This specifies a different promise from reserving label zero. Hide the index and color and let $T$ be the minimum number of fixed addresses determining the color. For each projection, either a fixed translation flips the color while preserving the projection, or the projection recovers it exactly. The [same threshold](AffineThreshold.lean) governs adaptive probes, strict sign degree and exact degree in address indicators. Below $T$, every adaptive predictor succeeds exactly half the time on uniform records, and even arbitrary real features of single addresses give zero correlation at degree below $T$. We prove $(k/4)^h=w^{1-o(1)}\le T\le (7/11)^h w=o(w)$, not equality with either endpoint. [Adding unused label rows](PadLayer.lean) recovers a specified parent bit from fewer than $7k/11$ children. [Iterating](PadTree.lean) reads one bit per selected address; [the fraction vanishes](PadFraction.lean) with an explicit cutoff. This is a problem on records, not on assignments to the $N$ input variables.

**Local costs determine the threshold asymptotically.** Hold a parent's slot fixed and allow the low digit and rank to vary. Let $a_j$ be the fewest child half bits determining the inherited bit at expansion $j$. The [zero-slot histories](SignalFixed.lean) have exact threshold $A=\prod_j a_j$. For the actual list, [one representative per sibling group](SignalCover.lean) recovers the shared slot. [Lean proves](SignalBound.lean) $A\le T\le U=\prod_j(a_j+4)$ and $(k-16h)U\le kA$, so $T=(1+O(h/k))A$. The exact equality test below accounts for the shared slots.

**Exact threshold.** [ParityPrice.exact_price](ParityExact.lean) identifies recovery at every budget with a backwards recurrence on address parities. A leaf costs one probe for any nonconstant mask. At a parent the product of child characters must equal its character up to sign for every label and draw, using one shared slot and rank. [Eliminating a level](ParityStep.lean) preserves the optimum even for unreachable labels. Grouping parent masks by the weight of their row combination lets all of them share two tables of running slot XORs. The paper gives an $O(N^8\log^2 N)$ random-access bit bound including construction of the matrix; Lean proves the recurrence, not the time bound.

**When the product is exact.** [The field constraints](ParityCompatible.lean) let us absorb inactive children's slot masks into one active child. For a parent mask with row weight $r$, the [minimum cost](ParityCompressed.lean) is $rc+(r\bmod 2)e$ with the same $c,e$ for every mask at that level. A shortest odd collection achieving the correction has at most $m+1$ members. [Local minimizers](ParityStage.lean) come from minimizing row weight, since $e<c$. If $p$ counts odd $a_j$ for $2\le j<h$, [ParityPrice.exact_product](ParityProduct.lean) proves $1\le T/A\le(1+33/(16k))^p$. Equality $T=A$ holds iff, for each such odd $a_j$, an odd collection of minimizing masks at the next expansion has slot XOR zero. The paper also shows that a row basis change can force equality and that other matrices satisfying the distance bound can give relative error of order $h/k$. These variants do not settle equality for the original greedy rule.

**Sign degree on the original promise.** Assign a separate slot to each occurrence at each stage. Setting exactly the resulting term's addresses to one gives a [unique match against the full list](FixedUnique.lean). On this subpromise [strict sign and exact interpolation degree both equal $A$](RouteDegree.lean). [Translating by differences of zero-slot histories](RouteShift.lean) preserves every designated slot and reverses the color below $A$ inspected bits. Conversely $A$ leaf signals suffice, each linear on routed supports. On the full promise [strict sign degree is at least $A$](PromiseDegree.lean), so every signed error $0\le\epsilon<1$ requires degree between $A\ge(\lfloor 4k/11\rfloor+1)^h$ and $w$. A fixed reserve of at most $R=\lfloor N/(2k)\rfloor+2^{32}w$ bits suffices for this lower bound under every fixing of all other bits. Each lower-degree polynomial [fails strict sign on at least $2^{N-R}$ legal inputs](PromiseFailures.lean), counting zeros. This is not a constant fraction claim.

**High precision on the same promise.** Put $r=k/2$, $K=k^{h-1}$ and $M=(2^K-1)^r$. For $0\le\epsilon<1/M$ the lower bound improves to [half the width](PromiseExact.lean): $w/2\le u_\epsilon(F_N)\le w$. A [row combination of weight between $k/2$ and twice the distance bound](HalfMask.lean) gives [a legal parity on $k/2$ free groups](HalfParity.lean). Later stages replace each wire by a [disjoint AND](HalfPack.lean). [Averaging over orientations](HalfOrient.lean) cancels illegal inputs in pairs and leaves a [nonzero top parity coefficient](TopEndpoint.lean). With $R'=\lfloor N/(2k)\rfloor+2^{33}w$, each polynomial of degree below $w/2$ has absolute error above $\epsilon$ on at least $2^{N-R'}$ legal inputs. These need not be sign errors.

**Exact cutoff on the paired restriction.** With exactly one full block per pair and parity of the orientations as output, [every degree/error budget](PairCutoff.lean) is equivalent to approximating one on the $M$ settings with no full block while vanishing exactly elsewhere. The least signed error at degree at most $rK-1$ is $1/M$. The [attaining polynomial](TopEndpoint.lean) is for this restriction only.

**Full promise: degree proportional to width even for strict signs.** On the same list, [strict sign degree is at least $2w/11$](SlotWidth.lean). With no bound on illegal inputs, $w/2\le u_\epsilon(F_N)\le w$ whenever $0\le\epsilon<k^2/(k^2+1)$, including every fixed error below one for sufficiently large $N$. Unlike the paired restriction, this uses inputs where one empty group prevents a match despite many set bits elsewhere. One common reserve of $R_*=\lfloor N/(2k)\rfloor+2^{\lfloor3B/4\rfloor+32}w=o(N)$ bits suffices under every exterior fixing. Below either threshold at least $2^{N-R_*}$ legal inputs fail the respective test, counting zero as a sign failure.

**Exact slot degree.** With $s$ slots and $k$ groups put $D=\min(k,2s)$. At least $1152D^2$ bits per group suffice for [strict sign degree exactly $D$](SlotSharp.lean). The [weighted face maximum](SlotMaximum.lean) needs only $\lceil D/2\rceil$ retained slots. The [quadratic separator](SlotQuadratic.lean) need not interpolate. For $\log_2 k\le3t_1+27$, the printed list [fits $k/2$ slots per seed wire](SlotHalf.lean), so strict sign degree reaches at least $w/2$ with the same reserve and deletion guarantee. The condition suffices for this allocation, not necessarily for the lower bound.

**Word-count thresholds.** When every slot is either a word or broken, [testing for at least $t$ words](SlotThreshold.lean) has strict sign degree $D_t=\min(k,2(s-t+1))$ for $1\le t\le s$ and $b\ge1152D_t^2$. Even the two layers $t-1,t$ require that degree.

**Mixed moments of the slot test.** In the [filtered polynomial](SlotPolynomial.lean), a nonconstant factor of degree $j$ in one slot costs at least $j+1$ input bits. A product of finite signed measures killing degrees below $j_i$ on slot $i$ therefore annihilates the average when $\sum_{i:j_i>0}(j_i+1)$ exceeds the original degree. The full mixed difference takes every $j_i=1$.

**Face coefficients.** The [triangular subset transform](SlotTriangle.lean) truncates two nested subset sums at $m$ and $\lfloor m/2\rfloor$. It recovers the weights $8^j/(j+1)$ exactly for $2j\le m$, never exceeds them in magnitude, and changing from $m$ to $\lfloor m/2\rfloor$ costs at most $4\cdot8^j/m$ for $m>0$. For an input degree below twice the number of slots, the [projected section](SlotProjection.lean) in any marked slot has degree at most $2m$.

**Signed extrapolation.** Let $Q$ have weighted degree $d<2r$ on $r$ slots, with the costs above. For $a>0$ and $a(2m)^2\le1/16$, if the sum of the absolute section changes from $a$ to any point of $[a,1]$, weighted by $8^{|T|}$, is at most $M>0$, the [projected change](SlotOscillation.lean) from $a$ to zero is at most $256amM$. The dyadic jumps cost only linearly in their degree scale.

**When the allocation fails.** Let $\ell=\log_2 k$ and let $g$ be the budget above the maximum for one fewer stage. The first expansion has $t_1=\max(4,g-\ell)$. The [exact exceptional window](SlotWindow.lean) is $\ell\ge40$ and $1\le g\le\ell+\lfloor(\ell-28)/3\rfloor$. This is not an upper bound on sign degree.

The [local gate](SlotSign.lean) distinguishes one complete word among broken slots from all slots broken. Its sign degree is exactly $k$ for sufficiently many slots. [Extrapolation from broken inputs](SlotGrowth.lean) and a [sensitivity bound](SlotSensitivity.lean) remove any margin requirement. Stage two uses [two syndrome fibers](SlotSecond.lean) for signs and [a single large-alphabet slot](SlotApprox.lean) for approximation. Every later stage [multiplies both bounds by $k$](SlotIteration.lean) within the [original slot budgets](SlotBudget.lean).

**Quantum queries alone (paper-only).** A separate existential list of polynomial length and width $O(\log N)$ uses both positive and negative literals. Its unique-match promise has constant density, and the color has $Q=\Theta(N)$ but $b=O(\sqrt{N\log N})$. The proof uses the negative-weight adversary theorem [10, Theorem 2; 9, Theorem 7] on two copies of a family of binary syndrome tests. A uniform bound on simultaneous matches gives the contrasting polynomial upper bound.

## 7. Communication and the role of the global bound

Statements and proofs are in [main.tex](main.tex). Proposition 11 lifts bounded approximate degree through Sherstov's pattern matrices [6] for matrices bounded at every entry, the convention of [8, footnote 2], and with [7] Proposition 12 gives, for the functions of Theorem 2, unambiguous nondeterministic communication $O_\epsilon(\log n)$ for both outputs against bounded-error quantum communication $\Omega_\epsilon(n^{1-\epsilon})$. Without the global bound, Propositions 13–15 show that exact degree on the promise composes multiplicatively, that approximate degree $u$ satisfies $u(g)/9\le u(f\circ g)=O(b(f)u(g))$, and that $u(\mathrm{SLICE}_{2m-1}\circ\mathrm{PromiseGapOR}_k)=\Theta(\min(k,1+\log m))$ although both factors have $u=1$. Theorem 16 gives the general central-layer law for every inner promise. For total $\mathrm{OR}_k$ this yields $\Theta(\min(k,\sqrt{k(1+\log m)}))$ by the small-error degree of OR [11]. Proposition 13, parts (1) and (2) of Proposition 14, and the values and upper bound of Proposition 15 are machine-checked (Section 8). Propositions 11 and 12, Proposition 14(3) and the lower bound of Proposition 15 are not.

**Lifting Theorem 2″ (paper-only).** The partial pattern matrix $[F_N]_2$ on $2N$ bits per party has unambiguous cost $O(w)$ for each output and a completion of rank $2^{O(w)}$. Every globally unit-bounded margin-$1/3$ approximant has $\gamma_2\ge(5/27)2^{b(F_N)/26}$ and rank at least $(5/27)^2 2^{b(F_N)/13}$. Entanglement-assisted bounded-error quantum communication costs $\Theta(N)$ for the partial lift and for both total lifts. The two-sided small covers are specific to the promise: the false inputs of each total lift require $2^{\Omega(N/w)}$ monochromatic rectangles.

### Composition without a global bound

Let $d_i=u(g_i)>0$ and $D=u(f\circ(g_i))$. For any set $E$ of blocks, [Lean proves](HarmonicLower.lean)

$$
\max(0,u(f)-|E|)^2\le848640\,D\sum_{i\notin E}1/d_i.
$$

An easy block need not dominate the reciprocal sum: dropping it costs just one outer degree. For example, with outer parity on $n$ bits, one identity block and $n-1$ parities of degree $n^2$, dropping the identity improves the lower bound from order $n^2$ to order $n^3$. The proof adapts [Sherstov's correction polynomial](https://web.cs.ucla.edu/~sherstov/pdf/qsdpt.pdf) to signed measures supported on the **actual** inner output fibres. It needs no bound on the approximant at an illegal outer input.

### Unequal costs on symmetric promises (Theorem 1′)

Suppose the outer promise is a union of complete Hamming layers, each with its own label. Sort the nonconstant inner degrees $w_i=b(g_i)$ in decreasing order. For each pair of oppositely labeled layers $a<b$, set $r=\min(b,n-a)$. Its cost up to absolute factors is

$$
\min_{0\le h<b-a}
\frac{\sum_{i=h+1}^{r} w_i+\sqrt{(r-h)\sum_{i>r}w_i^2}}{b-a-h}.
$$

The maximum of these costs (zero for no opposite pair) gives the bounded approximate degree up to absolute factors, for both ordinary and wildcard composition. It also gives the outer bounded degree charging each monomial the sum of its variable costs. For a gap threshold just the boundary pair suffices; for OR the cost is $\Theta(\|w\|_2)$. The proof in [Section 7](main.tex) uses a common deletion of expensive blocks, adjacent-layer incidence matrices and a single vector witness across all scales. It does not require intermediate layers to be legal.

### Unequal margins and square certificates

Read the sign of $t_i$ when $|t_i|\ge\gamma_i$ and leave it unknown otherwise. Charge each occurrence of $t_i$ in a monomial a positive cost $\mu_i$. For a union of complete layers the same formula with sorted costs $\mu_i/\gamma_i$ gives the least degree up to absolute factors. The polynomial must be bounded by one on the **entire** real cube. The lower bound needs accuracy only when all signs are known and legal. The upper bound works whenever all completions force the same answer, and gives

$$
(1+P)/2=m^2,\qquad (1-P)/2=\sum_l p_l^2+\sum_i (1-t_i^2)\sum_l q_{il}^2
$$

within the same degree bound, including each multiplier. For arbitrary partial functions the upper bound holds with the weighted disagreement-vector cost in place of the layer formula.

### Unequal costs on arbitrary promises (Theorem 1″)

For any partial outer function on $n$ bits, charge a monomial the sum of its variable costs $w_i=b(g_i)>0$. If the resulting bounded approximate degree is $d$, ordinary and wildcard composition have bounded approximate degree $O(d\log\log(4+n))$. The proof rounds on the entire real cube, not just at promised inputs. The loss is constant when the sum of the maximum degrees within the dyadic cost classes, each multiplied by its class’s upper cost, is $O(d)$. This is an upper bound, not a matching weighted composition law in general. Theorem 1″ is a paper proof.

The joint profile in [Section 7](main.tex) can keep the loss constant even when the class maxima have unbounded sum: it takes account of which classes a single monomial uses heavily.

### Independent linear rounding (Theorem 1‴)

For $G$ classes with $2^g$ variables of cost $d2^{-g}$ in class $g$, a single tensor product of classwise linear maps rounding every unit-bounded multilinear polynomial of weighted degree at most $d$ needs output degree $\Theta(d\log(2+G))$. The lower bound holds even if accuracy is required only where every coordinate has magnitude at least $1/3$. It does not apply to coupled maps, input-dependent rounding or arbitrary composition.

### Weighted approximation of product laws

For independent signs of means $b_i$ and positive costs $w_i$, put $s_i=\sqrt{1-b_i^2}$, $S=\sum_iw_i(1-s_i)$ and $T^2=\sum_iw_i^2b_i^2$. At fixed error strictly between zero and one the least weighted Fourier degree is $S+O_\epsilon(T)$, even for signed approximants. The upper bound uses a probability law.

For $T>0$ write $h_i=w_i/T$. If $\sum_{h_i>\delta s_i}h_i^2 b_i^2\to0$ for every $\delta>0$, the minimum $\ell_1$ error at degree $S+zT$ tends to $\Phi(-z)$ without a mass constraint and $2\Phi(-z)$ with mass one, with or without nonnegativity. Under $\max_i h_i|b_i|\to0$ this condition is also necessary for the whole curve. These are paper proofs, not a lower bound for general composition.

## 8. Lean formalization

The Lean 4 project in this folder, built on Mathlib, checks the results listed below. Each headline file ends with `#print axioms`, which reports only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no added axiom. Conventions: a cube point is a map to `Bool`, with `true` read as $+1$. `bdeg f` is $b(f)$, the least degree of a polynomial bounded by one on the whole cube with margin $1/3$ on the promise. `udeg B f ε` is $u_\epsilon$, defined as an infimum, so $u_0$ is `udeg B f 0`. `sdeg` is $\deg_\pm$. `composition` and `wildcard` are the promises of Theorem 1, and `Nonconstant f` means that both outputs occur. All names below are in namespace `PartialComposition`.

| Paper | Lean (file) | What is proved |
|---|---|---|
| Theorem 1, upper bound | `upper` (UpperComposition.lean) | There is $C>0$ with $b(f\circ(g_i))\le C\,b(f)\max_i b(g_i)$, and the same bound for the wildcard promise. |
| Theorem 1, lower bound | `lower` (LowerComposition.lean) | There is $C>0$ with $b(f)\min_i b(g_i)\le C\,b(f\circ(g_i))$, and the same for the wildcard promise, for a nonempty outer index set. |
| Theorem 1′, weighted adjacency | `Spectral.weighted_adjacency` (WeightedLower.lean) | For any outer promise and positive inner degrees, $\lvert u^\top S_w v\rvert\le 192\cdot3^{12} b(F)$ for all real unit vectors supported on the negative and positive inputs. The degree is for ordinary composition. |
| Theorem 1′, grouping and incidence | `Weighted.pair_witness` (WeightedPair.lean) | For counts $k,k+t$ with $2k+t\le N$, constructs the group sizes and a nonzero adjacent-layer input of gain $A$ satisfying $M_v(k+t)\le t(v_1+4A)$. Includes the incomplete final group. |
| Theorem 1′, full lower bound | `Weighted.common_deletion`, `Weighted.formula_le_pair`, `Weighted.formula_lower` (WeightedDeletion.lean) | One heavy prefix works for every projected opposite pair. The max–min formula is at most an absolute constant times the largest ordinary pair degree, hence also times either full composition degree. No opposite pair gives zero. |
| Theorem 1′, common cutoff | `Weighted.formula_projection`, `Weighted.formula_boundary` (WeightedProjection.lean), `Weighted.SharpCut.sharp` (WeightedSharp.lean) | Deleting all weights strictly above the formula value $B$ keeps every projected pair at cost at most $5B/4$. No smaller universal factor works for this rule. Gap thresholds attain the maximum at the boundary pair. |
| Theorem 1′, one rectangle | `Weighted.Window.rectangle_witness` (WeightedCauchy.lean) | For counts at most $2m$ separated by $\delta>0$ in either order, finite real vectors give the unit disagreement sum at cost at most $24M_v(m)/\delta$ on each side. |
| Theorem 1′, global witness | `Weighted.formula_witness` (WeightedGlobal.lean) | For every layered promise and decreasing nonnegative integer costs, a single finite real vector family has unit disagreement sum on every opposite pair and cost at most $153600B$ per legal input. This includes the sum over scales and restoration of the deleted bits. |
| Theorem 1′, wildcard transfer | `Weighted.HasWitness.wildcard_difference` (WeightedDifference.lean) | For any finite block inputs and globally bounded approximants of margin $1/3$, the weighted disagreement vectors give a real difference identity with cost at most $1134$ times their cost. |
| Theorem 1′, delayed recurrence | `Weighted.Difference.polynomial` (WeightedOutput.lean) | A weighted difference identity of cost $W$ gives a polynomial of cost at most $50W$ with global bound one and signed margin $3/5$. Includes zero cost and delays longer than the averaging time. |
| Theorem 1′, parity fibres | `Weighted.parity_degree_iff`, `Weighted.bdeg_parity` (WeightedParity.lean) | At each integer budget, ordinary approximation after substituting parity blocks is equivalent to weighted approximation on the original promise. |
| Theorem 1′, full result | `Weighted.weighted_composition` (WeightedComposition.lean) | For arbitrary nonconstant blocks sorted by degree and any union of complete labelled layers, the max–min formula is at most `lowerPrice` times the largest ordinary pair degree. That degree is at most ordinary degree, then wildcard degree, which is at most $56700\cdot153600$ times the formula. The least weighted outer degree satisfies both bounds. |
| Unequal margins, arbitrary promises | `Weighted.HasWitness.margins` (WeightedMargins.lean) | At positive real costs and margins, a disagreement witness of cost $W\ge0$ gives one polynomial of cost at most $38600W$ with margin $3/5$ at every forced point. Both certificates are identities on all real space, with the multipliers charged. |
| Unequal margins, complete layers | `Weighted.Known.lower`, `Weighted.weighted_margins`, `Weighted.intermediate_margins` (WeightedConverse.lean, WeightedOptimum.lean) | For ratios sorted in decreasing order and margins at most one, the weak and certified minima are attained. The formula is at most $8\,\text{lowerPrice}^2$ times the weak minimum (margin $1/3$ on fully known legal signs); the certified minimum is at most $38600\cdot307200$ times the formula. The lower bound needs only the indicated complete layers. |
| Alternative walk test | `Weighted.reflectionWalk_test` (WeightedReflections.lean) | Given the witness and subspace conditions, one cutoff works for every phase, with value in $[0,1]$ everywhere, at least $4/5$ on positives and below $1/5$ on negatives. |
| Lemmas 3–8 | `Ellipse.growth`, `Smooth.smooth`, `Round.sequence`, `Witness.signed`, `Spectral.coupled`, `Spectral.pair`, Evolution.lean, `Spectral.polytorus`, `Spectral.annulus_bound`, `Spectral.extract` | The ingredients of `upper` and `lower`. Lemma 4 is proved through a polynomial spline cutoff. Lemma 5 uses the threshold $3^{12}d$. Lemma 8 is proved through an annulus maximum-modulus bound. The margin change uses the cubic $(3t-t^3)/2$ instead of $M_k$. |
| Proposition 9 | [`SmallError.small_composition`](SmallComposition.lean) | One constant works for all finite block families and all $0<\epsilon\le1/3$, for ordinary composition. The matching lower bound and total case of Corollary 9′ are not formalized. |
| Theorem 2 | `Secret.Printed.certificates` (Certificates.lean), with `emit_bounds` and `exact_signed` | Checked in the stronger form of Theorem 2′ above, with exactly those constants. The existential and seeded versions of Theorem 2, which use Sherstov's DNF theorem, and the Iteration paragraph are not formalized. |
| Proposition 10 | `color_energy`, `isolated_color`, `isolate` (PartialComposition.lean) | Only the three finite inequalities: the masked Bessel bound, the isolated coefficient bound and the factorial-moment estimate. The proposition itself is not formalized. |
| Proposition 13 | `Unbounded.exact_composition` (ExactComposition.lean) | $u_0(f\circ g)=u_0(f)\,u_0(g)$ for nonconstant $f,g$. The duality characterization is in `dual_of_lt` and `lt_of_dual`. |
| Proposition 14(1) | `Unbounded.unbounded_upper` (UnboundedComposition.lean) | There is $C>0$ with $u(f\circ(g_i))\le C\,b(f)\max_i u(g_i)$, for arbitrary inner functions. |
| Composition at high precision | `Unbounded.precision_lower` | For an $n$-bit outer function, $u_\epsilon(f\circ g)\ge u_\alpha(f)u_\delta(g)$ whenever $0<\delta\le1$ and $0\le\epsilon(2/\delta-1)^n\le\alpha$. |
| Composition without a global bound | [unequal_truncation](SignedRepair.lean), [dyadic_boost](DyadicBoost.lean), [harmonic_curve, trimmed_harmonic, quadratic_outer](HarmonicLower.lean), [linear_outer](LinearOuter.lean) | The capped sum, every deletion set, the quadratic lower bound and both product comparisons when $n\le K u(f)$. Neither promise need be total. |
| Proposition 14(2) | `Unbounded.unbounded_lower`, with `outer_lower`, `inner_lower`, `sign_lower` and `inner_ninth` | For nonconstant $f,g$ and every $\epsilon\ge0$, $\max(u_\epsilon(f),u_{\sqrt\epsilon}(g),u_\epsilon(f)\deg_\pm(g))\le u_\epsilon(f\circ g)$, and $u(g)\le 9\,u(f\circ g)$. |
| Proposition 15, values and upper bound | `Unbounded.slice_udeg`, `gapOr_udeg`, `gapOr_bdeg`, `slice_gap_upper` (SliceGap.lean) | $u(\mathrm{SLICE}_{2m-1})=1$ for $m\ge1$; $u(\mathrm{PromiseGapOR}_k)=b(\mathrm{PromiseGapOR}_k)=1$ for $k\ge1$; and, for $k\ge16$, $u(\mathrm{SLICE}_{2m-1}\circ\mathrm{PromiseGapOR}_k)\le\min(k,\lceil\log_{13}(24m)\rceil)$. |
| Theorem 16 | [`Unbounded.slice_composition`](SliceComposition.lean) | For $D=u(\mathrm{SLICE}_{2m-1}\circ g)$, $u_{1/\sqrt{6m}}(g)\le D\le u_{1/(6m)}(g)\le 3D$ for every $m\ge1$ and every partial $g$. |

`Secret.Family.amplify_slots` in [Amplify.lean](Amplify.lean) proves the general slot transfer used in Theorem 2″. It charges a signed correction only after its first possible degree, without assuming an additive decoder.

For the linear-degree construction, [`Secret.Family.linear_step`](LinearSparseWeight.lean) proves the one-digit transfer from hardness at $(\theta,d)$ to hardness at $(\theta',dD/3)$ when $\theta'\ge k\theta+4(dD/3)q$. It constructs the corrections from low-moment agreement and a discrepancy bound on the decoded slot laws.

[`Secret.stageFill`](LinearStageFill.lean) realizes every integer budget between the minimum and maximum at a fixed stage count. [`stageBudget_log`](LinearStageBudget.lean) takes the least feasible positive length. For $n=\lfloor\log_2\lfloor\log_2 N\rfloor\rfloor\ge16$, [`Secret.Linear.schedule`](LinearSchedule.lean) proves the paper's exact budget with at most $1+4(n+1)$ stages, stored last stage first. `correction_budget` covers the first step and every adjacent pair; `final_bounds` gives $2I_h\le N$ and $N<2^{68}d_h$. [`Secret.stageError`](LinearStageError.lean) proves the $1/32$ error bound given the one-slot estimate and at most $N^6$ slots.

[`Secret.Linear.linear_degree`](LinearSlot.lean) proves the list and degree bounds of Theorem 2″ without assuming any local probability laws. The [column choice](LinearColumns.lean) and [decoder](LinearSyndrome.lean) give a character expansion with at least a quarter of the groups balanced in each nonconstant term. [Row bounds](LinearRow.lean), [product cancellation](LinearCharacter.lean) and [extrapolation](LinearNoise.lean) give `slot_exists`, including the noise endpoint $p=1$.

The [iteration](LinearIteration.lean) starts with the two opposite literals, checks [all intermediate dimensions and label capacities](LinearCapacity.lean), and pads to exactly $N$ inputs. The resulting width is at most $2^{(n+11)(1+4(n+1))}$, with at most $2^{80w}$ candidates **before filtering**, an exact signed sum of degree at most $w$, and bounded approximate degree strictly above $2^{-68}N$. Each total monotone color OR has ordinary error-$1/3$ degree strictly above $N/(3\cdot 2^{68})$.

The same list admits a [shared monotone circuit](LinearCircuit.lean) for both ORs on **all** inputs. [Distributivity](LinearSubstitution.lean) identifies the filtered expansion with three layers per stage, followed by one input-selection layer for padding. The depth is at most $3(1+4(n+1))+1$. Each layer has [at most $N^{2054}$ gates](LinearCircuitWidth.lean), so even counting every possible edge between adjacent layers gives polynomial size.

[`Secret.Linear.explicit_linear`](LinearExplicit.lean) ties both generators to this list. `emitTerm` takes the size and one integer index. [`numericalCircuit`](LinearWiring.lean) takes only the size and emits [dense Boolean matrices](LinearNet.lean) and two output ports. Their evaluation agrees with both ORs on the whole cube by [factoring the retained choices](LinearChoices.lean). Counting even nonedges, the matrices have at most $(3(1+4(n+1))+1)N^{4108}$ entries.

The [numerical schedule](LinearPlan.lean) and [greedy column selector](LinearGreedy.lean) fix the decoder. The [ordered pattern buckets](LinearDirectory.lean) use only binary patterns. [`Access.indexed`](LinearRadix.lean) gives a bijection from integer indices to retained occurrences, preserving every color and literal position even when conjunctions coincide. [`Access.resources` and `materialize_entry`](LinearMaterialize.lean) bound the retained count by $2^{31w}\le M_h\le2^{80w}$ and verify that shared expansion writes at most $2w$ literals after the seed.

[Binary indexing](LinearDyadic.lean) uses exactly $\log_2 M_h$ fair bits, the leading bit giving the color. [Equal counts in restricted pattern buckets](LinearMarginals.lean) let us [permute the indices](LinearProjection.lean) while flipping the color and preserving the marked addresses whenever the bottom-up marking rule leaves the root unmarked. [Counting heavy parents](ProjectionFibers.lean) gives the uniform threshold.

**Reading one literal from the index.** The [local decoder](PathAccess.lean) recovers the color and any specified literal address from $O(\log N\log\log N)$ fixed index bits. At each stage it reads the slot, bucket rank and one within-half digit, not the digits of the siblings. The bound counts index probes, not table construction or lookup time.

**Compact directory.** The binary word at numerical rank $r$ in syndrome bucket $s$ is linear in the pair $(s,r)$ under bitwise XOR. The [sorted-list proof](RankOrder.lean) preserves the original indexing. A [single matrix](RankCompact.lean) of $k^2=O(\log^2 N)$ bits therefore replaces the pattern lists at every stage. `OrderedFiber.compact_half` identifies the resulting bit with the lookup in the local decoder. This storage count is for the directory, not the workspace used to choose the columns of $H$.

**Faster column selection.** Instead of scoring every candidate against every mask, [maintain a table](SweepRun.lean) starting with a single one at the zero column. After choosing a minimum $x$, replace each entry at $y$ by twice its value plus the old entry at $y+x$. The [score identity](SweepMoment.lean) preserves every comparison, including ties in [sign-word order](SweepTie.lean). The [two passes](SweepColumns.lean) visit $2k2^m$ entries in all, with values at most $3^k$.

**Direct inverse for the greedy matrix.** The [first sign indices](SystemSweep.lean) are zero followed by the first $m-1$ powers of two. Thus the first $m$ binary columns are a basis with a [linear-time inverse](SystemInverse.lean). The top $k-m$ bits of each ordered word are exactly the rank. Only $mk$ low-row bits need be stored, constructed in $O(mk)$ bit operations once the columns are chosen. [`Systematic.emit_spec`](SystemGenerate.lean) checks the ordered output without a prefix cache, using the original full dot-product count.

**Cost from a fresh sweep.** [`Sweep.indexed_spec`](SweepEmit.lean) returns the same color and ordered address vector with charge at most $2^{31}N^8(\lfloor\log_2 N\rfloor+1)^2$. The [ascending scan](SweepScan.lean) reads each candidate once. [Bounded updates](SweepPass.lean) do not wrap. Each word operation costs $2k+1$ units; [inverse XORs](SweepToggle.lean) and expansion ANDs and XORs cost one each. Packing, field selection and fan-out are wires. The charge excludes wiring synthesis and output serialization.

**Sequential choice, update and history.** On a row of $2^m$ values fitting $w$ bits, [`SequentialSweep.choose_run`](SequentialChoice.lean) selects the earliest minimum, restores the row and returns its index, including the empty index for $m=0$. The scan takes exactly $2^m(3w+2m+4)+w+3-m$ ticks. [`SequentialSweep.updateBank_run`](SequentialSweepUpdate.lean) preserves the index and original row and writes the updated row. The [XOR permutation](SequentialSweepOrder.lean) uses [sequential passes](SequentialSweep.lean), including rewinds. With a separator after each word, the update takes exactly $(2m+4)2^m(w+1)+4m+7$ ticks. At depth at least 16, `updates_budget` bounds all such updates by $2^{29}N^8(\lfloor\log_2 N\rfloor+1)^3$ ticks. [`machine_round`](SequentialChoiceRound.lean) composes selection and update and produces the next indexed machine row. At the same depth, `rounds_budget` bounds the sum of these round clocks by $2^{30}N^8(\lfloor\log_2 N\rfloor+1)^3$ ticks. Starting with the encoded initial row, [`loop_run`](SequentialChoiceLoop.lean) derives the countdown from the first word, alternates row banks, writes the chosen indices in order and halts with the final row and history rewound. This includes zero rounds and zero-bit indices. Including control and history, `loop_budget` gives $2^{31}N^8(\lfloor\log_2 N\rfloor+1)^3$ ticks under the same depth hypothesis. [`init_run`](SequentialChoiceInit.lean) constructs this row from low-first binary words for $m,k$ of widths $p,q$, allowing an empty encoding of zero. The initialization takes $(m+1)(2p+2)+(k+1)(2q+2)+2(2^m-1)+2^m(3k+3)+k+4$ ticks. [`sweep_parameters`](SequentialChoiceInitLoop.lean) includes the handoff and the loop: for $d=\lfloor\log_2 N\rfloor+1$ and depth at least 16 the total is at most $2^{32}N^8d^3$ from the two $d$-bit parameter words. [`params_run`](SequentialChoiceParams.lean) produces both words from binary $N$ alone. The parameter pass and handoff cost at most $512d^2$ ticks; [`binary_sweep`](SequentialChoiceParamsSweep.lean) returns $N$, its width, the final row and the ordered history within $2^{33}N^8d^3$ ticks. [`directory_pass`](SequentialChoiceDirectoryPass.lean) removes the separators. [`directory_digit`](SequentialChoiceDirectory.lean) identifies bit $jm+i$ of the result with bit $i$ of entry $j$ of `Systematic.directory N`. Conversion costs at most $2^{17}d^2$ ticks. Under the same depth hypothesis, [`binary_directory`](SequentialChoiceDirectoryBinary.lean) builds the packed directory from binary $N$, preserving $N,d$, within $2^{34}N^8d^3$ ticks in total. [`packed_read`](SequentialChoiceReadScan.lean) scans the directory with implicit high rank wires. [`stack_run`](SequentialChoiceReadStack.lean) expands the layers in order; [`compiled_budget`](SequentialChoiceReadCost.lean) bounds decoding by $2^{21}Nd^2$ ticks. Given the seed bit and three field streams for a valid-length index, [`framed_binary`](SequentialChoiceReadBinary.lean) allocates the templates, builds the directory and emits the color followed by the low-first words of `emitTerm` within $2^{35}N^8d^3$ ticks. [`route_compiled`](SequentialChoiceRouteLayout.lean) supplies these streams from the raw index. With the wiring fixed for $N$, [`binary_run` and `binary_reject`](SequentialChoiceRouteBinary.lean) halt with the serialized result within $2^{36}N^8d^3$ ticks or reject a wrong-length index within $88N+2$ ticks. This sequential count is separate from the random-access charge and does not include synthesizing the wiring.

**Alternative using prefix counts.** [Store](PrefixStore.lean) the counts of each syndrome on each low prefix of the pattern. They divide the ranks into two consecutive intervals according to the next high bit, so [descending through the counts](PrefixBucket.lean) preserves the numerical order. This needs $(k+1)2^m$ counts of at most $k+1$ bits each, rather than a scan of $2^k$ patterns. After the greedy choice of columns, $k^2$ descending steps produce the directory. [`PrefixRank.generate_spec`](PrefixGenerate.lean) checks the complete indexed output with this preprocessing. With the columns and counts supplied, [`Borrow.directory_bound`](PrefixBorrow.lean) charges at most $31k^3$ bit operations for all $k$ unrankings and directory writes, including random-access reads. Including the sweep, columns and count cache, [`Borrow.construct_bound`](PrefixDirectoryCost.lean) gives $128k^2 2^m+31k^3$. At depth at least 16, `Borrow.indexed_spec` includes term expansion within $2^{31}N^8(\lfloor\log_2 N\rfloor+1)^2$ bit operations. This is a fixed-schedule random-access count, not a uniform printer or a sequential clock.

**Uniform generation.** For $\lfloor\log_2\lfloor\log_2 N\rfloor\rfloor\ge16$, [`integer_run`](UniformInteger.lean) starts from the canonical little-endian encodings of $N$ and a valid term index, including index zero. It computes the schedule and wiring, then prints the color and ordered addresses within $N^{12}$ sequential steps. [The printed list](UniformPrinted.lean) agrees with the degree witness. From binary $N$ alone, [`uniform_circuit`](UniformCircuit.lean) produces a self-delimiting dense description of the shared circuit, including nonedges. The $N^{4114}$ upper bound charges the sequential setup and sweep, then [register operations and bit transfers](CircuitPrinter.lean), including [sequential column scans](CircuitWalk.lean). It is polynomial in $N$, not its bit length. Both outputs agree with their color ORs on all inputs.

**Shared bit expansion.** With the directory available, [one pass](BitExpansion.lean) generates the entire ordered term using at most $2wk$ ANDs and $2wk$ XORs. Each new address needs [one binary dot product](BitRow.lean); the [other fields](BitLayout.lean) are wires. `LocalRead.shared_expansion` checks both outputs against `emitTerm` and the exact operation count. This excludes construction of the directory and wiring.

**Parallel decoding.** Each step passes just one unknown half bit to the next address. [Guessing these bits](PathHistory.lean) gives at most one accepting history for any fixed predicate of one address. [Compiling its checks](PathCircuit.lean) gives a nonuniform depth-three circuit on the index bits and their negations, of width at most $N^{2066}$ per predicate. `LocalRead.parallel_access` checks the answer against `emitTerm`. This circuit decodes an index; it does not compute the partial function on its $N$ input bits.

Together the sweep and prefix counts take $O(k^2 2^m+k^3)=O(N^8\log^2 N)$ random-access bit operations to construct the pattern directory. The [original dense scans](LinearPreprocess.lean) use at most $N^{19}$ greedy parity evaluations, $N^{20}$ sign reads and $N^{2050}$ dense syndrome bit visits. Scores and partial sums are at most $N^{4106}$. These are counts for the specified scans, not a bound on evaluation time in Lean.

[`Secret.extension_transfer`](LinearExtension.lean) proves unconditionally that any total extension of either color indicator has ordinary error-$1/3$ degree at least $b(F)/3$. `Family.color_mono`, `color_extends` and `color_degree` apply this to both monotone ORs. `no_quadratic` rules out uniform quadratic scalar postprocessing. The factor three is also sharp for the general degree comparison: [five-bit majority](MajoritySharp.lean) admits a linear ordinary approximant (`Secret.Majority.ordinary_one`) but has bounded degree exactly three (`bounded_three`). This does not assert sharpness for the specific lists of Theorem 2″.

For [finite quantum bit queries](QueryModel.lean) at error $1/3$, [`Quantum.query_bounds`](QueryBounds.lean) combines the [signed probability bias](QueryLower.lean) with a [reversible readout](QueryUpper.lean). For every extension $G$ of either color indicator, $2^{-69}N<Q(F_N)\le Q(G)\le N$: the measurement labels can be exchanged for free. `explicit_linear` includes both total output ports of the numerical circuit.

`filterPack` in [FilterPack.lean](FilterPack.lean) proves the common price inequality in Theorem 1‴, including simultaneous ties. The signed-measure and sparse-test arguments and their application to rounding are paper proofs.

The following are not formalized:
- Theorem 1″, the communication consequences of Theorem 2″, and the separate logarithmic-width quantum query proposition;
- Proposition 10, beyond its three finite inequalities;
- Propositions 11 and 12, including the values $M_{11}(1/8)$ and $M_{13}(1/8)$;
- Proposition 14(3);
- the lower bound of Proposition 15 and its consequence $b(\mathrm{SLICE}_{2m-1})=\Omega(1+\log m)$;
- the application of Theorem 16 to total OR, which uses the external small-error bound [11].

## References

1. A. A. Sherstov. [Making polynomials robust to noise](https://theoryofcomputing.org/articles/v009a018/). Theory of Computing 9 (2013), 593–615.
2. S. Ben-David, A. Bouland, A. Garg and R. Kothari. [Classical lower bounds from quantum upper bounds](https://arxiv.org/abs/1807.06256). arXiv:1807.06256 (2018).
3. S. Chakraborty, C. Kayal, R. Mittal, M. Paraashar, S. Sanyal and N. Saurabh. [On the composition of randomized query complexity and approximate degree](https://eccc.weizmann.ac.il/report/2023/099/revision/1/download/). ECCC TR23-099, revision 1 (2023).
4. S. Pednekar and S. Podder. [A general composition theorem for approximate degree](https://arxiv.org/abs/2609.30139v2). arXiv:2609.30139, version 2 (2026).
5. A. A. Sherstov. [The approximate degree of DNF and CNF formulas](https://eccc.weizmann.ac.il/report/2022/123/download/). ECCC TR22-123 (2022).
6. A. A. Sherstov. [The pattern matrix method](https://arxiv.org/abs/0906.4291). SIAM J. Comput. 40 (2011), 1969–2000.
7. N. Linial and A. Shraibman. Lower bounds in communication complexity based on factorization norms. Random Structures Algorithms 34 (2009), 368–394.
8. A. Anshu, S. Ben-David, A. Garg, R. Jain, R. Kothari and T. Lee. [Separating quantum communication and approximate rank](https://arxiv.org/abs/1611.05754). CCC 2017; arXiv:1611.05754.
9. A. Belovs and R. Špalek. [Adversary lower bound for the $k$-sum problem](https://arxiv.org/abs/1206.6528v2). arXiv:1206.6528, version 2 (2012).
10. P. Høyer, T. Lee and R. Špalek. [Negative weights make adversaries stronger](https://arxiv.org/abs/quant-ph/0611054v2). arXiv:quant-ph/0611054, version 2 (2007).
11. R. de Wolf. [A note on quantum algorithms and the minimal degree of $\varepsilon$-error polynomials for symmetric functions](https://arxiv.org/abs/0802.1816v2). arXiv:0802.1816, version 2 (2008).
12. A. A. Sherstov. [Strong direct product theorems for quantum communication and query complexity](https://web.cs.ucla.edu/~sherstov/pdf/qsdpt.pdf). SIAM J. Comput. 41 (2012), 1122–1165.

## Reproduction

Run `tectonic main.tex` to produce `main.pdf` (distributed as [paper.pdf](paper.pdf)). Run `lake exe cache get` and `lake build` in this directory for the pinned Lean and Mathlib versions. The default target `Proofs` builds every file listed in `lakefile.toml`, with warnings treated as errors. The headline results are listed in Section 8. `PartialComposition.lean` also keeps the finite cores `ellipse`, `box_tail`, `compression`, `recover`, `color_energy`, `isolated_color` and `isolate`.
