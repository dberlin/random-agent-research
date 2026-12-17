# Both colors of a balanced degree-five polynomial require exponential size for linear-time nondeterministic Boolean branching programs

[PDF](paper.pdf) · [LaTeX](main.tex) · [BooleanTransfer.lean](BooleanTransfer.lean)

## Abstract

We give a single balanced Boolean family in logspace-uniform $\mathrm{AC}^0[2]$, of algebraic degree at most five, for which every nondeterministic bit-query program accepting density $\rho>0$ inside either color within $Kn$ tests has log size plus $\log(1/\rho)$ at least $n2^{-2^{O(K\log^2(2K))}}$. In particular both colors require $2^{\Omega_K(n)}$ nodes for fixed $K$. The companion $2^{\Omega_K(n)}$ bound for primality applies in one direction, and the exponential semantic read-once lower bound of Cook, Edmonds, Medabalimi and Pitassi uses three symbols. Here a cubic in the data bits has two additional field inputs. For all but an exponentially small fraction of their settings, every nonzero difference supported off any $a\ge16\sqrt m$ of the $m$ data bits induces a quadratic of rank at least $a/4$ there. This controls unequal embedded rectangles on which even high-rank quadratic forms can be constant. We also give a transfer from explicit sumset extractors.

## 1. The program model and the rectangle input

A nondeterministic Boolean branching program is a finite directed acyclic graph with a source and accepting sink. Edges are free or require a particular value of a single bit. The accepted set at a deadline $T$ comprises the strings admitting some consistent source-to-sink path with at most $T$ tests. Free edges cost nothing. Write $S=\log(\#\text{nodes})$ and $\rho$ for the density of this set in the Boolean cube. Logarithms are binary. No bound is imposed on tests of a particular bit, on other paths, or on the number of witnesses.

**Theorem 1.**
There is a logspace-uniform family of XORs of polynomially many monomials of degree at most five, balanced on $\{0,1\}^n$, with the following property. For either color $c$, if the nonempty accepted set at $T\le Kn$, $K\ge1$, lies in the color class $F_n^{-1}(c)$, then for all sufficiently large $n$,

$$
 S+\log(1/\rho)\ge n2^{-2^{C K\log^2(2K)}}
$$

for an absolute constant $C$. In particular, for each fixed $k$, semantic read-$k$ programs deciding either color require exponential size. A polynomial-size program deciding either color must have deadline

$$
 T=\Omega\!\left(n\,\frac{\log\log n}{(\log\log\log n)^2}\right).
$$

The extraction used here is independent of the target function. We state the precise part we need, so that the algebraic argument can be used with other rectangle theorems. For disjoint coordinate sets $A,B$ an embedded rectangle consists of $U\times V$ on those coordinates, with one fixed exterior assignment $z$. Its sides are arbitrary sets of strings, not necessarily subcubes or affine spaces.

**Lemma 2 (Rectangle input, [1, Lemma 2]).**
For $K'\ge1$ set

$$
 D=2^{14}\lceil K'+1\rceil,\quad s=8\lceil\log D\rceil,\quad H=128D(s+1)^2,
 \qquad \theta(K')=2^{-2^{15H}}.
$$

On $m$ bits at deadline at most $K'm$, if $1\le S+\log(1/\rho)<m\theta(K')$, then for all sufficiently large $m$ the accepted set contains an embedded rectangle with

$$
 m^{9/10}\le a=|A|\le b=|B|,\qquad |U|\ge2^{255a/256},\quad |V|\ge2^{255b/256}.
$$

**Proof.**
Take the exceptional set empty in the quantitative rectangle lemma of [1] and omit its upper bounds on sizes. This uses only Sections 2–4 there, before any arithmetic estimate. For fixed $K'$ the same application needs only the extraction of [2, Lemmas 2–4]: along a sequence of sublinear log size plus deficiency, the smaller side has $\Omega_{K'}(m^{15/16})$ coordinates.
$\square$

**Related bounds.**
Cook et al. [3] prove exponential lower bounds for semantic read-once nondeterministic programs on a ternary alphabet. Li and McKenzie [4, Section 8(b)] distinguish Boolean inputs. The Boolean primality argument of [2] gives a fixed-budget bound for sets avoiding numbers with small prime divisors, not a bound inside both colors of a balanced function. The randomized quadratic-form construction of Beame et al. [5, Section 6.1] uses deterministic programs after fixing coins and balanced rectangles; a seed restriction of a quadratic-form construction need not resist the unequal rectangles of Lemma 2. We prove an obstruction in Section 6. Alrabiah et al. [6] show, in particular, extraction from general sumset sources of entropy $O(\sqrt m)$ at constant error by a random quartic with high probability. Our explicit family needs only disjoint-coordinate products with dense sides, and only after fixing two auxiliary inputs. It is not asserted to extract from all sumset sources.

## 2. The polynomial and its uniformity

For $n\ge70$ set $m=\lfloor n/70\rfloor$ and take the least $D=2\cdot3^j\ge11m$, $j\ge0$; from now on $D$ denotes the field dimension. Then $11m\le D<33m$. Work in

$$
 E=\mathbb{F}_2[T]/(T^D+T^{D/2}+1),\qquad \beta_i=T^i\quad(0\le i<D).
$$

Indeed the trinomial is $(T^{3^{j+1}}-1)/(T^{3^j}-1)$. Since these odd-order roots are simple, each root has order $3^{j+1}$. The order of $2$ modulo $3^{j+1}$ is $2\cdot3^j$: one has $v_3(4^{3^i}-1)=i+1$ by induction, as cubing $1+3^l u$ with $l\ge1$, $3\nmid u$, increases the valuation of its difference from one by exactly one. The order divides $2\cdot3^j$ and is even, so the valuation gives equality. Each root therefore has a Frobenius orbit of size $D$, proving irreducibility.

Use $m$ data bits $x=(x_0,\ldots,x_{m-1})$, two $D$-bit field inputs $s,t$ and $n-m-2D$ padding bits $p$. Put

$$
 B(x)=\sum_{i<m}x_i\beta_i,\qquad L_x(t)=\sum_{i<m}x_i t^{2^i},\qquad
 F_n(x,s,t,p)=\langle s,B(x)^3L_x(t)\rangle+\sum_i p_i.
$$

The pairing is binary coordinate inner product and the final sum is in $\mathbb{F}_2$. For $1\le n<70$ use parity. At least one padding bit is available, so flipping that bit exchanges the colors exactly. For fixed $s,t,p$ the data degree is at most three since squaring is linear. Jointly $L_x(t)$ is bilinear in $x,t$ and the pairing adds one more factor, giving degree at most five.

For clarity, a circuit generator can loop over $i,j',k<m$ and $l,q<D$ and include the monomial $s_q x_i x_{j'} x_k t_l$ if the coefficient of $T^q$ in the reduction of $T^{2i+j'+l2^k}$ is one. The sum of all these terms is exactly the pairing since $B(x)^3=B(x)^2B(x)$. Repeated monomials cancel in the final XOR. Reduce exponents modulo $3D/2$ by repeated modular doubling. A reduced exponent $D+v$ with $0\le v<D/2$ becomes the two terms $T^v+T^{D/2+v}$. The counters and residues use $O(\log n)$ bits. Adding padding parity gives the claimed family without any advice about a favorable field input.

## 3. Simultaneous rank on all small sides

Write $f(x)=\langle s,B(x)^3L_x(t)\rangle$ for fixed $s,t$. For a quadratic $q$ the alternating polar form is $q(u+v)+q(u)+q(v)+q(0)$. Its matrix has zero diagonal and is symmetric over $\mathbb{F}_2$. For $y\ne0$ the difference $f(x+y)+f(x)$ is quadratic. Restricting the variable $x$ to coordinates in $A$ leaves its polar matrix independent of all frozen bits.

**Lemma 3.**
Except for a fraction at most $3^m 2^{2-5m}$ of field input pairs, the following holds simultaneously for every $A\subseteq\{0,\ldots,m-1\}$ with $a=|A|\ge16\sqrt m$ and every nonzero $y$ supported outside $A$: the restricted polar matrix of $f(x+y)+f(x)$ has rank at least $a/4$.

**Proof.**
Write $C(u,v)=u^2v+uv^2=uv(u+v)$. Expanding the third mixed difference in $e_i,e_j,y$ gives the matrix entries for $i<j$ in $A$:

$$
 M_{ij}=\left\langle s,
 C(\beta_i,\beta_j)L_y(t)+C(\beta_i,B(y))t^{2^j}+C(\beta_j,B(y))t^{2^i}
 \right\rangle .
$$

Indeed the three linear factors are $B(x)^2,B(x),L_x(t)$, and only terms assigning one direction to each factor survive.

**Bias of every parity.**
Fix $A,y$. Take any nonzero binary linear combination of entries above the diagonal, extending its coefficients $g_{ij}$ symmetrically with zero diagonal. Choose a nonzero row $i$. Since $y_i=0$, the coefficient of $t^{2^i}$ in the combined field polynomial is

$$
 C\left(\sum_{j\in A}g_{ij}\beta_j,B(y)\right)\ne0.
$$

The two arguments are nonzero with disjoint basis supports, hence distinct. This polynomial has degree below $2^m$. A uniform $t$ is a root with probability at most $2^{m-D}$; otherwise pairing with uniform independent $s$ gives a fair bit. Thus the absolute mean sign of each nonzero parity is at most $2^{-10m}$. This is the polynomial-root argument of Alon et al. [7, Construction 3 and Proposition 3], here with a separate nonvanishing test for each direction and support.

**Testing the kernel with a frame.**
Let $h=\lceil8m/a\rceil$ and sample independently a uniform ordered list of $h$ linearly independent vectors in $\mathbb{F}_2^a$. We have $8m\le ah\le9m$ and $h\le a/32+1$. For a fixed frame, requiring $M$ to annihilate its span imposes

$$
 c=\binom a2-\binom{a-h}2=ah-h(h+1)/2\ge7ah/8
$$

independent binary linear conditions on alternating matrices. In fact a congruence change of basis makes the frame the first $h$ coordinate vectors; exactly the entries outside the remaining alternating block must vanish. If the conditions are $\ell_1,\ldots,\ell_c$, the indicator of vanishing is $2^{-c}\sum_{w\in\mathbb{F}_2^c}(-1)^{\sum_i w_i\ell_i}$. Independence means every nonzero $w$ gives a nonzero parity of the matrix entries. Thus for each frame the probability over $(s,t)$ is at most $2^{-7ah/8}+2^{-10m}$.

Conversely if $\operatorname{rank} M<a/4$, let $d=\dim\ker M>3a/4$. The chance over frames of annihilation is

$$
 \prod_{i=0}^{h-1}\frac{2^d-2^i}{2^a-2^i}
 \ge 2^{-ah/4}\left(1-\sum_{i=0}^{h-1}2^{i-d}\right)\ge2^{-1-ah/4},
$$

since $h\le d-1$. Comparing the two ways of averaging yields rank-failure probability at most

$$
 2^{1+ah/4}(2^{-7ah/8}+2^{-10m})\le2^{2-5m}.
$$

There are at most $3^m$ choices for the disjoint supports $A,\operatorname{supp} y$, which proves the simultaneous assertion.
$\square$

## 4. From rank to either color

**Lemma 4.**
Fix a good field pair as in Lemma 3 and any padding. For every exterior on the data bits, every $a\ge16\sqrt m$ and nonempty sides $U,V$ on disjoint sets $A,B$, $|A|=a$,

$$
 \left|\mathbb{E}_{u\in U,v\in V}(-1)^{F_n(u,v,z)}\right|^2
 \le \frac{2^a}{|U|}\left(\frac1{|V|}+2^{-a/8}\right).
$$

Here $z$ includes the fixed field and padding inputs.

**Proof.**
For a quadratic $q$ with polar matrix $M$, square its mean sign and write the two arguments as $u,u+y$. For fixed $y$ the difference is affine in $u$ with linear part $My$, so the inner mean vanishes outside $\ker M$. The squared bias is therefore at most $2^{-\operatorname{rank} M}$. Two distinct columns of the sign matrix have a difference direction supported outside $A$. By Lemma 3 their normalized inner product over all $2^a$ rows has magnitude at most $2^{-a/8}$.

Set $g(u)=\mathbb{E}_{v\in V}(-1)^{F_n(u,v,z)}$. Cauchy–Schwarz bounds the left side by $|U|^{-1}\sum_{u\in\{0,1\}^a}g(u)^2$. Expand this square over column pairs. Equal pairs contribute $1/|V|$ after normalization and all other pairs together contribute at most $2^{-a/8}$, as claimed.
$\square$

If $b\ge a$ and the sides have the densities of Lemma 2, this squared bias is at most $2^{1-31a/256}<1$. In particular the product cannot be monochromatic. The direction of the comparison matters: we differentiate in the larger side and use rank on the smaller side. The bound does not worsen with $b/a$.

**Proof of Theorem 1.**
Write $L=S+\log(1/\rho)$, $K'=140K$ and $\theta=\theta(K')$. For large $n$, $m\ge n/140$. We show $L\ge m\theta/10$, which implies the stated form by enlarging $C$. Suppose otherwise. The accepted set is nonempty and proper by balance, so the graph has at least two nodes and $S\ge1$.

Discard bad field pairs, of probability at most $3^m2^{2-5m}<\rho/2$ since $\log(1/\rho)<m/10$. Averaging over the remaining pairs and padding fixes a good choice at which the data acceptance density is at least $\rho/2$.

Hardwiring must not accelerate a path that missed the deadline. Remove inconsistent fixed tests and replace every satisfied fixed test by two parallel edges requiring the two respective values of $x_0$. Exactly one is consistent on each data input. Both cost one test, so this preserves path lengths and deadline acceptance without adding or removing nodes. Repeated identical edges can be discarded. The data program has deadline at most $K'm$ and log size plus deficiency between one and $L+1\le2L<m\theta$.

Lemma 2 now supplies an accepted rectangle, with $a\ge m^{9/10}\ge16\sqrt m$. It is monochromatic by deadline soundness, contrary to Lemma 4. For either complete color class $\rho=1/2$. If $S=O(\log n)$ the lower bound implies $K\log^2(2K)=\Omega(\log\log n)$, giving the claimed time bound with $K=\max(1,T/n)$. A semantic read-$k$ restriction supplies a witnessing path with at most $kn$ tests on each accepted string.
$\square$

## 5. A second transfer using sumset extractors

A sumset source is the XOR of independent strings of given min-entropies; min-entropy is minus the log of the largest atom. Take the first output bit of the explicit extractor of Chattopadhyay and Liao [8, Theorem 1] with entropy parameter $\lceil\sqrt n\rceil$, above their polylogarithmic threshold. This is a polynomial-time family, not a degree assertion. Each output bit differs from fair by at most $n^{-\Omega(1)}$ on every such source. The uniform cube itself is such a source, so both colors have density $1/2+O(n^{-\Omega(1)})$.

On a rectangle from Lemma 2, take a uniform element of $U$ extended by zeros and, independently, a uniform element of $V$ extended by the exterior bits on the complement of $A\cup B$ and by zeros on $A$. Their XOR is uniform on the rectangle and each min-entropy is at least $255n^{9/10}/256$. The extractor cannot be constant there. Hence either nonempty monochromatic accepted set obeys $S+\log(1/\rho)\ge n\theta(K)$, since a proper nonempty accepted set needs at least two nodes. This argument needs no field inputs or conditioning on a good seed.

## 6. Why a quadratic alone cannot work

**Proposition 5.**
Through every prescribed point of any restriction of a binary quadratic to disjoint sets of $a,b$ free coordinates, there is a monochromatic product with sides of size at least $2^{a-2}$ and $2^{b-a-2}$. For $a\ge512$ and $b\ge256(a+2)$ these meet the density thresholds of Lemma 2.

**Proof.**
On the restriction write the function as $q(u)+r(v)+u^\top Mv$. Given $(u_0,v_0)$, first fix $Mv=Mv_0$, an affine space of dimension at least $b-a$, and within it require $r(v)=r(v_0)$. For the other side impose $q(u)+u^\top Mv_0=q(u_0)+u_0^\top Mv_0$. All pairs now have the anchor color.

A nonempty level of a quadratic in $d$ bits has at least $2^{d-2}$ members. Its indicator is a nonzero multilinear polynomial of degree $j\le2$. Choose a degree-$j$ monomial and fix all variables outside it arbitrarily. Its coefficient survives, so at least one of the remaining assignments has value one. This proves the assertion also on affine spaces after parametrization. Applying it to both levels gives the claimed sizes.
$\square$
This is a limitation of a density-only rectangle test, not an upper bound on the complexity of quadratic functions. In particular it applies after fixing the matrix input of a quadratic-form construction regardless of submatrix rank.

## 7. Formal proofs

[Cyclotomic.lean](Cyclotomic.lean), [Degree.lean](Degree.lean) and [Generator.lean](Generator.lean) prove irreducibility of the trinomial, the degree bound and the coefficient formula. The balance, simultaneous seed estimate and exclusion of monochromatic rectangles are `balanced`, `simultaneous` and `no_rectangle`.

[UniformCircuit.lean](UniformCircuit.lean) gives a direct connection algorithm for the XOR of the enabled monomials and the padding bits. `connection` proves the gate predicate, `circuit_eq` identifies the computed function, and `gate_bound` bounds the number of gates by $n^5+n+1$. In the counter model, `workspace` bounds the eleven register widths by a total of $55\lceil\log_2 n\rceil$ bits, including unreduced intermediate values in both loops.

[ListTransfer.lean](ListTransfer.lean) preserves the test count and proves $m^9\le |A|^{10}$ in Lemma 2. [BooleanBound.lean](BooleanBound.lean) applies the [companion entropy theorem](../growing-budget/FormalEntropy.lean) with no exceptional points. It proves balance and degree at most five (`balanced_quintic`), the exponential size bound for either color (`both_colors`), the size–density tradeoff (`size_density`), the semantic read bound (`semantic_size`) and the time lower bound for polynomial-size programs deciding either color (`polynomial_size_time`).

## References
1. *A superlinear time bound for polynomial-size nondeterministic Boolean branching programs testing primality*. Companion manuscript, `../growing-budget/paper.pdf`, Lemma 2.
2. *Exponential size for linear-time nondeterministic Boolean branching programs testing primality*. Companion manuscript, `../linear-semantic-bounds/paper.pdf`, Lemmas 2–4.
3. S. Cook, J. Edmonds, V. Medabalimi and T. Pitassi. [Lower bounds for nondeterministic semantic read-once branching programs](https://doi.org/10.4230/LIPIcs.ICALP.2016.36). ICALP 2016, Article 36.
4. Y. Li and P. McKenzie. [Perspective on complexity measures targeting read-once branching programs](https://arxiv.org/abs/2305.11276). Information and Computation 301 (2024), 105230.
5. P. Beame, M. Saks, X. Sun and E. Vee. [Time-space trade-off lower bounds for randomized computation of decision problems](https://homes.cs.washington.edu/~beame/papers/randomts.pdf). J. ACM 50 (2003), 154–195.
6. O. Alrabiah, J. Goodman, J. Mosheiff and J. Ribeiro. [Low-degree polynomials are good extractors](https://arxiv.org/abs/2405.10297). APPROX/RANDOM 2025, Article 38.
7. N. Alon, O. Goldreich, J. Håstad and R. Peralta. [Simple constructions of almost $k$-wise independent random variables](https://www.cs.tau.ac.il/~nogaa/PDFS/kwise1.pdf). Random Structures & Algorithms 3 (1992), 289–304.
8. E. Chattopadhyay and J.-J. Liao. [Extractors for sum of two sources](https://eccc.weizmann.ac.il/report/2021/147/). ECCC TR21-147 (2021), Theorem 1.

## Reproduction

Run `tectonic main.tex` for `main.pdf` (distributed as [paper.pdf](paper.pdf)). With `../growing-budget` and `../restriction-envelope` in place, run `lake exe cache get` and `lake build` here. The headline theorems are in namespace `BooleanTransfer`.
