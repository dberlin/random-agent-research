# Boolean polynomial systems of density $2^{-a}$ shatter $n-O_d(a)$ coordinates

[PDF](paper.pdf) · [LaTeX](main.tex) · [HeavyFibers.lean](HeavyFibers.lean) · [LinearRepair.lean](LinearRepair.lean) · [RepairCoordinates.lean](RepairCoordinates.lean) · [RepairCube.lean](RepairCube.lean) · [RepairGeneral.lean](RepairGeneral.lean) · [RepairQuadratic.lean](RepairQuadratic.lean)

## Abstract

Let $Z\subseteq\mathbb F_2^n$ be the common zero set of $m$ polynomials of degree at most $d$, with $|Z|\ge 2^{n-a}$. We prove that $Z$ shatters at least $n-K_da$ coordinates: one can reserve at most $K_da$ variables so that every assignment of the others extends to a common zero. The constant is independent of $m$ and $n$. The linear loss in $a$ is optimal even for affine equations. For quadratics we obtain $K_2=9$.

For comparison, the sharp Sauer–Shelah bound for arbitrary sets of density $1/2$ guarantees only $\lfloor n/2\rfloor$ shattered coordinates. Applying Chang and Fang's support theorem to the exact indicator gives $n-md$. For multilinear equations on $k$ fixed blocks, Milićević's theorem gives $n-O_k(a+1)$ via a contained multilinear variety. Our bound allows arbitrarily many equations and does not require a block structure.

We prove more: for every $A\subseteq Z$ of ambient density at least $2^{-a}$, some polynomial of degree at most $K_da$ vanishes off $Z$ but not everywhere on $A$. The proof passes to one finite difference and recovers an exact certificate from a bound on rare output values. A second proof gives degree at most $(q-1)2^{d^2/2+O(d\log d)}a$ over $\mathbb F_q$ at density $q^{-a}$.

## 1. Introduction

How many variables of a polynomial system can be assigned arbitrarily before solving for the rest? For affine equations over $\mathbb F_2$ the answer follows from elimination: a consistent system of rank $r$ has density $2^{-r}$ and $n-r$ free variables. For nonlinear equations the number of equations and the density can tell very different stories. The $n-1$ independent quadratics $x_1x_i=0$ for $2\le i\le n$ have a common zero set of density greater than $1/2$. Setting just $x_1=0$ works for every choice of the other bits. We show that at any fixed degree the number of coordinates one must reserve is controlled by the logarithm of the reciprocal density.

### 1.1. Main results

Let $V=\mathbb F_2^n$, let $U$ be any finite-dimensional binary vector space, and let $F:V\to U$. Write $Z=F^{-1}(0)$ and $\mu(B)=|B|/|V|$. All samples and expectations are uniform unless specified otherwise. For $a\ge0$, we allow $\mu(Z)\ge 2^{-a}$, not necessarily equality. There is no bound on $\dim U$ in terms of $d$ or $a$. A nonzero target fiber is handled by subtracting the target value.

A **repair set** for $Z$ is an index set $I\subseteq[n]$ satisfying

$$
\forall x\in V\quad\exists z\in Z\quad\forall i\notin I,\quad z_i=x_i. \tag{1}
$$

Thus $Z$ projects onto the whole cube on $I^c$. The set $I$ is chosen before $x$; the new values on $I$ may depend on $x$. This is stronger than covering radius at most $|I|$. It does not assert that a single choice of values on $I$ works for all $x$, or that the extension can be found efficiently.

A **certificate** is a scalar function $P:V\to\mathbb F_2$ with $\varnothing\ne\operatorname{supp}P\subseteq Z$. It **meets** $A$ if $P(x)\ne0$ at some $x\in A$. The certificate need not equal the indicator of $Z$, nor be supported inside $A$.

**Theorem 1 (all degrees).** For every integer $d\ge0$ there is a finite $K_d$ such that if $\deg F\le d$ and $A\subseteq Z$ has $\mu(A)\ge2^{-a}$, then there is a certificate meeting $A$ of degree at most $K_da$. Consequently $Z$ has a repair set of size at most $K_da$. Section 4 gives an explicit recurrence, with $K_d=2^{O(d^2)}$ for $d\ge1$.

**Theorem 2 (quadratics).** For $d=2$ one can take $K_2=9$. For $d=1$, $K_1=1$ suffices and is optimal. For $d=0$, take $K_0=0$.

**Theorem 3 (cubic rank refinement).** For $d=3$ let $r$ be the partition rank over $\mathbb F_2$ of the four-linear form $T(y;u,v,w)=y(\Delta_u\Delta_v\Delta_wF)$, $y\in U^*$. There is a certificate meeting $A$ of degree at most $9a+10r$. The proof of this bound is self-contained. Converting $r$ to $O(a)$ in this particular argument uses an external tensor theorem; Theorem 1 already gives the linear conclusion without it.

### 1.2. Prior bounds

Write $\operatorname{VC}(Z)$ for the largest number of coordinates onto which $Z$ projects surjectively. For arbitrary nonempty $Z$, the sharp cardinality bound of Sauer and Shelah [Sau72, She72] and the support theorem of Chang and Fang [CF25] give the following two benchmarks for a system $F_1,\ldots,F_m$:

$$
\operatorname{VC}(Z)\ge
\max\left\{r(n,|Z|),\ n-\sum_{i=1}^m\deg F_i\right\},
\quad r(n,s)=\min\left\{r:\sum_{j=0}^r\binom nj\ge s\right\}.
$$

For the second bound apply Lemma 4 to $\prod_i(1-F_i)$, omitting identically zero equations. The first bound is attained by taking sets of smallest Hamming weight first. At density $1/2$ the threshold is $\lfloor n/2\rfloor$, whereas Theorem 1 gives $n-K_d$. Neither earlier inequality alone exploits both density and the degree bound. When there are few equations the degree sum can still be the better estimate.

**Multilinear systems.** For a related structural theorem, see Milićević [Mil25, Theorem 2]. For a multilinear variety of density $2^{-a}$ in a product of $k$ binary vector spaces he finds a contained multilinear variety defined by at most $C_k(a+1)$ forms. The latter contains the origin. Its indicator has degree at most $kC_k(a+1)$, so Lemma 4 gives the bound in the abstract. This conclusion preserves substantial structure that our certificate need not have. Conversely, multilinearity there means linearity in each participating *block*. Squarefreeness in individual Boolean variables does not give a partition into $d$ such blocks: for instance, $\sum_{i<j}x_ix_j$ has a term for every pair. Nor does a contained variety through the origin automatically meet a prescribed dense subset.

**Internal approximation.** Gowers and Karam [GK23, Theorem 1.5] approximate intersections of degree-$d$ polynomial conditions from inside by one bounded-dimensional condition, for prime $p>d$. On the full space, taking error $\epsilon=p^{-a}/2$ and a point of $A$ in the approximation, one may fix the approximating map to its value there. The resulting fiber gives a certificate of degree at most $(p-1)dM(\epsilon,p,1,d)$ for scalar equations, where $M$ is their dimension bound. This gives a qualitative comparison, not a linear estimate in $a$, and excludes binary $d\ge2$. Theorem 1 does not in turn assert approximation of almost all of $Z$ by one bounded tuple of degree-$d$ tests.

**Proof strategy.** The support-to-shattering implication is known. The issue is to find a polynomial of small degree with *no* false positives. Compressing equations by random linear combinations gives an outer approximation [CT14, §5]. We first find a support on which even outputs that occur rarely must belong to a short list. Only then do we compress. Sections 2–4 give the proof. Section 5 treats the quadratic constant, Section 6 a separate cubic estimate, and Section 7 the lower bounds. Section 8 describes the finite-difference proof in Lean. Appendix A replaces the output list by interpolation on its image.

## 2. Degree, support and repair

Polynomial functions are taken in the unique squarefree representation, with vector coefficients for vector-valued maps. Existence follows by expanding products of coordinate point indicators and using $x_i^2=x_i$; uniqueness follows by evaluating successively at the indicators of subsets of $[n]$ in order of size. Write $\Delta_h f(x)=f(x+h)-f(x)$. Subtraction equals addition over the binary field, but the signed notation helps track identities.

Equivalently, a map has degree at most zero if it is constant, and degree at most $d+1$ if all its differences have degree at most $d$. Indeed differencing removes each highest-degree term in the translated expansion. Conversely a monomial of maximal degree $s$ is detected by taking the $s$ coordinate differences in its support. They give its coefficient, since a monomial missing any of those coordinates is killed. The two conventions agree also when $d>n$. In particular a top difference is constant in the base point, multilinear in its directions and alternating: use

$$
\Delta_{u+v}f(x)=\Delta_uf(x)+\Delta_vf(x+u),\qquad \Delta_u^2 f=0
$$

and commutation of differences. In characteristic two the alternating top form is symmetric under permutations. No division by a factorial is used.

Translation, precomposition by a linear map and postcomposition by a linear map do not increase degree. Sum has degree at most the maximum, and product of scalar functions has degree at most the sum, by squarefree reduction or the finite-difference product rule. A system with output dimension $m$ and degree bound $d$ therefore has an exact zero indicator of degree at most $md$: choose coordinates $F_i$ and use $\prod_i(1-F_i)$. We seek bounds independent of $m$.

**Lemma 4 (support projects).** A nonzero scalar function $P$ of degree at most $k$ has a repair set of size at most $k$ for its support.

**Proof.** Take a monomial of maximum degree in $P$ and let $I$ be its variable set. Under any substitution outside $I$, its coefficient remains nonzero: only a strict superset could contribute another term to that coefficient. The specialized polynomial is thus nonzero as a function. This is the support–shattering observation of Chang and Fang [CF25]. Equivalently, if $P$ is nonconstant, take a nonzero coordinate difference, find its repair set by induction, and adjoin the differing coordinate. At least one endpoint of every edge where the difference is nonzero belongs to the support. A function invariant under all coordinate changes is constant. This second proof is used in Lean. $\square$

**Lemma 5 (minimum distance).** A nonzero scalar or vector-valued function $P$ of degree at most $L$ satisfies $\mu(P\ne0)\ge 2^{-L}$.

**Proof.** For a constant this is immediate. If $P$ has both a zero and a nonzero value, some $\Delta_hP$ is nonzero. Its support lies in the union of the support of $P$ and one translate of it. Induction gives the claim. The nowhere-zero case is immediate. $\square$

## 3. A derivative with few light collisions

We first use integers $a,b\ge0$. Given $F$ define the set of **heavy values**

$$
G=\{u\in U:\mu(F=u)\ge2^{-b}\}.
$$

It has size at most $2^b$ by disjointness of fibers. For a subset $A$ of density at least $2^{-a}$ put

$$
I_h=\Pr_x[x,x+h\in A],\qquad E_h=\Pr_x[F(x+h)=F(x),\ F(x)\notin G].
$$

**Lemma 6 (one shift).** There exists $h$ with $I_h\ge2^{-2a-1}$ and $E_h\le2^{2a+2-b}$.

**Proof.** For independent $x,h$, the pair $(x,x+h)$ is uniform. Thus $\mathbb E I_h=\mu(A)^2\ge2^{-2a}$. Conditional on $x$ with light value, the collision probability is less than $2^{-b}$, so $\mathbb E E_h\le2^{-b}$. For some $h$,

$$
2+2^b E_h\le 2^{2a+2}I_h,
$$

since the expected left side is at most three and the expected right side is at least four. Use $E_h\ge0$ and $I_h\le1$. $\square$

A small exceptional set alone is insufficient: the support of an inner certificate must contain **no** false positives. The next lemma converts approximate control into exact control of the output list.

For sets of outputs put $B-C=\{u-v:u\in B,v\in C\}$. Define

$$
T_0(G)=G,\qquad T_{d+1}(G)=G-T_d(G-G),\qquad k_d=2^{d+1}-1.
$$

Since $k_0=1$ and $k_{d+1}=1+2k_d$, induction gives $|T_d(G)|\le |G|^{k_d}$.

**Lemma 7 (cube propagation).** Suppose $\deg F\le d$, $\deg W\le L$ for a scalar function $W$, and

$$
\mu(W\ne0,\ F\notin G)<2^{-(2^d L+d)}. \tag{2}
$$

Then $F(\operatorname{supp}W)\subseteq T_d(G)$.

**Proof.** Fix $x$ with $W(x)\ne0$. By Lemma 5 and (2) there is a $y$ with $W(y)\ne0$ and $F(y)\in G$. For $d=0$ this proves the claim. Otherwise put $h=y-x$ and

$$
W'(z)=W(z)W(z+h),\qquad F'(z)=F(z+h)-F(z).
$$

Now $W'(x)\ne0$, $\deg W'\le2L$ and $\deg F'\le d-1$. If $W'(z)\ne0$ but $F'(z)\notin G-G$, either $z$ or $z+h$ is exceptional in (2). Hence the new exceptional density is less than

$$
2\cdot 2^{-(2^d L+d)}=2^{-(2^{d-1}(2L)+d-1)}.
$$

Induction gives $F'(x)\in T_{d-1}(G-G)$, so $F(x)=F(y)-F'(x)\in T_d(G)$. The direction $h$ may depend on $x$, but **the output list does not**. The repeated pairing is the cube argument; no distinctness or linear independence of the directions is needed. $\square$

**Lemma 8 (separating the output list).** Given $T\subseteq U$ with $|T|<2^t$, there is a scalar polynomial $Q$ of degree at most $td$ such that at every input with $F(x)\in T$, $Q(x)\ne0$ if and only if $F(x)=0$.

**Proof.** Each nonzero vector is killed by exactly half of the linear functionals on $U$: translation by a functional nonzero on that vector exchanges the two classes. Some functional therefore kills at most half the nonzero entries of the list. Repeat on the surviving nonzero entries. After $t$ steps none survive. For the chosen functionals $\ell_i$ take $Q=\prod_i(1-\ell_i\circ F)$. No conclusion outside the list is required. $\square$

## 4. Proof of Theorem 1

For integer $a\ge0$ define

$$
\begin{aligned}
b(d,L,a)&=2^dL+d+1+2a+2,\\
J(d,L,a)&=L+\big(k_d b(d,L,a)+1\big)d,\\
B(0,a)&=0, & B(d,a)&=J\big(d,B(d-1,2a+1),a\big)\qquad(d\ge1).
\end{aligned} \tag{3}
$$

We prove by induction that a certificate of degree at most $B(d,a)$ meets any prescribed $A\subseteq Z$ of density at least $2^{-a}$. In degree zero the function vanishes everywhere because $A$ is nonempty, and $P=1$ suffices.

For $d\ge1$ put $L=B(d-1,2a+1)$ and $b=b(d,L,a)$. Use Lemma 6. The set $A_h=\{x:x,x+h\in A\}$ is contained in the zero set of $\Delta_h F$ and has density at least $2^{-2a-1}$. Induction gives a scalar $W$ of degree at most $L$ supported on the derivative zero set, with $W(x_0)\ne0$ for some $x_0\in A_h$. This is why meeting an arbitrary prescribed subset is part of the statement.

On the support of $W$ every point is a collision for the chosen shift. Thus

$$
\mu(W\ne0,F\notin G)\le E_h\le 2^{2a+2-b}=2^{-(2^dL+d+1)}.
$$

By Lemma 7 the entire output set there is contained in $T_d(G)$, of size at most $2^{bk_d}$. Apply Lemma 8 with $t=bk_d+1$. The product $P=WQ$ is supported on $Z$ and is nonzero at $x_0$ since $F(x_0)=0$. Its degree is at most $L+td=J(d,L,a)$. This completes the induction.

For explicit linearity put $c_0=0$ and $c_d=J(d,2c_{d-1},0)$. Then $B(d,a)\le c_d(a+1)$: the previous bound gives $L\le 2c_{d-1}(a+1)$, whence $b(d,L,a)\le b(d,2c_{d-1},0)(a+1)$ and the same comparison holds for $J$. In particular $c_d+1\le 2^{O(d)}(c_{d-1}+1)$.

For real $a\ge0$, if $F\equiv0$ use the constant certificate. Otherwise

$$
1-a\le 2^{-a}\le \mu(A)\le 1-2^{-d}
$$

by the tangent bound for the exponential and Lemma 5. Consequently $1\le 2^d a$. Applying the integer result at $\lceil a\rceil$ gives Theorem 1 with

$$
K_d=c_d(1+2\cdot2^d),
$$

since $\lceil a\rceil+1\le a+2$. Use Lemma 4 to pass to repair coordinates. This proof does not require a lower bound on $a$ independent of $d$ and includes the full-density case.

## 5. An explicit quadratic constant

We prove Theorem 2. For an affine map with a zero, the zero set is a coset of a kernel; if its density is at least $2^{-a}$ its codimension is at most $a$. Multiplying indicators of independent affine tests gives the claimed certificate. Pinning $m$ coordinates to zero shows optimality for affine systems.

Now let $\deg F\le2$ and $A\subseteq Z$ have density at least $2^{-a}$. Use the alternating bilinear map

$$
B(h,x)=F(x+h)-F(x)-F(h)+F(0).
$$

Write $B_h=B(h,\cdot):V\to U$, $c_h=\operatorname{rank}B_h$, $M_y:V\to V^*$ for the form $M_y(h)(x)=y(B(h,x))$, and $t_y=\operatorname{rank}M_y$. The incidence calculation below is Lampert's [Lam24, Lemma 2.1]; the weighted estimate (4) specializes Moshkovitz and Zhu [MZ26, Lemma 6.2] with weight one. We give the details to track the cost of imposing the remaining equations.

### 5.1. A cheap output quotient

For every $h$, $\Delta_h F(x)=0$ is an affine equation with linear part $B_h$, so it has density zero or $2^{-c_h}$. Two independent hits in $A$ are a collision. Therefore

$$
2^{-2a}\le\Pr_{h,x}[F(x+h)=F(x)]\le \mathbb E_h 2^{-c_h}=:\beta.
$$

The incidence set $\mathcal Z=\{(h,y):y\circ B_h=0\}$ has density $\beta$ in $V\times U^*$: its $h$-row is the annihilator of $\operatorname{im} B_h$, of codimension $c_h$. Its $y$-column is $\ker M_y$, of codimension $t_y$. Under uniform sampling **on incidences**, summing equal row or column contributions gives

$$
\mathbb E_{\mathcal Z}2^{c_h}=\mathbb E_{\mathcal Z}2^{t_y}=\beta^{-1}.
$$

By concavity of the logarithm the mean of $c_h+t_y$ is at most $4a$. Some row thus has, for $D=\operatorname{im} B_h$ and $Y=D^\perp\le U^*$,

$$
\dim D+\mathbb E_{y\in Y} t_y\le4a. \tag{4}
$$

### 5.2. An amortized common radical restriction

For any additive family $M_y$ of symmetric bilinear forms indexed by a finite abelian group $Y$, there is $K\le V$ such that

$$
M_y|_{K\times K}=0\quad(y\in Y),\qquad
\operatorname{codim}K\le2\mathbb E_{y\in Y}\operatorname{rank}M_y. \tag{5}
$$

To see this, if not all forms vanish choose $H=M_z\ne0$, let $t=\operatorname{rank}H$ and $L=\ker H$. Fix $M=M_y$ and write $s=\operatorname{rank}(M|_{L\times L})$. Put $P=\operatorname{im}M$, $Q=\operatorname{im}(M+H)$ in $V^*$, and let $\rho:V^*\to L^*$ be restriction. Then $P\cap Q$ contains $M(L)$, so has dimension at least $s$. Also $P+Q$ contains $\operatorname{im}H$, which $\rho$ kills by symmetry of $H$. Since $\rho(P+Q)$ contains $\rho M(L)$, it has dimension at least $s$. Rank-nullity gives $\dim(P+Q)\ge t+s$. Adding yields

$$
\operatorname{rank}M+\operatorname{rank}(M+H)\ge t+2s. \tag{6}
$$

Translations preserve the uniform law on $Y$, so averaging (6) shows that restricting all forms to $L$ drops their mean rank by at least $t/2$. This costs $t$ dimensions. Iterate inside $L$; at each nonterminal step its dimension strictly decreases, and summing the rank drops gives (5). This proof works even for singular $M$ and does not require choosing a common complement to radicals.

**Relation to earlier rank bounds.** For linear families of symmetric matrices over $\mathbb F_2$, (5) also follows by adapting Moshkovitz and Zhu [MZ26, Lemma 5.2 and §6.1]. The rank $r$ over the rational function field of the matrix of linear forms is at most twice the mean rank. Choose a nonzero member $H$ of rank $t$ and a basis putting its radical last. Restricting the family to the radical on both sides lowers the rational function field rank by at least $t$: if a restricted minor of size $s$ is nonzero, adjoin the first $t$ rows and columns to that minor in $M+\lambda H$. The coefficient of $\lambda^t$ is the minor times the determinant of the nonsingular block of $H$. As $H$ belongs to the family, adjoining the parameter cannot raise its generic rank. Iteration thus costs at most $r$ dimensions. Equation (6) avoids the auxiliary function field.

Apply (5) to the family in (4). The double-annihilator identity gives $B(K,K)\subseteq D$. For completeness, a vector outside $D$ can be adjoined to a basis of $D$ and detected by a functional vanishing on $D$, proving the identity. We get

$$
\operatorname{codim}K+2\dim D\le8a. \tag{7}
$$

### 5.3. Keeping a true point while imposing the remaining equations

Averaging over translates of $K$ gives a coset $w+K$ where the relative density of $A$ is at least $2^{-a}$. Choose its representative $w$ in $A$. Write $g(u)=F(w+u)$ on $K$. Then $g(0)=0$ and $g(u+v)-g(u)-g(v)=B(u,v)$ for $u,v\in K$. Hence $L:g\bmod D$, meaning $L(u)=g(u)+D$, is linear. The kernel contains all translates of the retained points of $A$, so $2^{-\operatorname{rank}L}\ge 2^{-a}$.

Choose a projection $\pi:U\to D$ equal to the identity on $D$ by extending a basis. On $K$ use $\operatorname{rank}L$ linear tests for $L(u)=0$, in coordinates of its image, and $\dim D$ quadratic tests for $\pi g(u)=0$. Together they say exactly $g(u)=0$. Their indicator product has degree at most $a+2\dim D$. To extend to all of $V$, substitute a linear projection onto $K$ applied to $x-w$, then multiply by the indicator of $w+K$ written using coordinates in $V/K$. This costs $\operatorname{codim}K$. The result equals one on every point of $Z\cap(w+K)$ and vanishes elsewhere; in particular it meets $A$. Equation (7) gives degree at most $9a$.

**Lower bound.** On four bits the single equation $\sum_{i<j}x_ix_j=1$ holds exactly at weights two and three. Its density is $10/16=5/8$, and distance from zero is two. On $m$ disjoint copies the density is $(5/8)^m$ and distance from zero is $2m$. Thus a universal quadratic coefficient for repair, covering radius or certificate degree is at least $2/\log_2(8/5)$. The optimal coefficient is not determined here.

## 6. A rank-sensitive cubic reduction

This section is independent of the all-degree induction. We give the details since a partition decomposition of a top derivative is not by itself a decomposition of the polynomial in low characteristic.

### 6.1. Definitions and the external input

For a multilinear scalar tensor $T$ of order $m$, partition rank is the least number of summands factoring into multilinear forms on two nonempty complementary groups of slots. In the binary case define $\operatorname{bias}T=\mathbb E(-1)^T$ and analytic rank $-\log_2\operatorname{bias}T$. Averaging the last slot makes the bias the probability of the zero contraction, hence positive.

For $\deg F\le d$ take $T(y;h_1,\dots,h_d)=y(\Delta_{h_d}\cdots\Delta_{h_1}F)$. Then $\operatorname{arank}T\le 2^d a$. Indeed for a sign function $f$, put $D_hf(x)=f(x+h)f(x)$ and $C_j(f)=\mathbb E_{x,h_1,\dots,h_j}D_{h_j}\cdots D_{h_1}f(x)$, with $C_0(f)=\mathbb E f$. Averaging one last direction gives $C_{j+1}(f)=\mathbb E_{h_1,\dots,h_j}(\mathbb E_x D_{h_j}\cdots D_{h_1}f(x))^2\ge C_j(f)^2$. Apply this to $f_y(x)=(-1)^{y(F(x))}$ and use convexity of the even power $2^d$ for $d\ge1$. The mean of $f_y$ over $x,y$ equals $\mu(Z)$ by character cancellation. Thus $\operatorname{bias}T\ge\mu(Z)^{2^d}$.

The sole external rank assertion needed to convert Theorem 3 to a linear bound by this route is the order-four case of the Chen–Ye preprint [CY26, Theorem 1.1]: partition rank is at most $R_4$ times analytic rank uniformly over finite fields. With this input $r\le8R_4a$. Alternatively Moshkovitz and Zhu [MZ22, Theorem 2] give $r=O(a\log(a+2))$ over the binary field. These are bounds on tensor rank, not prior statements of Theorem 3. Neither theorem is used in Sections 2–5 or Appendix A.

### 6.2. Removing singleton terms

Fix a partition decomposition of the cubic top tensor of length $r=p+q+s$: $p$ terms have a singleton input slot, $q$ have a singleton dual-output slot, and $s$ have two slots on each side. Restrict all three input directions to the common kernel $V_0$ of the $p$ singleton linear forms, costing at most $p$ dimensions. A singleton linear functional on $U^*$ is evaluation at a vector of $U$ (use a dual basis); let $D$ span these $q$ vectors. Restrict $y$ to $Y=D^\perp=(U/D)^*$, so we now work with the output modulo $D$.

The residual tensor on $Y\times V_0^3$ has the form

$$
\sum_{i=1}^3 b_i(M(y,x_i);x_j,x_k), \tag{8}
$$

where $j<k$ are the other two slots, $M:Y\times V_0\to E=\mathbb F_2^s$ is bilinear, and each $b_i$ is trilinear. To obtain it, list in $M$ all $s$ factors involving $y$, using the same dummy input slot. In $b_i$ sum the complementary bilinear factors weighted by the corresponding $E$-coordinates for terms whose $y$ is paired with input $i$. Individual complementary factors need not be symmetric or alternating.

### 6.3. Converting pairs to alternating products

At any stage use the current input space $H$, auxiliary space $E$, and alternating residual (8). If $M=0$ stop. Otherwise choose $y_0$ with $E_1=M(y_0,H)\ne0$ and restrict to $H'=\ker M(y_0,\cdot)$, costing $t=\dim E_1$. For $e=M(y_0,w)$ and $u,v\in H'$, evaluate (8) at $y_0$ with $w$ in slot $i$ and $u,v$ in the other slots. Only term $i$ survives. Thus $b_i(e;u,v)$ is independent of $i$ and alternating bilinear in $u,v$: these are properties of the **whole current residual**. Call the common value $b(e;u,v)$.

Project $E$ onto $E_1$ along a complement and expand this projection of $M$ in a basis $e_1,\dots,e_t$ of $E_1$, with bilinear coefficients $m_\ell(y,x)$. The projected part of (8) on $H'$ is the sum, over $\ell$, of

$$
m_\ell(y,x_1)b(e_\ell;x_2,x_3)+m_\ell(y,x_2)b(e_\ell;x_1,x_3)+m_\ell(y,x_3)b(e_\ell;x_1,x_2). \tag{9}
$$

Each summand (9) vanishes on repetition of any two input slots: one term is zero and the other two cancel. Subtracting preserves alternation, and the remaining expression uses the complementary projection of $M$, of auxiliary dimension $\dim E-t$. Iterate. Previously obtained terms are simply restricted further. On a final space $K$ the input codimension is at most $p+s$ and there are at most $s$ products (9).

### 6.4. Integrating and pinning on a true coset

Choose a coset $w+K$ where $A$ has relative density at least $2^{-a}$. The top derivative is unchanged by translation. For each surviving term write $m_\ell(y,u)=y(L_\ell(u))$ for a linear map $L_\ell:K\to U/D$, using the dual-basis identification. If $B_\ell$ denotes its alternating bilinear form, choose coordinates in a basis $v_i$ of $K$ and put

$$
Q_\ell(u)=\sum_{i<j} B_\ell(v_i,v_j)u_i u_j.
$$

The second difference of $Q_\ell$ is $B_\ell$ by symmetry and zero diagonal. The third difference of $Q_\ell L_\ell$ is precisely (9) after evaluation by $y$: the three terms assign one direction to the linear factor and the other two to the quadratic. Equivalently expand each product of three coordinates; repeated indices reduce degree and contribute zero, and the six permutations for distinct indices give exactly these three pairings. No factorial is inverted. Consequently for $t\le s$ the quotient map on the coset is

$$
F(w+u)\bmod D=R(u)+\sum_{\ell=1}^t Q_\ell(u)L_\ell(u),\qquad \deg R\le2.
$$

Select a tuple $c\in\mathbb F_2^t$ of pinned $Q$ values retaining a subset $A'$ of the translated true points of relative density at least $2^{-a-t}$ in $K$ (there are at most $2^t$ tuples). Put all equations

$$
Q_\ell(u)=c_\ell\quad(1\le\ell\le t),\qquad R(u)+\sum_\ell c_\ell L_\ell(u)=0
$$

in **one** quadratic system. Its zero set contains $A'$; the quadratic argument with this prescribed subset gives a certificate of degree at most $9(a+t)$ meeting $A'$. It already enforces all pins, so they cost no additional indicator degree. On its support $F(w+u)\in D$. Multiply by the zero tests for a linear projection of $F(w+u)$ onto $D$, costing at most $3q$ and preserving the marked hit. Lift off the coset as in Section 5.3. The degree is at most

$$
p+s+9(a+t)+3q\le9a+10r.
$$

This proves Theorem 3. In particular the discarded output directions are restored as actual cubic equations, not assumed to vanish on a coset chosen for the quotient alone.

## 7. Lower bounds and the cost of fixing the coordinates

The dependence on $a$ is optimal in order even for affine systems. The dependence on $d$ is not known to be optimal. For an illustrative separation of fixed repair from distance, take $d$ disjoint blocks of $d$ bits each and impose even parity of their all-ones indicators. Its density is $\alpha_d=(1+(1-2^{1-d})^d)/2$, by multiplying the means of the independent parity signs. Fewer than $d$ repair coordinates leave a block untouched and no block fully repairable. Force one untouched block to all ones and force every other block inactive by an untouched zero. This assignment has no extension. Conversely one may repair all $d$ bits of one block, and the equation indicator has degree at most $d$. The covering radius is only one: for a parity violation, switch off an active block. Disjoint repetitions multiply densities and add the required fixed repair sizes (restrict a putative repair set to each block system). Thus the repair and certificate coefficients must be at least $d/\log_2(1/\alpha_d)$, in particular $4/\log_2(8192/6497)$ for quartics. This grows as $(\log_e2)2^d$ as $d\to\infty$.

The gap in the dependence on $d$ is therefore between an exponential lower bound and the $2^{d^2/2+O(d\log d)}$ upper bound of Appendix A. Can one take $K_d=2^{O(d)}$? The arguments here are existential. They give neither an efficient procedure to find the coordinates nor a small circuit that supplies their values.

## 8. Formalization over the binary field

All declarations below are in namespace `Repair`. Over `ZMod 2`, `degree_iff_polynomial` identifies the recursive difference condition `Deg` with representability by a polynomial of the stated total degree. `Dense S a` means $|V|\le 2^a|S|$, using real unnormalized counts. `Repairs` expresses exactly (1) with a real cardinality bound. In particular the quantifier for $I$ precedes the one for $x$.

| File | Principal checked content |
| --- | --- |
| [RepairCoordinates.lean](RepairCoordinates.lean) | Degree calculus, `zero_test`, `repairs_of_deg`, the subspace inequality `rank_pair` and iteration `common_zero`. |
| [HeavyFibers.lean](HeavyFibers.lean) | `heavy_card`, `good_shift`, `separate_outputs`, including the halving argument. |
| [RepairCube.lean](RepairCube.lean) | `support_lower` for vector values, `expansion_bound`, `cube_values` with the strict exception threshold (2). |
| [RepairGeneral.lean](RepairGeneral.lean) | `all_cert` with a marked set, `budget_bound` for (3), and `all_repairs` for integer exponents. |
| [LinearRepair.lean](LinearRepair.lean) | `real_cert` and `fixed_repair`: the real version of Theorem 1 without an additive constant. |
| [PolynomialShattering.lean](PolynomialShattering.lean) | For an arbitrary list of multivariate polynomials over $\mathbb F_2$, `polynomial_shattering` and `quadratic_shattering` produce shattered coordinates directly from total degree and zero-set cardinality. The marked certificate is `marked_polynomial`. |
| [RepairQuadratic.lean](RepairQuadratic.lean) | The collision and compression bounds, coset and linear-fiber counts, and the quadratic certificate with coefficient 9. |
| [MarkedQuadratic.lean](MarkedQuadratic.lean) | `marked_quadratic_polynomial` proves the marked-set conclusion of Section 5.3: a polynomial of degree at most $9a$ that is nonzero somewhere on the prescribed subset and vanishes off the common zero set. |

Thus cubic and quartic linear bounds follow by specializing the checked all-degree theorem, with **no** assumed partition-rank inequality. The proof of the rank-sensitive bound $9a+10r$ in Section 6 instead uses a tensor decomposition.

To check the six modules, run the following commands from the directory containing this paper. The two build targets include their four local dependencies.

```sh
lake exe cache get
lake build +PolynomialShattering
```

## Appendix A. Weighted interpolation and uniform finite-field constants

Over a general finite field we replace Lemma 7 by weighted collisions and restriction spaces on the output list.

**Theorem A.1.** On $\mathbb F_q^n$ let $F$ have coordinate polynomials of total degree at most $d\ge1$ and values in a finite-dimensional $\mathbb F_q$-space. If $A\subseteq F^{-1}(0)$ has density at least $q^{-a}$, a scalar certificate meeting $A$ exists of degree at most $(q-1)C_d a$, where

$$
C_1=1,\qquad C_d=2\left(1+\frac{d}{\log_2(1+2^{-d})}\right)C_{d-1}\quad(d\ge2). \tag{10}
$$

Consequently a repair set of size at most $(q-1)C_da$ exists. In the binary case one can restart the recurrence at $C_2=9$ using Section 5. The constants in (10) have $\log_2 C_d=d^2/2+O(d\log d)$ since $\log_2(1+2^{-d})$ is comparable to $2^{-d}$.

### A.1. Two elementary facts about polynomial functions

Represent functions using individual degrees at most $q-1$ by reduction modulo $X_i^q-X_i$. Uniqueness follows by the univariate root bound and induction on the number of variables. Coordinate delta functions are products of $1-(X_i-u_i)^{q-1}$ and span all functions. A maximal-total-degree monomial again survives every assignment outside its variable set: another monomial that could contribute would have to agree in each retained exponent and have a positive exponent elsewhere. This proves the repair implication.

For a nonzero polynomial function of degree $m$ the nonzero fraction is at least $q^{-m/(q-1)}$. Write it in one variable with leading exponent $r\le q-1$. Its leading coefficient has degree at most $m-r$ and is nonzero. For inputs where that coefficient survives, at least $1-r/q$ of the last coordinates work. Concavity of $\log(1-r/q)$ between $0$ and $q-1$ gives $1-r/q\ge q^{-r/(q-1)}$; induction proves the assertion. Ordinary finite differences lower total degree by at least one, including when the characteristic divides the degree. We need no converse over general fields.

### A.2. Weighted choice of a derivative

For $d=1$ the zero set is an affine subspace of codimension at most $a$. Multiply one indicator $1-\ell^{q-1}$ for each independent affine equation. Suppose $d\ge2$ and write $C=C_{d-1}$. For each attained value $s$ let $q_s=\mu(F=s)>0$. Set

$$
\alpha_h=\Pr_x[x,x+h\in A],\quad
R_h=\mathbb E_x\frac{\mathbf 1_{F(x+h)=F(x)}}{q_{F(x)}},\quad
\lambda=\log_q\left(\sum_{j=0}^{q-1} q^{-dj/(q-1)}\right),\quad
\kappa=C(1+\lambda/d).
$$

Then $\mathbb E_h R_h=1$ by conditioning on $x$, and $\mathbb E_h\alpha_h\ge q^{-2a}$. Since $\kappa\ge1$, convexity gives $q^{2a\kappa}\mathbb E\alpha_h^\kappa\ge1$. Some $h$ has $\alpha_h>0$ and $R_h\le q^{2a\kappa}\alpha_h^\kappa$; otherwise summing the strict reverse inequality on the nonempty set of positive overlaps contradicts $\mathbb E R_h=1$.

Put $a'=-\log_q\alpha_h$. By induction there is a polynomial $W$ of degree $L\le(q-1)C a'$ supported on the derivative zeros and meeting $A\cap(A-h)$. Let $S=F(\operatorname{supp}W)$ and list its elements $s_1,\ldots,s_N$ in decreasing order of positive masses $p_i=\mu(W\ne0,F=s_i)$. Zero is in $S$. Since $p_j\ge p_i$ when $j\le i$, and $\sum_iq_{s_i}\le1$, Cauchy–Schwarz gives

$$
\sum_i i p_i\le\left(\sum_i\sqrt{p_i}\right)^2
\le\sum_i p_i/q_{s_i}\le R_h\le q^{\kappa(2a-a')}. \tag{11}
$$

The third inequality uses that every point in the support is a collision. The weights $q_{s_i}$ are global fiber masses, not the $p_i$ themselves.

### A.3. A lower bound from the output restriction space

Order ordinary monomials in coordinates on the output space by increasing total degree with lexicographic tie-breaking. Greedily select the restrictions to $S$ that increase the linear span. They form a basis of the functions on $S$ by the delta-function construction. They are closed under divisors: if a monomial is in the span of earlier ones on $S$, multiply that identity by any monomial; the order is preserved under multiplication. In particular no selected monomial contains an exponent $\ge q$, by $X_i^q=X_i$.

Choose a selected monomial of maximum degree $t$ with exponents $r_i$, $\sum r_i=t$. For $0\le j\le t$ let $N_j$ be its number of divisors of degree at most $j$, with $N_{-1}=0$. The space of restrictions of degree at most $j$ has dimension at least $N_j$, so there is a degree-at-most-$j$ polynomial $H_j$ nonzero on $S$ and zero on its first $N_j-1$ listed values. The function $W\cdot H_j(F)$ is nonzero by the definition of $S$ and has degree at most $L+dj$. The minimum-distance bound gives

$$
\sum_{i\ge N_j}p_i\ge q^{-(L+dj)/(q-1)}.
$$

Multiply by $N_j-N_{j-1}$ and sum. The coefficient of $p_i$ is at most $i$ by telescoping. Writing $z=q^{-d/(q-1)}$, the divisor generating function yields

$$
\sum_i i p_i\ge q^{-L/(q-1)}\prod_i(1+z+\cdots+z^{r_i})
\ge q^{(\lambda t-L)/(q-1)}. \tag{12}
$$

For the last inequality, $r\mapsto\log((1-z^{r+1})/(1-z))$ is concave on $[0,q-1]$ (differentiate twice), so it lies above its chord. Combining (11)–(12) gives $\lambda t/(q-1)\le C a'+\kappa(2a-a')$. Interpolate the indicator of zero on $S$ in the selected basis, of degree at most $t$. Composing it with $F$ and multiplying by $W$ preserves the marked hit and gives a certificate of normalized degree at most

$$
\frac{L+dt}{q-1}\le C a'+\frac d\lambda\big(Ca'+\kappa(2a-a')\big)
=2C(1+d/\lambda)a. \tag{13}
$$

The particular choice of $\kappa$ cancels the new density exponent exactly. For $q=2$ this already proves (10).

### A.4. The worst alphabet in this estimate is binary

We finally check $\lambda\ge\log_2(1+2^{-d})$ for every integer $q\ge2$. Put $u=\ln q/(q-1)$, $v=qu$, let $X$ be uniform on $[u,v]$, and put $Z=1/X$. Since $v-u=\ln q$ and $v/u=q$, we have $\mathbb EZ=1$. Integrating the derivative of $\ln(1-e^{-dx})$ gives

$$
\lambda=\mathbb E f(Z),\qquad f(z)=\frac{d}{e^{d/z}-1}.
$$

For $w=d/z>0$ the second derivative of $f$ has the sign of $(w-2)e^w+w+2$. This expression and its first derivative vanish at zero and its second derivative is $we^w\ge0$, so $f$ is convex. As $q$ increases, $u$ decreases and $v$ increases, by $1-1/q<\ln q<q-1$. The density of $Z$ is $1/(z^2\ln q)$ on $[1/v,1/u]$. Hence the larger alphabet has smaller density throughout the old support and adds mass only outside it. Subtract from $f$ the line through its values at the two old endpoints. The remainder is nonpositive on the old interval and nonnegative outside; its expectation can only increase. The subtracted affine function has unchanged expectation because both distributions have mean one. Thus $\lambda$ is nondecreasing in $q$, completing (10) and the proof of Theorem A.1.

## References

[CF25] Fan Chang and Yijia Fang. [VC-Dimension vs Degree: An uncertainty principle for Boolean functions](https://arxiv.org/abs/2510.13705v3). arXiv:2510.13705, 2025, revised 2026.

[CT14] Gil Cohen and Avishay Tal. [Two structural results for low degree polynomials and applications](https://arxiv.org/abs/1404.0654). arXiv:1404.0654, 2014.

[CY26] Qiyuan Chen and Ke Ye. [Partition rank is linearly equivalent to analytic rank over finite fields](https://arxiv.org/abs/2611.30721v2). arXiv:2611.30721, 2026.

[GK23] W. T. Gowers and Thomas Karam. [Low-complexity approximations for sets defined by generalizations of affine conditions](https://arxiv.org/abs/2306.00747). arXiv:2306.00747, 2023.

[Lam24] Amichai Lampert. [Slice rank and analytic rank for trilinear forms](https://arxiv.org/abs/2404.19704). arXiv:2404.19704, 2024.

[Mil25] Luka Milićević. [Low-codimensional subvarieties inside dense multilinear varieties](https://arxiv.org/abs/2512.14529). arXiv:2512.14529, 2025.

[MZ22] Guy Moshkovitz and Daniel G. Zhu. [Quasi-linear relation between partition and analytic rank](https://arxiv.org/abs/2211.05780). arXiv:2211.05780, 2022.

[MZ26] Guy Moshkovitz and Daniel G. Zhu. [Schur complements for tensors and multilinear commutative rank](https://arxiv.org/abs/2603.11038). arXiv:2603.11038, 2026.

[Sau72] Norbert Sauer. [On the density of families of sets](https://doi.org/10.1016/0097-3165(72)90019-2). Journal of Combinatorial Theory, Series A 13 (1972), 145–147.

[She72] Saharon Shelah. [A combinatorial problem; stability and order for models and theories in infinitary languages](https://doi.org/10.2140/pjm.1972.41.247). Pacific Journal of Mathematics 41 (1972), 247–261.

## Reproduction

Run `tectonic main.tex` in this directory to produce `main.pdf`. The distributed copy is [paper.pdf](paper.pdf). With Lean installed through Elan, run `lake exe cache get` and then `lake build` here to check the accompanying proofs.
