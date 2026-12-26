#let author = "Daniel Berlin"
#let title = "A Five-Query Smooth Determinant PCP Without Composition"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.0in, y: 0.9in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 2): set text(size: 12pt)

#let FF = $bb(F)$
#let Sym = math.op("Sym")
#let diag = math.op("diag")
#let spn = math.op("span")
#let rank = math.op("rank")
#let Maj = math.op("Maj")
#let poly = math.op("poly")
#let Vt = $tilde(V)$
#let Xt = $tilde(X)$
#let ut = $tilde(u)$
#let HV = $H_V$
#let HVt = $H_tilde(V)$
#let cS = $cal(S)$
#let cJ = $cal(J)$
#let cC = $cal(C)$
#let PhiA = $Phi_A$

#align(center)[#text(size: 17pt, weight: "bold", hyphenate: false)[A Five-Query Smooth Determinant PCP Without Composition]

#author \ 26 December 2026]

*Abstract.* Recent work \[1\] constructed a smooth determinant-based Probabilistically Checkable Proof (PCP) for Boolean circuits *without* proof composition or gap amplification, achieving constant query complexity with proof degree $<= 10$ ($<= 9$ at fixed $v$), field size $|FF| = ell^2 = 4^j$ ($j >= 23$), soundness rejection gap $gamma = 2^(-52)$, and polynomial proof length with bit-exponent $log_2 |X| \/ s approx 2^(77.11)$. The primary bottleneck in \[1\] was working in an uncoupled product of symmetric matrix spaces where directions have rank $3$, inflating the degree of every minor to $<= 3$ and the Nullstellensatz quotient degree to $<= 9$. We eliminate this bottleneck by lifting the matrix space to the *coupled symmetric block space* $Vt = Sym_3(FF) times.o V subset.eq Sym_(3s)(FF)$ equipped with *rank-1* coupled directions $h = ut ut^top$, where $ut = (c_1 u_a, c_2 u_a, c_3 u_a)^top$ ($a in [N]$, $c_1, c_2, c_3 in FF$). Over characteristic $2$, the Frobenius squaring map $c_b |-> c_b^2$ is a bijection on $FF$, so each diagonal block marginal $h_(b b) = c_b^2 u_a u_a^top$ is *exact uniform* in $HV$; simultaneously, $HVt$ is $(5\/ell)$-evading for all $ell >= 8$. By the Matrix Determinant Lemma, every minor (principal and non-principal) has degree $<= 1$ along $HVt$. Combined with a tighter *Disjoint-Pair Nullstellensatz* showing that $D_I D_(J') - D_(I union J') in cJ_2$ (rather than $cJ_3$), the circuit polynomial decomposes as $PhiA = chevron.l Z, G chevron.r$ with $G in cJ_3$ of degree $<= 3$ along $HVt$. This yields a *5-query* smooth determinant PCP without composition or gap amplification over $|FF| = ell^2 = 4^j$ ($j >= 19$), with proof degree $<= 4$ ($<= 3$ at fixed $v$), simultaneous soundness rejection gap $gamma = 2^(-43)$ ($512 times$ larger than \[1\]), ambient dimension reduced $2048 times$ (from $4096 times$ smaller $ell^3$ offset by the $2 times$ factor of $dim Sym_3(FF) = 6$ vs. $3$), and proof-length bit-exponent $log_2 |Xt| \/ s$ reduced by $(23\/38) dot 4096 approx 2479 times$ (from $approx 2^(77.11)$ to $approx 2^(65.83)$). A direct point-vs-constraint table yields a *2-query projection* determinant PCP without composition with rejection gap $gamma\/5 = 2^(-43)\/5$. We also analyze the structural barriers blocking degree $< 2$ for $G$ and $n poly(log n)$ length in this framework, and report a partial Lean 4.36 formalization (`DeterminantPcpFiveQuery.lean`, 21 machine-checked theorems, standard axioms only).

= Introduction and main results

The PCP Theorem \[2, 3\] is a cornerstone of computational complexity, establishing that every language in $sans("NP")$ admits polynomial-length proofs verifiable by a probabilistic verifier making $O(1)$ queries with constant soundness error. Classical constructions achieve $O(1)$ queries either by *proof composition* \[2, 3, 4\]—recursively replacing a verifier's local checks by inner PCPs—or by *gap amplification* \[5\]. Constructing a constant-query PCP *directly* in a single algebraic layer, without composition or gap amplification, remained elusive until the determinant-based construction of \[1\], which encodes circuit satisfiability into principal minors of symmetric matrices over an evading subspace built from Garcia–Stichtenoth algebraic-geometry codes \[6\].

In \[1\], evaluating cubic circuit constraints over three copies of a matrix space $V subset.eq Sym_s (FF)$ required perturbing all three blocks independently, yielding rank-$3$ directions in $V^3$. Along a rank-$3$ line, a determinant has degree up to $3$, which cascaded through the Combinatorial Nullstellensatz into quotient polynomials $G$ of degree $<= 9$, proof degree $<= 10$ ($<= 9$ at fixed $v$), an 11-query (fixed-$v$) / 12-query (full-space) low-degree test, line parameter $ell = 2^23$ ($|FF| = 2^46$), soundness rejection gap $gamma = 2^(-52)$, and proof-length bit-exponent $log_2 |X| \/ s approx 2^(77.11)$.

In this paper, we show that coupling the three blocks into a single $3s times 3s$ symmetric matrix space $Vt = Sym_3(FF) times.o V subset.eq Sym_(3s)(FF)$ with *rank-1* directions collapses every minor back to degree $<= 1$ while preserving exact uniform diagonal block marginals via the characteristic-$2$ Frobenius bijection. Coupled with a sharper disjoint-pair Nullstellensatz ideal bound ($cJ_2$ rather than $cJ_3$), we obtain a *5-query* smooth determinant PCP without composition, improving the soundness gap by $512 times$, the ambient dimension by $2048 times$, and the proof-length bit-exponent by $(23\/38) dot 4096 approx 2479 times$.

== Statement of main results

Throughout, let $FF = FF_q$ be a finite field of characteristic $2$ with $q = ell^2 = 4^j$ ($j >= 19$, so $ell = 2^j >= 2^19$ and $q >= 2^38$). For a vector space $X$ over $FF$ and a multiset $H subset.eq X$ of directions, a function $f : X -> FF^m$ has *degree $<= d$ along $H$* if for every $x in X$ and $h in H$, the univariate map $t |-> f(x + t h)$ agrees with a polynomial in $FF[t]^m$ of degree $<= d$. We say $H$ is *$epsilon$-evading* if for every nonzero linear functional $beta : X -> FF$, $Pr_(h tilde.op H)[beta(h) = 0] <= epsilon$.

*Theorem 1 (5-Query Smooth Determinant PCP Without Composition).* _Let $FF = FF_q$ have size $q = ell^2 = 4^j$ with $j >= 19$, and set $gamma := 2^(-43)$. There is a deterministic polynomial-time algorithm mapping any Boolean circuit $C$ of size $N$ (with $s := ceil(log_2(N + 2)) + 2$) to an $FF$-vector space $Xt = Vt times FF^R$ of polynomial size (with $dim Vt <= 6 ell^3 s$, $R = dim Vt <= 6 ell^3 s$, ambient dimension $dim Xt <= 12 ell^3 s$ reduced $2048 times$ from \[1\], and proof-length bit-exponent $log_2 |Xt| <= 12 ell^3 s log_2 q = O(ell^3 s log ell)$, reduced by $(23\/38) dot 4096 approx 2479 times$ from $approx 2^(77.11) s$ in \[1\] to $approx 2^(65.83) s$), a $(5\/ell)$-evading multiset $HVt subset.eq Vt$ of rank-1 symmetric matrices, and a single combined multiset $cS$ of 5-query degree-$<= 2$ constraints on $f : Xt -> FF^4$ (sampled using $O(log |Xt|) = O(ell^3 s log ell)$ random bits) such that:_
1. _(Smoothness, matching \[1, Definition 1.1\].) For a uniformly random constraint $(x_1, dots, x_5, P) in cS$, each of the 5 query positions $x_1, dots, x_5$ is marginally uniformly distributed in $Xt$._
2. _(Completeness.) If $C$ is satisfiable, then there exists a proof $f : Xt -> FF^4$ of degree $<= 4$ along $HVt times FF^R$ (and degree $<= 1$ on $f_1, f_2, f_3$ and $<= 3$ on $f_4$ along $HVt times {0}$) that satisfies every constraint in $cS$._
3. _(Simultaneous Soundness.) If $C$ is unsatisfiable, then for every proof $f : Xt -> FF^4$, at least $gamma |cS| = 2^(-43) |cS|$ constraints in $cS$ are violated._
_The construction uses zero proof composition and zero gap amplification._

Applying the standard point-vs-constraint projection to Theorem 1 immediately yields a 2-query projection PCP with no composition and an exact factor-5 soundness loss.

*Corollary 2 (2-Query Projection Determinant PCP Without Composition).* _Under the same parameters ($q = 4^j$, $j >= 19$), there is a deterministic polynomial-time reduction from any Boolean circuit $C$ to a 2-query projection PCP over $Xt$ (point table $f : Xt -> FF^4$ and constraint/line table $L$ assigning to each $c = (x_1, dots, x_5, P) in cS$ an accepting tuple $L(c) in P^(-1)(1) subset.eq (FF^4)^5$) with zero composition and zero gap amplification, such that:_
1. _the point query is uniformly distributed in $Xt$ and the verifier checks a single projection constraint $pi_(c, i)(L(c)) = f(x_i)$ (where $pi_(c, i)(a_1, dots, a_5) := a_i$ on $P^(-1)(1)$);_
2. _if $C$ is satisfiable, some $(f, L)$ is accepted with probability $1$;_
3. _if $C$ is unsatisfiable, every $(f, L)$ is rejected with probability at least $gamma \/ 5 = 2^(-43) \/ 5$._

Table 1 compares our parameters against the baseline determinant PCP of \[1\].

#align(center)[
#set text(size: 9pt)
#set par(justify: false)
#table(
  columns: (1.55in, 1.85in, 1.85in, 1.05in),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Parameter*], [*Baseline \[1\]*], [*This work (Theorem 1)*], [*Gain*],
  [Ambient matrix space], [$V^3$ (rank-$3$ directions)], [$Vt = Sym_3(FF) times.o V$ (rank-$1$)], [Rank $3 -> 1$],
  [Quotient degree $deg(G)$], [$<= 9$], [$<= 3$], [$3 times$ lower],
  [Proof degree ($H times FF^R$ / fixed $v$)], [$<= 10$ / $<= 9$], [$<= 4$ / $<= 3$], [$2.5 times$ / $3 times$],
  [Query complexity], [$11$ (fixed-$v$ LDT) / $12$ (full-space)], [*$5$* (Thm. 1) / *$2$* (Cor. 2)], [5-query smooth],
  [Line parameter $ell = 2^j$], [$j >= 23$ ($ell >= 2^23$)], [$j >= 19$ ($ell >= 2^19$)], [$16 times$ smaller],
  [Soundness gap $gamma$], [$2^(-52)$], [$2^(-43)$], [*$512 times$ larger*],
  [Ambient dimension $dim Xt \/ s$], [$<= 6 dot 2^69$], [$<= 12 dot 2^57$], [*$2048 times$ smaller*],
  [Bit-exponent $log_2 |Xt| \/ s$], [$approx 2^(77.11)$], [$approx 2^(65.83)$], [*$approx 2479 times$ smaller*],
)
]

= Coupled symmetric block space and rank-1 evading directions

== Base rank-1 evading space $V$ and coupled space $Vt$

We begin with the base symmetric matrix space $V subset.eq Sym_s (FF)$ from \[1, Section 3\], built from the Garcia–Stichtenoth algebraic-geometry code tower \[6\] over $FF = FF_q$ ($q = ell^2 = 4^j$).

*Fact 1 (Base evading space \[1, Section 3, Base Evading Space Lemma\]).* _For every $s >= 1$ and $q = ell^2 = 4^j$ ($ell >= 8$), there is a deterministic polynomial-time algorithm producing a list of $N = poly(ell, s)$ vectors $u_1, dots, u_N in FF^s$ such that the subspace $V := C_V + spn{u_a u_a^top : a in [N]} subset.eq Sym_s (FF)$ (where $C_V = {diag(x) : x in FF^s}$ is the space of $s times s$ diagonal matrices) satisfies:_
1. $dim V <= ell^3 s$;
2. _for every nonzero linear functional $beta : V -> FF$,_
   $ Pr_(a tilde.op [N]) [beta(u_a u_a^top) = 0] <= 4 / (ell - 1). $

Let $HV := {c u_a u_a^top : a in [N], c in FF}$ be the multiset of scaled rank-1 directions in $V$ (with uniform distribution given by independent uniform $a in [N]$ and $c in FF$). Notice that for any nonzero $beta : V -> FF$, $Pr_(h tilde.op HV)[beta(h) = 0] <= 4\/(ell - 1) + 1\/q$.

*Definition 1 (Coupled symmetric block space $Vt$ and rank-1 directions $HVt$).* Define the *coupled symmetric block space*
$ Vt := Sym_3(FF) times.o V subset.eq Sym_(3s)(FF), $
consisting of all $3s times 3s$ symmetric block matrices
$ M = mat(M_11, M_12, M_13; M_12, M_22, M_23; M_13, M_23, M_33), quad M_(b b') in V subset.eq Sym_s (FF) quad (1 <= b <= b' <= 3). $
Since $dim Sym_3(FF) = binom(4, 2) = 6$, we have $dim Vt = 6 dim V <= 6 ell^3 s$. Let $C_W := C_V^3 subset.eq Vt$ denote the $3s$-dimensional subspace of block-diagonal diagonal matrices $diag(x, y, z)$ ($x, y, z in FF^s$), so $M_(b b) in C_V$ and $M_(b b') = 0$ for $b != b'$.

Define the multiset $HVt subset.eq Vt$ of *coupled rank-1 directions* by sampling $a in [N]$ and $c_1, c_2, c_3 in FF$ independently and uniformly, forming the vector
$ ut := (c_1 u_a, c_2 u_a, c_3 u_a)^top in FF^(3s), $
and setting
$ h := ut ut^top = mat(c_1^2 u_a u_a^top, c_1 c_2 u_a u_a^top, c_1 c_3 u_a u_a^top; c_1 c_2 u_a u_a^top, c_2^2 u_a u_a^top, c_2 c_3 u_a u_a^top; c_1 c_3 u_a u_a^top, c_2 c_3 u_a u_a^top, c_3^2 u_a u_a^top) in Vt. $

== Rank-1 minor linearity, Frobenius marginals, and $(5\/ell)$-evadingness

Three elementary properties of $(Vt, HVt)$ drive the entire degree and query reduction.

*Lemma 1 (Rank-1 minor linearity).* _Every $h = ut ut^top in HVt$ is symmetric and has $rank(h) <= 1$ (every $2 times 2$ minor of $h$ vanishes). Consequently, for every $M in Vt$, every $h in HVt$, and any index subsets $I, J subset.eq [3s]$ with $|I| = |J|$ (principal or non-principal), the univariate function_
$ t |-> det((M + t h)_(I times J)) $
_is a polynomial in $FF[t]$ of degree $<= 1$._

_Proof._ Symmetry follows from $(ut ut^top)_(i j) = ut_i ut_j = ut_j ut_i$, and every $2 times 2$ minor vanishes since $(ut_(i_1) ut_(j_1))(ut_(i_2) ut_(j_2)) - (ut_(i_1) ut_(j_2))(ut_(i_2) ut_(j_1)) = 0$. Expanding $det((M + t h)_(I times J))$ by multilinearity in the rows, the coefficient of $t^k$ is a signed sum of $k times k$ minors of $h_(I times J)$ times complementary minors of $M_(I times J)$; since $rank(h) <= 1$, every $k times k$ minor of $h$ vanishes for $k >= 2$. #h(1fr) $square$

*Lemma 2 (Characteristic-2 Frobenius marginal bijection).* _Because $upright("char")(FF) = 2$ and $FF$ is finite, the squaring map $c |-> c^2$ is a bijection on $FF$. Consequently, when $h tilde.op HVt$ is sampled uniformly, each diagonal block marginal $h_(b b) = c_b^2 u_a u_a^top$ ($b in {1, 2, 3}$) is exact uniform in $HV$. Likewise, when $M tilde.op Vt$ is uniform, each diagonal block $M_(b b)$ is exact uniform in $V$._

_Proof._ For $a, b in FF$, $(a - b)^2 = a^2 - 2 a b + b^2 = a^2 - b^2$ since $2 = 0$ in $FF$. Thus $a^2 = b^2 ==> (a - b)^2 = 0 ==> a = b$, so $c |-> c^2$ is injective on the finite set $FF$, hence bijective. Since $c_b$ is uniform in $FF$ and independent of $a in [N]$, $c_b^2$ is uniform in $FF$ and independent of $a$, so $h_(b b) = c_b^2 u_a u_a^top$ has the exact uniform distribution on $HV$. The statement for $M_(b b)$ is immediate from $Vt = Sym_3(FF) times.o V$. #h(1fr) $square$

*Lemma 3 ($(5\/ell)$-evadingness of $HVt$).* _For every $ell >= 8$ and every nonzero linear functional $beta : Vt -> FF$,_
$ Pr_(h tilde.op HVt)[beta(h) = 0] <= 4 / (ell - 1) + 2 / ell^2 <= 5 / ell. $

_Proof._ Write $beta(M) = sum_(1 <= b <= b' <= 3) beta_(b, b')(M_(b b'))$, where each $beta_(b, b') : V -> FF$ is a linear functional on $V$. Since $beta != 0$, there exists at least one pair $(b_0, b'_0)$ with $1 <= b_0 <= b'_0 <= 3$ such that $beta_(b_0, b'_0) != 0$. Evaluating $beta$ on $h = ut ut^top$ gives
$ beta(h) = sum_(1 <= b <= b' <= 3) c_b c_(b') dot beta_(b, b')(u_a u_a^top), $
a homogeneous degree-$2$ polynomial in $(c_1, c_2, c_3) in FF^3$. Crucially, the $6$ quadratic monomials ${c_b c_(b') : 1 <= b <= b' <= 3}$ are linearly independent in $FF[c_1, c_2, c_3]$ (even in characteristic $2$, the monomials $c_1^2, c_2^2, c_3^2, c_1 c_2, c_1 c_3, c_2 c_3$ are distinct). By Fact 1,
$ Pr_(a tilde.op [N])[beta_(b_0, b'_0)(u_a u_a^top) = 0] <= 4 / (ell - 1). $
Conditioned on any $a in [N]$ with $beta_(b_0, b'_0)(u_a u_a^top) != 0$, the polynomial $P_a (c_1, c_2, c_3) := beta(h)$ is a nonzero polynomial of total degree $2$ over $FF$ ($|FF| = q = ell^2$). By the Schwartz–Zippel lemma, $Pr_(c_1, c_2, c_3 tilde.op FF)[P_a (c_1, c_2, c_3) = 0] <= 2\/q = 2\/ell^2$. By a union bound,
$ Pr_(h tilde.op HVt)[beta(h) = 0] <= 4 / (ell - 1) + 2 / ell^2. $
Finally, for all $ell >= 8$,
$ 5 / ell - (4 / (ell - 1) + 2 / ell^2) = (ell (ell - 7) + 2) / (ell^2 (ell - 1)) >= 0. $ #h(1fr) $square$

= Disjoint-Pair Nullstellensatz and circuit arithmetization

== The vanishing ideal $Z(M)$ and degree-stratified sets $cJ_k$

Let $zeta_1, dots, zeta_(R') : Vt -> FF$ be a fixed basis for the annihilator $C_W^perp subset.eq Vt^*$ of $C_W = C_V^3$ in $Vt$, where $R' = dim Vt - 3s$. Every off-diagonal entry $M_(i, i')$ ($i != i' in [3s]$) vanishes identically on $C_W$, and therefore lies in $spn(zeta_1, dots, zeta_(R'))$. Define the constraint vector $Z : Vt -> FF^R$ of length $R := R' + 3s = dim Vt <= 6 ell^3 s$ by
$ Z(M) := (zeta_1(M), dots, zeta_(R')(M), M_(1,1)(M_(1,1) - 1), dots, M_(3s, 3s)(M_(3s, 3s) - 1)). $
Observe that:
1. $Z(M) = 0$ if and only if $M = diag(x, y, z)$ with $x, y, z in {0, 1}^s$;
2. along every $h in HVt$, each linear coordinate $zeta_r (M)$ has degree $<= 1$, and each Booleanity coordinate $M_(i i)(M_(i i) - 1)$ has degree $<= 2$.

For each integer $k >= 0$, define the set $cJ_k$ of polynomials $P : Vt -> FF$ expressible as
$ P(M) = chevron.l Z(M), G(M) chevron.r = sum_(r=1)^R Z_r (M) G_r (M) $
where every coordinate polynomial $G_r : Vt -> FF$ has degree $<= k$ along $HVt$. Clearly $cJ_k$ is an $FF$-vector space, $cJ_k subset.eq cJ_(k+1)$, and multiplying any $P in cJ_k$ by a polynomial $Q : Vt -> FF$ of degree $<= d$ along $HVt$ yields $Q P in cJ_(k+d)$.

For any $I subset.eq [3s]$, let $D_I (M) := det(M_(I times I))$ denote the $I$-principal minor of $M$ (with $D_emptyset (M) = 1$). By Lemma 1, every $D_I$ has degree $<= 1$ along $HVt$.

== Tighter Disjoint-Pair Nullstellensatz

The following lemma strengthens the vanishing-ideal decomposition of \[1, Vanishing-Ideal Lemma\] on the non-block-diagonal space $Vt$, keeping the disjoint-pair reduction in $cJ_2$ (rather than $cJ_3$) and the general triple-product reduction in $cJ_3$.

*Lemma 4 (Tighter Disjoint-Pair Nullstellensatz on $Vt$).*
1. _(Claim 1: Single-element cofactor reduction.) For every $L subset.eq [3s]$ and every $i in L$,_
   $ D_L - M_(i i) D_(L without {i}) in cJ_1. $
2. _(Disjoint-Pair Claim.) For all disjoint subsets $I, J' subset.eq [3s]$ ($I inter J' = emptyset$),_
   $ D_I D_(J') - D_(I union J') in cJ_2. $
3. _(Overlapping-Pair Claim.) For all subsets $L, U subset.eq [3s]$ (not necessarily disjoint),_
   $ D_L D_U - D_(L union U) in cJ_3. $
4. _(Triple-Product Claim.) For all $L subset.eq [3s]$ and all disjoint $J_1, J_2 subset.eq [3s]$ (in particular $J_1 = s + J$ and $J_2 = 2s + K$ for $J, K subset.eq [s]$),_
   $ D_L D_(J_1) D_(J_2) - D_(L union J_1 union J_2) in cJ_3. $

_Proof._
*(1)* Expanding $D_L (M) = det(M_(L times L))$ along row $i$ yields
$ D_L (M) - M_(i i) D_(L without {i})(M) = sum_(i' in L without {i}) plus.minus M_(i, i') det(M_((L without {i}) times (L without {i'}))). $
Each off-diagonal entry $M_(i, i')$ ($i' != i$) vanishes on $C_W$, hence lies in $spn(zeta_1, dots, zeta_(R'))$. Each cofactor $det(M_((L without {i}) times (L without {i'})))$ is a single non-principal minor of $M$, which by Lemma 1 still has degree $<= 1$ along $HVt$. Hence $D_L - M_(i i) D_(L without {i}) in cJ_1$.

*(2)* We induct on $|J'|$. When $J' = emptyset$, $D_I D_emptyset - D_I = 0 in cJ_2$. For the inductive step, pick $i in J'$ and set $J'' := J' without {i}$ (so $i in.not I$ and $I union {i}$ is disjoint from $J''$). Use the exact commutative-ring identity
$ D_I D_(J') - D_(I union {i}) D_(J'') = D_I (D_(J') - M_(i i) D_(J'')) + D_(J'') (M_(i i) D_I - D_(I union {i})). $
By Claim 1, both parenthesized differences lie in $cJ_1$. Since $D_I$ and $D_(J'')$ each have degree $<= 1$ along $HVt$ (Lemma 1), both products lie in $cJ_2$. Adding the induction hypothesis $D_(I union {i}) D_(J'') - D_(I union J') in cJ_2$ gives $D_I D_(J') - D_(I union J') in cJ_2$.

*(3)* We induct on $|L inter U|$. If $L inter U = emptyset$, then $D_L D_U - D_(L union U) in cJ_2 subset.eq cJ_3$ by (2). Otherwise, pick $i in L inter U$ and set $L' := L without {i}$, $U' := U without {i}$. Verify the exact identity
$ D_L D_U - D_L D_(U') = D_L (D_U - M_(i i) D_(U')) + M_(i i) D_(U') (D_L - M_(i i) D_(L')) + D_(L') D_(U') (M_(i i)^2 - M_(i i)) - D_(U') (D_L - M_(i i) D_(L')). $
Check the degree of every multiplier along $HVt$:
- $D_L$ has degree $<= 1$ and $D_U - M_(i i) D_(U') in cJ_1$, giving an element of $cJ_2 subset.eq cJ_3$;
- $M_(i i) D_(U')$ has degree $<= 2$ and $D_L - M_(i i) D_(L') in cJ_1$, giving an element of $cJ_3$;
- $D_(L') D_(U')$ has degree $<= 2$ and $M_(i i)^2 - M_(i i)$ is a Booleanity coordinate of $Z(M)$, giving an element of $cJ_2 subset.eq cJ_3$;
- $D_(U')$ has degree $<= 1$ and $D_L - M_(i i) D_(L') in cJ_1$, giving an element of $cJ_2 subset.eq cJ_3$.
Thus $D_L D_U - D_L D_(U') in cJ_3$. Since $|L inter U'| = |L inter U| - 1$ and $L union U' = L union U$, the induction hypothesis gives $D_L D_(U') - D_(L union U) in cJ_3$, hence $D_L D_U - D_(L union U) in cJ_3$.

*(4)* Let $U := J_1 union J_2$. Write
$ D_L D_(J_1) D_(J_2) - D_(L union U) = D_L (D_(J_1) D_(J_2) - D_U) + (D_L D_U - D_(L union U)). $
By (2), $D_(J_1) D_(J_2) - D_U in cJ_2$; multiplying by $D_L$ (degree $<= 1$ along $HVt$) places the first term in $cJ_3$. By (3), the second term also lies in $cJ_3$. #h(1fr) $square$

== Circuit arithmetization on $Vt$

Let $C$ be a Boolean circuit of size $N$ over the complete basis of fan-in-2 NAND gates with a designated output gate `out`. To encode fixed Boolean constants, we include two dedicated constant wires $c_1, c_0$ alongside the $N$ circuit gates/wires: $c_1$ is constrained to $w(c_1) = 1$ via $A_("out")$ below, and $c_0$ is realized as a standard NAND gate $c_0 = upright("NAND")(c_1, c_1)$ enforced by $A_("gate")$ (so $w(c_0) + 1 + w(c_1)^2 = 0 ==> w(c_0) = 0$). Choose $s := ceil(log_2(N + 2)) + 2$ so that all $N + 2$ wires are indexed by a subset of ${0, 1}^s$ and we reserve two tag bits so that the following three indicator sets in ${0, 1}^(3s)$ are pairwise disjoint:
- $A_("gate")(x, y, z) = 1$ iff gate $x$ is a NAND gate with inputs $y, z$ (including $c_0 = upright("NAND")(c_1, c_1)$, checking $w(x) + 1 + w(y) w(z) = 0$ in $upright("char")(FF) = 2$);
- $A_("bool")(x, y, z) = 1$ iff $(x, y, z) = (x, x, x)$ for a wire $x$ (checking $w(x) + w(x)^2 = 0$, i.e., $w(x) in {0, 1}$);
- $A_("out")(x, y, z) = 1$ on the two designated triples $("out", y_0, z_0)$ and $(c_1, y_0, z_0)$ distinct from all gate and Booleanity triples (checking $w("out") + 1 = 0$ and $w(c_1) + 1 = 0$, i.e., $w("out") = w(c_1) = 1$).

Each indicator $A_bullet : {0, 1}^(3s) -> {0, 1}$ has a unique multilinear extension $tilde(A)_bullet (x, y, z) = sum_(L subset.eq [3s]) a_(bullet, L) product_(i in L) u_i$ (where $u = (x, y, z)$), which lifts canonically to the determinant polynomial
$ hat(A)_bullet (M) := sum_(L subset.eq [3s]) a_(bullet, L) D_L (M) $
on $Vt$. Note that $hat(A)_bullet (M)$ is deterministically computable from $C$ in time $poly(N, ell)$ (each indicator has $O(N)$ nonzero points in ${0, 1}^(3s)$, and for each point $u in {0, 1}^(3s)$ the Lagrange indicator $product_(i : u_i = 1) x_i product_(i : u_i = 0) (1 - x_i)$ is simply a single shifted determinant $det(M_u)$ evaluated on $Vt$ in $O(s^3)$ time!), and by Lemma 1 each $hat(A)_bullet (M)$ has degree $<= 1$ along $HVt$.

Given any three scalar values $(y_1, y_2, y_3) in FF^3$ at $M in Vt$, define the degree-$<= 2$ circuit-check polynomial
$ PhiA(M; y_1, y_2, y_3) := hat(A)_("gate")(M)(y_1 + 1 + y_2 y_3) + hat(A)_("bool")(M)(y_1 + y_1 y_2) + hat(A)_("out")(M)(y_1 + 1). $

*Proposition 1 (Completeness and exactness of $PhiA$).*
1. _If $C$ is satisfiable with witness $w : {0, 1}^s -> {0, 1}$, let $g_w (X) := sum_(I subset.eq [s]) hat(w)_I D_I (X)$ be the determinant lift of $w$'s multilinear extension to $V$. Then $g_w$ has degree $<= 1$ along $HV$, and there exists $G : Vt -> FF^R$ of degree $<= 3$ along $HVt$ such that for all $M in Vt$,_
   $ PhiA(M; g_w (M_11), g_w (M_22), g_w (M_33)) = chevron.l Z(M), G(M) chevron.r. $
2. _Conversely, if there exist $g : V -> FF$ and $G : Vt -> FF^R$ such that $PhiA(M; g(M_11), g(M_22), g(M_33)) = chevron.l Z(M), G(M) chevron.r$ for all $M in Vt$, then $w(x) := g(diag(x))$ is a satisfying Boolean assignment to $C$._

_Proof._
*(1)* Expanding $PhiA(M; g_w (M_11), g_w (M_22), g_w (M_33))$ yields a linear combination of single minors $D_L (M)$, products $D_L (M) D_I (M)$ ($I subset.eq [s]$), and triple products $D_L (M) D_(s+J)(M) D_(2s+K)(M)$ (or $D_L (M) D_I (M) D_(s+J)(M)$ with $I$ and $s+J$ disjoint). By Lemma 4(3)–(4), every such product agrees modulo $cJ_3$ with the single principal minor of the union of its index sets. Hence $PhiA(M; g_w (M_11), g_w (M_22), g_w (M_33)) - P(M) in cJ_3$ for a linear combination $P(M) = sum_(T subset.eq [3s]) c_T D_T (M)$ of principal minors. Restricting to $M = diag(x, y, z)$ with $x, y, z in {0, 1}^s$, every element of $cJ_3$ vanishes (since $Z(diag(x, y, z)) = 0$), and $PhiA(diag(x, y, z); w(x), w(y), w(z)) = 0$ because $w$ satisfies all gates, Booleanity, and the output constraint. Thus the multilinear polynomial $sum_T c_T product_(i in T) u_i$ vanishes on all of ${0, 1}^(3s)$, forcing $c_T = 0$ for every $T$ and hence $P equiv 0$. Therefore $PhiA in cJ_3$, giving $G$ of degree $<= 3$ along $HVt$.

*(2)* Restricting $PhiA(M; g(M_11), g(M_22), g(M_33)) = chevron.l Z(M), G(M) chevron.r$ to $M = diag(x, y, z)$ ($x, y, z in {0, 1}^s$) gives $PhiA(diag(x, y, z); w(x), w(y), w(z)) = 0$ for all $x, y, z in {0, 1}^s$. Because the supports of $A_("gate"), A_("bool"), A_("out")$ are disjoint, $w(x) in {0, 1}$, every NAND gate holds, and $w("out") = 1$. #h(1fr) $square$

= The 5-query smooth verifier and all 8 constraint types

Set $Xt := Vt times FF^R$. A proof is a table $f : Xt -> FF^4$, written $f(M, v) = (f_1(M, v), f_2(M, v), f_3(M, v), f_4(M, v))$. For a satisfying assignment $w$ with $g_w$ and $G$ from Proposition 1, the *honest proof* is
$ f_b (M, v) := g_w (M_(b b)) quad (b in {1, 2, 3}), quad f_4(M, v) := chevron.l v, G(M) chevron.r. $
Along any line $(M, v) + t(h, u)$ in $HVt times FF^R$, $f_1, f_2, f_3$ have degree $<= 1$ in $t$, and $f_4(M + t h, v + t u) = chevron.l v + t u, G(M + t h) chevron.r$ has degree $<= 1 + 3 = 4$ in $t$; along $HVt times {0}$ (fixed $v$), $f_4$ has degree $<= 3$.

The combined constraint multiset $cS$ is the disjoint union of *8 equally weighted constraint types* (each having weight $1\/8$ in $cS$; any type making $k < 5$ active queries is padded with $5 - k$ independent uniform dummy queries in $Xt$ ignored by its predicate, so every constraint in $cS$ has 5 query positions):

1. *Type 1 — Degree-$<= 1$ LDT on $f_1$ (3 active queries, linear).* Sample uniform $(M, v) in Xt$, uniform $h in HVt$, and 3 distinct uniform $t_1, t_2, t_3 in FF$. Query $(M + t_i h, v)$ for $i = 1, 2, 3$ and check the unique degree-$<= 1$ linear interpolation identity $sum_(i=1)^3 lambda_i (t_1, t_2, t_3) f_1(M + t_i h, v) = 0$.
2. *Type 2 — Degree-$<= 3$ LDT on $f_4$ (5 active queries, linear).* Sample uniform $(M, v) in Xt$, uniform $h in HVt$, and 5 distinct uniform $t_1, dots, t_5 in FF$. Query $(M + t_i h, v)$ for $i = 1, dots, 5$ and check the unique degree-$<= 3$ linear interpolation identity $sum_(i=1)^5 mu_i (t_1, dots, t_5) f_4(M + t_i h, v) = 0$.
3. *Type 3 — Block-1 invariance of $f_1$ (2 active queries, linear).* Sample uniform $(M, v) in Xt$ and uniform $(M', v') in Xt$ conditioned on $M'_11 = M_11$ (resampling the other 5 blocks of $M'$ in $V$ and $v' in FF^R$ independently). Check $f_1(M, v) = f_1(M', v')$.
4. *Type 4 — Cross-block consistency of $f_2$ with $f_1$ (2 active queries, linear).* Sample uniform $(M, v) in Xt$ and uniform $(M', v') in Xt$ conditioned on $M'_11 = M_22$ (all other blocks and $v, v'$ independent). Check $f_2(M, v) = f_1(M', v')$.
5. *Type 5 — Cross-block consistency of $f_3$ with $f_1$ (2 active queries, linear).* Sample uniform $(M, v) in Xt$ and uniform $(M', v') in Xt$ conditioned on $M'_11 = M_33$ (all other blocks and $v, v'$ independent). Check $f_3(M, v) = f_1(M', v')$.
6. *Type 6 — Hadamard additivity of $f_4$ in $v$ (3 active queries, linear).* Sample uniform $M in Vt$ and independent uniform $v, v' in FF^R$. Query $(M, v), (M, v'), (M, v + v')$ and check $f_4(M, v) + f_4(M, v') = f_4(M, v + v')$.
7. *Type 7 — Hadamard $FF$-homogeneity of $f_4$ in $v$ (2 active queries, linear).* Sample uniform $M in Vt$, uniform $v in FF^R$, and uniform $alpha in FF^*$. Query $(M, v)$ and $(M, alpha v)$ and check $f_4(M, alpha v) = alpha f_4(M, v)$.
8. *Type 8 — Masked circuit-equation check (2 active queries, degree $<= 2$).* Sample uniform $M in Vt$ and uniform $v in FF^R$. Query $(M, v)$ and $(M, v + Z(M))$ and check
   $ PhiA(M; f_1(M, v), f_2(M, v), f_3(M, v)) = f_4(M, v + Z(M)) - f_4(M, v). $

*Verification of smoothness, randomness, and completeness.* In Types 1–2, $M$ is uniform in $Vt$ and independent of $(h, t_i)$, so $M + t_i h$ is uniform in $Vt$ and $(M + t_i h, v)$ is uniform in $Xt$. In Types 3–5, both $M_11, M_22, M_33$ are exact uniform in $V$ (Lemma 2), so coupling one block while resampling the remaining 5 blocks and $v'$ preserves the exact uniform marginal on $Xt$ for both queries. In Type 6, $v, v', v + v'$ are each uniform in $FF^R$. In Type 7, $alpha != 0$ implies $alpha v$ is uniform in $FF^R$. In Type 8, $v |-> v + Z(M)$ is a bijection on $FF^R$ for every $M$, so both $(M, v)$ and $(M, v + Z(M))$ are exact uniform in $Xt$. Each constraint type draws at most two elements of $Xt$ (plus at most one direction $h in HVt$ and five scalars in $FF$, plus dummy padding queries), so the verifier uses $O(log |Xt|) = O(ell^3 s log ell)$ random bits. Every constraint has degree $<= 2$ in the proof values, and the honest proof satisfies all 8 types identically.

= Simultaneous soundness analysis (proof of Theorem 1 and Corollary 2)

We invoke two standard algebraic tools from \[1\]: the low-degree test along an evading direction set, and the distance lemma for functions of bounded degree along a dense subset of evading directions.

*Fact 2 (Low-Degree Test along evading directions \[1, Low-Degree Test Theorem\]).* _Let $X$ be an $FF$-vector space ($|FF| = q$), $H subset.eq X$ be an $epsilon$-evading multiset, $d >= 1$, and $r > 0$ satisfy $r < 2^(-9)(d + 2)^(-3)$ and $epsilon < r$. If $F : X -> FF^m$ fails the $(d + 2)$-query degree-$<= d$ line test along $H$ with probability at most $r^2$, then there exist a function $tilde(F) : X -> FF^m$ and a subset $H' subset.eq H$ with $|H'| >= (1 - 14 r) |H|$ such that:_
1. $Pr_(x tilde.op X)[F(x) != tilde(F)(x)] <= 4 r$;
2. _for every $h in H'$, $tilde(F)$ has degree $<= d$ along $h$._

*Lemma 5 (Distance Lemma along dense evading subsets, cf. \[1, Distance Lemma\]).* _Let $H'' subset.eq HVt$ satisfy $|H''| >= |HVt|\/2$, where $HVt$ is $(5\/ell)$-evading with $ell >= 20$. If $Delta : Vt -> FF$ is not identically zero and has degree $<= D$ along every $h in H''$, then_
$ Pr_(M tilde.op Vt)[Delta(M) != 0] >= 1 - (2 D) / q. $

_Proof._ Let $S := {M in Vt : Delta(M) != 0}$ and $mu := |S|\/|Vt| > 0$. Consider the Cayley graph on $Vt$ with step distribution $t h$ ($h tilde.op H''$, $t tilde.op FF$ independent uniform). For any nontrivial additive character $chi_beta$ of $Vt$ ($beta in Vt^* without {0}$), its eigenvalue is
$ lambda_beta = EE_(h tilde.op H'', t tilde.op FF)[chi_beta(t h)] = Pr_(h tilde.op H'')[beta(h) = 0] <= frac(|HVt|, |H''|) Pr_(h tilde.op HVt)[beta(h) = 0] <= 2 dot 5 / ell = 10 / ell <= 1 / 2. $
By Parseval's identity on $Vt$,
$ Pr_(M tilde.op Vt, h tilde.op H'', t tilde.op FF)[M in S and M + t h in.not S] = mu - mu^2 - sum_(beta != 0) |hat(1)_S (beta)|^2 lambda_beta >= mu(1 - mu)(1 - 10 / ell) >= (1 / 2) mu(1 - mu). $
On the other hand, for every $M in S$ and $h in H''$, the univariate polynomial $t |-> Delta(M + t h)$ is nonzero of degree $<= D$, so it vanishes for at most $D$ values of $t in FF$. Thus $Pr[M in S and M + t h in.not S] <= mu dot D\/q$. Dividing by $mu > 0$ yields $(1\/2)(1 - mu) <= D\/q$, hence $mu >= 1 - 2D\/q$. #h(1fr) $square$

== Parameter budget and three-step soundness proof

Fix $d = 3$, $r := 2^(-16)$, $ell := 2^j >= 2^19$, $q := ell^2 >= 2^38$, $gamma := 2^(-43)$, and $gamma' := 8 gamma = 2^(-40)$. We verify all required parameter inequalities (each machine-checked in `DeterminantPcpFiveQuery.lean`):
- *LDT radius:* $r = 1\/65536 < 1\/64000 = 2^(-9)(3 + 2)^(-3)$ (and $r < 2^(-9)(1 + 2)^(-3) = 1\/13824$ for $d = 1$);
- *Evading bound:* $5\/ell <= 5 dot 2^(-19) < 2^(-16) = r$ (and $4\/(ell - 1) + 1\/q < 4\/(ell - 1) + 2\/ell^2 <= 5\/ell < r$ for $HV$);
- *Step-2 budget:* $(1608\/7) gamma' = (1 + 5 dot 40) gamma' \/ (7\/8) approx 229.71 gamma' <= 256 gamma' = 2^(-32) = r^2$;
- *Step-3 density and distance:* $1 - 56 r = 1 - 56\/65536 >= 1\/2$, $86 gamma' + 16 r < 1\/2$, and $10\/q <= 10 dot 2^(-38) < 1\/2$.

_Proof of Theorem 1 (Simultaneous Soundness)._ Suppose $f : Xt -> FF^4$ violates strictly fewer than $gamma |cS|$ constraints in $cS$. Because the 8 constraint types have equal weight $1\/8$, each type $k in {1, dots, 8}$ has rejection probability $<= gamma' = 8 gamma = 2^(-40)$.

*Step 1 (Decoding $g : V -> FF$ and $G : Vt -> FF^R$).*
For each $X in V$, define $g(X) := Maj_((M, v) : M_11 = X) f_1(M, v)$. For any finite distribution with maximum probability $p$, $1 - p <= 1 - sum p_i^2$, so Type 3 gives
$ Pr_((M, v) tilde.op Xt)[f_1(M, v) != g(M_11)] <= Pr_(M, M' : M_11 = M'_11; v, v')[f_1(M, v) != f_1(M', v')] <= gamma'. $
Combining with Types 4 and 5 by the triangle inequality yields
$ Pr_((M, v))[f_2(M, v) != g(M_22)] <= 2 gamma', quad Pr_((M, v))[f_3(M, v) != g(M_33)] <= 2 gamma'. $
Next, for each $M in Vt$, let $epsilon_6(M)$ and $epsilon_7(M)$ denote the conditional rejection probabilities of Types 6 and 7 at $M$, so $EE_M [epsilon_6(M)] <= gamma'$ and $EE_M [epsilon_7(M)] <= gamma'$. Call $M$ *BLR-good* if $epsilon_6(M) < 1\/16$ and $epsilon_7(M) < 1\/16$. By Markov's inequality, $Pr_M [M "not BLR-good"] <= 16 gamma' + 16 gamma' = 32 gamma'$. For every BLR-good $M$, by the Blum–Luby–Rubinfeld linearity theorem \[7\], the self-corrected function $tilde(f)_4(M, v) := Maj_(v')(f_4(M, v + v') - f_4(M, v'))$ is exact additive in $v$ and satisfies $Pr_v [f_4(M, v) != tilde(f)_4(M, v)] <= 2 epsilon_6(M)$. Moreover, averaging over independent uniform $alpha in FF^*$ and $v in FF^R$ gives
$ Pr_(alpha in FF^*, v in FF^R)[tilde(f)_4(M, alpha v) != alpha tilde(f)_4(M, v)] <= 4 epsilon_6(M) + epsilon_7(M) < 5 / 16. $
Let $S_("hom") := {alpha in FF^* : tilde(f)_4(M, alpha v) = alpha tilde(f)_4(M, v) " for all " v in FF^R}$. For each $alpha in.not S_("hom")$, the two distinct additive maps $v |-> tilde(f)_4(M, alpha v)$ and $v |-> alpha tilde(f)_4(M, v)$ agree on a proper additive subgroup of $FF^R$, so they disagree with probability $>= 1\/2$ over uniform $v in FF^R$. Hence
$ (1 / 2) Pr_(alpha in FF^*)[alpha in.not S_("hom")] <= Pr_(alpha, v)[tilde(f)_4(M, alpha v) != alpha tilde(f)_4(M, v)] <= 4 epsilon_6(M) + epsilon_7(M) < 5 / 16, $
which yields $|S_("hom")| > (3\/8)(q - 1)$ and $|S_("hom") union {0}| > (3\/8)(q - 1) + 1$. Since $tilde(f)_4(M, dot)$ is additive, $K := S_("hom") union {0}$ contains $0, 1$ and is closed under $+$ and $dot$ (and hence under inverses, as $K$ is a finite subring of the field $FF$), so $K$ is a subfield of $FF_q$. Every proper subfield of $FF_q$ has size $<= sqrt(q) < (3\/8)(q - 1) + 1$ (valid for all $q >= 9$; here $q >= 2^38$). Therefore $K = FF$ and $S_("hom") = FF^*$, so $tilde(f)_4(M, dot)$ is $FF$-linear and $tilde(f)_4(M, v) = chevron.l v, G(M) chevron.r$ for a unique $G(M) in FF^R$. Setting $G(M) := 0$ for non-BLR-good $M$, we obtain
$ Pr_((M, v) tilde.op Xt)[f_4(M, v) != chevron.l v, G(M) chevron.r] <= 32 gamma' + 2 gamma' = 34 gamma' <= 40 gamma'. $

*Step 2 (Low-degree tests for $g$ and $G$).*
By Type 1 and the union bound over its 3 uniform queries, $g(M_11)$ fails the degree-$<= 1$ test along $HVt$ with probability at most $gamma' + 3 gamma' = 4 gamma' <= r^2$. By Lemma 2, $(M_11, h_11)$ is exact uniform in $V times HV$, so $g : V -> FF$ fails the degree-$<= 1$ test along $HV$ with probability $<= 4 gamma' <= r^2$. Fact 2 ($d = 1$) therefore yields $tilde(g) : V -> FF$ and $H'_g subset.eq HV$ with $|H'_g| >= (1 - 14 r)|HV|$ such that $Pr_(X tilde.op V)[g(X) != tilde(g)(X)] <= 4 r$ and $tilde(g)$ has degree $<= 1$ along every $h in H'_g$.

For $G : Vt -> FF^R$, by Type 2 and the union bound over its 5 uniform queries, $(M, v) |-> chevron.l v, G(M) chevron.r$ fails the degree-$<= 3$ test along $HVt times {0}$ with probability at most $gamma' + 5(40 gamma') = 201 gamma'$. Whenever $G$ itself fails the linear degree-$<= 3$ check at $(M, h, t_1, dots, t_5)$, the residual vector $sum_(i=1)^5 mu_i G(M + t_i h) in FF^R$ is nonzero, so its inner product with a uniform $v in FF^R$ is nonzero with probability $1 - 1\/q >= 7\/8$. Hence $G$ fails the degree-$<= 3$ test along $HVt$ with probability at most
$ (201 gamma') / (7 / 8) = (1608 / 7) gamma' <= 256 gamma' = r^2. $
Fact 2 ($d = 3$) therefore yields $tilde(G) : Vt -> FF^R$ and $H'_G subset.eq HVt$ with $|H'_G| >= (1 - 14 r)|HVt|$ such that $Pr_(M tilde.op Vt)[G(M) != tilde(G)(M)] <= 4 r$ and $tilde(G)$ has degree $<= 3$ along every $h in H'_G$.

*Step 3 (Global identity via the Distance Lemma).*
Define the combined good direction set
$ H'' := H'_G inter {h in HVt : h_11 in H'_g, h_22 in H'_g, h_33 in H'_g}. $
By Lemma 2, each diagonal marginal $h_(b b)$ ($b in {1, 2, 3}$) is exact uniform in $HV$, so $Pr_(h tilde.op HVt)[h_(b b) in.not H'_g] <= 14 r$. By a simple union bound (requiring *no* independence between $h_11, h_22, h_33$),
$ |H''| >= (1 - 14 r - 14 r - 14 r - 14 r) |HVt| = (1 - 56 r) |HVt| >= frac(|HVt|, 2). $
Consider the discrepancy function
$ Delta(M) := PhiA(M; tilde(g)(M_11), tilde(g)(M_22), tilde(g)(M_33)) - chevron.l Z(M), tilde(G)(M) chevron.r. $
Along every $h in H''$: $hat(A)_bullet (M)$ and $tilde(g)(M_(b b))$ have degree $<= 1$, so $PhiA(M; tilde(g)(M_11), tilde(g)(M_22), tilde(g)(M_33))$ has degree $<= 3$; each coordinate of $Z(M)$ has degree $<= 2$ and each coordinate of $tilde(G)(M)$ has degree $<= 3$, so $chevron.l Z(M), tilde(G)(M) chevron.r$ has degree $<= 2 + 3 = 5$. Thus $deg_(H'')(Delta) <= 5$.

On the other hand, for uniform $(M, v) in Xt$, whenever Type 8 passes and $f_b (M, v) = tilde(g)(M_(b b))$ ($b = 1, 2, 3$), $f_4(M, v) = chevron.l v, tilde(G)(M) chevron.r$, and $f_4(M, v + Z(M)) = chevron.l v + Z(M), tilde(G)(M) chevron.r$, we have $Delta(M) = 0$. By a union bound over these events (using that both $(M, v)$ and $(M, v + Z(M))$ are exact uniform in $Xt$, and each $M_(b b)$ is exact uniform in $V$):
$ Pr_(M tilde.op Vt)[Delta(M) != 0] <= underbrace(gamma', "Type 8") + underbrace((gamma' + 4 r), f_1 -> tilde(g)) + underbrace((2 gamma' + 4 r), f_2 -> tilde(g)) + underbrace((2 gamma' + 4 r), f_3 -> tilde(g)) + underbrace((40 gamma' + 4 r), f_4(M, v)) + underbrace(40 gamma', f_4(M, v + Z)) $
(where $G(M) != tilde(G)(M)$ is counted once since it depends only on $M$), giving
$ Pr_(M tilde.op Vt)[Delta(M) != 0] <= 86 gamma' + 16 r < 1 / 2. $
If $Delta$ were not identically zero, Lemma 5 ($D = 5$) would force $Pr[Delta(M) != 0] >= 1 - 10\/q > 1\/2$, a contradiction. Therefore $Delta equiv 0$ identically on $Vt$, so by Proposition 1(2) the circuit $C$ is satisfiable. #h(1fr) $square$

_Proof of Corollary 2._ Let $cS$ be the 5-query constraint multiset of Theorem 1. Introduce the constraint table $L$ assigning to each $c = (x_1, dots, x_5, P) in cS$ an accepting 5-tuple $L(c) = (a_1, dots, a_5) in P^(-1)(1) subset.eq (FF^4)^5$ (equivalently, over the full alphabet $(FF^4)^5$, define $pi_(c, i)(a) := a_i$ when $P(a) = 1$ and $pi_(c, i)(a) := bot in.not FF^4$ when $P(a) = 0$). The 2-query projection verifier picks uniform $c in cS$ and uniform $i in [5]$, queries $L(c)$ and $f(x_i)$, and accepts iff $pi_(c, i)(L(c)) = f(x_i)$—literally a single projection check. Completeness is immediate from $L(c) = (f(x_1), dots, f(x_5)) in P^(-1)(1)$, and smoothness of $x_i$ follows from Theorem 1(1). If $C$ is unsatisfiable, Theorem 1(3) guarantees that $f$ violates at least $gamma |cS|$ constraints $c in cS$. For each violated $c$, $(f(x_1), dots, f(x_5)) in.not P^(-1)(1)$, so either $L(c) in.not P^(-1)(1)$ (when using the full alphabet, $pi_(c, i)(L(c)) = bot != f(x_i)$, rejected with probability $1$) or $L(c) in P^(-1)(1)$ differs from $(f(x_1), dots, f(x_5))$ in at least one coordinate $i in [5]$ (rejected with probability $>= 1\/5$). Hence the rejection probability is at least $gamma\/5 = 2^(-43)\/5$. #h(1fr) $square$

= Structural barriers and open problems

Two natural questions arise from Theorem 1: whether the query complexity can be reduced below $5$ (specifically to $4$ or $3$ queries without composition), and whether the proof length can be reduced to quasilinear $N poly(log N)$. Both face clear structural obstructions in the determinant framework:

1. *Barrier to $deg(G) < 2$ (and $<= 3$-query LDT).* Even with rank-1 directions $h = ut ut^top in HVt$ ($ut = (c_1 u_a, c_2 u_a, c_3 u_a)^top$)—the minimal nonzero rank—every minor $D_I$ has degree $1$, and any nontrivial Boolean circuit requires nonlinear gate constraints multiplied by a wiring indicator $hat(A)(M)$, yielding a cubic polynomial $PhiA$ of degree $3$ along $HVt$. While $Z(M)$ contains both degree-$1$ linear coordinates $zeta_r (M)$ and degree-$2$ Booleanity coordinates $M_(i i)(M_(i i) - 1)$, no polynomial quotient $G in FF[Vt]^R$ with $deg_(HVt)(G) <= 1$ can represent $PhiA = chevron.l Z, G chevron.r$. Indeed, compare the $t^3$-coefficients of both sides along $M + t h$ as polynomials in $(c_1, c_2, c_3)$ (where $6 < q$): every linear term $zeta_r (M + t h) G_r (M + t h)$ has degree $<= 2$ in $t$ and contributes $0$ to $t^3$, while each Booleanity term $Z_(R' + i)(M + t h) G_(R' + i)(M + t h)$ (for index $i$ in block $b in {1, 2, 3}$) contributes $h_(i i)^2 dot D G_(R' + i)(M)[h] = c_b^4 (u_a)_k^4 dot D G_(R' + i)(M)[h]$. Because the directional derivative $D G_(R' + i)(M)[h]$ is linear in $h$ (hence homogeneous of degree $2$ in $c_1, c_2, c_3$), every monomial in the $t^3$-coefficient of $chevron.l Z(M + t h), G(M + t h) chevron.r$ is divisible by $c_1^4$, $c_2^4$, or $c_3^4$, so the coefficient of $c_1^2 c_2^2 c_3^2$ is identically zero. By contrast, restricting to $M = diag(x, y, z) in C_W$, the $t^3$-coefficient of $PhiA(M + t h; g_w (M_11 + t h_11), g_w (M_22 + t h_22), g_w (M_33 + t h_33))$ has $c_1^2 c_2^2 c_3^2$ coefficient $(D_(u_a^2)^((x)) tilde(A)_("gate"))(D_(u_a^2) tilde(w))(y)(D_(u_a^2) tilde(w))(z) + (D_(u_a^2)^((z)) tilde(A)_("bool"))(D_(u_a^2) tilde(w))(x)(D_(u_a^2) tilde(w))(y)$ (where $D_(u_a^2) := sum_(k=1)^s (u_a)_k^2 partial \/ partial u_k$), which is non-vanishing on $C_W$ for any nontrivial circuit with a non-constant witness $w$ (as $A_("gate")$ and $A_("bool")$ have disjoint supports). Hence $deg_(HVt)(G) >= 2$ is algebraically forced. Pushing from $deg(G) = 3$ (5 queries) down to $deg(G) = 2$ (4 queries) is not ruled out by this obstruction alone, but would require eliminating the overlap term $M_(i i) D_(U') (D_L - M_(i i) D_(L')) in cJ_3$ in Lemma 4(3)—for example, by encoding $hat(A)$ and the wire evaluations on disjoint variable blocks.
2. *Barrier to $N poly(log N)$ proof length.* Because the proof domain is $Xt = Vt times FF^R$, its size is $q^(dim Vt + R) = q^(Theta(ell^3 s)) = N^(Theta(ell^3 log ell))$. Even though coupling the blocks cuts the ambient dimension $2048 times$ and the bit-exponent $log_2 |Xt| \/ s$ by $(23\/38) dot 4096 approx 2479 times$ (from $approx 2^(77.11)$ to $approx 2^(65.83)$), the base Garcia–Stichtenoth evading subspace $V subset.eq Sym_s (FF)$ has dimension $Theta(ell^3 s)$ with $ell = Omega((d + 2)^3)$ dictated by the low-degree test radius $r < 2^(-9)(d + 2)^(-3)$. Breaking the $N^(poly(ell))$ polynomial-length barrier without composition would require either a polylogarithmic-dimension rank-1 evading family or a fundamentally different univariate/Reed–Solomon low-degree test.

= Partial formal verification in Lean 4.36

To provide machine-checked assurance for the core algebraic identities, degree-stratified Nullstellensatz inductions, rank-1 matrix properties, rational evading bound, and exact soundness parameter budgets of Theorem 1, we formalized 21 theorems in Lean 4.36 (`DeterminantPcpFiveQuery.lean`, `namespace DeterminantPcpFiveQuery`), compiling with zero errors, zero warnings, zero `sorry`, and standard axioms only. Table 2 summarizes the verified declarations.

#block(breakable: false)[
#align(center)[
#set text(size: 9pt)
#set par(justify: false)
#table(
  columns: (1.75in, 4.0in, 0.5in),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper component*], [*Verified Lean 4.36 theorems (`DeterminantPcpFiveQuery.lean`)*], [*Count*],
  [Frobenius bijection (Lem. 2)], [`char2_sq_bijective` ($c |-> c^2$ bijective on finite $FF$ of char $2$)], [1],
  [Nullstellensatz filtration (Lem. 4)], [`disjoint_pair_step_identity`, `disjoint_pair_mem_ideal`, `disjoint_pair_ideal_le` (ring-ideal closure); `disjoint_pair_mem_J2`, `overlapping_pair_step_identity`, `overlapping_pair_mem_J3`, `triple_product_mem_J3` (degree-stratified submodule filtration $cJ_0 <= cJ_1 <= cJ_2 <= cJ_3$ for Lemma 4(2)–(4))], [7],
  [Rank-1 outer product (Lem. 1)], [`coupled_outer_product_symm`, `coupled_outer_product_minor2_zero`, `coupled_outer_product_det2_zero` (symmetry & $2 times 2$ minor vanishing)], [3],
  [$(5\/ell)$-evading bound (Lem. 3)], [`evading_five_over_ell` ($4\/(ell - 1) + 2\/ell^2 <= 5\/ell$ for real $ell >= 8$)], [1],
  [LDT & soundness budgets (§5, $j = 19$)], [`gamma_prime_eq`, `ldt_param_check`, `evading_lt_r`, `step2_soundness_budget`, `step3_H_double_prime_ge_half`, `step3_delta_prob_lt_half`, `step3_q_bound_lt_half`, `gamma_improvement_ratio`, `ell_and_length_improvement_ratios` (incl. $2048 times$ dim and $23\/38 dot 4096 > 2478$ bit-exponent ratios)], [9],
)
]
]

_Scope of formalization._ This is a *partial formalization* of supporting algebraic, matrix-theoretic, and quantitative lemmas rather than a complete machine-checked proof of Theorem 1. Specifically, `DeterminantPcpFiveQuery.lean` verifies the characteristic-2 Frobenius bijection, both the ring-ideal closure and the degree-stratified submodule inductions ($cJ_0 <= cJ_1 <= cJ_2 <= cJ_3$) of Lemma 4(2)–(4), symmetry and $2 times 2$ minor vanishing of $ut ut^top$, the rational $(5\/ell)$-evading inequality for all real $ell >= 8$, and all 9 exact rational LDT/soundness/improvement-ratio inequalities at the endpoint $j = 19$ ($ell = 2^19$, $q = 2^38$), which is monotonically sufficient for all $j >= 19$ since $5\/ell$, $4\/(ell - 1) + 1\/q$, and $10\/q$ are strictly decreasing in $j$ while $r, gamma, gamma'$ remain fixed. The Garcia–Stichtenoth code construction (Fact 1), the general Matrix Determinant Lemma and cofactor expansion (Lemma 1 and Lemma 4(1)), BLR linearity, the low-degree test theorem (Fact 2), and the full PCP verifier soundness assembly are established or cited in the paper text.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] _Determinant PCP without Composition (`000184`)._ Technical note, `anthropics/crypto-notes`, 2026. `https://github.com/anthropics/crypto-notes/tree/main/notes/000184-determinant-pcp` \
\[2\] S. Arora, C. Lund, R. Motwani, M. Sudan and M. Szegedy. _Proof verification and the hardness of approximation problems._ Journal of the ACM 45(3), 1998, pp. 501–555. \
\[3\] S. Arora and S. Safra. _Probabilistic checking of proofs: a new characterization of NP._ Journal of the ACM 45(1), 1998, pp. 70–122. \
\[4\] R. Raz and S. Safra. _A sub-constant error-probability low-degree test, and a sub-constant error-probability PCP characterization of NP._ STOC, 1997, pp. 475–484. \
\[5\] I. Dinur. _The PCP theorem by gap amplification._ Journal of the ACM 54(3), 2007, Article 12. \
\[6\] A. Garcia and H. Stichtenoth. _A tower of Artin–Schreier extensions of function fields attaining the Drinfeld–Vladut bound._ Inventiones Mathematicae 121(1), 1995, pp. 211–222. \
\[7\] M. Blum, M. Luby and R. Rubinfeld. _Self-testing/correcting with applications to numerical problems._ Journal of Computer and System Sciences 47(3), 1993, pp. 549–595.
