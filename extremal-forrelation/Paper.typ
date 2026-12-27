#let author = "Daniel Berlin"
#let title = "An Unconditional Omega(2^(3n/8)) Adaptive Classical Query Lower Bound for Extremal Forrelation"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.78in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#set math.equation(supplement: none)
#let numeq(body) = math.equation(block: true, numbering: "(1)", body)
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let RR = $bb(R)$
#let FF = $bb(F)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let calA = $cal(A)$
#let calD = $cal(D)$
#let calE = $cal(E)$
#let calF = $cal(F)$
#let calG = $cal(G)$
#let calU = $cal(U)$
#let calW = $cal(W)$
#let calPS = $cal(P S)$
#let GL = $upright("GL")$
#let perm = $op("perm")$
#let diag = $op("diag")$
#let forr = $op("forr")$
#let span = $op("span")$
#let ker = $op("ker")$
#let unif = $upright("Unif")$
#let RMM = $upright("RMM")$
#let TV = $upright("TV")$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    An Unconditional $Omega(2^(3n\/8))$ Adaptive Classical Query \
    Lower Bound for Extremal Forrelation
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/extremal-forrelation")[github.com/dberlin/random-agent-research/extremal-forrelation]]
]

#v(0.45em)

*Abstract.* In the *Extremal Forrelation* problem on $n = 2m$ bits, an algorithm is given oracle access to a pair of Boolean functions $(f, g) : FF_2^n -> {-1, +1}$ promised to satisfy $forr(f, g) = +1$ or $forr(f, g) = -1$ (equivalently, $g$ is bent and $f = plus.minus tilde(g)$), and must decide which case holds. While a single exact quantum query solves the problem with zero error, the best previously published unconditional adaptive classical query lower bound is $tilde(Omega)(2^(n\/4))$ due to Girish and Servedio (ITCS 2026), while Canonne, Chen, and Mestre (arXiv:2602.07503v2) established an $Omega(2^((1\/2 - o(1)) n))$ lower bound for *nonadaptive* classical algorithms. We prove an unconditional, log-free $Omega(2^(3n\/8))$ lower bound on the adaptive randomized classical query complexity of Extremal Forrelation, exponentially improving upon $tilde(Omega)(2^(n\/4))$ and matching the exponent of the construction-specific $tilde(O)(2^(3n\/8))$ adaptive attack sketched in Appendix B.4 of Canonne, Chen, and Mestre on the 1-level Randomized Maiorana–McFarland distribution.

Our proof combines three new technical ingredients: (1) an exact permanent representation $EE_(pi tilde S_(M_0))[W_(A, pi)(ell)] = (1\/M_0!) perm(B^((A)))$ valid for *every* adaptive transcript $ell$ (allowing arbitrary fiber collisions and cross-collisions); (2) a universal permanent lower bound obtained by applying the Egorychev–Falikman theorem to the Sinkhorn scaling of $B^((A)) + epsilon J_(M_0)$ ($epsilon -> 0^+$) and bootstrapping the Sinkhorn fixed-point equations; and (3) an additive-combinatorial $2$-subspace bound showing that any $q$-element subset of $FF_2^n$ spans at most $(3\/8) q^(8\/3)$ $2$-dimensional linear subspaces having a coset in the set, paired with an adaptive difference-sign martingale and Parseval's identity.

= Introduction and main result

Let $n = 2m$ be an even positive integer and set $M_0 := 2^m = 2^(n\/2)$. For a Boolean function $g : FF_2^n -> {-1, +1}$, its normalized Walsh–Hadamard transform is
$ tilde(g)(y) := 2^(-n\/2) sum_(x in FF_2^n) g(x) (-1)^(x dot y) quad (y in FF_2^n), $
where $x dot y := sum_(i=1)^n x_i y_i mod 2$. Recall that $g$ is *bent* if $tilde(g)(y) in {-1, +1}$ for every $y in FF_2^n$. For a pair of Boolean functions $(f, g) : FF_2^n -> {-1, +1}$, their *Forrelation* \[1\] is
$ forr(f, g) := 2^(-n) sum_(y in FF_2^n) f(y) tilde(g)(y) = 2^(-3n\/2) sum_(x, y in FF_2^n) f(y) g(x) (-1)^(x dot y) in [-1, +1]. $
By Parseval's identity ($2^(-n) sum_y tilde(g)(y)^2 = 1$) and Cauchy–Schwarz, the extreme values $forr(f, g) = +1$ and $forr(f, g) = -1$ occur if and only if $g$ is bent and $f = +tilde(g)$ or $f = -tilde(g)$, respectively.

In the *Extremal Forrelation* problem, an algorithm is given oracle access to $(f, g)$ promised to satisfy $forr(f, g) in {+1, -1}$, and must output the sign of $forr(f, g)$ with error probability at most $1\/3$. This promise problem admits an *exact* $1$-query quantum algorithm: starting from $2^(-1\/2)(|0 chevron.r + |1 chevron.r) |+ chevron.r^(times.o n)$, a single query to the combined phase oracle $|0, x chevron.r |-> g(x)|0, x chevron.r$, $|1, y chevron.r |-> f(y)|1, y chevron.r$ followed by $H^(times.o n)$ controlled on the first qubit being $0$ produces $2^(-1\/2)(|0 chevron.r |tilde(g) chevron.r + |1 chevron.r |f chevron.r)$, where $|tilde(g) chevron.r := 2^(-n\/2) sum_y tilde(g)(y) |y chevron.r$ and $|f chevron.r := 2^(-n\/2) sum_y f(y) |y chevron.r$. Applying a Hadamard gate to the first qubit maps $f = +tilde(g)$ to $|0 chevron.r|tilde(g) chevron.r$ and $f = -tilde(g)$ to $|1 chevron.r|tilde(g) chevron.r$, identifying the sign with probability $1$.

Classically, Aaronson and Ambainis \[1\] introduced Forrelation (with gap $plus.minus Omega(1)$) and proved an $tilde(Omega)(2^(n\/2))$ classical query lower bound for the non-extremal problem; independently of that query bound, Raz and Tal \[2\] used a Forrelation variant to obtain an *oracle separation* between $upright("BQP")$ and $upright("PH")$. For *Extremal* Forrelation—where the promise $f = plus.minus tilde(g)$ imposes rigid algebraic structure on $(f, g)$—Girish and Servedio \[3\] proved an adaptive classical query lower bound of $tilde(Omega)(2^(n\/4))$, and Canonne, Chen, and Mestre \[4\] proved an $Omega(2^((1\/2 - o(1)) n))$ lower bound for *nonadaptive* classical query algorithms. Our main theorem exponentially improves the adaptive lower bound and eliminates all logarithmic losses.

*Theorem 1 ($Omega(2^(3n\/8))$ Adaptive Classical Lower Bound).* _Every adaptive randomized classical query algorithm that solves Extremal Forrelation on $n = 2m$ bits with error probability at most $1\/3$ requires $Omega(2^(3n\/8))$ queries (with no logarithmic loss)._

*Remark 1 (Relation to Canonne–Chen–Mestre and the 1-level RMM exponent).* _In arXiv:2602.07503v2 (October 1, 2026, Appendices B.3–B.4; see also Appendix D retracting v1) \[4\], Canonne, Kenny Chen, and Mestre sketch a construction-specific $tilde(O)(2^(3n\/8))$ adaptive classical query upper bound (explicitly omitting its formal analysis) against the random bent-function distribution constructed by sampling a uniformly random $m$-dimensional subspace $V subset.eq FF_2^n$, a uniformly random bijection between the quotient spaces $FF_2^n \/ V$ and $FF_2^n \/ V^perp$, and independent uniformly random signs on cosets. This is the exact same distribution as the 1-level Randomized Maiorana–McFarland (RMM) distribution $calD_RMM^+$ used in Section 2: writing $A = vec(A_1, A_2) tilde unif(GL(2m, FF_2))$ and $A^(-T) = vec(B_1, B_2)$, the kernel $V = ker(A_1)$ is a uniformly random $m$-dimensional subspace of $FF_2^n$, $ker(B_2) = V^perp$, the permutation $pi : FF_2^m -> FF_2^m$ induces a uniformly random bijection between $FF_2^n \/ V tilde.eq FF_2^m$ and $FF_2^n \/ V^perp tilde.eq FF_2^m$, and the independent signs $phi(u) in {-1, +1}$ absorb any change of coset representatives. Thus Theorem 1 matches the exponent of the construction-specific upper bound sketched in Appendix B.4 of Canonne–Chen–Mestre \[4\]._

== Overview of the proof

To distinguish $calD_RMM^+$ from the uniform distribution $calU$ over pairs $(f, g) in {-1, +1}^(FF_2^n) times {-1, +1}^(FF_2^n)$ (and hence, by symmetry and the triangle inequality, $calD_RMM^+$ from $calD_RMM^-$), we use Patarin's H-coefficient technique \[8\]. For any deterministic adaptive $q$-query decision tree $T$ with $q <= c dot 2^(3n\/8)$, we lower bound the likelihood ratio $R(ell) := PP_(calD_RMM^+)[T(f, g) = ell] \/ PP_calU [T(f, g) = ell]$ on a high-probability set $calG$ of good transcripts $ell$:
1. *Exact Permanent Representation (Proposition 1):* Conditioned on the linear transformation $A in GL(2m, FF_2)$, the likelihood weight $W_(A, pi)(ell) := 2^q PP_phi [T(f, g) = ell mid(|) A, pi]$ factors over fibers $u in FF_2^m$. Averaging over the uniform permutation $pi tilde S_(M_0)$ yields the exact identity $EE_pi [W_(A, pi)(ell)] = (1\/M_0!) perm(B^((A)))$ for an explicit nonnegative $M_0 times M_0$ matrix $B^((A))$, without discarding transcripts that exhibit fiber collisions or cross-collisions.
2. *Egorychev–Falikman / Sinkhorn Permanent Lower Bound (Lemma 4):* Applying the Egorychev–Falikman theorem \[5, 6\] to the Sinkhorn scaling \[7\] of $B_epsilon := B^((A)) + epsilon J_(M_0)$ ($epsilon -> 0^+$) and bootstrapping the Sinkhorn fixed-point equations yields a universal lower bound
   $ 1 / (M_0!) perm(B^((A))) >= exp(sum_(u in FF_2^m) a_u - 2 sum_(u in FF_2^m) a_u^2 - 3 / 2 sum_(v in FF_2^m) tilde(c)_v^2) $
   in terms of the normalized row and column sum deviations $a_u, tilde(c)_v$ of $B^((A)) - J_(M_0)$. This bypasses sequential peeling entirely.
3. *Additive-Combinatorial $2$-Subspace Bound + Difference-Sign Martingale (Lemmas 1–3):* Every $q$-element subset $X subset.eq FF_2^n$ spans at most $(3\/8) q^(8\/3)$ distinct $2$-dimensional linear subspaces $W$ having a coset in $X$ (Lemma 1). At $q <= c dot 2^(3n\/8)$, with probability $1 - O(c^(8\/3))$ over $A$, every fiber $X_u, Y'_v$ has size at most $3$ (hence is automatically affinely independent), and the counts of size-$2$ and size-$3$ fibers concentrate (Lemma 2). Combined with an adaptive martingale bound on difference-sign sums $sum_(x : x plus.o d in X) alpha(x) alpha(x plus.o d)$ (Lemma 3) and Parseval's identity, we show $|sum_u a_u| = O(c^4) + o(1)$ and $sum_u a_u^2 + sum_v tilde(c)_v^2 = o(1)$.

= Hard distribution and exact permanent representation

We define the 1-level Randomized Maiorana–McFarland (RMM) distribution $calD_RMM^+$ on pairs $(f, g) : FF_2^n -> {-1, +1}$ as follows (cf. \[10\] for the classical Maiorana–McFarland bent-function family):
- Sample $A = vec(A_1, A_2) tilde unif(GL(2m, FF_2))$ where $A_1, A_2 in FF_2^(m times 2m)$, and write its inverse transpose as $A^(-T) = vec(B_1, B_2)$ with $B_1, B_2 in FF_2^(m times 2m)$, so that $A_1^T B_1 + A_2^T B_2 = I_(2m)$ and $A^(-1) = mat(B_1^T, B_2^T)$;
- Independently sample a uniformly random bijection $pi : FF_2^m -> FF_2^m$ (i.e., $pi tilde S_(M_0)$) and a uniformly random sign function $phi : FF_2^m -> {-1, +1}$;
- Define $g, f : FF_2^n -> {-1, +1}$ by
  $ g(x) := (-1)^(pi(A_1 x) dot (A_2 x)) phi(A_1 x), quad f(y) := (-1)^(pi^(-1)(B_2 y) dot (B_1 y)) phi(pi^(-1)(B_2 y)). $
Let $calD_RMM^-$ be the distribution of $(-f, g)$ when $(f, g) tilde calD_RMM^+$.

*Verification of the Extremal Forrelation promise.* For any $(f, g)$ in the support of $calD_RMM^+$ and any $y in FF_2^n$, substituting $x = A^(-1) vec(u, w) = B_1^T u + B_2^T w$ (so $A_1 x = u$, $A_2 x = w$, and $x dot y = u dot (B_1 y) + w dot (B_2 y)$) gives
$ tilde(g)(y) = 2^(-m) sum_(u in FF_2^m) phi(u) (-1)^(u dot (B_1 y)) sum_(w in FF_2^m) (-1)^(w dot (pi(u) plus.o B_2 y)) = (-1)^(pi^(-1)(B_2 y) dot (B_1 y)) phi(pi^(-1)(B_2 y)) = f(y), $
since the inner sum equals $2^m bb(1)[pi(u) = B_2 y]$. Thus $g$ is bent and $forr(f, g) = +1$ for every $(f, g) in upright("supp")(calD_RMM^+)$, while $forr(-f, g) = -1$ for every $(-f, g) in upright("supp")(calD_RMM^-)$.

Fix any deterministic adaptive decision tree $T$ of depth $q <= c dot 2^(3n\/8)$, where $c > 0$ is a sufficiently small absolute constant. Without loss of generality, $T$ makes no repeated queries to the same oracle and always makes exactly $q$ queries along every root-to-leaf path. A leaf (transcript) $ell$ of $T$ is uniquely specified by the queried sets $X, Y subset.eq FF_2^n$ (with $|X| = q_1$, $|Y| = q_2$, $q_1 + q_2 = q$) and the observed answers $alpha : X -> {-1, +1}$ (for $g$) and $beta : Y -> {-1, +1}$ (for $f$). Under the uniform oracle distribution $calU$, every leaf $ell$ is reached with probability $PP_calU [T(f, g) = ell] = 2^(-q)$. For fixed $A in GL(2m, FF_2)$ and $pi in S_(M_0)$, define the normalized conditional likelihood weight
$ W_(A, pi)(ell) := 2^q PP_phi [T(f, g) = ell mid(|) A, pi], $
so that the overall likelihood ratio at leaf $ell$ is
$ R(ell) := (PP_(calD_RMM^+)[T(f, g) = ell]) / (PP_calU [T(f, g) = ell]) = EE_(A, pi)[W_(A, pi)(ell)]. $
For a leaf $ell = (X, Y, alpha, beta)$, define the pairwise sign kernel $w(x, y) := alpha(x) beta(y) (-1)^(x dot y)$. For fixed $A in GL(2m, FF_2)$ and $u, v in FF_2^m$, define the fibers
$ X_u := {x in X : A_1 x = u}, quad Y'_v := {y in Y : B_2 y = v}, $
and the fiber-size buckets $S_j := {u in FF_2^m : |X_u| = j}$, $T_j := {v in FF_2^m : |Y'_v| = j}$, $S := union.big_(j >= 1) S_j$, $T := union.big_(j >= 1) T_j$, $S_(>= 2) := union.big_(j >= 2) S_j$, $T_(>= 2) := union.big_(j >= 2) T_j$.

*Proposition 1 (Exact Permanent Identity).* _For every leaf $ell = (X, Y, alpha, beta)$ and every $A in GL(2m, FF_2)$,_
$ EE_(pi tilde S_(M_0))[W_(A, pi)(ell)] = 1 / (M_0!) perm(B^((A))), $
_where $B^((A)) in RR_(>= 0)^(FF_2^m times FF_2^m)$ is defined by_
$ B^((A))_(u, v) := 2^(|X_u| + |Y'_v|) PP_(phi(u) tilde unif({-1, +1})) [forall x in X_u : phi(u)(-1)^(v dot A_2 x) = alpha(x) and forall y in Y'_v : phi(u)(-1)^(u dot B_1 y) = beta(y)]. $
_Moreover, defining $B^0_(u, v) := 2^(|X_u|) PP_phi [forall x in X_u : phi (-1)^(v dot A_2 x) = alpha(x)]$ and $B^1_(u, v) := 2^(|Y'_v|) PP_phi [forall y in Y'_v : phi (-1)^(u dot B_1 y) = beta(y)]$, we have for all $(u, v) in FF_2^m times FF_2^m$:_
$ B^((A))_(u, v) = cases(B^0_(u, v) B^1_(u, v) (1 + w(x_u, y_v)) & "if" u in S "and" v in T " (for any " x_u in X_u "," space y_v in Y'_v ")", B^0_(u, v) B^1_(u, v) & "otherwise.") $

*Proof.* Because $T$ is deterministic, the event $T(f, g) = ell$ holds if and only if $g(x) = alpha(x)$ for all $x in X$ and $f(y) = beta(y)$ for all $y in Y$. Conditioned on $(A, pi)$, the random bits ${phi(u)}_(u in FF_2^m)$ are mutually independent, and $phi(u)$ appears only in the values ${g(x) : x in X_u}$ and ${f(y) : y in Y'_(pi(u))}$ (since $pi^(-1)(B_2 y) = u <=> B_2 y = pi(u)$). As $sum_u (|X_u| + |Y'_(pi(u))|) = q_1 + q_2 = q$, we obtain the exact product factorization
$ W_(A, pi)(ell) = product_(u in FF_2^m) B^((A))_(u, pi(u)), $
whose expectation over $pi tilde S_(M_0)$ is $(1\/M_0!) perm(B^((A)))$.

For the entrywise factorization, if $X_u = emptyset$ then $B^0_(u, v) = 1$ and $B^((A))_(u, v) = B^1_(u, v)$; symmetrically if $Y'_v = emptyset$. Suppose now that $X_u != emptyset$ and $Y'_v != emptyset$, and pick any representatives $x_u in X_u$ and $y_v in Y'_v$. The condition $forall x in X_u : phi (-1)^(v dot A_2 x) = alpha(x)$ holds if and only if $phi = alpha(x_u)(-1)^(v dot A_2 x_u)$ together with the $phi$-independent consistency condition $forall x in X_u : alpha(x) alpha(x_u)(-1)^(v dot A_2(x plus.o x_u)) = 1$ (which is precisely the event $B^0_(u, v) > 0$, on which $B^0_(u, v) = 2^(|X_u| - 1)$). Symmetrically, the $Y'_v$ condition holds if and only if $phi = beta(y_v)(-1)^(u dot B_1 y_v)$ together with $B^1_(u, v) > 0$ (on which $B^1_(u, v) = 2^(|Y'_v| - 1)$). Since $A_1^T B_1 + A_2^T B_2 = I_(2m)$ and $A_1 x_u = u$, $B_2 y_v = v$, we have
$ v dot A_2 x_u + u dot B_1 y_v = (B_2 y_v) dot (A_2 x_u) + (A_1 x_u) dot (B_1 y_v) = x_u dot (A_1^T B_1 + A_2^T B_2) y_v = x_u dot y_v. $
Hence the two assignments to $phi$ agree if and only if $alpha(x_u) beta(y_v) (-1)^(x_u dot y_v) = w(x_u, y_v) = +1$, in which case $B^((A))_(u, v) = 2^(|X_u| + |Y'_v| - 1) = 2^(|X_u| - 1) dot 2^(|Y'_v| - 1) dot 2 = B^0_(u, v) B^1_(u, v)(1 + w(x_u, y_v))$; when $w(x_u, y_v) = -1$, both sides are $0$. #h(1fr) $square$

Observe also that whenever $x, x' in X_u$ and $y in Y'_v$, we have $x plus.o x' in ker(A_1)$ and $B_2 y = v$, so $(x plus.o x') dot y = (A_2(x plus.o x')) dot (B_2 y) = v dot A_2(x plus.o x')$. This gives the identity
#numeq($ alpha(x) alpha(x') (-1)^(v dot A_2(x plus.o x')) = w(x, y) w(x', y). $) <eq:pair-id>

= Combinatorial and martingale lemmas

For a subset $X subset.eq FF_2^n$ and $d in FF_2^n without {0}$, let $r_X(d) := |{(x, x') in X^2 : x plus.o x' = d}|$ be the number of ordered pairs in $X$ with difference $d$.

*Lemma 1 ($2$-Subspace Bound).* _For every subset $X subset.eq FF_2^n$ of size $q >= 1$, let $calW(X)$ be the set of $2$-dimensional linear subspaces $W subset.eq FF_2^n$ such that some coset $x + W$ is contained in $X$. Then $|calW(X)| <= (3\/8) q^(8\/3)$._

*Proof.* For $v in FF_2^n without {0}$, let $p(v) := r_X(v)\/2$ be the number of unordered pairs in $X$ with difference $v$. Then $sum_(v != 0) p(v) = binom(q, 2) < q^2 \/ 2$. Set $t := q^(2\/3)$ and $H := {v != 0 : p(v) >= t}$. By Markov's inequality, $|H| < q^2 \/ (2 t)$. Every $2$-dimensional subspace $W = {0, v_1, v_2, v_3} in calW(X)$ falls into at least one of two cases:
- At least two of ${v_1, v_2, v_3}$ lie in $H$: since any two distinct nonzero vectors in $W$ determine $W = span(v_i, v_j)$, there are at most $binom(|H|, 2) <= |H|^2 \/ 2 <= q^4 \/ (8 t^2)$ such subspaces.
- At least one $v in {v_1, v_2, v_3} without H$ satisfies $p(v) < t$: any coset $x + W subset.eq X$ partitions into two distinct (hence disjoint) unordered pairs ${a, b}, {c, d} subset.eq X$ with $a plus.o b = c plus.o d = v$, which uniquely determine $W = {0, a plus.o b, a plus.o c, a plus.o d}$. Hence there are at most $sum_(v in.not H) binom(p(v), 2) <= (t\/2) sum_(v != 0) p(v) <= t q^2 \/ 4$ such subspaces.

Summing the two bounds yields $|calW(X)| <= q^4 \/ (8 t^2) + t q^2 \/ 4 = (3\/8) q^(8\/3)$. #h(1fr) $square$

*Lemma 2 (Good $A$ up to $q <= c dot 2^(3n\/8)$).* _Fix $X, Y subset.eq FF_2^n$ with $|X| + |Y| = q <= c dot 2^(3n\/8)$. Define $calA_"good"$ to be the event on $A tilde unif(GL(2m, FF_2))$ that:_
1. _$|X_u| <= 3$ for all $u in FF_2^m$, and $|Y'_v| <= 3$ for all $v in FF_2^m$;_
2. _$|S_2|, |T_2| <= 200 q^2 \/ M_0$ and $|S_3|, |T_3| <= 200 q^3 \/ M_0^2$._

_Then $PP_A [calA_"good"] >= 1 - (3\/8) c^(8\/3) - c^4 \/ 24 - 1\/100$._

*Proof.* If $|X_u| >= 4$ for some $u in FF_2^m$, then $X$ contains four distinct points $x_1, x_2, x_3, x_4$ with $A_1 x_1 = A_1 x_2 = A_1 x_3 = A_1 x_4$. Either:
- $x_1 plus.o x_2 plus.o x_3 plus.o x_4 = 0$, in which case $W = {0, x_1 plus.o x_2, x_1 plus.o x_3, x_2 plus.o x_3} in calW(X)$ satisfies $W subset.eq ker(A_1)$. Since $ker(A_1)$ is a uniformly random $m$-dimensional subspace of $FF_2^(2m)$, any fixed $2$-dimensional subspace $W$ satisfies $PP[W subset.eq ker(A_1)] = (M_0 - 1)(M_0 - 2) \/ ((M_0^2 - 1)(M_0^2 - 2)) < M_0^(-2)$. By Lemma 1 and a union bound over $calW(X)$, this occurs with probability at most $(3\/8) q_1^(8\/3) \/ M_0^2$.
- $x_1 plus.o x_2 plus.o x_3 plus.o x_4 != 0$, in which case $x_1 plus.o x_2, x_1 plus.o x_3, x_1 plus.o x_4$ are $3$ linearly independent vectors in $ker(A_1)$, which occurs with probability $(M_0 - 1)(M_0 - 2)(M_0 - 4) \/ ((M_0^2 - 1)(M_0^2 - 2)(M_0^2 - 4)) < M_0^(-3)$. By a union bound over all $binom(q_1, 4)$ $4$-tuples in $X$, this occurs with probability at most $q_1^4 \/ (24 M_0^3)$.

Since $A^(-T)$ is also uniformly distributed in $GL(2m, FF_2)$, the same bound applies to $Y$ and $ker(B_2)$ with $q_2$ in place of $q_1$. Using $q_1^(8\/3) + q_2^(8\/3) <= q^(8\/3)$ and $q_1^4 + q_2^4 <= q^4$ (as $q_1 + q_2 = q$), Condition 1 fails with probability at most
$ 3 / 8 dot q^(8\/3) / M_0^2 + q^4 / (24 M_0^3) <= 3 / 8 c^(8\/3) + c^4 / 24. $
For Condition 2, any $2$ distinct points in $X$ collide under $A_1$ with probability $(M_0 - 1) \/ (M_0^2 - 1) < M_0^(-1)$, and any $3$ distinct points in $X$ have $2$ linearly independent pairwise differences and thus collide under $A_1$ with probability $(M_0 - 1)(M_0 - 2) \/ ((M_0^2 - 1)(M_0^2 - 2)) < M_0^(-2)$. Hence $EE[|S_2|] <= binom(q_1, 2) \/ M_0 <= q^2 \/ (2 M_0)$ and $EE[|S_3|] <= binom(q_1, 3) \/ M_0^2 <= q^3 \/ (6 M_0^2)$, and symmetrically for $T_2, T_3$. By Markov's inequality, Condition 2 fails with probability at most $2\/400 + 2\/1200 = 1\/150 < 1\/100$. #h(1fr) $square$

*Lemma 3 (Good Transcripts $calG$ under $T(calU)$).* _Call a leaf $ell = (X, Y, alpha, beta)$ *good* ($ell in calG$) if:_
1. _$|sum_(y in Y) beta(y)(-1)^(x dot y)| <= sqrt(4 n q)$ for all $x in FF_2^n$;_
2. _$|sum_(x in X) alpha(x)(-1)^(x dot y)| <= sqrt(4 n q)$ for all $y in FF_2^n$;_
3. _$|sum_(x in X, y in Y) w(x, y)| <= 2 n q$;_
4. _For all $d in FF_2^n without {0}$,_
   $ abs(sum_(x in X : x plus.o d in X) alpha(x) alpha(x plus.o d)) <= sqrt(16 n dot r_X(d)), quad abs(sum_(y in Y : y plus.o d in Y) beta(y) beta(y plus.o d)) <= sqrt(16 n dot r_Y(d)). $

_Then $PP_(ell tilde T(calU)) [ell in.not calG] <= 4 q e^(-n) + 2 e^(-n\/2) + 4 q e^(-3n) = o(1)$._

*Proof.* Under $calU$, the oracle values of $f$ and $g$ are mutually independent and uniformly random in ${-1, +1}$. Let $calF_t$ be the $sigma$-algebra generated by the first $t$ queries and answers of $T$, and let $X_(<= t), Y_(<= t)$ be the sets of $g$-queries and $f$-queries made in the first $t$ steps. Because $T$ never repeats a query, the $t$-th oracle answer is uniform in ${-1, +1}$ and independent of $calF_(t-1)$.

*Conditions 1–2.* Fix $x in FF_2^n$ before running $T$, and define the martingale $M_0 := 0$, $M_t := sum_(y in Y_(<= t)) beta(y)(-1)^(x dot y)$ for $t = 1, dots, q$. At step $t$, if $T$ queries $f(y_t)$ then $M_t - M_(t-1) = beta(y_t)(-1)^(x dot y_t) tilde unif({-1, +1})$ conditioned on $calF_(t-1)$; otherwise $M_t - M_(t-1) = 0$. Thus $EE[M_t - M_(t-1) mid(|) calF_(t-1)] = 0$ and $|M_t - M_(t-1)| <= 1$. By the Azuma–Hoeffding inequality, for every fixed $t in {1, dots, q\}$,
$ PP[|M_t| > sqrt(4 n q)] <= 2 exp(- (4 n q) / (2 t)) <= 2 e^(-2 n). $
Symmetrically, for each fixed $y in FF_2^n$ and $t in {1, dots, q\}$, $PP[|sum_(x in X_(<= t)) alpha(x)(-1)^(x dot y)| > sqrt(4 n q)] <= 2 e^(-2 n)$. Let $calE_t$ be the $calF_(t-1)$-measurable event that $|sum_(y in Y_(<= t-1)) beta(y)(-1)^(x dot y)| <= sqrt(4 n q)$ for all $x in FF_2^n$ and $|sum_(x in X_(<= t-1)) alpha(x)(-1)^(x dot y)| <= sqrt(4 n q)$ for all $y in FF_2^n$, and let $calE := inter.big_(t=1)^(q+1) calE_t$ (where $calE_(q+1)$ is precisely Conditions 1–2 at the leaf $t = q$, and $calE_1$ holds trivially). By a union bound over $t in {1, dots, q}$ and all $2^n$ vectors in $FF_2^n$,
$ PP[not calE] <= q dot 2 dot 2^n dot 2 e^(-2 n) = 4 q dot 2^n e^(-2 n) <= 4 q e^(-n), $
since $2 < e$.

*Condition 3.* Define $S_0 := 0$ and $S_t := sum_(x in X_(<= t), y in Y_(<= t)) w(x, y)$. At step $t$, if $T$ queries $g(x_t)$ then $S_t - S_(t-1) = alpha(x_t) sum_(y in Y_(<= t-1)) beta(y)(-1)^(x_t dot y)$; if $T$ queries $f(y_t)$ then $S_t - S_(t-1) = beta(y_t) sum_(x in X_(<= t-1)) alpha(x)(-1)^(x dot y_t)$. Define the stopped martingale $tilde(S)_0 := 0$ with increments $tilde(S)_t - tilde(S)_(t-1) := (S_t - S_(t-1)) bb(1)[calE_t]$. Because $calE_t$ is $calF_(t-1)$-measurable, $EE[tilde(S)_t - tilde(S)_(t-1) mid(|) calF_(t-1)] = 0$ and $|tilde(S)_t - tilde(S)_(t-1)| <= sqrt(4 n q)$ almost surely. By Azuma–Hoeffding,
$ PP[|tilde(S)_q| > 2 n q] <= 2 exp(- ((2 n q)^2) / (2 q dot 4 n q)) = 2 e^(-n\/2). $
On the event $calE$, Conditions 1–2 hold and $S_q = tilde(S)_q$, so Conditions 1–3 fail with probability at most $4 q e^(-n) + 2 e^(-n\/2)$.

*Condition 4.* Fix $d in FF_2^n without {0}$ before running $T$. At step $t$, if $T$ queries $g(x_t)$ and $x_t plus.o d in X_(<= t-1)$, the sum $sum_(x in X_(<= t) : x plus.o d in X_(<= t)) alpha(x) alpha(x plus.o d)$ changes by $2 alpha(x_t) alpha(x_t plus.o d)$ (since both ordered pairs $(x_t, x_t plus.o d)$ and $(x_t plus.o d, x_t)$ enter the sum), which is distributed as $unif({-2, +2})$ conditioned on $calF_(t-1)$; otherwise the sum changes by $0$. Let $N_q = r_X(d)\/2 in {0, 1, dots, q}$ be the total number of nonzero increments, and let $Z_1, dots, Z_(N_q)$ be those nonzero increments in chronological order. Padding $(Z_1, dots, Z_(N_q))$ with independent auxiliary variables $Z_(N_q + 1), dots, Z_q tilde^(upright("i.i.d.")) unif({-2, +2})$ (independent of $T$ and $calU$) yields a fixed-length sequence $(Z_1, dots, Z_q)$ of i.i.d. $unif({-2, +2})$ random variables. For each fixed $k in {1, dots, q\}$, Hoeffding's inequality gives
$ PP[abs(sum_(j=1)^k Z_j) > sqrt(32 n k)] <= 2 exp(- (32 n k) / (8 k)) = 2 e^(-4 n). $
Taking a union bound over all $k in {1, dots, q\}$ ensures that $|sum_(j=1)^k Z_j| <= sqrt(32 n k)$ holds simultaneously for every $k in [q]$—and in particular at $k = N_q = r_X(d)\/2$ (with $N_q = 0$ trivial), giving $|sum_(x, x plus.o d in X) alpha(x) alpha(x plus.o d)| <= sqrt(16 n dot r_X(d))$—except with probability at most $2 q e^(-4 n)$. Taking a union bound over all $2^n - 1$ vectors $d in FF_2^n without {0}$ and symmetrically over $Y$ bounds the failure probability of Condition 4 by $4 q (2^n - 1) e^(-4 n) <= 4 q e^(-3 n)$. Summing the bounds for Conditions 1–4 completes the proof. #h(1fr) $square$

= Permanent lower bound via Egorychev–Falikman and Sinkhorn bootstrap

Fix $ell in calG$ and $A in calA_"good"$, and assume $n$ is sufficiently large so that $q \/ M_0 <= c dot 2^(-n\/8) <= 1\/100$. Write $B := B^((A))$, $E := B - J_(M_0)$ (where $J_(M_0)$ is the $M_0 times M_0$ all-ones matrix), and define the normalized row and column sum deviations
$ a_u := 1 / M_0 sum_(v in FF_2^m) E_(u, v), quad tilde(c)_v := 1 / M_0 sum_(u in FF_2^m) E_(u, v). $

*Lemma 4 (Universal Permanent Lower Bound).* _For all sufficiently large $n$, every $ell in calG$, and every $A in calA_"good"$,_
$ 1 / (M_0!) perm(B) >= exp(sum_(u in FF_2^m) a_u - 2 sum_(u in FF_2^m) a_u^2 - 3 / 2 sum_(v in FF_2^m) tilde(c)_v^2). $

*Proof.* Because $A in calA_"good"$, every fiber $X_u$ and $Y'_v$ has size at most $3$ and is therefore affinely independent in $FF_2^n$: for $X_u$ of size $k in {0, 1, 2, 3}$, the vectors ${A_2(x plus.o x_u) : x in X_u without {x_u}}$ are linearly independent in $FF_2^m$ (since $A_1(x plus.o x_u) = 0$ and $A$ is invertible). Consequently, for every $u, v in FF_2^m$:
- $M_0^(-1) sum_v B^0_(u, v) = 1$ and $M_0^(-1) sum_u B^1_(u, v) = 1$;
- $B_(u, v) = B^1_(u, v) in {0, 1, 2, 4}$ for $u in.not S$, $B_(u, v) = B^0_(u, v) in {0, 1, 2, 4}$ for $v in.not T$, and $0 <= B_(u, v) <= 2^(3 + 3 - 1) = 32$ everywhere.

For any $epsilon in (0, 1\/100)$, set $B_epsilon := B + epsilon J_(M_0)$. Since $B_epsilon$ has strictly positive entries, Sinkhorn's theorem \[7\] yields positive vectors $r, c in RR_(> 0)^(FF_2^m)$, normalized so that $M_0^(-1) sum_v c_v = 1$, such that $D_epsilon := M_0^(-1) diag(r) B_epsilon diag(c)$ is doubly stochastic, i.e.,
#numeq($ 1 / r_u = 1 / M_0 sum_(v in FF_2^m) (B_epsilon)_(u, v) c_v, quad 1 / c_v = 1 / M_0 sum_(u in FF_2^m) (B_epsilon)_(u, v) r_u. $) <eq:sinkhorn>
By the Egorychev–Falikman theorem \[5, 6\], $perm(D_epsilon) >= M_0! \/ M_0^(M_0)$, and therefore
#numeq($ 1 / (M_0!) perm(B_epsilon) = (M_0^(M_0)) / (M_0! product_u r_u product_v c_v) perm(D_epsilon) >= 1 / (product_u r_u product_v c_v). $) <eq:ef>

*Sinkhorn bootstrap.* We establish $c_v = 1 + O(q\/M_0 + epsilon)$ and $r_u = 1 + O(q\/M_0 + epsilon)$ uniformly over $u, v in FF_2^m$:
1. For $u in.not S$, $(B_epsilon)_(u, v) <= 4 + epsilon < 5$, so $1\/r_u <= (5\/M_0) sum_v c_v = 5$, whence $r_u >= 1\/5$.
2. For all $v$, $1\/c_v >= (1\/(5 M_0)) sum_(u in.not S) B^1_(u, v) = (1\/5)(1 - M_0^(-1) sum_(u in S) B^1_(u, v)) >= (1\/5)(1 - 4 q \/ M_0) >= 1\/6$, so $c_v <= 6$.
3. For $u in.not S$, since $B^1_(u, v) = 1$ for $v in.not T$ and $M_0^(-1) sum_v c_v = 1$, we have $|1\/r_u - (1 + epsilon)| = |M_0^(-1) sum_(v in T) (B^1_(u, v) - 1) c_v| <= 18 q \/ M_0 <= 0.18$, so $r_u in [5\/6, 5\/4]$.
4. Let $overline(r) := M_0^(-1) sum_u r_u$. For $v in.not T$, $(B_epsilon)_(u, v) <= 5$, so $1\/c_v <= 5 overline(r)$, whence $c_v >= 1\/(5 overline(r))$. Plugging into (@eq:sinkhorn) for any $u$ gives $1\/r_u >= (1\/(5 overline(r) M_0)) sum_(v in.not T) B^0_(u, v) >= (1\/(5 overline(r)))(1 - 4 q \/ M_0) >= 1\/(6 overline(r))$, so $r_u <= 6 overline(r)$ for all $u$. Averaging over $u$ yields $overline(r) <= 5\/4 + (6 q \/ M_0) overline(r) <= 5\/4 + 0.06 overline(r)$, hence $overline(r) < 2$ and $r_u <= 12$ for all $u$.
5. Substituting $r_u = 1 + O(q\/M_0 + epsilon)$ on $S^c$ and $r_u <= 12$ on $S$ back into (@eq:sinkhorn) gives $1\/c_v = 1 + O(q\/M_0 + epsilon)$ for all $v$, hence $c_v = 1 + O(q\/M_0 + epsilon)$ and $1\/r_u = 1 + O(q\/M_0 + epsilon)$ uniformly for all $u, v$.

Now write $delta_v := c_v - 1$ (so $sum_v delta_v = 0$) and $b_u := M_0^(-1) sum_v E_(u, v) delta_v$, so that $1\/r_u = 1 + epsilon + a_u + b_u$. For $n$ sufficiently large and $epsilon$ sufficiently small, $|delta_v| <= 1\/4$ and $|a_u + b_u| <= 1\/4$ for all $u, v$. Using $ln(1 + epsilon + z) > ln(1 + z) >= z - z^2$ for $|z| <= 1\/4$ and $ln(1 + delta) <= delta - (1\/3) delta^2$ for $|delta| <= 1\/4$, together with $sum_u b_u = sum_v tilde(c)_v delta_v$ and $(a_u + b_u)^2 <= 2 a_u^2 + 2 b_u^2$, we obtain
$ ln 1 / (product_u r_u product_v c_v) = sum_u ln(1 + epsilon + a_u + b_u) - sum_v ln(1 + delta_v) >= sum_u a_u + sum_v tilde(c)_v delta_v - 2 sum_u a_u^2 - 2 sum_u b_u^2 + 1 / 3 norm(delta)_2^2. $
By Cauchy–Schwarz, $sum_u b_u^2 = M_0^(-2) norm(E delta)_2^2 <= (norm(E)_F^2 \/ M_0^2) norm(delta)_2^2$. Since $E_(u, v) = 0$ outside $((S_2 union S_3) times FF_2^m) union (FF_2^m times (T_2 union T_3)) union (S times T)$, with $|E_(u, v)| <= 3$ outside $S times T$ and $|E_(u, v)| <= 31$ on $S times T$, Lemma 2 gives
$ (norm(E)_F^2) / M_0^2 <= (9(|S_2| + |S_3| + |T_2| + |T_3|)) / M_0 + (31^2 q^2) / M_0^2 = O(q^2 / M_0^2) <= 1 / 12 $
for $n$ sufficiently large. Therefore $-2 sum_u b_u^2 + (1\/3) norm(delta)_2^2 >= (1\/6) norm(delta)_2^2$. Completing the square via $sum_v tilde(c)_v delta_v + (1\/6) norm(delta)_2^2 >= -(3\/2) sum_v tilde(c)_v^2$, substituting into (@eq:ef), and letting $epsilon -> 0^+$ (by continuity of the permanent) proves Lemma 4. #h(1fr) $square$

= Bounding the permanent exponent and proof of Theorem 1

Fix $ell in calG$ and $A in calA_"good"$. Decompose $E_(u, v) = (B^0_(u, v) - 1) + (B^1_(u, v) - 1) + Delta_(u, v)$, where
$ Delta_(u, v) := B_(u, v) - B^0_(u, v) - B^1_(u, v) + 1. $
Observe that $Delta_(u, v) = 0$ whenever $u in.not S$ or $v in.not T$, and $sum_v (B^0_(u, v) - 1) = sum_u (B^1_(u, v) - 1) = 0$.

== Linear term $sum_u a_u$

Because $sum_v (B^0_(u, v) - 1) = sum_u (B^1_(u, v) - 1) = 0$, we have $sum_u a_u = M_0^(-1) sum_(u in S, v in T) Delta_(u, v)$. Using Proposition 1 and identity (@eq:pair-id), we evaluate $Delta_(u, v)$ on each block of $S times T$:
- On $S_1 times T_1$ ($X_u = {x_u}, Y'_v = {y_v}$): $Delta_(u, v) = w(x_u, y_v)$.
- On $S_2 times T_1$ ($X_u = {x_1, x_2}, Y'_v = {y}$): $B^0_(u, v) = 1 + w(x_1, y) w(x_2, y)$, so $Delta_(u, v) = B^0_(u, v) w(x_1, y) = w(x_1, y) + w(x_2, y)$. Symmetrically, on $S_1 times T_2$, $Delta_(u, v) = w(x, y_1) + w(x, y_2)$.
- On $S_3 times T_1$ ($X_u = {x_1, x_2, x_3}, Y'_v = {y}$): $B^0_(u, v) = (1 + w(x_1, y) w(x_2, y))(1 + w(x_1, y) w(x_3, y))$, so
  $ Delta_(u, v) = B^0_(u, v) w(x_1, y) = w(x_1, y) + w(x_2, y) + w(x_3, y) + w(x_1, y) w(x_2, y) w(x_3, y). $
  Symmetrically, on $S_1 times T_3$, $Delta_(u, v) = w(x, y_1) + w(x, y_2) + w(x, y_3) + w(x, y_1) w(x, y_2) w(x, y_3)$.
- On $S_(>= 2) times T_(>= 2)$: $|Delta_(u, v)| <= 32$ (since $0 <= B_(u, v) <= 32$ and $0 <= B^0_(u, v), B^1_(u, v) <= 4$) and $|sum_(x in X_u, y in Y'_v) w(x, y)| <= |X_u||Y'_v| <= 9$, so $|Delta_(u, v) - sum_(x in X_u, y in Y'_v) w(x, y)| <= 41$.

For each $u in S_3$ with $X_u = {x_1, x_2, x_3}$, let $tilde(x)_u := x_1 plus.o x_2 plus.o x_3 in FF_2^n$. Then $w(x_1, y) w(x_2, y) w(x_3, y) = alpha(x_1) alpha(x_2) alpha(x_3) beta(y) (-1)^(tilde(x)_u dot y)$. Letting $Y_1 := union.big_(v in T_1) Y'_v$, Condition 1 of $ell in calG$ gives
$ abs(sum_(v in T_1) w(x_1, y_v) w(x_2, y_v) w(x_3, y_v)) = abs(sum_(y in Y_1) beta(y) (-1)^(tilde(x)_u dot y)) <= sqrt(4 n q) + 2 |T_2| + 3 |T_3|, $
and symmetrically for each $v in T_3$. Combining this with Condition 3 of $calG$ ($|sum_(x in X, y in Y) w(x, y)| <= 2 n q$) and $A in calA_"good"$ (Lemma 2) yields
$ abs(sum_u a_u) <= (2 n q) / M_0 + ((|S_3| + |T_3|)(sqrt(4 n q) + O(q^2 \/ M_0))) / M_0 + (41(|S_2| + |S_3|)(|T_2| + |T_3|)) / M_0 = O(c^4) + o(1), $
since $(|S_2||T_2|)\/M_0 = O(q^4 \/ M_0^3) = O(c^4)$ and all other terms are $o(1)$ at $q <= c dot 2^(3n\/8)$.

== Quadratic terms $sum_u a_u^2$ and $sum_v tilde(c)_v^2$

Since $a_u = M_0^(-1) sum_(v in T_(>= 2)) (B^1_(u, v) - 1) + M_0^(-1) sum_(v in T) Delta_(u, v)$ (with the second term vanishing for $u in.not S$), applying $(x + y + z)^2 <= 4 x^2 + 4 y^2 + 2 z^2$ gives
$ sum_u a_u^2 <= 4 sum_u (1 / M_0 sum_(v in T_2) (B^1_(u, v) - 1))^2 + 4 sum_u (1 / M_0 sum_(v in T_3) (B^1_(u, v) - 1))^2 + 2 sum_(u in S) (1 / M_0 sum_(v in T) Delta_(u, v))^2. $
We bound the three terms in turn:
- *First term (Parseval + Condition 4 of $calG$).* For each $v in T_2$ with $Y'_v = {y, y'}$, we have $d_v := y plus.o y' in ker(B_2) without {0}$ and $B^1_(u, v) - 1 = tau_v (-1)^(u dot B_1 d_v)$ where $tau_v := beta(y) beta(y') in {-1, +1}$. Because $A^(-T) = vec(B_1, B_2)$ is invertible, $B_1$ is injective on $ker(B_2)$, so the characters ${(-1)^(u dot B_1 d)}_(d in ker(B_2) without {0})$ are distinct and hence orthogonal over $u in FF_2^m$. By Parseval's identity,
  $ sum_(u in FF_2^m) (1 / M_0 sum_(v in T_2) (B^1_(u, v) - 1))^2 = 1 / M_0 sum_(d in ker(B_2) without {0}) (sum_(v in T_2 : d_v = d) tau_v)^2. $
  For each $d in ker(B_2) without {0}$, every unordered pair ${y, y plus.o d} subset.eq Y$ lies in a single fiber $Y'_v$ with $v in T_2 union T_3$. Letting $m_3(d) := |{v in T_3 : d in Y'_v plus.o Y'_v}|$ (the number of size-$3$ fibers containing a pair with difference $d$), Condition 4 of $ell in calG$ gives
  $ abs(sum_(v in T_2 : d_v = d) tau_v) <= 1 / 2 abs(sum_(y in Y : y plus.o d in Y) beta(y) beta(y plus.o d)) + m_3(d) <= sqrt(4 n dot r_Y(d)) + m_3(d). $
  Using $(a + b)^2 <= 2 a^2 + 2 b^2$, $sum_(d in ker(B_2) without {0}) r_Y(d) = 2|T_2| + 6|T_3|$, and $sum_d m_3(d)^2 <= (sum_d m_3(d))^2 = (3|T_3|)^2 = 9|T_3|^2$, the first term is at most
  $ (8 n (2|T_2| + 6|T_3|) + 18|T_3|^2) / M_0 = O((n q^2) / M_0^2 + q^6 / M_0^5) = O(n dot 2^(-n\/4)) = o(1). $
- *Second term.* Since $|B^1_(u, v) - 1| <= 3$ for every $v in T_3$, we have
  $ sum_(u in FF_2^m) (1 / M_0 sum_(v in T_3) (B^1_(u, v) - 1))^2 <= (9 |T_3|^2) / M_0 = O(q^6 / M_0^5) = o(1). $
- *Third term.* For every $u in S$, using the block formulas for $Delta_(u, v)$ above and Condition 1 of $calG$: if $u in S_3$ with $X_u = {x_1, x_2, x_3}$ and $tilde(x)_u = x_1 plus.o x_2 plus.o x_3$, extending the four sums over $y in Y_1$ to all $y in Y$ subtracts at most $4 |Y'_v|$ terms per $v in T_2 union T_3$, while $|Delta_(u, v)| <= 32$, contributing at most $32 + 4 dot 2 = 40$ per $v in T_2$ and $32 + 4 dot 3 = 44$ per $v in T_3$ (and the same bound holds a fortiori for $u in S_1 union S_2$). Hence, uniformly for every $u in S$,
  $ abs(sum_(v in T) Delta_(u, v)) <= 4 sqrt(4 n q) + 44(|T_2| + |T_3|), $
  and therefore
  $ sum_(u in S) (1 / M_0 sum_(v in T) Delta_(u, v))^2 <= q / M_0^2 dot O(n q + q^4 / M_0^2) = O((n q^2) / M_0^2 + q^5 / M_0^4) = o(1). $

Combining all three terms gives $sum_u a_u^2 = o(1)$, and by symmetry (exchanging $X, S, A_1, B^0$ with $Y, T, B_2, B^1$) we also obtain $sum_v tilde(c)_v^2 = o(1)$.

== Proof of Theorem 1

For every leaf $ell in calG$, combining Proposition 1, Lemma 2, Lemma 4, and the bounds of Sections 5.1–5.2 yields
$ R(ell) = EE_A [1 / (M_0!) perm(B^((A)))] >= PP_A [calA_"good"] dot exp(-O(c^4) - o(1)) >= (1 - 3 / 8 c^(8\/3) - c^4 / 24 - 1 / 100)(1 - O(c^4) - o(1)). $
Choosing the absolute constant $c > 0$ sufficiently small ensures that $R(ell) >= 1 - 1\/10$ for all $ell in calG$ and all sufficiently large even $n$. By the H-coefficient inequality \[8\] and Lemma 3,
$ d_TV (T(calU), T(calD_RMM^+)) = EE_(ell tilde T(calU)) [max(0, 1 - R(ell))] <= PP_(ell tilde T(calU)) [ell in.not calG] + max_(ell in calG) max(0, 1 - R(ell)) <= 1 / 10 + o(1) < 1 / 6 $
for all sufficiently large $n$.

To pass from $calD_RMM^+$ to $calD_RMM^-$, consider the deterministic $q$-query decision tree $T'(f, g) := T(-f, g)$, which simulates $T$ and negates every answer returned by the $f$-oracle. Because $(-f, g) tilde calU$ whenever $(f, g) tilde calU$, we have $T'(calU) = T(calU)$ and $T'(calD_RMM^+) = T(calD_RMM^-)$. Applying the bound above to $T'$ gives
$ d_TV (T(calU), T(calD_RMM^-)) = d_TV (T'(calU), T'(calD_RMM^+)) < 1 / 6. $
By the triangle inequality,
$ d_TV (T(calD_RMM^+), T(calD_RMM^-)) <= d_TV (T(calD_RMM^+), T(calU)) + d_TV (T(calU), T(calD_RMM^-)) < 1 / 6 + 1 / 6 = 1 / 3. $
Thus every deterministic adaptive $q$-query algorithm outputting a decision in ${+1, -1}$ has distinguishing advantage strictly less than $1\/3$ between $calD_RMM^+$ and $calD_RMM^-$, and hence incurs error probability strictly greater than $(1 - 1\/3)\/2 = 1\/3$ on the uniform mixture $(1\/2) calD_RMM^+ + (1\/2) calD_RMM^-$. By Yao's minimax principle \[9\], every randomized adaptive $q$-query algorithm (being a distribution over deterministic $q$-query decision trees) has worst-case error probability strictly greater than $1\/3$ on Extremal Forrelation for all sufficiently large even $n$. This completes the proof of Theorem 1. #h(1fr) $square$

= Conclusion and open problems

Theorem 1 establishes an unconditional, log-free $Omega(2^(3n\/8))$ adaptive classical query lower bound for Extremal Forrelation, matching the exponent of the construction-specific $tilde(O)(2^(3n\/8))$ upper bound sketched in Appendix B.4 of Canonne–Chen–Mestre \[4\] for 1-level RMM. Pushing the adaptive classical lower bound for Extremal Forrelation beyond $2^(3n\/8)$ toward the conjectured $tilde(Omega)(2^(n\/2))$ barrier requires hard distributions over bent functions that resist $2$-subspace attacks:
- *Partial Spreads ($calPS^- \/ calPS_(upright("ap"))$)* \[10\] are strictly weaker than 1-level RMM: because $g$ is constant on each $m$-dimensional subspace $E_i without {0}$, querying a linear subspace $X$ of size $q = O(2^(n\/4))$ already captures a $2$-dimensional subspace $W subset.eq E_i$ on which $g$ is constant, breaking $calPS^-$ at $O(2^(n\/4))$ queries.
- *Multi-level RMM ($L >= 2$ levels)* resists the global $2$-plane attack up to $q approx n dot 2^((1\/2 - 1\/(8 L)) n)$ (in particular $2^(7n\/16)$ for $L = 2$). However, simply *forbidding* affine $4$-tuples via a union bound over all $2^k$ outer fibers $a in FF_2^k$ (splitting $n = r + 2k$) fails *earlier* than 1-level RMM: for a random subset $Z$ of size $q$ inside a subspace $V$ of size $S = q^(4\/3) 2^(-k\/3)$, each fiber $Z_a$ has size $q \/ 2^k$, and $sum_(a in FF_2^k) |Z_a|^(8\/3) \/ 2^r = q^(8\/3) \/ 2^(r + 5k\/3) > q^(8\/3) \/ 2^n$. Overcoming the $2^(3n\/8)$ barrier with multi-level RMM therefore requires *retaining* single-coset affine $4$-tuple collisions inside the outer matrix and averaging their $plus.minus 1$ signs over the inner linear maps before taking the product across fibers.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] S. Aaronson and A. Ambainis. _Forrelation: A problem that optimally separates quantum from classical computing._ SIAM Journal on Computing 47(3), 2018, pp. 982–1038 (preliminary version in STOC 2015). \
\[2\] R. Raz and A. Tal. _Oracle separation of BQP and PH._ Journal of the ACM 69(4), 2022, Article 30 (preliminary version in STOC 2019). \
\[3\] U. Girish and R. A. Servedio. _Forrelation Is Extremally Hard._ Proceedings of the 17th Innovations in Theoretical Computer Science Conference (ITCS), 2026; doi:10.4230/LIPIcs.ITCS.2026.72; arXiv:2508.02514. \
\[4\] C. Canonne, K. Chen, and J. Mestre. _The Quantumly Fast and the Classically Forrious._ arXiv:2602.07503v2 (October 1, 2026). \
\[5\] G. P. Egorychev. _The solution of van der Waerden's problem for permanents._ Advances in Mathematics 42(3), 1981, pp. 299–305. \
\[6\] D. I. Falikman. _Proof of the van der Waerden conjecture regarding the permanent of a doubly stochastic matrix._ Mathematical Notes 29(6), 1981, pp. 475–479. \
\[7\] R. Sinkhorn. _A relationship between arbitrary positive matrices and doubly stochastic matrices._ Annals of Mathematical Statistics 35(2), 1964, pp. 876–879. \
\[8\] J. Patarin. _The "Coefficients H" technique._ Selected Areas in Cryptography (SAC 2008), LNCS 5381, pp. 328–345. \
\[9\] A. C.-C. Yao. _Probabilistic computations: Toward a unified measure of complexity._ Proceedings of the 18th Annual Symposium on Foundations of Computer Science (FOCS), 1977, pp. 222–227. \
\[10\] J. F. Dillon. _Elementary Hadamard Difference Sets._ Ph.D. Thesis, University of Maryland, 1974.
