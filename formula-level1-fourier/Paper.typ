#let author = "Daniel Berlin"
#let title = "Sub-Square-Root Level-1 Fourier L1 Bounds for De Morgan Formulas and Superlinear Average-Case Threshold Lower Bounds"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.78in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let RR = $bb(R)$
#let NN = $bb(N)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let calF = $cal(F)$
#let calP = $cal(P)$
#let DM = $upright("DM")$
#let Inf = $op("Inf")$
#let Var = $op("Var")$
#let Cov = $op("Cov")$
#let MAJ = $upright("MAJ")$
#let LCA = $op("LCA")$
#let sgn = $op("sgn")$
#let vars = $op("vars")$
#let unif = $op("Unif")$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Sub-Square-Root Level-1 Fourier $L_1$ Bounds for De Morgan Formulas \
    and Superlinear Average-Case Threshold Lower Bounds
  ]

  #v(0.35em)
  #author#footnote[The influence and level-one bounds are formalized in Lean using Tal’s Fourier tail estimate. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/formula-level1-fourier")[github.com/dberlin/random-agent-research/tree/main/formula-level1-fourier].] \
  27 December 2026
]

#v(0.45em)

*Abstract.* For a Boolean function $f : {-1, 1}^n -> {-1, 1}$ computed by a De Morgan formula of leaf-size $M >= 1$, the spectral tail bound of Tal (FOCS 2014, via Reichardt 2011) and the shrinkage analysis of Impagliazzo–Kabanets (2014/2017) yield total influence $I(f) <= O(sqrt(M))$ and hence level-1 Fourier $ell_1$-norm $L_(1, 1)(f) := sum_(i=1)^n |hat(f)(i)| <= O(sqrt(M))$. While the *worst-case* bounded-error approximate degree and quantum query complexity of $MAJ_n$ are $Theta(n)$ (Paturi 1992), under the uniform distribution $MAJ_n$ admits $O(sqrt(n))$ distributional approximate degree and quantum query complexity, so black-box quantum or degree methods cannot improve $L_(1, 1)(f) <= O(sqrt(M))$ or the resulting $Omega(n)$ uniform-input average-case leaf-size lower bound for $MAJ_n$.
By exploiting the tree structure of De Morgan formulas directly, we prove three results:
(1) *Read-$r$ total influence (Theorem 1):* every read-$r$ De Morgan formula $g$ of leaf-size $M >= 1$ satisfies $L_(1, 1)(g) <= I(g) <= O(r dot M^(1\/2 - 1\/(2(4^r - 1))))$, via a variance-weighted influence bound, a placeholder-block Hölder $(3, 3\/2)$ induction, and a nested multi-scale LCA tree decomposition.
(2) *Sub-square-root level-1 Fourier $L_1$ bound for all De Morgan formulas (Theorem 2):* splitting variables into heavy ($> r$ occurrences) and light ($<= r$ occurrences) sets with $r = Theta(log log M)$ yields $L_(1, 1)(f) <= O(sqrt(M \/ log log(M + 16))) = o(sqrt(M))$ for every $M$-leaf De Morgan formula $f$.
(3) *Martingale-covariance bound for unate dominance-ordered functions and thresholds (Theorem 3 & Corollaries 3.1–3.2):* combining Theorem 2 with a random-order martingale-difference decomposition yields $|Cov(f, T)| <= O(sqrt(M \/ log log(M + 16)) dot max_(i in [n]) |hat(T)(i)|)$ for every unate function $T$ with a consistent variable dominance order—in particular every weighted linear threshold function (halfspace) and every symmetric threshold function. As corollaries, any De Morgan formula achieving agreement $1\/2 + gamma$ with $MAJ_n$ on uniform inputs (for any $gamma in (0, 1\/2]$, constant or vanishing, for odd $n$; and for $gamma >= binom(n, n\/2) 2^(-n)$ for even $n$) requires leaf-size $L_DM (f) = Omega(gamma^2 n log log(gamma^2 n + 16))$, and every normalized level-$j$ symmetric Walsh sum satisfies $binom(n, j)^(-1\/2) |sum_(|S| = j) hat(f)(S)| <= O(sqrt(j M \/ (n log log(M + 16))))$.

= Introduction, notation, and main results

We study Boolean functions $f : {-1, 1}^n -> {-1, 1}$ (equivalently $f : {0, 1}^n -> {-1, 1}$ under the identification $x_i in {-1, 1}$ with $b_i = (1 - x_i)\/2 in {0, 1}$, where $f = +1$ corresponds to Boolean output $1$ and $f = -1$ to Boolean output $0$ when viewing biases $p = PP[f = 1]$). A *De Morgan formula* is a rooted binary tree whose internal nodes are labeled by $and$ or $or$ gates and whose leaves are labeled by literals $x_i$ or $not x_i$ (or constants $0, 1$, which may be simplified away without increasing leaf-size). By De Morgan's laws, negations can always be pushed to the leaves without changing the number of leaves. The *leaf-size* $L(f)$ of a formula is its number of literal leaves, and $L_DM (f)$ denotes the minimum leaf-size of a De Morgan formula computing $f$. A De Morgan formula is *read-$r$* if each variable $x_i$ appears at most $r$ times among its leaves (counting both polarities $x_i$ and $not x_i$).

Every function $f : {-1, 1}^n -> RR$ has the unique Fourier–Walsh expansion $f(x) = sum_(S subset.eq [n]) hat(f)(S) chi_S (x)$, where $chi_S (x) := product_(i in S) x_i$ and $hat(f)(S) := EE_(x tilde unif({-1, 1}^n)) [f(x) chi_S (x)]$. We write $hat(f)(i) := hat(f)({i})$ for the degree-1 Fourier coefficients,
$ L_(1, 1)(f) := sum_(i=1)^n |hat(f)(i)|, quad W^(>= k)(f) := sum_(|S| >= k) hat(f)(S)^2, $
and for Boolean $f : {-1, 1}^n -> {-1, 1}$, the *influence* of coordinate $i$ and *total influence* are
$ Inf_i (f) := PP_(x tilde unif({-1, 1}^n)) [f(x) != f(x^(plus.o i))], quad I(f) := sum_(i=1)^n Inf_i (f) = sum_(S subset.eq [n]) |S| hat(f)(S)^2 = sum_(k >= 1) W^(>= k)(f), $
where $x^(plus.o i)$ denotes $x$ with coordinate $i$ negated. Note that for every Boolean $f : {-1, 1}^n -> {-1, 1}$ and every $i in [n]$, $|hat(f)(i)| = (1\/2)|EE[f(x^(i -> 1)) - f(x^(i -> -1))]| <= Inf_i (f)$, whence $L_(1, 1)(f) <= I(f)$. For two functions $f, T : {-1, 1}^n -> RR$, we write $Cov(f, T) := EE[f T] - EE[f] EE[T]$. Throughout, $log$ denotes the natural logarithm $ln$ unless a base is specified (with $log log(M + 16) := ln ln(M + 16) > 1$ for all $M >= 0$).

== Prior art and the black-box $sqrt(M)$ barrier

For general De Morgan formulas of leaf-size $M$, Tal \[1\] (building on Reichardt's optimal quantum query algorithm for formulas \[2\] and the polynomial method of Beals–Buhrman–Cleve–Mosca–de Wolf \[3\]) proved the exponential Fourier tail $W^(>= k)(f) <= 2 exp(-c_0 k \/ sqrt(M))$, which implies $I(f) <= O(sqrt(M))$ and $L_(1, 1)(f) <= O(sqrt(M))$; Impagliazzo and Kabanets \[4\] also obtained $I(f) <= O(sqrt(M))$ via random restrictions. Since $I(MAJ_n) = Theta(sqrt(n))$ and $L_(1, 1)(MAJ_n) = Theta(sqrt(n))$, this yields an $Omega(n)$ lower bound for constant-error uniform-input average-case computation of $MAJ_n$ by De Morgan formulas.

It is important to distinguish worst-case from distributional complexity for $MAJ_n$:
- In the *worst case*, both the bounded-error approximate degree and the quantum query complexity of $MAJ_n$ are $Theta(n)$ (Paturi \[5\], Beals et al. \[3\]).
- Under the *uniform distribution*, however, $MAJ_n$ has $O(sqrt(n))$ distributional approximate degree and $O(sqrt(n))$ distributional quantum query complexity (for constant error, since the Hamming weight concentrates within $O(sqrt(n))$ of $n\/2$ and can be approximated on that window by a degree-$O(sqrt(n))$ polynomial or quantum counting).

Consequently, the direct composition of uniform-input distributional approximation with the generic $O(sqrt(M))$ quantum-query or approximate-degree simulation of $f$ cannot improve $L_(1, 1)(f) <= O(sqrt(M))$ or beat $L_DM^"avg" (MAJ_n) = Omega(n)$ (note that a low-query distributional approximator for $MAJ_n$ on most inputs does not itself yield a total Boolean function with low worst-case query complexity on all inputs). (For the read-once case $r = 1$, Dubiner–Zwick \[6\] and Håstad–Razborov–Yao \[7\] combined with Impagliazzo–Kabanets \[4\] give $I(g) <= O(M^(0.3058))$; on the upper-bound side, Valiant's randomized monotone construction \[8\] achieves leaf-size $O(n^(1.635))$ for constant-error average-case $MAJ_n$.)

== Main results

Table 1 summarizes the main theorems and corollaries proved in this manuscript.

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (0.85in, 2.20in, 2.05in, 1.40in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.6pt,
  [*Result*], [*Scope / target*], [*Bound*], [*Core ingredients*],
  [Theorem 1], [Read-$r$ De Morgan formula $g$, leaf-size $M >= 1$], [$L_(1, 1)(g) <= I(g) <= O(r dot M^(1\/2 - 1\/(2(4^r - 1))))$], [Lemmas 2.1, 2.2, 3.1 + Pigeonhole + Hölder],
  [Theorem 2], [All De Morgan formulas $f$, leaf-size $M >= 1$], [$L_(1, 1)(f) <= O(sqrt(M \/ log log(M + 16)))$], [Heavy/light variable split + Theorem 1],
  [Theorem 3], [Unate $T$ with consistent dominance order (all halfspaces & symmetric thresholds)], [$|Cov(f, T)| <= O(sqrt(M \/ log log(M + 16)) dot max_i |hat(T)(i)|)$], [Random-order martingale + swap dominance + Thm 2],
  [Corollary 3.1], [Symmetric thresholds $T$; $MAJ_n$ at agreement $1\/2 + gamma$ (constant or vanishing)], [$|Cov(f, T)| <= O(sqrt(M \/ (n log log(M + 16))))$; $L_DM (f) = Omega(gamma^2 n log log(gamma^2 n + 16))$], [Theorem 3 + Parseval ($max_i |hat(T)(i)| <= n^(-1\/2)$)],
  [Corollary 3.2], [Normalized level-$j$ symmetric Walsh sum, $1 <= j <= n$], [$binom(n, j)^(-1\/2) |sum_(|S| = j) hat(f)(S)| <= O(sqrt(j M \/ (n log log(M + 16))))$], [Random-order martingale + Parseval + Thm 2],
)
#v(0.15em)
#text(size: 8.2pt)[*Table 1:* Summary of main theorems and corollaries.]
]
]

*Theorem 1 (Read-$r$ De Morgan Formula Total Influence).* _For every integer $r >= 1$ and every read-$r$ De Morgan formula $g : {-1, 1}^n -> {-1, 1}$ of leaf-size $M >= 1$,_
$ L_(1, 1)(g) <= I(g) <= O(r dot M^(1 / 2 - 1 / (2(4^r - 1)))), $
_where the implicit constant is absolute (independent of $r$, $n$, and $M$)._

*Theorem 2 (Sub-Square-Root Level-1 Fourier $L_1$ Bound for All De Morgan Formulas).* _For every De Morgan formula $f : {-1, 1}^n -> {-1, 1}$ of leaf-size $M >= 1$,_
$ L_(1, 1)(f) <= O(sqrt(M / (log log(M + 16)))). $

To state Theorem 3, recall that a Boolean function $T : {-1, 1}^n -> {-1, 1}$ is *unate* if for every $i in [n]$, $T$ is either non-decreasing or non-increasing in $x_i$. After negating the coordinates in which $T$ is non-increasing, $T$ is monotone (non-decreasing in every coordinate). We say a monotone function $T$ has a *consistent variable dominance order* $1 succ.eq 2 succ.eq dots succ.eq n$ (after permuting coordinates) if for every $1 <= i < j <= n$ and every assignment $y in {-1, 1}^([n] without {i, j})$,
$ T(y, x_i = +1, x_j = -1) >= T(y, x_i = -1, x_j = +1). $
This property holds for *every weighted linear threshold function (halfspace)* $T(x) = sgn(sum_(i=1)^n w_i x_i - theta)$ (with any non-decreasing tie-breaking convention for $sgn(0) in {-1, +1}$), after flipping signs so $w_i >= 0$ and ordering coordinates by $|w_1| >= |w_2| >= dots >= |w_n|$, and trivially for *every symmetric threshold function*.

*Theorem 3 (Martingale-Covariance Bound for Unate Dominance-Ordered Functions).* _Let $T : {-1, 1}^n -> {-1, 1}$ be any unate Boolean function admitting a consistent variable dominance order (in particular, any weighted linear threshold function or any symmetric threshold function). Then for every De Morgan formula $f : {-1, 1}^n -> {-1, 1}$ of leaf-size $M >= 1$,_
$ abs(Cov(f, T)) <= O(sqrt(M / (log log(M + 16))) dot max_(i in [n]) |hat(T)(i)|). $

*Corollary 3.1 (Symmetric Thresholds and Arbitrary Vanishing Advantage for $MAJ_n$).* _For every symmetric threshold function $T : {-1, 1}^n -> {-1, 1}$ and every De Morgan formula $f$ of leaf-size $M >= 1$,_
$ abs(Cov(f, T)) <= O(sqrt(M / (n log log(M + 16)))). $
_In particular, if $f$ achieves uniform-input agreement $PP_(x tilde {-1, 1}^n) [f(x) = MAJ_n (x)] >= 1\/2 + gamma$ with $MAJ_n$, then for every odd $n$ and every $gamma in (0, 1\/2]$ (constant or vanishing), and for every even $n$ and every $gamma >= binom(n, n\/2) 2^(-n)$,_
$ L_DM (f) = Omega(gamma^2 n log log(gamma^2 n + 16)). $

*Corollary 3.2 (Normalized Level-$j$ Symmetric Walsh Bound).* _For every De Morgan formula $f : {-1, 1}^n -> {-1, 1}$ of leaf-size $M >= 1$ and every $j in {1, dots, n}$,_
$ (1) / (sqrt(binom(n, j))) abs(sum_(|S| = j) hat(f)(S)) <= O(sqrt((j M) / (n log log(M + 16)))). $

= Variance-weighted influence and placeholder-block induction

In this section we establish the two analytic lemmas underlying Theorem 1: a variance-weighted strengthening of Tal's $O(sqrt(s))$ total influence bound, and a structural induction over trees of disjoint-variable blocks with at most one positive placeholder input each.

== Variance-weighted total influence

*Lemma 2.1 (Variance-Weighted Tal/Reichardt Influence Bound).* _There is an absolute constant $C_"Tal" > 0$ such that every De Morgan formula $F : {-1, 1}^n -> {-1, 1}$ of leaf-size $s >= 0$ with $p := PP[F = 1]$ satisfies_
$ I(F) <= C_"Tal" dot (4 p (1 - p))^(2\/3) sqrt(s). $

*Proof.* Set $v := Var(F) = 4 p (1 - p) in [0, 1]$. If $s = 0$ or $v = 0$, then $F$ is constant and $I(F) = 0$. Assume $s >= 1$ and $v in (0, 1]$. By Tal \[1\] (via Reichardt \[2\] and Beals et al. \[3\]), there exists an absolute constant $c_0 > 0$ such that $W^(>= k)(F) <= 2 e^(-c_0 k \/ sqrt(s))$ for all integers $k >= 1$. Since $W^(>= k)(F) <= W^(>= 1)(F) = Var(F) = v$ for every $k >= 1$, splitting the identity $I(F) = sum_(k >= 1) W^(>= k)(F)$ at $k_0 := floor((sqrt(s) \/ c_0) ln(2\/v)) >= 0$ yields
$ I(F) <= k_0 dot v + sum_(k = k_0 + 1)^infinity 2 e^(-c_0 k \/ sqrt(s)) = k_0 dot v + (2 e^(-c_0 (k_0 + 1) \/ sqrt(s))) / (1 - e^(-c_0 \/ sqrt(s))). $
By definition of $k_0$, we have $k_0 <= (sqrt(s) \/ c_0) ln(2\/v)$ and $k_0 + 1 > (sqrt(s) \/ c_0) ln(2\/v)$, so $2 e^(-c_0 (k_0 + 1) \/ sqrt(s)) < v$. Moreover, concavity of $u |-> 1 - e^(-c_0 u)$ on $[0, 1]$ implies $1 - e^(-c_0 \/ sqrt(s)) >= (1 - e^(-c_0)) \/ sqrt(s)$ for all $s >= 1$. Setting $C_1 := max(1\/c_0, 1\/(1 - e^(-c_0)))$, we obtain
$ I(F) <= C_1 sqrt(s) dot v (ln(2 / v) + 1) = C_1 sqrt(s) dot v ln((2 e) / v). $
Maximizing $phi(v) := v^(1\/3) ln(2 e \/ v)$ over $v in (0, 1]$ gives the unique stationary point $v^* = 2 e^(-2) in (0, 1)$ with $phi(v^*) = 3 (2 e^(-2))^(1\/3) < 2$. Hence $I(F) <= C_"Tal" dot v^(2\/3) sqrt(s)$ with $C_"Tal" := 2 C_1$. #h(1fr) $square$

== Placeholder-block Hölder $(3, 3\/2)$ induction

After pushing all negations to the leaves of a De Morgan formula, every internal gate is $and$ or $or$ (monotone). Consequently, whenever a subformula $S$ is viewed as a *placeholder block* $B_j (x^((j)), y_j)$ with one designated internal wire $y_j$, the placeholder $y_j$ occurs once and *positively* (monotonically) in $B_j$.

*Lemma 2.2 (Placeholder-Block Hölder $(3, 3\/2)$ Induction).* _Let $S$ be a De Morgan formula constructed as a tree of $m >= 1$ leaf-bearing blocks $B_1, dots, B_m$ (together with arbitrarily many pure binary $and \/ or$ cut gates of $0$ leaves) on *pairwise disjoint* variable sets, where each block $B_j$ has leaf-size $<= s$ ($s >= 0$) and at most one placeholder input wire $y_j$ (occurring once, positively). Then with $p_S := PP[S = 1]$,_
$ I(S) <= C_"Tal" dot (4 p_S (1 - p_S))^(2\/3) dot (4 m)^(1\/3) sqrt(s). $

*Proof.* We proceed by structural induction on the tree of leaf-bearing blocks and pure binary cut gates.

*Base case (leaf block, $m = 1$, no placeholder).* Immediate from Lemma 2.1, since $(4 dot 1)^(1\/3) > 1$.

*Inductive step 1 (pure binary cut gate, $S = S_1 and S_2$, $m = m_1 + m_2$).* Let $p_1 := PP[S_1 = 1]$, $p_2 := PP[S_2 = 1]$, and $p_S = p_1 p_2$. Because $S_1$ and $S_2$ depend on disjoint variable sets, flipping a variable of $S_1$ changes $S$ if and only if it changes $S_1$ and $S_2 = 1$ (an independent event of probability $p_2$), and symmetrically for $S_2$. Thus $I(S) = p_2 I(S_1) + p_1 I(S_2)$. Applying the induction hypothesis to $S_1$ and $S_2$, followed by Hölder's inequality with conjugate exponents $(3\/2, 3)$, yields
$ (I(S)) / (C_"Tal" sqrt(s)) <= p_2 (4 p_1 (1 - p_1))^(2\/3) (4 m_1)^(1\/3) + p_1 (4 p_2 (1 - p_2))^(2\/3) (4 m_2)^(1\/3) $
$ <= (p_2^(3\/2) dot 4 p_1 (1 - p_1) + p_1^(3\/2) dot 4 p_2 (1 - p_2))^(2\/3) dot (4 (m_1 + m_2))^(1\/3). $
The first factor equals $(4 p_1 p_2 (sqrt(p_2)(1 - p_1) + sqrt(p_1)(1 - p_2)))^(2\/3)$. Writing $a := sqrt(p_1) in [0, 1]$ and $b := sqrt(p_2) in [0, 1]$, we have the exact identity
$ (1 - a^2 b^2) - (b(1 - a^2) + a(1 - b^2)) = (1 - a)(1 - b)(1 - a b) >= 0, $
so $sqrt(p_2)(1 - p_1) + sqrt(p_1)(1 - p_2) <= 1 - p_1 p_2 = 1 - p_S$, giving $I(S) <= C_"Tal" (4 p_S (1 - p_S))^(2\/3) (4 m)^(1\/3) sqrt(s)$. The $or$ cut gate case $S = S_1 or S_2$ follows by $0 <-> 1$ duality (replacing $S, S_1, S_2$ by $not S, not S_1, not S_2$, which preserves $I(dot)$ and $4 p (1 - p)$).

*Inductive step 2 (placeholder block, $S = B_j (x^((j)), T_"in")$, $m = m_1 + 1$).* Here $T_"in"$ is a subtree of $m_1 >= 1$ leaf-bearing blocks on variables disjoint from $x^((j))$. Define $C_j (x^((j))) := B_j (x^((j)), 0)$ with bias $c := PP[C_j = 1]$, and $A_j (x^((j))) := B_j (x^((j)), 1)$ with bias $a := PP[A_j = 1]$. Because $y_j$ occurs positively in $B_j$, we have $C_j <= A_j$ pointwise and hence $0 <= c <= a <= 1$; both $C_j$ and $A_j$ are De Morgan formulas of leaf-size $<= s$. Let $q := PP[T_"in" = 1]$, so independence of $x^((j))$ and $vars(T_"in")$ gives $p_S = (1 - q) c + q a$ and the exact influence decomposition
$ I(S) = (a - c) I(T_"in") + (1 - q) I(C_j) + q I(A_j), $
since flipping a variable in $T_"in"$ flips $S$ iff it flips $T_"in"$ and $C_j (x^((j))) != A_j (x^((j)))$ (probability $a - c$), while flipping a variable in $x^((j))$ acts on $C_j$ when $T_"in" = 0$ (probability $1 - q$) and on $A_j$ when $T_"in" = 1$ (probability $q$).

Applying the induction hypothesis to $T_"in"$ and Lemma 2.1 to $C_j$ and $A_j$:
$ (I(S)) / (C_"Tal" sqrt(s)) <= (a - c)(4 q (1 - q))^(2\/3) (4 m_1)^(1\/3) + ((1 - q)(4 c (1 - c))^(2\/3) + q (4 a (1 - a))^(2\/3)) dot 4^(-1\/3) dot 4^(1\/3). $
Applying Hölder's inequality with exponents $(3\/2, 3)$ to the two terms (noting $(4^(-1\/3))^(3\/2) = 1\/2$ and $4 m_1 + 4 = 4(m_1 + 1) = 4 m$) reduces the induction step to proving that for all $q in [0, 1]$ and $0 <= c <= a <= 1$,
$ (a - c)^(3\/2) dot 4 q (1 - q) + 1 / 2 ((1 - q)(4 c (1 - c))^(2\/3) + q (4 a (1 - a))^(2\/3))^(3\/2) <= 4 p_S (1 - p_S). $
We establish this inequality in four lines:
1. By convexity of $u |-> u^(3\/2)$ on $[0, infinity)$ and Jensen's inequality, the second term is at most $(1\/2)((1 - q) dot 4 c (1 - c) + q dot 4 a (1 - a)) = 2(1 - q) c (1 - c) + 2 q a (1 - a)$.
2. By the law of total variance, $4 p_S (1 - p_S) = 4(1 - q) c (1 - c) + 4 q a (1 - a) + 4 q (1 - q) d^2$, where $d := a - c in [0, 1]$. Subtracting the bound from (1) and dividing by $2$, it suffices to show
   $ (1 - q) c (1 - c) + q (c + d)(1 - c - d) >= 2 q (1 - q) d^(3\/2) (1 - sqrt(d)). $
3. As a function of $c in [0, 1 - d]$, the left-hand side is a concave quadratic, so its minimum is attained at an endpoint $c in {0, 1 - d}$, where its values are $q d (1 - d)$ and $(1 - q) d (1 - d)$, respectively; hence the left-hand side is at least $min(q, 1 - q) dot d (1 - d)$.
4. Since $min(q, 1 - q) >= q (1 - q)$ for all $q in [0, 1]$ and $1 - d = (1 - sqrt(d))(1 + sqrt(d)) >= 2 sqrt(d)(1 - sqrt(d))$ for all $d in [0, 1]$ (as $1 >= sqrt(d)$), the inequality holds everywhere. #h(1fr) $square$

= Nested multi-scale tree decomposition and proof of Theorem 1

== Nested multi-scale tree decomposition

*Lemma 3.1 (Nested Multi-Scale Tree Decomposition).* _Let $T$ be a rooted binary formula tree of leaf-size $M >= 1$ (with all internal gates $and \/ or$), and let $r >= 1$ be an integer satisfying $M >= 2^(4^r \/ 3)$. Define the $r + 1$ scales $s_0 < s_1 < dots < s_r$ by_
$ alpha_t := (1 - 4^(-t)) / (1 - 4^(-r)), quad s_t := floor(M^(alpha_t)) quad (t = 0, 1, dots, r), $
_so $s_0 = 1$ and $s_r = M$. Then:_
1. _For every $t in {1, dots, r\}$, $s_t >= 2 s_(t-1)$ and $s_t in [(1\/2) M^(alpha_t), M^(alpha_t)]$._
2. _There exists a nested sequence of tree partitions $calP_r, calP_(r-1), dots, calP_0$ of $T$ (meaning $calP_(t-1)$ refines $calP_t$ for each $t in [r]$) where each $calP_t = calP_t^"blocks" union.sq calP_t^"gates"$ consists of *leaf-bearing blocks* $S in calP_t^"blocks"$ (each having $<= s_t$ ordinary leaves and at most one placeholder wire, occurring once positively) and *pure binary cut gates* in $calP_t^"gates"$ (each being a single internal $and \/ or$ gate of $0$ ordinary leaves and $2$ placeholder inputs), with $calP_r^"blocks" = {T}$ and_
   $ |calP_t^"blocks"| <= (10 M) / s_t quad "for all" t = 0, 1, dots, r. $

*Proof.* For (1), note that for every $t in {1, dots, r\}$,
$ alpha_t - alpha_(t-1) = (3 dot 4^(-t)) / (1 - 4^(-r)) >= (3 dot 4^(-r)) / (1 - 4^(-r)) > 3 dot 4^(-r). $
Since $M >= 2^(4^r \/ 3)$, we have $M^(alpha_t - alpha_(t-1)) > 2$, and in particular $M^(alpha_t) >= 2$ for all $t >= 1$. Hence $s_t = floor(M^(alpha_t)) >= (1\/2) M^(alpha_t)$ (and trivially $s_0 = 1 = M^(alpha_0)$), and $s_t = floor(M^(alpha_t)) >= floor(2 M^(alpha_(t-1))) >= 2 floor(M^(alpha_(t-1))) = 2 s_(t-1)$.

For (2), we construct $calP_r, calP_(r-1), dots, calP_0$ top-down. Initialize $calP_r^"blocks" := {T}$ and $calP_r^"gates" := emptyset$; clearly $|calP_r^"blocks"| = 1 <= 10 M \/ s_r$.

Suppose $calP_t = calP_t^"blocks" union.sq calP_t^"gates"$ has been constructed with $|calP_t^"blocks"| <= 10 M \/ s_t$. To form $calP_(t-1)$, keep every gate in $calP_t^"gates"$ in $calP_(t-1)^"gates"$, and keep every block $S in calP_t^"blocks"$ with ordinary leaf-size $L(S) <= s_(t-1)$ intact in $calP_(t-1)^"blocks"$.

For each block $S in calP_t^"blocks"$ with $L(S) > s_(t-1)$ (and optional placeholder leaf $y_S$), we decompose $S$ as follows. Let $A_0$ be the set of minimal nodes $v$ of $S$ whose ordinary leaf count satisfies $L(v) > s_(t-1)$ (so both children of $v$ have $<= s_(t-1)$ ordinary leaves, and $L(v) >= s_(t-1) + 1$). Because the subtrees rooted at nodes of $A_0$ are pairwise disjoint, $k := |A_0|$ satisfies $1 <= k <= L(S) \/ (s_(t-1) + 1)$, and setting $L_"out" := L(S) - sum_(v in A_0) L(v) >= 0$ gives $k(s_(t-1) + 1) + L_"out" <= L(S)$.

Let $U := A_0 union {y_S}$ if $S$ has a placeholder leaf $y_S$, and $U := A_0$ otherwise, and let $A := LCA(U)$ be the LCA-closure of $U$ in $S$. Put $A_"int" := A without {y_S}$ (every node of $A_"int"$ is an internal binary $and \/ or$ gate of $S$; we add $A_"int"$ to $calP_(t-1)^"gates"$). In any rooted binary tree, $|LCA(U)| <= 2|U| - 1$. Thus:
- If $y_S$ is absent, $|A_"int"| = |A| <= 2 k - 1$; deleting $A_"int"$ splits $S$ into $|A_"int"| + 1 <= 2 k$ hanging $0$-placeholder subtrees of leaf-size $<= s_(t-1)$ and at most $|A_"int"| <= 2 k - 1$ directed $1$-placeholder paths ($|A| - 1$ compressed edges of $A$, plus at most one top path if $upright("root")(S) in.not A_"int"$).
- If $y_S$ is present, $|A| <= 2(k + 1) - 1 = 2 k + 1$, so $|A_"int"| = |A| - 1 <= 2 k$; the compressed tree on $A$ has $|A| - 1 = |A_"int"|$ edges, leaving $2|A_"int"| - |A_"int"| = |A_"int"| <= 2 k$ hanging $0$-placeholder subtrees of leaf-size $<= s_(t-1)$ and at most $|A_"int"| + 1 <= 2 k + 1$ directed $1$-placeholder paths.

In both cases, the total number of hanging $0$-placeholder subtrees plus $1$-placeholder paths is at most $4 k + 1 <= 5 k$ (since $k >= 1$). Every side-subtree hanging off any $1$-placeholder path $P$ has $<= s_(t-1)$ ordinary leaves (otherwise it would contain a node of $A_0$, forcing its attachment vertex on $P$ into $A_"int"$). Moreover, at most one node $v^* in A_0$ can be an ancestor of $y_S$; if such $v^*$ exists, the single path $P^*$ from $v^*$ to $y_S$ lies strictly inside one child of $v^*$ and therefore has $L(P^*) <= s_(t-1)$ ordinary leaves (requiring no further splitting). Every other path $P != P^*$ lies entirely outside $union.big_(v in A_0) upright("subtree")(v)$, so $sum_(P != P^*) L(P) <= L_"out"$.

Greedily chop each non-empty path $P != P^*$ into maximal segments of ordinary leaf-size $<= s_(t-1)$ (empty paths are direct wires contributing $0$ blocks). Adjacent segments sum to $>= s_(t-1) + 1$ leaves, so a non-empty path $P$ yields $q_P <= 1 + 2 L(P) \/ (s_(t-1) + 1)$ blocks, contributing at most $2 L(P) \/ (s_(t-1) + 1)$ *extra* blocks beyond $1$. Therefore, the total number of leaf-bearing blocks produced from $S$ is at most
$ 5 k + sum_(P != P^*) (2 L(P)) / (s_(t-1) + 1) <= 5 k + (2 L_"out") / (s_(t-1) + 1) <= (5(k(s_(t-1) + 1) + L_"out")) / (s_(t-1) + 1) <= (5 L(S)) / (s_(t-1) + 1) < (5 L(S)) / s_(t-1). $
Each resulting block has $<= s_(t-1)$ ordinary leaves and at most one placeholder wire (occurring once positively). Summing over all $S in calP_t^"blocks"$ (keeping blocks with $L(S) <= s_(t-1)$ and splitting those with $L(S) > s_(t-1)$) and using $sum_(S in calP_t^"blocks") L(S) = M$ together with $s_t >= 2 s_(t-1)$ gives
$ |calP_(t-1)^"blocks"| <= |calP_t^"blocks"| + (5 M) / s_(t-1) <= (10 M) / s_t + (5 M) / s_(t-1) <= (10 M) / s_(t-1). $
By induction, $|calP_t^"blocks"| <= 10 M \/ s_t$ holds for all $t = 0, 1, dots, r$. #h(1fr) $square$

== Proof of Theorem 1

Let $g : {-1, 1}^n -> {-1, 1}$ be a read-$r$ De Morgan formula of leaf-size $M >= 1$, with negations pushed to the leaves. Put $delta_r := 1 \/ (2(4^r - 1))$.

*Small-$M$ guard ($M < 2^(4^r \/ 3)$).* Here $M^(delta_r) < 2^(4^r \/ (6(4^r - 1))) <= 2^(2\/9) < 1.17$ for all $r >= 1$. By Lemma 2.1 (with $4 p (1 - p) <= 1$), $L_(1, 1)(g) <= I(g) <= C_"Tal" sqrt(M) <= 2^(2\/9) C_"Tal" M^(1\/2 - delta_r) = O(r dot M^(1\/2 - delta_r))$, proving Theorem 1 without decomposition.

*Main regime ($M >= 2^(4^r \/ 3)$).* Apply Lemma 3.1 to obtain the scales $s_0, dots, s_r$ and nested partitions $calP_r, dots, calP_0$. For each variable $i in [n]$ and $t in {0, dots, r\}$, let $c_t (i)$ denote the number of leaf-bearing blocks in $calP_t^"blocks"$ containing at least one leaf labeled $x_i$ or $not x_i$.
- For any variable $i$ that does not appear in $g$, $c_t (i) = 0$ for all $t$ and $Inf_i (g) = 0$.
- For every variable $i$ that appears in $g$ (i.e., $c_0 (i) >= 1$), since $g$ is read-$r$, $calP_(t-1)$ refines $calP_t$, and $calP_r^"blocks" = {T}$ consists of the whole tree, we have the non-increasing chain of integers
  $ r >= c_0 (i) >= c_1 (i) >= dots >= c_r (i) = 1. $
  Because there are $r$ steps $t in {1, dots, r\}$ and at most $r - 1$ strict decreases from $c_0 (i) <= r$ to $c_r (i) = 1$, the Pigeonhole Principle guarantees that every used variable $i$ belongs to $V_t := {i in [n] : c_(t-1)(i) = c_t (i) >= 1}$ for at least one $t in {1, dots, r\}$.

Therefore, $I(g) <= sum_(t=1)^r sum_(i in V_t) Inf_i (g)$. Fix $t in {1, dots, r\}$. By averaging over the coordinates outside $V_t$,
$ sum_(i in V_t) Inf_i (g) = EE_(a tilde {-1, 1}^([n] without V_t)) [I(g|_(x_([n] without V_t) = a))] <= max_a I(h_t), $
where $h_t := g|_(x_([n] without V_t) = a)$ for a maximizing assignment $a$. For each block $S in calP_t^"blocks"$, let $S_a$ denote the formula obtained from $S$ by substituting $x_([n] without V_t) = a$ (keeping the tree decomposition into child components from $calP_(t-1)$, and simplifying constants within each child block $B in calP_(t-1)^"blocks"$, which only lowers its leaf-size to $<= s_(t-1)$).

The key structural consequence of $i in V_t$ having $c_(t-1)(i) = c_t (i)$ is that *inside every block $S in calP_t^"blocks"$, its $m_S >= 1$ child leaf-bearing blocks in $calP_(t-1)^"blocks"$ lie on pairwise disjoint subsets of $V_t$* (if some $i in V_t$ appeared in two distinct child blocks of $S$, then $c_(t-1)(i)$ would strictly exceed $c_t (i)$).

Now consider any input $x in {-1, 1}^(V_t)$ and any coordinate $i in V_t$ such that $h_t (x) != h_t (x^(plus.o i))$. In the tree of components $calP_t = calP_t^"blocks" union.sq calP_t^"gates"$, choose a *bottom-most* component $C in calP_t$ whose output changes when $x_i$ is flipped. Then $C$ cannot be a pure binary cut gate in $calP_t^"gates"$ (since a pure binary gate has no variable leaves, its output can only change if one of its child components changes, contradicting minimality). Hence $C$ is a leaf-bearing block $S in calP_t^"blocks"$ whose incoming placeholder wire (if any) keeps the same Boolean value $b in {0, 1}$ under $x$ and $x^(plus.o i)$, so $S_a (x, b) != S_a (x^(plus.o i), b)$ (where $S_a (dot, 0) = S_a (dot, 1) = S_a$ if $S$ has no placeholder). Summing over $i in V_t$ and taking expectation over $x tilde unif({-1, 1}^(V_t))$ gives the sensitivity union bound
$ I(h_t) <= sum_(S in calP_t^"blocks") (I(S_a (dot, 0)) + I(S_a (dot, 1))). $
For each $S in calP_t^"blocks"$ and $b in {0, 1}$, fixing the single external placeholder of $S_a$ to $b$ leaves a tree of $m_S$ leaf-bearing blocks from $calP_(t-1)^"blocks"$ (plus pure binary cut gates) on pairwise disjoint variable sets, each block having leaf-size $<= s_(t-1)$ and at most one positive internal placeholder. By Lemma 2.2 (using $4 p (1 - p) <= 1$),
$ I(S_a (dot, b)) <= C_"Tal" (4 m_S)^(1\/3) sqrt(s_(t-1)). $
Summing over $S in calP_t^"blocks"$, applying Hölder's inequality with exponents $(3\/2, 3)$, and using $sum_(S in calP_t^"blocks") m_S = |calP_(t-1)^"blocks"|$, Lemma 3.1(1)–(2) ($|calP_t^"blocks"| <= 10 M \/ s_t$, $s_t >= (1\/2) M^(alpha_t)$, $s_(t-1) <= M^(alpha_(t-1))$):
$ I(h_t) <= 2 C_"Tal" 4^(1\/3) sqrt(s_(t-1)) sum_(S in calP_t^"blocks") m_S^(1\/3) <= 2 C_"Tal" 4^(1\/3) sqrt(s_(t-1)) dot |calP_t^"blocks"|^(2\/3) |calP_(t-1)^"blocks"|^(1\/3) $
$ <= 20 dot 4^(1\/3) C_"Tal" dot M dot s_t^(-2\/3) s_(t-1)^(1\/6) <= 20 dot 2^(4\/3) C_"Tal" dot M^(1 - (2\/3) alpha_t + (1\/6) alpha_(t-1)). $
Finally, a direct calculation shows that for every $t in {1, dots, r\}$,
$ 1 - 2 / 3 alpha_t + 1 / 6 alpha_(t-1) = 1 - (2 / 3 (1 - 4^(-t)) - 1 / 6 (1 - 4 dot 4^(-t))) / (1 - 4^(-r)) = 1 - (1 / 2) / (1 - 4^(-r)) = 1 / 2 - 1 / (2(4^r - 1)) = 1 / 2 - delta_r. $
Summing over $t = 1, dots, r$ gives $L_(1, 1)(g) <= I(g) <= 20 dot 2^(4\/3) C_"Tal" dot r dot M^(1\/2 - delta_r) = O(r dot M^(1\/2 - 1\/(2(4^r - 1))))$. #h(1fr) $square$

= Heavy/light variable split and proof of Theorem 2

*Proof of Theorem 2.* Let $f : {-1, 1}^n -> {-1, 1}$ be a De Morgan formula of leaf-size $M >= 1$. If $M < e^(46)$, then $ln ln(M + 16) <= ln ln(e^(46) + 16) < 4$, so Tal's bound (Lemma 2.1 with $4 p (1 - p) <= 1$) directly gives $L_(1, 1)(f) <= I(f) <= C_"Tal" sqrt(M) <= 2 C_"Tal" sqrt(M \/ ln ln(M + 16))$.

Assume now that $M >= e^(46)$, so that $(ln M) \/ (3 ln ln M) > 4$. Set
$ r := floor(log_4 ((ln M) / (3 ln ln M))) >= 1. $
Then $4^r <= (ln M) \/ (3 ln ln M)$ and $r = Theta(ln ln M) = Theta(ln ln(M + 16))$. Let $H subset.eq [n]$ be the set of *heavy* variables appearing strictly more than $r$ times in $f$, and let $overline(H) := [n] without H$ be the *light* variables (each appearing $<= r$ times). Since $f$ has $M$ leaves, $|H| < M \/ r$.

Split $L_(1, 1)(f) = sum_(i in H) |hat(f)(i)| + sum_(i in overline(H)) |hat(f)(i)|$.
- *Heavy variables:* By Cauchy–Schwarz and Parseval ($sum_(i in H) hat(f)(i)^2 <= EE[f^2] = 1$),
  $ sum_(i in H) |hat(f)(i)| <= sqrt(|H| dot sum_(i in H) hat(f)(i)^2) <= sqrt(M / r) = O(sqrt(M / (ln ln(M + 16)))). $
- *Light variables:* For every $i in overline(H)$, $hat(f)(i) = EE_(x_H) [hat(f|_(x_H))(i)]$, so by the triangle inequality,
  $ sum_(i in overline(H)) |hat(f)(i)| <= EE_(x_H) [L_(1, 1)(f|_(x_H))]. $
  For every fixing of $x_H$, the restricted formula $f|_(x_H)$ is a read-$r$ De Morgan formula of leaf-size $<= M$ (after simplifying constants; if leaf-size is $0$, $L_(1, 1) = 0$). Applying Theorem 1 yields
  $ EE_(x_H) [L_(1, 1)(f|_(x_H))] <= O(r dot M^(1\/2 - 1\/(2(4^r - 1)))). $
  Since $4^r - 1 < 4^r <= (ln M) \/ (3 ln ln M)$, we have $(ln M) \/ (2(4^r - 1)) > (3\/2) ln ln M$, so $M^(-1\/(2(4^r - 1))) < (ln M)^(-3\/2)$. Thus the light contribution is
  $ O(r dot (sqrt(M)) / ((ln M)^(3\/2))) = O((ln ln M) / ((ln M)^(3\/2)) sqrt(M)) = o(sqrt(M / (ln ln(M + 16)))). $

Combining the heavy and light bounds yields $L_(1, 1)(f) <= O(sqrt(M \/ ln ln(M + 16)))$. #h(1fr) $square$

= Random-order martingale covariance bound (Theorem 3 and Corollaries)

== Proof of Theorem 3

Let $T : {-1, 1}^n -> {-1, 1}$ be unate with a consistent variable dominance order, and let $f : {-1, 1}^n -> {-1, 1}$ be a De Morgan formula of leaf-size $M >= 1$. By flipping the signs of coordinates in which $T$ is non-increasing (which preserves $Cov(f, T)$, $max_i |hat(T)(i)|$, and De Morgan formula leaf-size $M$, as it only flips literal polarities at the leaves) and relabeling coordinates, we may assume without loss of generality that $T$ is monotone and satisfies
$ T(y, x_i = +1, x_j = -1) >= T(y, x_i = -1, x_j = +1) $
for all $1 <= i < j <= n$ and all $y in {-1, 1}^([n] without {i, j})$.

*Step 1 (Swap dominance on restrictions).* Let $S subset.eq [n]$ be any non-empty subset, let $x_(overline(S)) in {-1, 1}^(overline(S))$ be any assignment to $overline(S) := [n] without S$, and set $i^*(S) := min S$. We claim that for every $j in S$,
$ 0 <= hat(T|_(x_(overline(S))))(j) <= hat(T|_(x_(overline(S))))(i^*(S)). $
Indeed, monotonicity of $T$ implies $T|_(x_(overline(S)))$ is monotone, so $hat(T|_(x_(overline(S))))(j) = Inf_j (T|_(x_(overline(S)))) >= 0$. If $j = i^*(S)$, equality holds. For $j > i^*(S)$, letting $y$ range uniformly over ${-1, 1}^(S without {i^*(S), j})$,
$ hat(T|_(x_(overline(S))))(i^*(S)) - hat(T|_(x_(overline(S))))(j) = EE_(x_S) [T|_(x_(overline(S)))(x_S)(x_(i^*(S)) - x_j)] $
$ = 1 / 2 EE_y [T|_(x_(overline(S)))(y, x_(i^*(S)) = +1, x_j = -1) - T|_(x_(overline(S)))(y, x_(i^*(S)) = -1, x_j = +1)] >= 0. $

*Step 2 (Random-order martingale-difference orthogonality).* Let $pi in S_n$ be a uniformly random permutation independent of $x tilde unif({-1, 1}^n)$. For fixed $pi$, define the Doob martingales
$ M_k := EE[f(x) mid(|) x_(pi(1)), dots, x_(pi(k))], quad N_k := EE[T(x) mid(|) x_(pi(1)), dots, x_(pi(k))] quad (k = 0, 1, dots, n), $
with $M_0 = EE[f]$, $M_n = f(x)$, $N_0 = EE[T]$, $N_n = T(x)$. Because martingale differences are orthogonal ($EE[(M_k - M_(k-1))(N_ell - N_(ell-1))] = 0$ for $k != ell$), averaging over $pi$ gives
$ Cov(f, T) = EE[(M_n - M_0)(N_n - N_0)] = sum_(k=1)^n EE_(pi, x) [(M_k - M_(k-1))(N_k - N_(k-1))]. $
Fix $k in {1, dots, n}$ and let $m := n - k + 1 in {1, dots, n}$ be the number of unrevealed coordinates just before step $k$. Let $S := {pi(k), dots, pi(n)}$ be the live set ($|S| = m$). Then $S$ is uniformly distributed over $binom([n], m)$, and conditioned on $(S, x_(overline(S)))$, the next revealed coordinate $i := pi(k)$ is uniformly distributed over $S$ and independent of $x_S$. Given $(S, x_(overline(S)), i)$, we have $M_k - M_(k-1) = hat(f|_(x_(overline(S))))(i) dot x_i$ and $N_k - N_(k-1) = hat(T|_(x_(overline(S))))(i) dot x_i$. Since $x_i^2 = 1$, averaging over $i in S$ and $x_i$ yields
$ EE_(i in S, x_i) [(M_k - M_(k-1))(N_k - N_(k-1)) mid(|) S, x_(overline(S))] = 1 / m sum_(i in S) hat(f|_(x_(overline(S))))(i) dot hat(T|_(x_(overline(S))))(i). $

*Step 3 (Applying Theorem 2 and taking expectation over $x_(overline(S))$).* Define $phi(s) := sqrt(s \/ ln ln(s + 16))$ for $s >= 0$ (with $phi(0) = 0$). For each live set $S$, let $s(S)$ be the number of leaves of $f$ labeled by variables in $S$; note that $s(S)$ depends only on $S$, not on $x_(overline(S))$, and after substituting $x_(overline(S))$ and simplifying constants, $f|_(x_(overline(S)))$ has leaf-size $<= s(S)$. By Theorem 2 (with absolute constant $C > 0$; when $s(S) = 0$, $f|_(x_(overline(S)))$ is constant and $L_(1, 1) = 0 = C phi(0)$) and Step 1:
$ abs(1 / m sum_(i in S) hat(f|_(x_(overline(S))))(i) dot hat(T|_(x_(overline(S))))(i)) <= (L_(1, 1)(f|_(x_(overline(S))))) / m dot hat(T|_(x_(overline(S))))(i^*(S)) <= (C phi(s(S))) / m dot hat(T|_(x_(overline(S))))(i^*(S)). $
Since $s(S)$ and $i^*(S)$ are deterministic given $S$, taking expectation over $x_(overline(S))$ gives
$ EE_(x_(overline(S))) [hat(T|_(x_(overline(S))))(i^*(S))] = EE_(x_(overline(S))) [EE_(x_S) [T(x) x_(i^*(S))]] = hat(T)(i^*(S)) <= max_(i in [n]) |hat(T)(i)|. $

*Step 4 (Sublinear growth of $phi$, Jensen's inequality, and harmonic summation).* We claim that for all $0 <= s <= M$,
$ phi(s) <= phi(M) dot (s / M)^(1\/3). $
This is trivial for $s = 0$. For $s > 0$, it is equivalent to showing that $g(s) := phi(s) \/ s^(1\/3) = s^(1\/6) \/ sqrt(ln ln(s + 16))$ is strictly increasing on $(0, infinity)$. Differentiating $ln g(s) = (1\/6) ln s - (1\/2) ln ln ln(s + 16)$ yields
$ (d) / (d s) ln g(s) = 1 / (6 s) (1 - 3 / ((1 + 16\/s) ln(s + 16) ln ln(s + 16))). $
If $s in (0, 16]$, then $1 + 16\/s >= 2$, $ln(s + 16) > ln 16 > 2.77$, and $ln ln(s + 16) > ln(2.77) > 1.01$, so the denominator exceeds $5.5 > 3$. If $s > 16$, then $1 + 16\/s > 1$, $ln(s + 16) > ln 32 > 3.46$, and $ln ln(s + 16) > ln(3.46) > 1.24$, so the denominator exceeds $4.2 > 3$. Hence $(d\/d s) ln g(s) > 0$ for all $s > 0$, proving the claim.

Since each leaf of $f$ belongs to a uniformly random $S in binom([n], m)$ with probability $m\/n$, linearity of expectation gives $EE_S [s(S)] = (m\/n) M$. By concavity of $u |-> u^(1\/3)$ and Jensen's inequality,
$ EE_S [(s(S) / M)^(1\/3)] <= ((EE_S [s(S)]) / M)^(1\/3) = (m / n)^(1\/3). $
Summing over $m = 1, dots, n$ and using $sum_(m=1)^n m^(-2\/3) <= integral_0^n t^(-2\/3) d t = 3 n^(1\/3)$ yields
$ abs(Cov(f, T)) <= C phi(M) dot (max_(i in [n]) |hat(T)(i)|) dot n^(-1\/3) sum_(m=1)^n m^(-2\/3) <= 3 C phi(M) dot max_(i in [n]) |hat(T)(i)|, $
which completes the proof of Theorem 3. #h(1fr) $square$

== Proofs of Corollaries 3.1 and 3.2

*Proof of Corollary 3.1.* Let $T : {-1, 1}^n -> {-1, 1}$ be any symmetric threshold function. By symmetry, all degree-1 Fourier coefficients $hat(T)(i)$ are equal, so Parseval's identity $n dot hat(T)(1)^2 = sum_(i=1)^n hat(T)(i)^2 <= EE[T^2] = 1$ gives $max_(i in [n]) |hat(T)(i)| <= 1\/sqrt(n)$. Theorem 3 immediately yields $|Cov(f, T)| <= C' sqrt(M \/ (n ln ln(M + 16)))$ for an absolute constant $C' > 0$.

Now suppose $PP[f(x) = MAJ_n (x)] >= 1\/2 + gamma$, so $EE[f dot MAJ_n] >= 2 gamma$. If $n$ is odd, $EE[MAJ_n] = 0$ and therefore $Cov(f, MAJ_n) = EE[f dot MAJ_n] >= 2 gamma$ for every $gamma in (0, 1\/2]$. If $n$ is even (with $MAJ_n (x) = +1$ on ties), $|EE[MAJ_n]| = binom(n, n\/2) 2^(-n)$ and $|Cov(f, MAJ_n)| >= 2 gamma - |EE[f]||EE[MAJ_n]| >= 2 gamma - binom(n, n\/2) 2^(-n) >= gamma$ whenever $gamma >= binom(n, n\/2) 2^(-n)$. In both cases, $|Cov(f, MAJ_n)| >= gamma$, so
$ M / (ln ln(M + 16)) >= (gamma^2 n) / (C')^2. $
Writing $c_0 := (C')^(-2) > 0$ and $A := gamma^2 n > 0$, since $ln ln(M + 16) > 1$ we have $M >= c_0 A$, whence $ln ln(M + 16) >= ln ln(c_0 A + 16) = Omega(ln ln(A + 16))$, and substituting back gives $M >= c_0 A ln ln(M + 16) = Omega(gamma^2 n ln ln(gamma^2 n + 16))$. #h(1fr) $square$

*Proof of Corollary 3.2.* Define the normalized level-$j$ symmetric multilinear polynomial $P(x) := binom(n, j)^(-1\/2) sum_(|A| = j) chi_A (x)$, so $EE[P] = 0$ and $Cov(f, P) = EE[f P] = binom(n, j)^(-1\/2) sum_(|A| = j) hat(f)(A)$. Apply the random-order martingale identity of Theorem 3 to $(f, P)$: for any live set $S in binom([n], m)$ ($m = n - k + 1 in {1, dots, n}$), any revealed assignment $x_(overline(S))$, and every $i in S$, the degree-1 Fourier coefficient of $P|_(x_(overline(S)))$ at $i$ is *independent of $i$*:
$ hat(P|_(x_(overline(S))))(i) = binom(n, j)^(-1\/2) sum_(B subset.eq overline(S), |B| = j - 1) chi_B (x_(overline(S))) =: Q_S (x_(overline(S))) $
(with $Q_S equiv 0$ when $n - m < j - 1$). By Cauchy–Schwarz and Parseval over $x_(overline(S))$,
$ EE_(x_(overline(S))) [abs(Q_S (x_(overline(S))))] <= norm(Q_S)_2 = sqrt((binom(n - m, j - 1)) / (binom(n, j))) = sqrt(j / n dot (binom(n - m, j - 1)) / (binom(n - 1, j - 1))) <= sqrt(j / n), $
since $n - m <= n - 1$ for all $m >= 1$. Substituting $abs((1\/m) sum_(i in S) hat(f|_(x_(overline(S))))(i) hat(P|_(x_(overline(S))))(i)) <= (C phi(s(S)) \/ m) abs(Q_S (x_(overline(S))))$, taking expectation over $x_(overline(S))$, and repeating Step 4 of Theorem 3 ($phi(s(S)) <= phi(M)(s(S)\/M)^(1\/3)$, Jensen's inequality, and $sum_(m=1)^n m^(-2\/3) <= 3 n^(1\/3)$) yields
$ (1) / (sqrt(binom(n, j))) abs(sum_(|A| = j) hat(f)(A)) <= 3 C phi(M) sqrt(j / n) = O(sqrt((j M) / (n ln ln(M + 16)))), $
completing the proof of Corollary 3.2. #h(1fr) $square$

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] A. Tal. _Shrinkage of De Morgan formulae by spectral techniques._ Proceedings of the 55th Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2014, pp. 551–560. \
\[2\] B. W. Reichardt. _Reflections for quantum query algorithms._ Proceedings of the 22nd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA), 2011, pp. 560–569. \
\[3\] R. Beals, H. Buhrman, R. Cleve, M. Mosca, and R. de Wolf. _Quantum lower bounds by polynomials._ Journal of the ACM 48(4), 2001, pp. 778–797. \
\[4\] R. Impagliazzo and V. Kabanets. _Fourier concentration from shrinkage._ Computational Complexity 26(2), 2017, pp. 275–321 (preliminary version in CCC 2014). \
\[5\] R. Paturi. _On the degree of polynomials that approximate symmetric Boolean functions._ Proceedings of the 24th Annual ACM Symposium on Theory of Computing (STOC), 1992, pp. 468–474. \
\[6\] M. Dubiner and U. Zwick. _Amplification by read-once formulas._ SIAM Journal on Computing 23(1), 1994, pp. 15–38. \
\[7\] J. Håstad, A. Razborov, and A. Yao. _On the shrinkage exponent for read-once formulae._ Theoretical Computer Science 141(1–2), 1995, pp. 269–282. \
\[8\] L. G. Valiant. _Short monotone formulae for the majority function._ Journal of Algorithms 5(3), 1984, pp. 363–366.
