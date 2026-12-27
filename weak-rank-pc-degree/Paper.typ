#let author = "Daniel Berlin"
#let title = "Exact Polynomial Calculus Degree of the Weak Rank Principle: An Asymptotic Factor-of-2 Separation from Sum-of-Squares and Nullstellensatz"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.75in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let FF = $bb(F)$
#let RR = $bb(R)$
#let CC = $bb(C)$
#let ZZ = $bb(Z)$
#let QQ = $bb(Q)$
#let calF = $cal(F)$
#let PC = $upright("PC")$
#let NS = $upright("NS")$
#let SoS = $upright("SoS")$
#let WRank = $upright("WRank")$
#let Deg = $upright("Deg")$
#let rank = $op("rank")$
#let adj = $op("adj")$
#let Tr = $op("Tr")$
#let diag = $op("diag")$
#let span = $op("span")$
#let Syz = $upright("Syz")$
#let Koszul = $upright("Koszul")$
#let GL = $upright("GL")$
#let UU = $upright("U")$

#align(center)[
  #set par(justify: false)
  #text(size: 13.4pt, weight: "bold", hyphenate: false)[
    Exact Polynomial Calculus Degree of the Weak Rank Principle: \
    An Asymptotic Factor-of-2 Separation from Sum-of-Squares and Nullstellensatz
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/weak-rank-pc-degree")[github.com/dberlin/random-agent-research/tree/main/weak-rank-pc-degree]]
]

#v(0.45em)

*Abstract.* For an $m times m$ matrix $A$ over a field $FF$ with $rank(A) > r >= 1$, the *Weak Rank Principle* $WRank_(m, r)(A)$ is the unsatisfiable quadratic system $X Y = A$ in $2 m r$ commuting indeterminates $X in FF^(m times r)$ and $Y in FF^(r times m)$. Kunisky and Yu (2026) recently proved that over $RR$ the exact Sum-of-Squares ($SoS$) degree—and implicitly the Nullstellensatz ($NS$) degree—of $WRank_(m, r)(A)$ is $2 r + 2$, while Galesi, Grochow, Pitassi, and She (CCC 2023, Theorem 1.5) proved a Polynomial Calculus ($PC$) degree lower bound of $r\/2 + 1$ on $X Y = I_m$ over any field.
We determine the *exact Polynomial Calculus degree* of $WRank_(m, r)(A)$, proving that it equals $r + 2$ over every field of characteristic $0$ (and over every field for $r <= 4$), with an upper bound of $r + 2$ over every field for all $r >= 1$. This doubles the Galesi–Grochow–Pitassi–She lower bound to its exact value and establishes an *asymptotic factor-of-2 separation* ($r + 2$ versus $2 r + 2$, ratio $(2 r + 2)\/(r + 2) -> 2$) between dynamic Polynomial Calculus and static Sum-of-Squares and Nullstellensatz over the same field $RR$.
Our lower bound follows from a *Syzygy Rigidity Theorem* for matrix multiplication: every homogeneous syzygy of $g_(i, j) := (X Y)_(i, j)$ with coefficient degree $<= r - 1$ is a Koszul syzygy, whence $PC_(r + 1)(X Y - I_m) = NS_(r + 1)(X Y - I_m)$. As an immediate corollary, deriving any entry of $Y X = I_n$ from $X Y = I_n$ ($n >= 2$) requires $PC$ degree at least $n + 2$ (tight at $n = 2$ over every field, including characteristic $2$). We also give a short self-contained invariant-theoretic proof that $Deg_(NS\/FF)(WRank_(m, r)(A)) = 2 r + 2$ over every characteristic-$0$ field.

= Introduction, preliminaries, and main results

The proof complexity of elementary linear-algebraic principles—such as matrix rank bounds and the implication $X Y = I_n => Y X = I_n$—is a central benchmark for algebraic and semi-algebraic proof systems. Recent work has focused intensively on the *Weak Rank Principle* ($WRank$), which asserts that a matrix $A$ of rank strictly greater than $r$ cannot be factored as $X Y$ with inner dimension $r$:

- *Galesi, Grochow, Pitassi, and She* \[1\] (CCC 2023, Theorem 1.5) studied the algebraic proof complexity of Tensor Isomorphism and proved that refuting $X Y = I_m$ ($X in FF^(m times r)$, $Y in FF^(r times m)$, $1 <= r < m$) in Polynomial Calculus requires degree at least $r\/2 + 1$ over any field $FF$.
- *Garlík, Gryaznov, Ren, and Tzameret* \[2\] (Aug 2026) introduced the Weak Rank Principle as an algebraic generalization of the weak pigeonhole principle and proved exponential size lower bounds in $PC$ with Resolution ($upright("PCR")_(FF_2)$) and Sherali–Adams for Boolean and bamboo-tree encodings.
- *Kunisky and Yu* \[3\] (Nov 2026) studied the unconstrained real Weak Rank Principle $X Y^top = A$ ($rank(A) > r$) and the Right-Inverse $=>$ Left-Inverse principle ($X Y = I_n => Y X = I_n$) in the Sum-of-Squares ($SoS$) proof system, establishing exact $SoS$ degrees:
  $ Deg_SoS (WRank_(m, r)(A)) = 2 r + 2, quad Deg_SoS (X Y = I_n tack.r Y X = I_n) = 2 n + 2. $
  Because every degree-$d$ Nullstellensatz ($NS$) refutation over $RR$ is a degree-$d$ $SoS$ refutation, Kunisky and Yu implicitly established $Deg_(NS\/RR)(WRank_(m, r)(A)) = 2 r + 2$ as well.
- For context on the relative power of dynamic $PC$ and static $SoS$, *Berkholz* \[4\] (STACS 2018) proved that over Boolean variables, any degree-$d$ dynamic $PC$ refutation over $RR$ can be simulated by a degree-$2 d$ static $SoS$ refutation.

In this manuscript, we determine the exact $PC$ degree of $WRank_(m, r)(A)$, proving that it equals $r + 2$—halving the exact $SoS$ and $NS$ degree $2 r + 2$ asymptotically (ratio $(2 r + 2)\/(r + 2) -> 2$) and doubling the $r\/2 + 1$ lower bound of Galesi–Grochow–Pitassi–She \[1\] to the exact threshold in characteristic $0$ (and for $r <= 4$ over every field).

== Notation and proof systems

Let $FF$ be a field, let $m, r >= 1$ be integers, and let $X = (x_(i, k))_(1 <= i <= m, 1 <= k <= r)$ and $Y = (y_(k, j))_(1 <= k <= r, 1 <= j <= m)$ be matrices of $2 m r$ commuting indeterminates over $FF$. For $A in FF^(m times m)$, the *Weak Rank Principle* $WRank_(m, r)(A)$ is the system of $m^2$ quadratic polynomial equations
$ f_(i, j)(X, Y) := sum_(k=1)^r x_(i, k) y_(k, j) - A_(i, j) = 0 quad (1 <= i, j <= m). $
(Replacing $Y$ by $Y^top$ matches Kunisky–Yu's $X Y^top = A$ identically.) We write $[n] := {1, dots, n}$.

In *Polynomial Calculus* ($PC\/FF$), starting from axioms $calF subset.eq FF[X, Y]$, a derivation of degree at most $D$ is a sequence of polynomials of total degree $<= D$ in which each line is either an axiom in $calF$, an $FF$-linear combination of earlier lines, or $z dot p$ for a variable $z in X union Y$ and an earlier line $p$ with $deg(p) <= D - 1$. We write $PC_D (calF)$ for the $FF$-vector space of all polynomials derivable from $calF$ in $PC$ degree $<= D$, and $Deg_(PC\/FF)(calF) := min { D : 1 in PC_D (calF) }$.

In *Nullstellensatz* ($NS\/FF$), for $calF = {f_1, dots, f_s}$ we define
$ NS_D (calF) := { sum_(alpha = 1)^s q_alpha f_alpha : q_alpha in FF[X, Y], deg(q_alpha f_alpha) <= D }, $
with $NS_1 (calF) := {0}$ when every axiom has degree $>= 2$, and $Deg_(NS\/FF)(calF) := min { D : 1 in NS_D (calF) }$. Clearly $NS_D (calF) subset.eq PC_D (calF)$ for all $D$, so $Deg_(PC\/FF)(calF) <= Deg_(NS\/FF)(calF)$.

== Main results

Table 1 summarizes the exact degrees and structural theorems proved in this paper.

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (0.95in, 2.25in, 1.55in, 1.75in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.6pt,
  [*Result*], [*System / scope*], [*Bound / identity*], [*Field hypothesis*],
  [Theorem 1(1)], [$WRank_(m, r)(A)$, $rank(A) > r >= 1$], [$Deg_(PC\/FF) <= r + 2$], [Every field $FF$],
  [Theorem 1(2)], [$WRank_(m, r)(A)$, $rank(A) > r >= 1$], [$Deg_(PC\/FF) = r + 2$], [$upright("char")(FF) = 0$; any $FF$ for $r <= 4$],
  [Theorem 1(3)], [$WRank_(m, r)(A)$, $rank(A) > r >= 1$], [$Deg_(NS\/FF) = 2 r + 2$], [$upright("char")(FF) = 0$ (upper: any $FF$)],
  [Theorem 2], [Homogeneous syzygies of $g_(i, j) = (X Y)_(i, j)$], [$deg(q) <= r - 1 =>$ Koszul; $PC_(r+1) = NS_(r+1)$], [$upright("char")(FF) = 0$; any $FF$ for $r <= 4$],
  [Corollary 3], [$X Y = I_n tack.r (Y X)_(a, b) = delta_(a, b)$, $n >= 2$], [$Deg_(PC\/FF) >= n + 2$ (tight for $n = 2$)], [$upright("char")(FF) = 0$; any $FF$ for $n <= 4$ (tight $n = 2$: any $FF$)],
)
#v(0.15em)
#text(size: 8.2pt)[*Table 1:* Summary of main results.]
]
]

*Theorem 1 (Exact $PC$ and $NS$ Degrees of $WRank_(m, r)(A)$).* _Let $m > r >= 1$ and let $A in FF^(m times m)$ satisfy $rank(A) > r$._
1. _($PC$ upper bound, every field $FF$.) $Deg_(PC\/FF)(WRank_(m, r)(A)) <= r + 2$._
2. _(Exact $PC$ degree.) If $upright("char")(FF) = 0$ (for all $r >= 1$), or if $r <= 4$ (over any field $FF$), then_
   $ Deg_(PC\/FF)(WRank_(m, r)(A)) = r + 2. $
3. _(Exact $NS$ degree.) Over every field $FF$, $Deg_(NS\/FF)(WRank_(m, r)(A)) <= 2 r + 2$; if $upright("char")(FF) = 0$, then_
   $ Deg_(NS\/FF)(WRank_(m, r)(A)) = 2 r + 2. $

*Corollary 1.1 (Asymptotic Factor-of-2 Separation of Dynamic $PC$ from Static $SoS$ and $NS$ over $RR$).* _For every $m > r >= 1$ and every $A in RR^(m times m)$ with $rank(A) > r$, combining Theorem 1 with Kunisky–Yu \[3\] gives_
$ Deg_(PC\/RR)(WRank_(m, r)(A)) = r + 2 < 2 r + 2 = Deg_SoS (WRank_(m, r)(A)) = Deg_(NS\/RR)(WRank_(m, r)(A)), $
_an asymptotic factor-of-2 degree separation ($(2 r + 2)\/(r + 2) -> 2$ as $r -> infinity$) over the same field $RR$. (On Boolean systems, Berkholz \[4\] proved that static $SoS$ simulates degree-$d$ dynamic $PC$ in degree $2 d$; Corollary 1.1 exhibits an analogous asymptotic factor-of-2 gap on unrestricted real quadratic equations.)_

*Theorem 2 (Syzygy Rigidity of Matrix Multiplication $X Y$).* _Let $m, r >= 1$, and let $FF$ be a field of characteristic $0$ (or arbitrary characteristic if $r <= 4$). Set $g_(i, j) := (X Y)_(i, j) = sum_(k=1)^r x_(i, k) y_(k, j) in FF[X, Y]$. Every homogeneous syzygy_
$ sum_(i, j = 1)^m q_(i, j)(X, Y) g_(i, j)(X, Y) = 0 quad "with" deg(q_(i, j)) <= r - 1 $
_is a *Koszul syzygy*: there exist homogeneous polynomials $c_((i, j), (a, b)) in FF[X, Y]$ of degree $deg(q_(i, j)) - 2$ (zero if $deg(q_(i, j)) < 2$) satisfying $c_((i, j), (a, b)) = -c_((a, b), (i, j))$ and $c_((i, j), (i, j)) = 0$ such that_
$ q_(i, j) = sum_(a, b = 1)^m c_((i, j), (a, b)) g_(a, b) quad (1 <= i, j <= m). $
_Consequently, under the same characteristic hypotheses,_
$ PC_(r + 1)(X Y - I_m) = NS_(r + 1)(X Y - I_m). $

*Corollary 3 (Right-Inverse $=>$ Left-Inverse $PC$ Lower Bound and Tightness at $n = 2$).* _For every $n >= 2$ and every field $FF$ of characteristic $0$ (or arbitrary characteristic if $n <= 4$), deriving any entry $(Y X)_(a, b) - delta_(a, b) = 0$ from $X Y = I_n$ ($X, Y in FF^(n times n)$) requires $PC$ degree at least $n + 2$:_
$ Deg_(PC\/FF)(X Y = I_n tack.r (Y X)_(a, b) = delta_(a, b)) >= n + 2. $
_For $n = 2$, this bound is tight over *every* field $FF$ (including $upright("char")(FF) = 2$): all four entries $(Y X)_(a, b) - delta_(a, b)$ lie in $PC_4 (X Y - I_2)$._

= Proof of Theorem 1(1): $PC$ upper bound $<= r + 2$ over every field

We construct an explicit degree-$(r + 2)$ $PC$ refutation of $WRank_(m, r)(A)$ using only integer cofactor identities, so it holds over every field $FF$.

*Step 1 (Reduction to $I_(r + 1)$).* Since $rank(A) > r$, choose an invertible $(r + 1) times (r + 1)$ submatrix $B = A_(I, J)$ with $|I| = |J| = r + 1$. Relabeling rows so that $I = [r + 1]$, let $B^(-1) = (beta_(j, ell))_(j in J, ell in [r + 1])$ and define the homogeneous linear forms $tilde(y)_(k, ell) := sum_(j in J) beta_(j, ell) y_(k, j)$ ($1 <= k <= r$, $1 <= ell <= r + 1$). Taking $FF$-linear combinations of the axioms $f_(i, j)$ derives, in degree $2$:
$ tilde(f)_(i, ell) := sum_(j in J) beta_(j, ell) f_(i, j) = sum_(k=1)^r x_(i, k) tilde(y)_(k, ell) - delta_(i, ell) = 0 quad (1 <= i, ell <= r + 1). $
Multiplying any derived polynomial $p$ by a linear form $tilde(y)_(k, ell)$ is an $FF$-linear combination of single-variable multiplications $y_(k, j) dot p$, increasing degree by at most $1$.

*Step 2 (Deriving $Delta_r = 0$ in degree $r + 2$).* Let $U := (x_(i, k))_(1 <= i, k <= r)$, $Delta_r := det(U)$ (degree $r$), and $C_(k, i) := (adj(U))_(k, i) = (-1)^(i + k) det(U^((i, k)))$ (degree $r - 1$). Over $ZZ$ (hence over every field $FF$), $adj(U) dot U = Delta_r I_r$. For each $k in [r]$, multiply each axiom $tilde(f)_(i, r + 1)$ (degree $2$) term-by-term by $C_(k, i)$ (degree $r - 1$) and sum over $i = 1, dots, r$. Every intermediate line has degree $<= (r - 1) + 2 = r + 1$, deriving
$ sum_(i=1)^r C_(k, i) tilde(f)_(i, r + 1) = sum_(s=1)^r (sum_(i=1)^r C_(k, i) x_(i, s)) tilde(y)_(s, r + 1) = Delta_r dot tilde(y)_(k, r + 1) = 0 quad (1 <= k <= r). $
Multiply each derived equation $Delta_r tilde(y)_(k, r + 1) = 0$ by $x_(r + 1, k)$ (degree $r + 2$), sum over $k in [r]$, and subtract $Delta_r dot tilde(f)_(r + 1, r + 1)$ (constructed term-by-term from $tilde(f)_(r + 1, r + 1)$ in degree $<= r + 2$):
$ sum_(k=1)^r x_(r + 1, k) (Delta_r tilde(y)_(k, r + 1)) - Delta_r (sum_(k=1)^r x_(r + 1, k) tilde(y)_(k, r + 1) - 1) = Delta_r = 0. $
Thus $Delta_r in PC_(r + 2)(WRank_(m, r)(A))$.

*Step 3 (Descending induction on $s = r, r - 1, dots, 1$).* Let $U^((s)) := (x_(i, k))_(1 <= i <= s, 1 <= k <= r)$ be the top $s times r$ submatrix of $X_I$. We prove by downward induction on $s = r, r - 1, dots, 1$ that every $s times s$ minor of $U^((s))$ lies in $PC_(r + 2)(WRank_(m, r)(A))$.
- *Base case $s = r$:* The unique $r times r$ minor of $U^((r)) = U$ is $Delta_r$, derived in Step 2.
- *Inductive step ($s -> s - 1$, for $s >= 2$):* Assume every $s times s$ minor of $U^((s))$ has been derived. Let $K = {k_1 < dots < k_s} subset.eq [r]$ be any $s$-subset of columns, let $M := U^((s))_([s], K)$ ($s times s$), and let $C^((s))_(a, i)$ ($1 <= a, i <= s$) be the $(s - 1) times (s - 1)$ cofactors of $M$ (degree $s - 1$). For any $a, ell in [s]$, multiply $tilde(f)_(i, ell)$ term-by-term by $C^((s))_(a, i)$ (staying in degree $<= s + 1 <= r + 1$) and sum over $i = 1, dots, s$:
  $ sum_(i=1)^s C^((s))_(a, i) tilde(f)_(i, ell) = sum_(j=1)^r (sum_(i=1)^s C^((s))_(a, i) x_(i, j)) tilde(y)_(j, ell) - C^((s))_(a, ell). $
  For each $j in [r]$, $D_j := sum_(i=1)^s C^((s))_(a, i) x_(i, j)$ is the determinant of the $s times s$ matrix obtained from $M$ by replacing column $a$ with column $j$ of $U^((s))$: it vanishes identically if $j in K without {k_a}$, and equals (up to sign) an $s times s$ minor of $U^((s))$ otherwise. By the induction hypothesis, each $D_j = 0$ is already derived; multiplying each $D_j$ by $tilde(y)_(j, ell)$ (degree $s + 1 <= r + 1$) and subtracting derives $C^((s))_(a, ell) = 0$. Varying $K$, $a$, and $ell$ derives every $(s - 1) times (s - 1)$ minor of $U^((s))$—and in particular of $U^((s - 1))$—in degree $<= s + 1 <= r + 1$.

*Step 4 (Final contradiction).* At $s = 1$, every $1 times 1$ minor of $U^((1))$ is derived, i.e., $x_(1, 1) = dots = x_(1, r) = 0$. Multiplying $x_(1, k) = 0$ by $tilde(y)_(k, 1)$ (degree $2$), summing over $k in [r]$, and subtracting $tilde(f)_(1, 1) = sum_(k=1)^r x_(1, k) tilde(y)_(k, 1) - 1$ derives $1 = 0$ in total $PC$ degree $r + 2$. #h(1fr) $square$

= Proof of Theorem 2: Syzygy Rigidity of $X Y$

We induct on $r >= 1$, uniformly over all $m >= 1$. Denote by $S(r)$ the statement that over the stated field $FF$, for every $m >= 1$, every homogeneous syzygy $sum_(i, j = 1)^m q_(i, j) g_(i, j) = 0$ with $deg(q_(i, j)) <= r - 1$ is Koszul.

For each $k in [r]$, let $deg_k^X$ be the degree in column $k$ of $X$ and $deg_k^Y$ the degree in row $k$ of $Y$, and define the *torus weight* $e_k := deg_k^X - deg_k^Y in ZZ$. Since every term $x_(i, k) y_(k, j)$ of $g_(i, j) = sum_(k=1)^r x_(i, k) y_(k, j)$ has $(X, Y)$-bidegree $(1, 1)$ and torus weight $bold(e) = (0, dots, 0)$, any homogeneous syzygy $sum_(i, j) q_(i, j) g_(i, j) = 0$ of coefficient degree $d <= r - 1$ decomposes into independent syzygies of fixed $(X, Y)$-bidegree $(d_X, d_Y)$ (with $d = d_X + d_Y <= r - 1$) and fixed torus weight $bold(e) = (e_1, dots, e_r) in ZZ^r$.

*Base case $r = 1$.* Here $d = 0$, so $q_(i, j) in FF$ are constants. Because $g_(i, j) = x_(i, 1) y_(1, j)$ are distinct monomials, $sum_(i, j) q_(i, j) g_(i, j) = 0$ forces $q_(i, j) = 0$ for all $i, j$ (trivially Koszul over every field $FF$).

*Inductive step ($r - 1 -> r$, for $r >= 2$).* Write $u_i := x_(i, r)$, $v_j := y_(r, j)$, $X = (X', u)$, and $Y = vec(Y', v^top)$, so that $g_(i, j) = g'_(i, j) + u_i v_j$ where $g'_(i, j) = (X' Y')_(i, j)$. We consider three cases.

*Case 1 ($bold(e) != bold(0)$, arbitrary field $FF$).* Permuting the inner indices $[r]$ and, if necessary, swapping $(X, Y) <-> (Y^top, X^top)$, we may assume without loss of generality that $e_r > 0$. Since every monomial of $q_(i, j)$ has total degree $d$ and satisfies $deg_u - deg_v = e_r > 0$, its $(u, v)$-bidegree has the form $(e_r + t, t)$ for an integer $0 <= t <= floor((d - e_r)\/2)$. Expand
$ q_(i, j) = sum_(t = 0)^(floor((d - e_r)\/2)) q_(i, j)^((e_r + t, t)), $
where $q_(i, j)^((e_r + t, t))$ is homogeneous of $(u, v)$-bidegree $(e_r + t, t)$ and $(X', Y')$-degree $d - e_r - 2 t$. We prove by induction on $t = 0, 1, dots, floor((d - e_r)\/2)$ that subtracting Koszul syzygies of $g$ reduces $q^((e_r + t', t')) = 0$ for all $t' <= t$.

Assume $q^((e_r + t', t')) = 0$ for all $t' < t$. Then the $(u, v)$-bidegree $(e_r + t, t)$ component of $sum_(i, j) q_(i, j) (g'_(i, j) + u_i v_j) = 0$ is
$ sum_(i, j = 1)^m q_(i, j)^((e_r + t, t)) g'_(i, j) = 0. $
Its $(X', Y')$-degree is $d - e_r - 2 t <= d - 1 <= r - 2 = (r - 1) - 1$. Applying the induction hypothesis $S(r - 1)$ to the coefficient of each $(u, v)$-monomial of bidegree $(e_r + t, t)$ yields antisymmetric polynomials $c_((i, j), (a, b))$ (homogeneous of $(u, v)$-bidegree $(e_r + t, t)$ and total degree $d - 2$; zero if $d - e_r - 2 t < 2$) such that $q_(i, j)^((e_r + t, t)) = sum_(a, b) c_((i, j), (a, b)) g'_(a, b)$. Subtracting the full Koszul syzygy $sum_(a, b) c_((i, j), (a, b)) (g'_(a, b) + u_a v_b)$ from $q_(i, j)$ preserves total degree $d$, torus weight $bold(e)$ (in particular excess $e_r$), and $q^((e_r + t', t')) = 0$ for all $t' < t$, while eliminating $q^((e_r + t, t))$ (any newly created term $c_((i, j), (a, b)) u_a v_b$ has $(u, v)$-bidegree $(e_r + t + 1, t + 1)$, which has $t + 1 <= floor((d - e_r)\/2)$ whenever $c != 0$). After $t = floor((d - e_r)\/2)$, we have $q = 0$, so the original syzygy is Koszul.

*Case 2a ($bold(e) = bold(0)$ and $d <= r - 2$, arbitrary field $FF$).* Expand $q_(i, j) = sum_(t = 0)^(floor(d\/2)) q_(i, j)^((t, t))$ by $(u, v)$-bidegree $(t, t)$. At step $t$, the $(X', Y')$-degree of $q_(i, j)^((t, t))$ is $d - 2 t <= r - 2 = (r - 1) - 1$, so the identical induction on $t = 0, 1, dots, floor(d\/2)$ invoking $S(r - 1)$ shows that $q$ is Koszul.

(Note that when $r$ is even, $bold(e) = bold(0)$ implies $d_X - d_Y = sum_k e_k = 0$, so $d = 2 d_X$ is even and $d <= r - 1$ automatically forces $d <= r - 2$. In particular, for $r = 4$ only Case 1 and Case 2a occur, invoking only $S(3)$, so $S(4)$ holds over every field $FF$ once $S(3)$ does.)

*Case 2b ($bold(e) = bold(0)$ and $d = r - 1$, so $r = 2 t + 1$ is odd and $d_X = d_Y = t$).*
- *Subcase $r = 3, t = 1$ (arbitrary field $FF$).* Write $q_(i, j) = sum_(k=1)^3 sum_(a, b = 1)^m lambda_(i, j; a, b)^((k)) x_(a, k) y_(k, b)$. For any $k_1 != k_2 in {1, 2, 3\}$ and any $a, b, c, d in [m]$, extracting the coefficient of $x_(a, k_1) y_(k_1, b) x_(c, k_2) y_(k_2, d)$ in $sum_(i, j) q_(i, j) g_(i, j) = 0$ gives
  $ lambda_(c, d; a, b)^((k_1)) + lambda_(a, b; c, d)^((k_2)) = 0. $
  Taking $(k_1, k_2) = (1, 2)$ and $(3, 2)$ gives $lambda_(c, d; a, b)^((1)) = -lambda_(a, b; c, d)^((2)) = lambda_(c, d; a, b)^((3))$, and similarly $(k_1, k_2) = (2, 3)$ and $(1, 3)$ gives $lambda^((2)) = lambda^((1))$. Hence $lambda^((1)) = lambda^((2)) = lambda^((3)) =: lambda$ satisfies $lambda_(c, d; a, b) = -lambda_(a, b; c, d)$; moreover, the coefficient of $x_(a, 1)^2 y_(1, b)^2$ yields $lambda_(a, b; a, b) = 0$ (even in characteristic $2$). Thus $q_(i, j) = sum_(a, b) lambda_(i, j; a, b) g_(a, b)$ is Koszul.

- *General odd $r = 2 t + 1 >= 3$ ($upright("char")(FF) = 0$).* Let $K subset.eq FF$ be the finitely generated subfield over $QQ$ containing all coefficients of $q$, and choose a field embedding $K arrow.hook CC$. Consider the finite-dimensional $GL_r (CC)$-module
  $ M := Syz(g)_((t, t)) \/ Koszul(g)_((t, t)) $
  under the right-left action $(X, Y) |-> (X G, G^(-1) Y)$, which leaves every $g_(i, j) = (X Y)_(i, j)$ invariant. By Case 1, every nonzero torus weight space $M_(bold(e))$ ($bold(e) != bold(0)$) vanishes, so $M = M_(bold(0))$.

  For any elementary matrix $E_(a, b)(lambda) = I_r + lambda e_(a, b)$ ($a != b$, $lambda in CC$), the substitution $(X, Y) |-> (X E_(a, b)(lambda), E_(a, b)(-lambda) Y)$ maps $x_(i, b) |-> x_(i, b) + lambda x_(i, a)$ and $y_(a, j) |-> y_(a, j) - lambda y_(b, j)$, shifting torus weights by $+(bold(e)_a - bold(e)_b)$ per power of $lambda$. Thus for any $v in M = M_(bold(0))$,
  $ E_(a, b)(lambda) dot v = sum_(s >= 0) lambda^s v_s, quad v_s in M_(s(bold(e)_a - bold(e)_b)) = {0} quad (s >= 1). $
  Hence every elementary matrix $E_(a, b)(lambda)$ acts trivially on $M$, and every diagonal matrix acts trivially on $M_(bold(0))$; since elementary and diagonal matrices generate $GL_r (CC)$, all of $GL_r (CC)$ acts trivially on $M$.

  Averaging $q$ over the compact unitary group $UU(r) subset GL_r (CC)$ with respect to Haar measure produces a $UU(r)$-invariant—hence, by Zariski density of $UU(r)$ in $GL_r (CC)$, $GL_r (CC)$-invariant—syzygy $overline(q) in Syz(g)_((t, t))^(GL_r)$ with $[overline(q)] = [q]$ in $M$. By the First Fundamental Theorem of Invariant Theory for $GL_r$ \[5\], there exist homogeneous polynomials $P_(i, j) in CC[Z]$ of degree $t$ in an $m times m$ matrix of indeterminates $Z = (Z_(i, j))$ such that $overline(q)_(i, j)(X, Y) = P_(i, j)(X Y)$. Then $F(Z) := sum_(i, j = 1)^m P_(i, j)(Z) Z_(i, j) in CC[Z]$ has degree $t + 1 <= r$ (as $r = 2 t + 1 >= 3$) and vanishes on all rank-$<= r$ matrices $Z = X Y$.

*Lemma 3.1 (Low-Degree Vanishing on Rank-$<= r$ Matrices).* _Any polynomial $F(Z) in CC[Z]$ of total degree $D <= r$ that vanishes on all $m times m$ matrices of rank $<= r$ is identically $0$._

*Proof.* If $F != 0$, pick a monomial of $F$ with nonzero coefficient; it involves entries from at most $D <= r$ rows of $Z$. Setting all other rows of $Z$ to $0$ yields matrices of rank $<= D <= r$ on which $F$ must vanish, contradicting that the restriction of $F$ to those rows is a nonzero polynomial over the infinite field $CC$. #h(1fr) $square$

Applying Lemma 3.1 to $F(Z) = sum_(i, j) P_(i, j)(Z) Z_(i, j)$ gives $sum_(i, j) P_(i, j)(Z) Z_(i, j) = 0$ identically in $CC[Z]$. Since the entries $Z_(i, j)$ are independent indeterminates, $(P_(i, j)(Z))$ is a Koszul syzygy of $(Z_(i, j))$; substituting $Z = X Y$ shows $overline(q) in Koszul(g)_((t, t))$, so $[q] = [overline(q)] = 0$ in $M$. Hence $q$ is a Koszul syzygy over $CC$, and therefore over $FF$ (since membership in $Koszul(g)_((t, t))$ is a linear system with coefficients in $FF$). This completes the induction for Syzygy Rigidity.

To deduce $PC_(r + 1)(X Y - I_m) = NS_(r + 1)(X Y - I_m)$, we establish the following consequence.

*Lemma 3.2 (Degree-Drop Lemma).* _Let $f_(i, j) := g_(i, j) - delta_(i, j)$ ($1 <= i, j <= m$), and set $NS_d := NS_d (X Y - I_m)$ for $d >= 2$ and $NS_1 := {0}$. Under the hypotheses of Theorem 2, for every $2 <= d <= r + 1$ and every $p in NS_d$: if $deg(p) <= d - 1$, then $p in NS_(d - 1)$._

*Proof.* Write $p = sum_(i, j) q_(i, j) f_(i, j)$ with $deg(q_(i, j)) <= d - 2 <= r - 1$, and decompose $q_(i, j) = q_(i, j)^"top" + q_(i, j)^"low"$, where $q_(i, j)^"top"$ is homogeneous of degree $d - 2$ and $deg(q_(i, j)^"low") <= d - 3$. Since $deg(p) <= d - 1$, the degree-$d$ homogeneous part of $p$ vanishes: $sum_(i, j) q_(i, j)^"top" g_(i, j) = 0$. By Syzygy Rigidity, there exist antisymmetric $c_((i, j), (a, b))$ of degree $d - 4$ (with $c = 0$ if $d <= 3$) such that $q_(i, j)^"top" = sum_(a, b) c_((i, j), (a, b)) g_(a, b)$. Then
$ sum_(i, j) q_(i, j)^"top" f_(i, j) = sum_(i, j, a, b) c_((i, j), (a, b)) (f_(a, b) + delta_(a, b)) f_(i, j) = sum_(i, j) (sum_(a=1)^m c_((i, j), (a, a))) f_(i, j) in NS_(d - 1), $
because $sum_(i, j, a, b) c_((i, j), (a, b)) f_(a, b) f_(i, j) = 0$ by antisymmetry of $c$ and $deg(sum_a c_((i, j), (a, a))) <= d - 4 <= d - 3$. Adding $sum_(i, j) q_(i, j)^"low" f_(i, j) in NS_(d - 1)$ yields $p in NS_(d - 1)$. #h(1fr) $square$

Now every axiom $f_(i, j)$ lies in $NS_2 subset.eq NS_(r + 1)$; $NS_(r + 1)$ is closed under $FF$-linear combinations; and if $p in NS_(r + 1)$ has $deg(p) <= r$, then $p in NS_r$ by Lemma 3.2, whence $z dot p in NS_(r + 1)$ for every variable $z in X union Y$. By induction on derivation length, $PC_(r + 1)(X Y - I_m) = NS_(r + 1)(X Y - I_m)$, completing the proof of Theorem 2. #h(1fr) $square$

= Proofs of Theorem 1(2)–(3) and Corollary 3

== Reduction from general $A$ to $I_rho$

Given $A in FF^(m times m)$ of rank $rho > r$, choose $P, Q in GL_m (FF)$ such that $P A Q = diag(I_rho, 0)$. The invertible homogeneous linear change of variables $(X, Y) |-> (P^(-1) X, Y Q^(-1))$ together with the invertible linear transformation of axioms $f |-> P f Q$ preserves both $PC$ and $NS$ degrees identically. Setting the last $m - rho$ rows of $X$ and columns of $Y$ to $0$ cannot increase $PC$ or $NS$ degree and reduces the system to $X Y = I_rho$ ($X in FF^(rho times r)$, $Y in FF^(r times rho)$).

== Proof of Theorem 1(2)

Under the hypotheses of Theorem 2 ($upright("char")(FF) = 0$ for all $r >= 1$, or arbitrary $FF$ for $r <= 4$), we have $PC_(r + 1)(X Y - I_rho) = NS_(r + 1)(X Y - I_rho)$. If $1 in NS_(r + 1)(X Y - I_rho)$, then since $deg(1) = 0 <= r$, iterating Lemma 3.2 from $d = r + 1$ down to $d = 2$ yields $1 in NS_1 = {0}$, a contradiction. Hence $1 in.not PC_(r + 1)(X Y - I_rho)$, so $Deg_(PC\/FF)(WRank_(m, r)(A)) >= r + 2$. Together with Theorem 1(1), this gives $Deg_(PC\/FF)(WRank_(m, r)(A)) = r + 2$. #h(1fr) $square$

== Proof of Theorem 1(3)

*Upper bound ($<= 2 r + 2$, every field $FF$).* In the polynomial ring $FF[E]$ over an $(r + 1) times (r + 1)$ matrix of indeterminates $E = (E_(i, j))$, the polynomial $det(I_(r + 1) + E) - 1$ has degree $r + 1$ and zero constant term, so it admits a representation $det(I_(r + 1) + E) - 1 = sum_(i, j = 1)^(r + 1) Q_(i, j)(E) E_(i, j)$ with $deg_E (Q_(i, j)) <= r$. Passing to an invertible $(r + 1) times (r + 1)$ submatrix $B$ of $A$ as in Step 1 of Section 2 (yielding the linear-combination axioms $tilde(f)_(i, ell) = (X_I tilde(Y))_(i, ell) - delta_(i, ell)$) and substituting $E = X_I tilde(Y) - I_(r + 1)$ (each entry of degree $2$ in $(X, Y)$) into the identity $det(X_I tilde(Y)) equiv 0$ (since $X_I$ has only $r < r + 1$ columns) gives
$ -1 = sum_(i, j = 1)^(r + 1) Q_(i, j)(X_I tilde(Y) - I_(r + 1)) dot tilde(f)_(i, j) in NS_(2 r + 2)(WRank_(m, r)(A)). $

*Lower bound ($>= 2 r + 2$, $upright("char")(FF) = 0$).* By the reduction to $I_rho$, suppose $1 = sum_(i, j = 1)^rho q_(i, j)(X, Y) ((X Y)_(i, j) - delta_(i, j))$ with $deg(q_(i, j)) <= 2 r - 1$. Embedding the finitely generated coefficient subfield into $CC$ and averaging over $UU(r)$ yields $GL_r (CC)$-invariant polynomials $overline(q)_(i, j)(X, Y) = P_(i, j)(X Y)$ (by \[5\]) with $deg_Z (P_(i, j)) <= floor((2 r - 1)\/2) = r - 1$. Then $F(Z) := 1 - sum_(i, j = 1)^rho P_(i, j)(Z)(Z_(i, j) - delta_(i, j)) in CC[Z]$ has degree $<= r$ in $Z$ and vanishes on all rank-$<= r$ matrices $Z = X Y$. By Lemma 3.1, $F(Z) equiv 0$; evaluating at $Z = I_rho$ gives $1 = F(I_rho) = 0$, a contradiction. #h(1fr) $square$

== Proof of Corollary 3

*Lower bound ($>= n + 2$).* Apply Theorem 2 with $m = r = n >= 2$: $PC_(n + 1)(X Y - I_n) = NS_(n + 1)(X Y - I_n)$. If $(Y X)_(a, b) - delta_(a, b) in NS_(n + 1)(X Y - I_n)$, then since $deg((Y X)_(a, b) - delta_(a, b)) = 2$, iterating Lemma 3.2 from $d = n + 1$ down to $d = 3$ forces $(Y X)_(a, b) - delta_(a, b) in NS_2 (X Y - I_n) = span_FF {(X Y)_(i, j) - delta_(i, j)}$. This is impossible:
- For $a != b$, $(Y X)_(a, b)$ has torus weight $bold(e)_b - bold(e)_a != bold(0)$, whereas every $(X Y)_(i, j) - delta_(i, j)$ has torus weight $bold(0)$.
- For $a = b$ (with $n >= 2$), choose $c != a$. In $(Y X)_(a, a) - 1 = sum_(k=1)^n y_(a, k) x_(k, a) - 1$, the monomial $x_(c, a) y_(a, c)$ has coefficient $1$ while $x_(c, c) y_(c, c)$ has coefficient $0$; among all $(X Y)_(i, j) - delta_(i, j)$, only $(X Y)_(c, c) - 1$ contains $x_(c, a) y_(a, c)$, and it also contains $x_(c, c) y_(c, c)$ with coefficient $1$.

*Tightness for $n = 2$ over every field $FF$ (including $upright("char")(FF) = 2$).* Let $T := Y X - I_2$ and $F := X Y - I_2$. We give an explicit 3-step derivation of all four entries of $T$ in $PC_4 (F)$ using only integer coefficients (valid in every characteristic, without dividing by $2$):
1. *Off-diagonal entries and diagonal equality in $NS_4 (F) subset.eq PC_4 (F)$.* For any $2 times 2$ integer matrix $A$ with $Tr(A) = 0$, using $adj(X) X = (det X) I_2$, $Y adj(Y) = (det Y) I_2$, and $adj(X) adj(Y) = adj(Y X)$, we have the exact $ZZ$-polynomial identity
   $ Tr(adj(Y) A adj(X) (X Y - I_2)) = (det X)(det Y) Tr(A) - Tr(A adj(Y X)) = -Tr(A adj(Y X)). $
   Since $adj(Y) A adj(X)$ has degree $2$ and $F$ has degree $2$, the left-hand side lies in $NS_4 (F) subset.eq PC_4 (F)$. Evaluating at $A = E_(2, 1)$, $E_(1, 2)$, and $H := diag(1, -1)$ yields
   $ T_(1, 2), quad T_(2, 1), quad T_(1, 1) - T_(2, 2) in NS_4 (F) subset.eq PC_4 (F), $
   each of degree $2$.
2. *Deriving $t X = 0$ in degree $3$.* Set $t := T_(1, 1) = (Y X)_(1, 1) - 1$ (degree $2$). Every entry of
   $ T - t I_2 = mat(0, T_(1, 2); T_(2, 1), T_(2, 2) - T_(1, 1)) $
   has been derived in $PC_4 (F)$ and has degree $2$. Multiplying its entries by the variables of $X$ (staying in degree $3$) and subtracting from the degree-$3$ axiom consequences $(X Y - I_2) X$ via the matrix identity $X T = X(Y X - I_2) = (X Y - I_2) X$ derives all four entries of
   $ t X = (X Y - I_2) X - X(T - t I_2) in PC_4 (F)^(2 times 2), $
   each of degree $3$.
3. *Deriving $t I_2 = 0$ in degree $4$.* Multiplying the derived degree-$3$ entries of $t X$ on the right by $Y$ (degree $4$) and subtracting $t(X Y - I_2)$ (constructed term-by-term from the degree-$2$ axioms $X Y - I_2$ by multiplying by each monomial of the degree-$2$ polynomial $t$, staying in degree $<= 4$) derives
   $ (t X) Y - t (X Y - I_2) = t I_2 in PC_4 (F)^(2 times 2). $
   Thus $T_(1, 1) = t in PC_4 (F)$, and hence $T_(2, 2) = T_(1, 1) - (T_(1, 1) - T_(2, 2)) in PC_4 (F)$. #h(1fr) $square$

= Computational verification summary

All symbolic identities and low-dimension exact degrees were independently verified in Python:
1. *Exact symbolic $ZZ$-polynomial verification:* Steps 2–4 of Theorem 1(1) were verified identically in $ZZ[X, Y]$ for $r = 1, 2, 3, 4$ with exact maximum $PC$ degree $r + 2 in {3, 4, 5, 6}$, and the $n = 2$ identities of Corollary 3 were verified identically in $ZZ[X, Y]$.
2. *Exact $PC$ degree solver (sparse Gaussian elimination over $FF_(101)$):*
   - $WRank_(3, 2)(I_3)$: not refutable at $D = 2$ ($dim PC_2 = 9$) or $D = 3$ ($dim PC_3 = 117 = 9 + 9 dot 12 = dim NS_3$); refutable at $D = 4 = r + 2$.
   - $X Y = I_2 tack.r Y X = I_2$: none of $(Y X)_(a, b) - delta_(a, b)$ lie in $PC_2$ or $PC_3$, while all four entries lie in $PC_4 (X Y - I_2)$.
3. *Syzygy Rigidity and sharpness at $deg(q) = r$:*
   - $(r, m) = (3, 4)$ at bidegree $(1, 1)$ over $FF_2, FF_3, FF_5, FF_(101)$: $dim Syz = 120 = binom(16, 2) = dim Koszul$.
   - $(r, m) = (3, 5)$ at bidegree $(1, 1)$ over $FF_(101)$: $dim Syz = 300 = binom(25, 2) = dim Koszul$.
   - $(r, m) = (4, 2)$ at bidegree $(2, 1)$ over $FF_(101)$: $dim Syz = 48 = dim Koszul$.
   - Sharpness at $deg(q) = r$: $(r, m) = (2, 2)$ at bidegree $(1, 1)$ has $dim(Syz \/ Koszul) = 3$, spanned by $Tr(adj(Y) A adj(X)(X Y))$ for traceless $A$; $(r, m) = (2, 3)$ has $dim(Syz \/ Koszul) = 27$.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] N. Galesi, J. A. Grochow, T. Pitassi, and A. She. _On the Algebraic Proof Complexity of Tensor Isomorphism._ Proceedings of the 38th Computational Complexity Conference (CCC), LIPIcs 264, 2023, pp. 17:1–17:38. \
\[2\] M. Garlík, S. Gryaznov, S. Ren, and I. Tzameret. _Weak Rank Principle in Algebraic and Semi-Algebraic Proof Complexity._ arXiv:2608.08760, August 2026. \
\[3\] D. Kunisky and X. Yu. _Exact Sum-of-Squares Degree of the Weak Rank Principle and Matrix Inversion._ arXiv:2611.05250, November 2026. \
\[4\] C. Berkholz. _The Relation between Polynomial Calculus, Sherali–Adams, and Sum-of-Squares Proofs._ Proceedings of the 35th Symposium on Theoretical Aspects of Computer Science (STACS), LIPIcs 96, 2018, pp. 11:1–11:14. \
\[5\] H. Weyl. _The Classical Groups: Their Invariants and Representations._ Princeton University Press, 2nd ed., 1946 (see also C. Procesi, _Lie Groups: An Approach through Invariants and Representations_, Springer, 2007).
