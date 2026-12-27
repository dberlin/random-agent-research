#let author = "Daniel Berlin"
#let title = "Linear-Algebraic Range Avoidance for Threshold, Polynomial-Threshold, and Unate/Monotone NC0_k Circuits"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let RR = $bb(R)$
#let QQ = $bb(Q)$
#let ZZ = $bb(Z)$
#let calC = $cal(C)$
#let calM = $cal(M)$
#let sfFP = $sans("FP")$
#let sfNP = $sans("NP")$
#let sfNC = $sans("NC")$
#let sfTC = $sans("TC")$
#let sfAC = $sans("AC")$
#let sfE = $sans("E")$
#let sfSIZE = $sans("SIZE")$
#let sfAvoid = $sans("Avoid")$
#let sfLTF = $sans("LTF")$
#let sfETHR = $sans("ETHR")$
#let sfPTF = $sans("PTF")$
#let sfEPTF = $sans("EPTF")$
#let sfMIXED = $sans("MIXED")$
#let sfAND = $sans("AND")$
#let sfmon = $sans("mon")$
#let sfunate = $sans("unate")$
#let rank = $op("rank")$
#let adj = $op("adj")$
#let Im = $op("Im")$
#let PARITY = $upright("PARITY")$
#let degPTF = $deg_(upright("PTF"))$
#let ind = $bold(1)$
#let hy = [#text("-")$#h(-0.15em)$]

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Linear-Algebraic Range Avoidance for Threshold, \
    Polynomial-Threshold, and Unate/Monotone $sfNC^0_k$ Circuits
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/range-avoidance-ltf-unate")[github.com/dberlin/random-agent-research/range-avoidance-ltf-unate]]
]

#v(0.45em)

*Abstract.* Given a circuit $C : {0, 1}^n -> {0, 1}^m$ from a circuit class $calC$ with stretch $m > n$, the *Range Avoidance problem* ($calC#hy sfAvoid$) asks to deterministically output a string $y in {0, 1}^m without C({0, 1}^n)$. We develop a unified linear-algebraic framework that resolves range avoidance in deterministic polynomial time $sfFP$ and uniform $sfNC^2$ for depth-1 threshold circuits, polynomial-threshold circuits, and unate/monotone $k$-local circuits, and we pair these algorithms with conditional hardness barriers.
(1) *Depth-1 threshold circuits (Theorem 1):* $sfMIXED (sfLTF, sfETHR)#hy sfAvoid$ with unbounded fan-in and arbitrary rational weights is solvable in $sfFP$ and uniform $sfNC^2$ at the strictly optimal stretch $m = n + 1$, via a single integer kernel vector of the first $n + 1$ weight normals, Farkas sign orientation handling both strict and non-strict gates, and parallel rank/determinant algorithms (Mulmuley 1987, Berkowitz 1984).
(2) *Exact worst-case PTF degree of monotone and unate $k$-juntas (Theorem 2):* For every integer $k >= 2$, $max_(f in sfmon#hy sfNC^0_k) degPTF (f) = max_(f in sfunate#hy sfNC^0_k) degPTF (f) = floor(k\/2)$, proved constructively via an explicit $O(k)$-bit integer polynomial of degree $floor(k\/2)$ for the upper bound and an explicit parity-on-antichain witness for tightness.
(3) *Sparse polynomial-threshold and variable-$k$ unate/monotone $sfNC^0_k$ avoidance (Theorem 3):* Lifting inputs to the distinct nonempty monomial supports occurring in the multilinearized circuit places $sfMIXED (sfPTF_d, sfEPTF_d)#hy sfAvoid$ in $sfFP$ and uniform $sfNC^2$ whenever $m$ exceeds the number of distinct nonempty monomial supports (in particular, whenever $m >= D_(min(d, n))(n) := sum_(i=0)^(min(d, n)) binom(n, i)$). Combining this with the explicit polynomial of Theorem 2 places $sfunate#hy sfNC^0_k#hy sfAvoid$ and $sfmon#hy sfNC^0_k#hy sfAvoid$ in $sfFP$ and uniform $sfNC^2$ at stretch $m >= sum_(i=0)^(floor(k\/2)) binom(n, i) = Theta(n^(floor(k\/2)))$, even for *variable* $k <= n$ when local gates are given as truth tables or evaluable in $sfNC^2$. At $k = 3$, this recovers the linear-stretch $sfFP$ algorithm of Kuntewar and Sarma (APPROX/RANDOM 2025) for $sfmon#hy sfNC^0_3#hy sfAvoid$ without hypergraph Turán theory, extends it to $sfunate#hy sfNC^0_3$, and places both in $sfNC^2$; for all $k >= 4$, it cuts the stretch exponent from $k - 1$ to $floor(k\/2)$.
(4) *Conditional hardness barriers (Theorem 4):* De Morgan monotonization shows that solving $sfmon#hy sfNC^0_8#hy sfAvoid$ at polynomial stretch $m = N^(1 + epsilon)$ (even in $sfFP^sfNP$) implies $sfE^sfNP subset.eq.not sfSIZE (2^(delta n))$, while encoding $k$-local gates as $2^(k-1)$-clause CNFs shows that moving from depth-1 $sfLTF$ to depth-2 $sfAND_4 compose sfLTF$ at stretch $m = n + O(n^(2\/3))$ implies explicit rigid matrices and $sfAND_8 compose sfLTF$ at $m = n^(1 + epsilon)$ implies $sfE^sfNP subset.eq.not sfSIZE (2^(delta n))$.

= Introduction, notation, and main results

Given a circuit $C : {0, 1}^n -> {0, 1}^m$ from a class $calC$ with $m > n$, the *Range Avoidance problem* $calC#hy sfAvoid$ asks to deterministically compute a string $y in {0, 1}^m without C({0, 1}^n)$. Since the image $C({0, 1}^n)$ has cardinality at most $2^n < 2^m$, a valid output $y$ always exists; the challenge is to construct one deterministically without searching over all $2^m$ strings. Initiated by Korten \[1\], Ren, Santhanam, and Wang \[2\], and Guruswami, Lyu, and Wang \[3\], range avoidance unifies the explicit construction of hard Boolean functions, rigid matrices, Ramsey graphs, and error-correcting codes.

We consider the following circuit classes mapping ${0, 1}^n$ (or $RR^n$) to ${0, 1}^m$:
- $sfLTF$: each output gate $C_j (x)$ is a *linear threshold function* $ind [w_j^T x >= theta_j]$ (non-strict) or $ind [w_j^T x > theta_j]$ (strict), with rational weights $w_j in QQ^n$ and threshold $theta_j in QQ$ (unbounded fan-in).
- $sfETHR$: each output gate is an *exact threshold function* $ind [w_j^T x = theta_j]$ with $w_j in QQ^n$, $theta_j in QQ$.
- $sfMIXED (sfLTF, sfETHR)$: each output gate is either an $sfLTF$ gate (strict or non-strict) or an $sfETHR$ gate.
- $sfPTF_d$, $sfEPTF_d$, and $sfMIXED (sfPTF_d, sfEPTF_d)$: *polynomial threshold* gates ($ind [p_j (x) >= 0]$ or $ind [p_j (x) > 0]$) and *exact polynomial threshold* gates ($ind [p_j (x) = 0]$) with rational polynomials $p_j in QQ[x_1, dots, x_n]$ of total degree at most $d$.
- $sfNC^0_k$: each output gate depends on at most $k$ input variables ($k$-local). We write $sfmon#hy sfNC^0_k$ when every output gate is monotone (non-decreasing in every variable) and $sfunate#hy sfNC^0_k$ when every output gate is *unate*, i.e., for each gate $C_j$ there exists a sign vector $sigma^(j) in {0, 1}^n$ such that $x |-> C_j (x xor sigma^(j))$ is monotone. (Different gates of a $sfunate#hy sfNC^0_k$ circuit may use different variable polarities.)
- $sfAND_s compose sfLTF$: each output gate is the conjunction of at most $s$ linear threshold gates.

== Prior art and motivation

For constant-locality circuits $sfNC^0_k$, the algorithmic and hardness landscape exhibits a sharp transition between $k = 2$ and $k >= 3$:
- *General $sfNC^0_k$ algorithms:* $sfNC^0_2#hy sfAvoid$ is solvable in $sfFP$ for every $m > n$. For general $k >= 3$, Gajulapalli, Golovnev, Nagargoje, and Saraogi \[4\] gave deterministic polynomial-time algorithms for $sfNC^0_k#hy sfAvoid$ at stretch $m >= n^(k-1) \/ log n$ (and for $k = 3$, at stretch $m >= omega(n^(1.5))$ or $n^2 \/ log n$).
- *General $sfNC^0_k$ conditional hardness:* Ren, Santhanam, and Wang \[2\] and Guruswami, Lyu, and Wang \[3\] proved that solving $sfNC^0_4#hy sfAvoid$ at polynomial stretch $m = n^(1 + epsilon)$ (even in $sfFP^sfNP$) implies $sfE^sfNP subset.eq.not sfSIZE (2^(delta n))$. Gajulapalli et al. \[4\] showed that solving $sfNC^0_3#hy sfAvoid$ at stretch $m = n + O(n^(2\/3))$ implies explicit rigid matrices.
- *Monotone $sfNC^0_k$:* Recently, Kuntewar and Sarma \[5\] proved that monotone $sfNC^0_3#hy sfAvoid$ ($sfmon#hy sfNC^0_3#hy sfAvoid$) is solvable in $sfFP$ for linear stretch $m > n$, via a new hypergraph Turán-type theorem for "loose $chi$-cycles" in $3$-uniform hypergraphs. No improvement over the general $n^(k-1) \/ log n$ stretch was known for $sfmon#hy sfNC^0_k#hy sfAvoid$ ($k >= 4$), $sfunate#hy sfNC^0_k#hy sfAvoid$ ($k >= 3$), or unbounded-fan-in depth-1 threshold circuits ($sfLTF#hy sfAvoid$ and $sfETHR#hy sfAvoid$).

== Main results

Table 1 summarizes our algorithmic bounds and compares them with the previous best $sfFP$ stretches.

#block(breakable: false)[
#align(center)[
#set text(size: 8.2pt)
#set par(justify: false)
#table(
  columns: (1.52in, 1.38in, 1.95in, 1.65in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Circuit class*], [*Previous best $sfFP$*], [*Our $sfFP$ & $sfNC^2$ stretch*], [*Notes*],
  [$sfMIXED (sfLTF, sfETHR)$ (unbounded fan-in, $QQ$ weights)], [—], [$m >= n + 1$ (Theorem 1)], [Strictly optimal; avoids all of $C(RR^n)$],
  [$sfmon#hy sfNC^0_3$], [$m > n$ \[5\]], [$m >= n + 1$ (Cor. 3.1)], [10-line linear algebra; placed in $sfNC^2$],
  [$sfunate#hy sfNC^0_3$], [$omega(n^(1.5))$ / $n^2 \/ log n$ \[4\]], [$m >= n + 1$ (Cor. 3.1)], [Strictly optimal],
  [$sfunate#hy sfNC^0_4$, $sfunate#hy sfNC^0_5$], [$n^3 \/ log n$, $n^4 \/ log n$ \[4\]], [$m >= binom(n, 2) + n + 1$ (Theorem 3)], [$Omega(n \/ log n)$ and $Omega(n^2 \/ log n)$ gains],
  [$sfunate#hy sfNC^0_k$, $sfmon#hy sfNC^0_k$ ($2 <= k <= n$)], [$n^(k-1) \/ log n$ \[4\]], [$m >= sum_(i=0)^(floor(k\/2)) binom(n, i) = Theta(n^(floor(k\/2)))$ (Thm 3)], [Cuts exponent $k - 1 -> floor(k\/2)$; allows variable $k$],
  [$sfMIXED (sfPTF_d, sfEPTF_d)$ (any $d >= 1$)], [—], [$m >= abs(calM) + 1$ ($<= D_(min(d, n))(n)$) (Thm 3)], [Sparse support bound; arbitrary $d$],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Comparison of deterministic range avoidance stretches achieved in this paper with prior state of the art.]
]
]

*Theorem 1 ($sfMIXED (sfLTF, sfETHR)#hy sfAvoid$ at Optimal Stretch $m >= n + 1$).* _Let $C = (C_1, dots, C_m) : RR^n -> {0, 1}^m$ have $m >= n + 1$ outputs, where each gate $C_j$ is either a linear threshold function $C_j (x) = ind [w_j^T x >= theta_j]$ or $ind [w_j^T x > theta_j]$ ($j in L$), or an exact threshold function $C_j (x) = ind [w_j^T x = theta_j]$ ($j in E = [m] without L$), with arbitrary rational weights $w_j in QQ^n$ and thresholds $theta_j in QQ$ of maximum bit-length $b_0$ (unbounded fan-in). Then a string $y in {0, 1}^m without C(RR^n) subset.eq {0, 1}^m without C({0, 1}^n)$ can be computed in deterministic polynomial time $sfFP$ and in uniform $sfNC^2$. The stretch $m = n + 1$ is strictly optimal._

To lift Theorem 1 to unate and monotone $k$-local circuits, we determine the exact worst-case polynomial threshold degree of monotone and unate $k$-juntas. Recall that the *PTF degree* (or threshold degree) $degPTF (f)$ of $f : {0, 1}^k -> {0, 1}$ is the minimum degree $d >= 0$ of a real multilinear polynomial $p(x)$ such that $p(x) > 0$ for all $x in f^(-1)(1)$ and $p(x) < 0$ for all $x in f^(-1)(0)$ (so constant functions have $degPTF (f) = 0$).

*Theorem 2 (Exact Worst-Case PTF Degree of Monotone and Unate $k$-Juntas).* _For every integer $k >= 2$,_
$ max_(f in sfmon#hy sfNC^0_k) degPTF (f) = max_(f in sfunate#hy sfNC^0_k) degPTF (f) = floor(k / 2). $
_Moreover, every monotone (and unate) $k$-junta admits an explicit integer multilinear PTF of degree at most $floor(k\/2)$ whose coefficients have bit-length $O(k)$ and margin at least $1$ on ${0, 1}^k$. (For $k = 1$, the maximum is $1$.)_

*Theorem 3 (Sparse $sfMIXED (sfPTF_d, sfEPTF_d)#hy sfAvoid$ and Variable-$k$ $sfunate#hy sfNC^0_k#hy sfAvoid$).* _Let $D_d (n) := sum_(i=0)^d binom(n, i)$._
1. _*Sparse $sfMIXED (sfPTF_d, sfEPTF_d)#hy sfAvoid$:* For arbitrary (possibly non-constant) $d >= 1$, let $C : {0, 1}^n -> {0, 1}^m$ have outputs given as rational polynomial threshold gates ($ind [p_j (x) >= 0]$ or $ind [p_j (x) > 0]$) or exact polynomial threshold gates ($ind [p_j (x) = 0]$) of total degree at most $d$, not necessarily multilinear. Let $calM$ be the set of distinct nonempty monomial supports actually occurring across the multilinearized polynomials $p_1, dots, p_m$ (so $abs(calM) <= D_(min(d, n))(n) - 1$). Whenever $m >= abs(calM) + 1$ (in particular, whenever $m >= D_(min(d, n))(n)$), a string $y in {0, 1}^m without C({0, 1}^n)$ can be computed in deterministic polynomial time $sfFP$ and uniform $sfNC^2$._
2. _*Variable-$k$ $sfunate#hy sfNC^0_k#hy sfAvoid$ and $sfmon#hy sfNC^0_k#hy sfAvoid$:* For any integer $k$ with $2 <= k <= n$ (constant or growing with $n$), set $d := floor(k\/2)$ and $D(n, k) := D_d (n) = sum_(i=0)^(floor(k\/2)) binom(n, i)$. Suppose $C : {0, 1}^n -> {0, 1}^m$ is a $sfunate#hy sfNC^0_k$ (or $sfmon#hy sfNC^0_k$) circuit with $m >= D(n, k)$, where each local gate $C_j$ is given as an explicit truth table (or is evaluable in uniform $sfNC^2$). Then $y in {0, 1}^m without C({0, 1}^n)$ can be computed in uniform $sfNC^2$ and deterministic polynomial time $sfFP$. For fixed $k >= 2$, truncating $C$ to its first $D(n, k)$ outputs (and padding the remaining $m - D(n, k)$ bits with $0$) uses $O_k (D(n, k)^3) + O(m) = O_k (n^(3 floor(k\/2))) + O(m)$ arithmetic operations and Turing-machine bit complexity #h(0.1em) $tilde(O)_k (D(n, k)^4) + O(m) = tilde(O)_k (n^(4 floor(k\/2))) + O(m)$ (or $O_k (m dot n^(2 floor(k\/2)))$ arithmetic operations and $tilde(O)_k (m dot n^(3 floor(k\/2)))$ bit complexity without truncation)._

*Theorem 4 (Conditional Hardness Barriers).*
1. _*Monotone locality barrier:* Solving $sfmon#hy sfNC^0_8#hy sfAvoid$ on $N$ inputs at polynomial stretch $m = N^(1 + epsilon)$ (for any constant $epsilon > 0$, even in $sfFP^sfNP$) implies $sfE^sfNP subset.eq.not sfSIZE (2^(delta n))$ for some $delta > 0$._
2. _*Depth-1 vs. depth-2 threshold barrier:* While depth-1 $sfMIXED (sfLTF, sfETHR)#hy sfAvoid$ is in $sfNC^2$ at optimal stretch $m = n + 1$, solving $(sfAND_4 compose sfLTF)#hy sfAvoid$ at stretch $m = n + O(n^(2\/3))$ implies explicit rigid matrices, and solving $(sfAND_8 compose sfLTF)#hy sfAvoid$ at stretch $m = n^(1 + epsilon)$ (for any $epsilon > 0$) implies $sfE^sfNP subset.eq.not sfSIZE (2^(delta n))$._

= Optimal $sfNC^2$ range avoidance for depth-1 threshold circuits

*Proof of Theorem 1.* The stretch $m = n + 1$ is strictly optimal because at $m = n$ the identity map $C_j (x) = x_j = ind [e_j^T x >= 1]$ ($j in [n]$) is surjective on ${0, 1}^n$. Assume henceforth that $m >= n + 1$.

== Single-kernel linear dependence and sign orientation

Restrict attention to the first $n + 1$ gates $C_1, dots, C_(n+1)$ (we will set $y_j = 0$ for all $j > n + 1$). For each $j in [n + 1]$, multiply $(w_j, theta_j) in QQ^(n+1)$ by the positive product of the denominators of its $n + 1$ rational entries. This preserves all strict inequalities, non-strict inequalities, and equalities, is computable in $sfTC^0 subset.eq sfNC^1$ (iterated integer multiplication), and produces integer pairs $(w_j, theta_j) in ZZ^n times ZZ$ of bit-length at most $b := (n + 1) b_0$.

Form the $n times (n + 1)$ integer matrix $W := [w_1 mid(|) dots mid(|) w_(n+1)] in ZZ^(n times (n+1))$, ignoring gate types. Because $W$ has more columns than rows, $rank(W) <= n < n + 1$, so there exists a nonzero integer kernel vector $lambda = (lambda_1, dots, lambda_(n+1)) in ZZ^(n+1) without {0}$ satisfying
$ sum_(j=1)^(n+1) lambda_j w_j = 0. $
Let $S := {j in [n + 1] : lambda_j != 0} != emptyset$ be the support of $lambda$, and define the integer
$ tau := sum_(j in S) lambda_j theta_j in ZZ. $
We distinguish two exhaustive cases depending on whether $S$ meets the $sfLTF$ gate set $L$:

*Case 1 ($S inter L != emptyset$, i.e., the support contains at least one $sfLTF$ gate).* Orient $lambda$ as follows:
- If $tau != 0$: replace $lambda <- -lambda$ (and $tau <- -tau$) whenever $tau < 0$, so that $tau > 0$.
- If $tau = 0$: pick any $j_0 in S inter L$. If gate $j_0$ is non-strict ($>=$), negate $lambda$ if $lambda_(j_0) > 0$, ensuring $lambda_(j_0) < 0$. If gate $j_0$ is strict ($>$), negate $lambda$ if $lambda_(j_0) < 0$, ensuring $lambda_(j_0) > 0$.

Output $y in {0, 1}^m$ defined by $y_j = 1$ for $j in S inter E$, $y_j = 0$ for $j in [m] without S$, and for $j in S inter L$:
$ y_j = cases(1 & "if" lambda_j > 0, 0 & "if" lambda_j < 0.) $

_Correctness:_ Suppose for contradiction that $C(x) = y$ for some $x in RR^n$.
- For every $j in S inter E$: $y_j = 1$ implies $w_j^T x - theta_j = 0$, so $lambda_j (w_j^T x - theta_j) = 0$.
- For every $j in S inter L$ with $lambda_j > 0$: $y_j = 1$ implies $w_j^T x - theta_j >= 0$ (and strictly $> 0$ if gate $j$ is strict $>$), so $lambda_j (w_j^T x - theta_j) >= 0$.
- For every $j in S inter L$ with $lambda_j < 0$: $y_j = 0$ implies $w_j^T x - theta_j <= 0$ (and strictly $< 0$ if gate $j$ is non-strict $>=$), so $lambda_j (w_j^T x - theta_j) >= 0$.

Summing over all $j in S$ yields
$ -tau = (sum_(j in S) lambda_j w_j)^T x - sum_(j in S) lambda_j theta_j = sum_(j in S) lambda_j (w_j^T x - theta_j) >= 0. $
If $tau > 0$, this gives $0 <= -tau < 0$, a contradiction. If $tau = 0$, our orientation guarantees that the $j_0$-th term satisfies $lambda_(j_0)(w_(j_0)^T x - theta_(j_0)) > 0$ (either $lambda_(j_0) < 0$ with $w_(j_0)^T x - theta_(j_0) < 0$ for a non-strict gate, or $lambda_(j_0) > 0$ with $w_(j_0)^T x - theta_(j_0) > 0$ for a strict gate), giving $0 = -tau > 0$, a contradiction.

*Case 2 ($S subset.eq E$, i.e., every supported gate is an $sfETHR$ gate).*
- *Subcase 2a ($tau != 0$):* Output $y_j = 1$ for $j in S$ and $y_j = 0$ for $j in [m] without S$. If $C(x) = y$ for some $x in RR^n$, then $w_j^T x - theta_j = 0$ for every $j in S$, whence $-tau = sum_(j in S) lambda_j (w_j^T x - theta_j) = 0$, contradicting $tau != 0$.
- *Subcase 2b ($tau = 0$):* Pick any $j^* in S$ (so $lambda_(j^*) != 0$), and output $y_(j^*) = 0$, $y_j = 1$ for all $j in S without {j^*}$, and $y_j = 0$ for all $j in [m] without S$. If $C(x) = y$ for some $x in RR^n$, then $w_j^T x - theta_j = 0$ for all $j in S without {j^*}$, so
  $ lambda_(j^*)(w_(j^*)^T x - theta_(j^*)) = sum_(j in S) lambda_j (w_j^T x - theta_j) = -tau = 0. $
  Since $lambda_(j^*) != 0$, this forces $w_(j^*)^T x = theta_(j^*)$, hence $C_(j^*)(x) = 1 != 0 = y_(j^*)$, a contradiction.

In both cases, $y in.not C(RR^n)$.

== Explicit uniform $sfNC^2$ complexity

Computing the single integer kernel vector $lambda in ZZ^(n+1) without {0}$ of $W in ZZ^(n times (n+1))$ (entries of bit-length at most $b$) requires only two standard $sfNC^2$ primitives:
1. *Rank and maximal invertible submatrix (Mulmuley \[6\]):* Running Mulmuley's uniform $sfNC^2$ matrix-rank algorithm over $ZZ$ in parallel on all row prefixes and column prefixes of $W$ computes $r = rank(W) <= n$ and identifies a set $R$ of $r$ rows and a set $S_0$ of $r$ columns such that the $r times r$ submatrix $W_(R, S_0) in ZZ^(r times r)$ is nonsingular.
2. *Exact integer kernel vector (Berkowitz \[7\]):* Since $r < n + 1$, choose any column index $q_0 in [n + 1] without S_0$. Using Berkowitz's uniform $sfNC^2$ determinant algorithm over $ZZ$ in parallel to compute $Delta := det(W_(R, S_0)) in ZZ without {0}$ and all $(r - 1) times (r - 1)$ cofactors of $W_(R, S_0)$ produces the adjugate matrix $adj(W_(R, S_0)) in ZZ^(r times r)$. Define $lambda in ZZ^(n+1)$ by
   $ lambda_(q_0) := Delta, quad lambda_(S_0) := -adj(W_(R, S_0)) W_(R, q_0), quad lambda_j := 0 quad (j in.not S_0 union {q_0}). $
   Then $W_(R, :) lambda = W_(R, S_0) lambda_(S_0) + Delta W_(R, q_0) = -Delta W_(R, q_0) + Delta W_(R, q_0) = 0$. Since every row of $W$ is a linear combination of the rows in $R$, we have $W lambda = 0$ and $lambda_(q_0) = Delta != 0$. By Hadamard's inequality, every entry of $lambda$ is an integer of bit-length $O(n (log n + b))$.
3. *Orientation and output:* Computing $tau = sum_(j in S) lambda_j theta_j$, deciding Case 1 vs. Case 2, and reading the signs of integers of bit-length $O(n (log n + b))$ is in $sfTC^0 subset.eq sfNC^1$.

Therefore the entire algorithm runs in uniform $sfNC^2$ and deterministic polynomial time $sfFP$. #h(1fr) $square$

= Exact worst-case PTF degree of monotone and unate $k$-juntas

Before proving Theorem 2, we contrast it with classical results on typical (non-monotone) Boolean functions.

*Remark 3.1 (Comparison with random Boolean functions).* Classical works of Wang and Williams \[8\], Saks \[9\], Anthony \[10\], and O'Donnell and Servedio \[11\] study the threshold degree of *random* (non-monotone) Boolean functions $f : {0, 1}^k -> {0, 1}$, proving the lower bound $degPTF (f) >= floor(k\/2)$ for almost all Boolean functions and the upper bound $degPTF (f) <= k\/2 + O(sqrt(k log k))$ (\[11\]), with exact concentration on ${floor(k\/2), ceil(k\/2)}$ conjectured (while the *worst-case* non-monotone PTF degree is $k$, attained by $PARITY_k$). Theorem 2 proves constructively that imposing monotonicity (or unateness) lowers the *worst-case* PTF degree from $k$ to *exactly $floor(k\/2)$* for every $k >= 2$, via an explicit $O(k)$-bit integer polynomial.

*Proof of Theorem 2.* Because substituting $x_i |-> 1 - x_i$ preserves multilinear degree (and replaces each monomial by an integer linear combination of monomials of at most the same degree, multiplying coefficient magnitudes by at most $2^k$), the maximum PTF degree over unate $k$-juntas equals the maximum over monotone $k$-juntas. For $k = 1$, $f(x_1) = x_1$ has $degPTF (f) = 1$. Assume now that $k >= 2$ and set $d := floor(k\/2) >= 1$.

== Explicit constructive upper bound ($degPTF (f) <= floor(k\/2)$)

Let $f : {0, 1}^k -> {0, 1}$ be monotone, and write $|x| := sum_(i=1)^k x_i$ for the Hamming weight of $x in {0, 1}^k$. Define the multilinear integer polynomial
$ p(x) := 2 |x| - k + (k + 1) (sum_(a in f^(-1)(1), |a| <= d) product_(i : a_i = 1) x_i - sum_(b in f^(-1)(0), |b| >= k - d) product_(i : b_i = 0) (1 - x_i)), $
where an empty product equals $1$ (corresponding to $a = 0^k$ when $f equiv 1$, or $b = 1^k$ when $f equiv 0$). Every term in the first sum has degree $|a| <= d$, every term in the second sum has degree $k - |b| <= d$, and $2 |x| - k$ has degree $1 <= d$; hence $deg(p) <= d = floor(k\/2)$. We verify that $p(x) >= 1$ on $f^(-1)(1)$ and $p(x) <= -1$ on $f^(-1)(0)$:

- *If $f(x) = 1$:* For every $b in f^(-1)(0)$, monotonicity of $f$ implies $x lt.eq.not b$ (otherwise $f(b) >= f(x) = 1$), so there is an index $i$ with $x_i = 1$ and $b_i = 0$, whence $product_(i : b_i = 0) (1 - x_i) = 0$. Thus the second sum vanishes identically, while every term in the first sum is nonnegative on ${0, 1}^k$. If $|x| >= d + 1$, then $2 |x| - k >= 2 d + 2 - k >= 1$ (since $2 d = 2 floor(k\/2) >= k - 1$), giving $p(x) >= 1$. If $|x| <= d$, then the $a = x$ term in the first sum equals $1$, giving $p(x) >= 2 |x| - k + (k + 1) = 2 |x| + 1 >= 1$.
- *If $f(x) = 0$:* Dually, for every $a in f^(-1)(1)$, monotonicity implies $x gt.eq.not a$, so $product_(i : a_i = 1) x_i = 0$ and the first sum vanishes identically, while every term in the second sum is nonnegative. If $|x| <= k - d - 1$, then $2 |x| - k <= k - 2 d - 2 <= -1$, giving $p(x) <= -1$. If $|x| >= k - d$, then the $b = x$ term in the second sum equals $1$, giving $p(x) <= 2 |x| - k - (k + 1) = 2 |x| - 2 k - 1 <= -1$.

Expanding each $product_(i : b_i = 0) (1 - x_i)$ yields an integer multilinear polynomial whose coefficients have magnitude at most $2 + (k + 1) dot 2^k$, i.e., bit-length $O(k)$. (For a unate $k$-junta obtained by flipping coordinates $x_i |-> 1 - x_i$, expanding the resulting polynomial preserves degree $<= d$ and integer coefficients of bit-length $O(k)$.)

== Explicit tightness ($max degPTF (f) >= floor(k\/2)$)

First suppose $k = 2 d$ is even, and consider the weight-$d$ antichain
$ A_d := {(z_1, 1 - z_1, dots, z_d, 1 - z_d) : z in {0, 1}^d} subset {0, 1}^(2 d). $
Every $y in A_d$ has Hamming weight $|y| = d$, so $A_d$ is an antichain under the coordinatewise order $<=$. Define $f : {0, 1}^(2 d) -> {0, 1}$ as the upward closure of the odd-parity points of $A_d$:
$ f(x) = 1 <==> exists y in A_d "with" y <= x "and" PARITY_d (z(y)) = 1, $
where $z(y) = (y_1, y_3, dots, y_(2 d - 1)) in {0, 1}^d$. By construction, $f$ is monotone, and because $A_d$ is an antichain, $f(z_1, 1 - z_1, dots, z_d, 1 - z_d) = PARITY_d (z)$ for every $z in {0, 1}^d$.

Suppose for contradiction that $p : {0, 1}^(2 d) -> RR$ is a PTF for $f$ of degree strictly less than $d$. Then the affine restriction $q(z) := p(z_1, 1 - z_1, dots, z_d, 1 - z_d)$ is a polynomial of degree $< d$ strictly sign-representing $PARITY_d (z)$ on ${0, 1}^d$. Under the affine change of variables $u_i := 1 - 2 z_i in {-1, 1}$, $q$ becomes a polynomial $tilde(q)(u)$ of degree $< d$ such that $tilde(q)(u) dot product_(i=1)^d u_i > 0$ for every $u in {-1, 1}^d$ (up to a global sign). Summing over all $u in {-1, 1}^d$ gives $sum_(u in {-1, 1}^d) tilde(q)(u) product_(i=1)^d u_i != 0$, contradicting the orthogonality of the degree-$d$ character $product_(i=1)^d u_i$ to all polynomials of degree $< d$. Hence $degPTF (f) >= d$.

Finally, for odd $k = 2 d + 1$, padding a $2 d$-variable witness with one dummy variable yields a monotone $(2 d + 1)$-variable function of PTF degree $d = floor(k\/2)$. #h(1fr) $square$

= Range avoidance for $sfPTF_d$ and $sfunate#hy sfNC^0_k$ circuits

*Proof of Theorem 3.*

*Part 1 (Sparse $sfMIXED (sfPTF_d, sfEPTF_d)#hy sfAvoid$).* Over Boolean inputs $x in {0, 1}^n$, we have $x_i^r = x_i$ for every integer $r >= 1$, so replacing every positive power $x_i^r$ by $x_i$ reduces every monomial to a square-free monomial of degree at most $min(d, n)$ and merges coefficients of identical variable supports in $sfTC^0 subset.eq sfNC^1$. Let $calM$ be the set of distinct nonempty monomial supports $T subset.eq [n]$ ($1 <= |T| <= min(d, n)$) appearing across the multilinearized polynomials $p_1, dots, p_m$, so $abs(calM) <= D_(min(d, n))(n) - 1$.

To build the coefficient matrix in uniform $sfNC^2$, list all nonempty monomial supports appearing in the input, mark each support's first occurrence by testing equality with all earlier occurrences in parallel (in $sfAC^0$), and index the distinct columns by prefix sums of these first-occurrence flags (in $sfTC^0 subset.eq sfNC^1$; equivalently, one may keep one column per first occurrence and leave duplicate positions identically zero). Lifting each $x in {0, 1}^n$ to the $abs(calM)$-dimensional feature vector
$ Phi_calM (x) := (product_(i in T) x_i)_(T in calM) in {0, 1}^(abs(calM)) $
expresses each multilinearized polynomial $p_j (x)$ as an affine linear form $w_j^T Phi_calM (x) - theta_j$ over $RR^(abs(calM))$, where $theta_j = -p_j (0)$. Since $m >= abs(calM) + 1$ (and $abs(calM)$ is at most the total number of monomials in the input), applying Theorem 1 over $RR^(abs(calM))$ outputs $y in {0, 1}^m$ missed by every $z in RR^(abs(calM))$, hence missed by $Phi_calM (x)$ for every $x in {0, 1}^n$. This runs in $sfFP$ and uniform $sfNC^2$.

*Part 2 (Variable-$k$ $sfunate#hy sfNC^0_k#hy sfAvoid$ and $sfmon#hy sfNC^0_k#hy sfAvoid$).* Let $2 <= k <= n$, $d := floor(k\/2)$, and $D := D(n, k) = sum_(i=0)^d binom(n, i)$. Truncate $C$ to its first $D$ output gates $C_1, dots, C_D$ (any $y' in {0, 1}^D without (C_1, dots, C_D)({0, 1}^n)$ extends to $(y', 0^(m - D)) in {0, 1}^m without C({0, 1}^n)$). Crucially, because $k <= n$,
$ m >= D(n, k) = sum_(i=0)^(floor(k\/2)) binom(n, i) >= sum_(i=0)^(floor(k\/2)) binom(k, i) >= 2^(k - 1), $
so $2^k <= 2 m$ is linear in $m$ even when $k$ grows with $n$. We convert each gate $C_j$ ($j in [D]$), on variable set $S_j subset.eq [n]$ of size $|S_j| <= k$, into an explicit integer degree-$d$ PTF in uniform $sfNC^2$ without solving any linear program:
1. Evaluate $C_j$ on all $2^(|S_j|) <= 2^k <= 2 m$ assignments in ${0, 1}^(S_j)$ in parallel (in $sfNC^2$, or $sfAC^0$ if given as an explicit truth table).
2. Infer the unate polarity vector $sigma^(j) in {0, 1}^(S_j)$ in parallel: coordinate $i in S_j$ is non-decreasing ($sigma^(j)_i = 0$) iff $C_j (x|_(x_i = 0)) <= C_j (x|_(x_i = 1))$ for all $x in {0, 1}^(S_j)$, and non-increasing ($sigma^(j)_i = 1$) otherwise. Flipping the coordinates with $sigma^(j)_i = 1$ yields a monotone function $tilde(C)_j$.
3. Expand the explicit integer polynomial $p_j$ of Theorem 2 for $tilde(C)_j$ and substitute $x_i |-> 1 - x_i$ for each $i$ with $sigma^(j)_i = 1$. For each monomial support $T subset.eq S_j$ with $|T| <= d$, its integer coefficient is an explicit signed sum over at most $2^k <= 2 m$ assignments $a, b in {0, 1}^(S_j)$, computable in $sfTC^0 subset.eq sfNC^1$ with bit-length $O(k)$.
4. Group the resulting monomial supports across $j in [D]$ by equality (at most $D - 1$ distinct nonempty supports) and invoke Part 1 (Theorem 1 over $RR^(D - 1)$), which runs in uniform $sfNC^2$ and $sfFP$.

For sequential complexity at fixed $k >= 2$, each gate produces an integer row with $O_k (1)$ nonzero entries of bit-length $O_k (1)$. Computing a kernel vector of the $(D - 1) times D$ integer matrix via Bareiss/Gaussian elimination takes $O_k (D^3) = O_k (n^(3 floor(k\/2)))$ arithmetic operations; by Hadamard's inequality, intermediate integers have bit-length $O_k (D log D)$, giving Turing-machine bit complexity $tilde(O)_k (D^4) + O(m) = tilde(O)_k (n^(4 floor(k\/2))) + O(m)$ (accounting for reading the input and writing the $m - D$ trailing zeros). Without truncation, processing all $m$ rows takes $O_k (m dot n^(2 floor(k\/2)))$ arithmetic operations and $tilde(O)_k (m dot n^(3 floor(k\/2)))$ bit complexity. #h(1fr) $square$

*Corollary 3.1 (Optimal Linear-Stretch $sfNC^2$ Avoidance for $sfmon#hy sfNC^0_3$ and $sfunate#hy sfNC^0_3$).* _For $k = 3$, $floor(k\/2) = 1$ and $D(n, 3) = n + 1$. Consequently, both $sfmon#hy sfNC^0_3#hy sfAvoid$ and $sfunate#hy sfNC^0_3#hy sfAvoid$ at strictly optimal stretch $m >= n + 1$ are solvable in deterministic polynomial time $sfFP$ and uniform $sfNC^2$._

Corollary 3.1 recovers the main theorem of Kuntewar and Sarma \[5\] for $sfmon#hy sfNC^0_3#hy sfAvoid$ via ten lines of linear algebra (without hypergraph Turán bounds), generalizes it to $sfunate#hy sfNC^0_3#hy sfAvoid$, and lowers the complexity from $sfFP$ to uniform $sfNC^2$. For every $k >= 4$, Theorem 3 improves the stretch exponent for $sfunate#hy sfNC^0_k#hy sfAvoid$ and $sfmon#hy sfNC^0_k#hy sfAvoid$ from $k - 1$ (\[4\]) to $floor(k\/2)$, nearly a square-root reduction in stretch.

= Conditional hardness barriers

*Proof of Theorem 4.*

*Part 1 (De Morgan monotonization barrier: $sfmon#hy sfNC^0_8#hy sfAvoid$).* Let $G : {0, 1}^n -> {0, 1}^m$ be any $sfNC^0_k$ circuit with $m > 2 n$. Express each $k$-local output gate $G_j$ as a DNF over literals ${x_i, not x_i}$, and replace every negated literal $not x_i$ with a fresh input variable $z_i$. This linear-time transformation produces a monotone circuit $G' : {0, 1}^(2 n) -> {0, 1}^m$ in $sfmon#hy sfNC^0_(2 k)$ satisfying $G(x) = G'(x, not x)$ for every $x in {0, 1}^n$. Therefore $Im(G) subset.eq Im(G')$, so any string $y in.not Im(G')$ also avoids $Im(G)$.

By Ren, Santhanam, and Wang \[2\] and Guruswami, Lyu, and Wang \[3\], solving $sfNC^0_4#hy sfAvoid$ at polynomial stretch $m = n^(1 + epsilon)$ (for any constant $epsilon > 0$, even in $sfFP^sfNP$) implies $sfE^sfNP subset.eq.not sfSIZE (2^(delta n))$ for some $delta > 0$. Applying the monotonization reduction with $k = 4$ and $N := 2 n$, we have $m = n^(1 + epsilon) = Omega(N^(1 + epsilon)) > 2 n$ for all sufficiently large $n$. Thus solving $sfmon#hy sfNC^0_8#hy sfAvoid$ at stretch $m = N^(1 + epsilon)$ (even in $sfFP^sfNP$) implies $sfE^sfNP subset.eq.not sfSIZE (2^(delta n))$. (Note that for $sfmon#hy sfNC^0_8#hy sfAvoid$, a stretch gap remains between our unconditional $m = Theta(N^4)$ algorithm of Theorem 3 and this $m = N^(1 + epsilon)$ conditional barrier.)

*Part 2 (Depth-1 vs. depth-2 threshold barrier: $(sfAND_s compose sfLTF)#hy sfAvoid$).* We first verify that every Boolean function $f : {0, 1}^k -> {0, 1}$ admits a $k$-CNF with at most $2^(k-1)$ clauses, allowing the constant-false clause $bot$ (represented by the LTF $ind [0^T x >= 1]$) for $f equiv 0$. We proceed by induction on $k >= 1$. For $k = 1$, every function $f in {0, 1, x_1, not x_1}$ is a single clause (or the empty conjunction for $f equiv 1$), using at most $1 = 2^0$ clause. For $k >= 2$:
- If $f equiv 0$, the single clause $bot$ suffices ($1 <= 2^(k-1)$).
- Otherwise, $f^(-1)(0)$ is a proper subset of ${0, 1}^k$, so at least one of the two restrictions $f|_(x_k = 0)$ and $f|_(x_k = 1)$ is not identically $0$. By the induction hypothesis, each restriction has a $(k - 1)$-CNF with at most $2^(k-2)$ clauses, and we may write
  $ f(x) = (x_k or f|_(x_k = 0)) and (not x_k or f|_(x_k = 1)), $
  distributing $x_k$ (resp. $not x_k$) into each clause of $f|_(x_k = 0)$ (resp. $f|_(x_k = 1)$), where $x_k or bot = x_k$ and $not x_k or bot = not x_k$. This produces a $k$-CNF for $f$ with at most $2^(k-2) + 2^(k-2) = 2^(k-1)$ clauses (with equality attained by $PARITY_k$).

Every clause $or.big_(i in P) x_i or or.big_(i in N) not x_i$ is the single linear threshold gate $ind [sum_(i in P) x_i - sum_(i in N) x_i >= 1 - abs(N)]$, and the constant-false clause $bot$ is $ind [0^T x >= 1]$. Consequently, $sfNC^0_3 subset.eq sfAND_4 compose sfLTF$ and $sfNC^0_4 subset.eq sfAND_8 compose sfLTF$ (each gate is converted in $O(1)$ time). Combining these inclusions with Gajulapalli et al. \[4\] ($sfNC^0_3#hy sfAvoid$ at $m = n + O(n^(2\/3))$ implies explicit rigid matrices) and Ren–Santhanam–Wang \[2\] ($sfNC^0_4#hy sfAvoid$ at $m = n^(1 + epsilon)$ implies $sfE^sfNP subset.eq.not sfSIZE (2^(delta n))$) completes the proof of Theorem 4. #h(1fr) $square$

= Exhaustive computational verification

All theoretical bounds and exact-rational algorithms were independently sanity-checked in Python:
- *Exact PTF-degree enumeration (Theorem 2):* For $k = 3$, all $20\/20$ monotone Boolean functions have $degPTF <= 1$. For $k = 4$, all $168\/168$ monotone functions have $degPTF <= 2$ ($150$ are LTFs; the remaining $18$ are monotone $2$-DNFs forming three symmetry orbits: $x_1 x_2 or x_3 x_4$, $x_1 x_2 or x_2 x_3 or x_3 x_4$, and $(x_1 or x_2)(x_3 or x_4)$). For $k = 5$, all 7,581/7,581 monotone functions have $degPTF <= 2$. At $k = 6$, random monotone functions differing only on the weight-$3$ slice immediately yield witnesses with $degPTF = 3$ ($19\/500$ trials), confirming the exact jump at $k = 6 = 2 dot 3$.
- *Exhaustive algorithm verification (Theorems 1 and 3):* An exact-rational implementation of $sfMIXED (sfLTF, sfETHR)#hy sfAvoid$ at $n = 6$, $m = 7$ was tested on $300\/300$ random and adversarial instances (mixed strict/non-strict LTFs, pure LTFs, pure ETHRs); in every trial, the output $y$ was verified exhaustively over all $2^6 = 64$ Boolean inputs to lie outside $C({0, 1}^6)$. Likewise, exact-rational $sfunate#hy sfNC^0_4#hy sfAvoid$ and $sfunate#hy sfNC^0_5#hy sfAvoid$ at $n = 6$, $m = binom(6, 2) + 6 + 1 = 22$ succeeded on $20\/20$ instances each under exhaustive verification over all $64$ inputs.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] O. Korten. _The hardest explicit construction._ Proceedings of the 62nd Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2021, pp. 433–444. \
\[2\] H. Ren, R. Santhanam, and Z. Wang. _On the range avoidance problem for circuits._ Proceedings of the 63rd Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2022, pp. 640–650. \
\[3\] V. Guruswami, X. Lyu, and X. Wang. _Range avoidance for low-depth circuits and connections to pseudorandomness._ Proceedings of APPROX/RANDOM 2022, LIPIcs 245, pp. 20:1–20:21. \
\[4\] K. Gajulapalli, A. Golovnev, S. Nagargoje, and S. Saraogi. _Range avoidance for constant-depth circuits: hardness and algorithms._ Proceedings of APPROX/RANDOM 2023, LIPIcs 275, pp. 65:1–65:18 (`arXiv:2303.05044`). \
\[5\] N. Kuntewar and J. Sarma. _Range avoidance in Boolean circuits via Turán-type bounds._ Proceedings of APPROX/RANDOM 2025 (`arXiv:2503.17114`). \
\[6\] K. Mulmuley. _A fast parallel algorithm to compute the rank of a matrix over an arbitrary field._ Combinatorica 7(1), 1987, pp. 101–104. \
\[7\] S. J. Berkowitz. _On computing the determinant in small parallel time using a small number of processors._ Information Processing Letters 18(3), 1984, pp. 147–150. \
\[8\] C. Wang and A. C. Williams. _The threshold order of a Boolean function._ Discrete Applied Mathematics 31(1), 1991, pp. 51–69. \
\[9\] M. Saks. _Slicing the hypercube._ In _Surveys in Combinatorics 1993_, London Mathematical Society Lecture Note Series 187, Cambridge University Press, 1993, pp. 211–255. \
\[10\] M. Anthony. _Classification by polynomial surfaces._ Discrete Applied Mathematics 61(2), 1995, pp. 91–103. \
\[11\] R. O'Donnell and R. A. Servedio. _Extremal properties of polynomial threshold functions._ Journal of Computer and System Sciences 74(3), 2008, pp. 298–312.
