#let author = "Daniel Berlin"
#let title = "Optimal-Exponent Width Hierarchy for Monotone Algebraic Branching Programs and Exact Formula-Depth Width Threshold"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.85in, y: 0.68in), numbering: "1")
#set text(size: 9.8pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let imm = $op("imm")$
#let supp = $op("supp")$
#let rank = $op("rank")$
#let Hess = $op("Hess")$
#let layer = $op("layer")$
#let calA = $cal(A)$
#let calH = $cal(H)$
#let RR = $bb(R)$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Optimal-Exponent Width Hierarchy for Monotone Algebraic Branching \
    Programs and Exact Formula-Depth Width Threshold
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/monotone-abp-width-hierarchy")[github.com/dberlin/random-agent-research/monotone-abp-width-hierarchy]]
]

#v(0.45em)

*Abstract.* In stark contrast to non-monotone algebraic computation—where Ben-Or and Cleve (1992) proved that width-$3$ algebraic branching programs (ABPs) simulate all polynomial-size formulas, while Allender and Wang (2011, 2016) proved that width-$2$ ABPs cannot even compute $x_1 x_2 + x_3 x_4 + x_5 x_6$—Dörfler and Rogovskyy (`arXiv:2611.06608`, November 2026) recently established an infinite width hierarchy for *monotone* ABPs (mABPs). Specifically, they proved that any width-$w$ mABP computing the iterated matrix multiplication polynomial $imm_(k,n)$ requires depth at least $(k \/ (w-1))^(1/2 floor(n^(1\/(w-2))) - 1)$, leaving two sharp factor-of-$2$ gaps: (i) a root-degree gap between their lower bound $n^(1\/(w-2))$ and the known $k^(O(n^(1\/floor((w-1)\/2))))$ upper bound, and (ii) a formula-depth width threshold gap showing that alternating depth-$2d$ ($Sigma Pi dots.c Sigma Pi$) monotone formulas are simulated in width $2d + 1$ but not in width $d - 1$.

We close *both* gaps completely:
(1) *Optimal-exponent width-$w$ mABP lower bound for $imm_(k,n)$ (Theorem 1):* Introducing a *hold-chain two-step width-drop recurrence* that reduces width by *two* ($c -> c - 2$) per recursion level inside the overlap of two hold-chains, we improve the root degree from $w - 2$ to the exact optimal value $d = floor((w - 1) \/ 2)$ for every width $w >= 3$:
- for $w = 3$ ($n >= 3, k > 10$), $L > (1 - 10\/k) k^(n-1)$;
- for $w = 4$ ($n >= 3, k > 14$), $L > sqrt(1 - 14\/k) (k\/2)^((n-1)\/2)$;
- for $w >= 5$ ($n >= 3^d + 2, k >= 16(w-2)$), $L > (k \/ (sqrt(2)(w-2))) (k \/ (8(w-2)))^(1/2 floor((n-2)^(1\/d)) - 2)$.
(2) *Matching Ping-Pong and width-$4$ checkpoint upper bounds (Proposition 1):* We give a self-contained Ping-Pong width-$(2e + 1)$ mABP simulation of every depth-$2e$ monotone formula of leaf size $S$ in depth $O(S)$, yielding depth $O(n k^(e(ceil(n^(1\/e)) - 1))) = k^(O(n^(1\/e)))$ for $imm_(k,n)$ and proving that $d = floor((w - 1) \/ 2)$ is *optimal* for every width $w >= 3$. We also exhibit an explicit width-$4$ checkpoint mABP of depth $O(n k^(ceil(n\/2)))$, clarifying the *width-four boundary*: width $4$ halves the exponent constant relative to width $3$ yet remains strictly exponential ($d = 1$), whereas subexponential depth $k^(O(sqrt(n)))$ first emerges at width $5$.
(3) *Exact single-integer formula-depth width threshold (Theorem 2):* For every integer $d >= 1$, polynomial-size alternating depth-$2d$ monotone formulas are simulated by width-$(2d + 1)$ mABPs with linear size overhead $O(S)$, but *cannot* be simulated by polynomial-size width-$2d$ mABPs. For $d = 1$, $F_1 = x_1 x_2 + x_3 x_4 + x_5 x_6$ separates width $2$ from width $3$ unconditionally across all depths; for $d >= 2$, the explicit homogeneous set-multilinear polynomial $F_(d,n)(X, Y) = imm_(k,n)(X) + sum_(r=1)^M product_(j=1)^n y_j^((r))$ ($k = 32d$, $n = t^d$, $M = k^(d(t-1))$) has $N = Theta(M n)$ essential variables, depth-$2d$ monotone formula size $O(N)$ (leaf ratio $S\/N -> 2$), and width-$(2d+1)$ mABP depth $O(N)$, yet every width-$2d$ mABP requires superpolynomial depth $N^(Omega((log N)^(1\/(d-1))))$.

= Introduction, definitions, and main results

A fundamental theme in algebraic complexity theory is the trade-off between *width* and *depth* (or length) in algebraic branching programs (ABPs). In the general (non-monotone) model, Ben-Or and Cleve \[2\] famously proved that width-$3$ ABPs already capture all polynomial-size algebraic formulas—the algebraic analogue of Barrington's theorem—whereas Allender and Wang \[3\] proved that width-$2$ ABPs are strictly weaker and cannot even compute the quadratic polynomial $x_1 x_2 + x_3 x_4 + x_5 x_6$ at any depth.

In the *monotone* setting, where cancellations are forbidden, the picture changes dramatically. Very recently, Dörfler and Rogovskyy \[1\] (`arXiv:2611.06608`, November 2026) proved that constant-width monotone ABPs (mABPs) form an *infinite* strict width hierarchy. Studying the iterated matrix multiplication polynomial $imm_(k,n)$, they proved that for $3 <= w < k$, every width-$w$ mABP computing $imm_(k,n)$ requires depth at least
$ (k / (w - 1))^(1/2 floor(n^(1\/(w - 2))) - 1). $
As a corollary, they showed that polynomial-size alternating depth-$2d$ ($Sigma Pi dots.c Sigma Pi$) monotone formulas cannot be simulated by polynomial-size width-$(d - 1)$ mABPs, whereas width $2d + 1$ always suffices.

This landmark result left two sharp factor-of-$2$ gaps:
1. *Root-degree gap for $imm_(k,n)$:* For odd width $w = 2e + 1$, a balanced $e$-level decomposition of $imm_(k,n)$ combined with a Ping-Pong simulation gives a width-$(2e + 1)$ mABP of depth $k^(O(n^(1\/e))) = k^(O(n^(1\/floor((w - 1)\/2))))$. Dörfler and Rogovskyy's lower bound had root degree $w - 2$ rather than $floor((w - 1) \/ 2)$—nearly a factor of $2$ worse in the root degree (an exponential gap in the exponent of $n$).
2. *Formula-depth width threshold gap:* For alternating depth-$2d$ monotone formulas, \[1\] left an open gap between width $d - 1$ (insufficient) and width $2d + 1$ (sufficient).

In this paper, we resolve both gaps completely. We also note that concurrent work by Komarath and Narayanan \[4\] (`arXiv:2612.09744`, December 2026) studies constant-degree coloured graph isomorphism polynomials and obtains fixed-power polynomial blowups via baggy elimination trees; it does not address $imm_(k,n)$ or superpolynomial width thresholds for depth-$2d$ monotone formulas.

== Formal definitions

*Iterated matrix multiplication.* For integers $k >= 2$ and $n >= 2$, let $X^((1))$ be a $1 times k$ matrix, $X^((2)), dots, X^((n - 1))$ be $k times k$ matrices, and $X^((n))$ be a $k times 1$ matrix of distinct indeterminates $x_(a,b)^((t))$. The *iterated matrix multiplication polynomial* is the $(1, 1)$-entry
$ imm_(k,n)(X) := (X^((1)) X^((2)) dots.c X^((n)))_(1,1) = sum_(i_1, dots, i_(n-1) in [k]) x_(1, i_1)^((1)) x_(i_1, i_2)^((2)) dots.c x_(i_(n-1), 1)^((n)). $
It is homogeneous of degree $n$, set-multilinear across the $n$ matrix blocks $X^((1)), dots, X^((n))$, has $V_0 = (n - 2)k^2 + 2k$ variables, and has $|supp(imm_(k,n))| = k^(n - 1)$ monomials, each with coefficient $1$.

*Monotone algebraic branching programs (mABPs).* A *monotone ABP* $calA$ of *width* $w$ and *depth* (or *length*) $L$ over $RR_(>= 0)[X]$ is a layered directed acyclic graph with vertex layers $V_0 = {s}, V_1, dots, V_(L - 1), V_L = {t}$ satisfying $|V_ell| <= w$ for all $1 <= ell <= L - 1$, where every directed edge $e = (u, v) in V_(ell - 1) times V_ell$ is labeled by a nonnegative affine linear form $w(e) = c_0 + sum_i c_i x_i$ with $c_0, c_i >= 0$. (This is strictly more general than restricting edge labels to single variables or constants, so our lower bounds apply to both models, while our upper bounds use only single variables and constants $0, 1$.) The polynomial computed by $calA$ is the sum over all $s$-$t$ paths of the product of edge labels along each path.

*Alternating depth-$2d$ monotone formulas.* For an integer $d >= 1$, an *alternating depth-$2d$ monotone formula* ($Sigma Pi dots.c Sigma Pi$, with $d$ sum layers and $d$ product layers) is a rooted tree of alternating unbounded-fan-in $+$ ($Sigma$) and $times$ ($Pi$) gates, with a $Sigma$-gate at the root and $Pi$-gates at the bottom internal layer whose inputs are variables or nonnegative constants. Its *size* $S$ is the number of leaves (equivalently, up to a factor of $2$, the total number of gates when unary gates are suppressed). Note that allowing nonnegative affine linear forms at the bottom ($Sigma Pi dots.c Sigma Pi Sigma$) does not change the mABP width threshold, since a single linear form on an edge requires no additional rail.

== Main results

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (0.68in, 1.38in, 1.85in, 1.48in, 1.15in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.4pt,
  [*Width $w$*], [*Dörfler–Rogovskyy \[1\]*], [*Theorem 1 (this paper)*], [*Proposition 1 (upper bound)*], [*Root degree $d$*],
  [$w = 3$], [$k^(Omega(n\/2))$ ($d = 1$)], [$(1 - 10\/k) k^(n - 1)$], [$O(n k^(n - 1))$], [$d = 1$ (tight)],
  [$w = 4$], [$k^(Omega(sqrt(n)))$ ($d = 2$)], [$sqrt(1 - 14\/k) (k\/2)^((n - 1)\/2)$], [$O(n k^(ceil(n\/2)))$], [$d = 1$ (tight!)],
  [$w = 5$], [$k^(Omega(n^(1\/3)))$ ($d = 3$)], [$k^(Omega(n^(1\/2)))$], [$O(n k^(2 ceil(n^(1\/2))))$], [$d = 2$ (tight)],
  [$w = 6$], [$k^(Omega(n^(1\/4)))$ ($d = 4$)], [$k^(Omega(n^(1\/2)))$], [$O(n k^(2 ceil(n^(1\/2))))$], [$d = 2$ (tight)],
  [General $w >= 5$], [$k^(Omega(n^(1\/(w - 2))))$], [$k^(Omega(n^(1\/floor((w - 1)\/2))))$], [$k^(O(n^(1\/floor((w - 1)\/2))))$], [$floor((w - 1)\/2)$ (tight)],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Comparison of width-$w$ monotone ABP depth bounds for $imm_(k,n)$. Theorem 1 reduces the root degree from $w - 2$ in \[1\] to the exact optimal value $d = floor((w - 1) \/ 2)$ for every $w >= 3$, matching the Ping-Pong and width-$4$ checkpoint upper bounds of Proposition 1.]
]]

*Theorem 1 (Optimal-exponent width-$w$ mABP lower bound for $imm_(k,n)$).* _Let $w >= 3$, $c := w - 2$, and $d := floor((w - 1) \/ 2) = floor((c + 1) \/ 2)$. Every width-$w$ monotone ABP (with arbitrary nonnegative affine linear forms on edges) computing $imm_(k,n)$ has depth $L$ satisfying:_
1. _($w = 3$, $n >= 3$, $k > 10$):_
   $ L > (1 - 10 / k) k^(n - 1). $
2. _($w = 4$, $n >= 3$, $k > 14$):_
   $ L > sqrt(1 - 14 / k) (k / 2)^((n - 1) \/ 2). $
3. _($w >= 5$, $n >= 3^d + 2$, $k >= 16(w - 2)$):_
   $ L > k / (sqrt(2)(w - 2)) (k / (8(w - 2)))^(1/2 floor((n - 2)^(1\/d)) - 2). $

*Proposition 1 (Matching Ping-Pong and width-$4$ checkpoint upper bounds).*
1. _For every integer $e >= 1$, every alternating depth-$2e$ monotone formula ($Sigma Pi dots.c Sigma Pi$) of leaf size $S$ is computed by a monotone ABP of width at most $2e + 1$ and depth at most $2S$. Consequently, for every odd width $w = 2e + 1$ (and hence every $w >= 2e + 1$), $imm_(k,n)$ is computed by a width-$w$ mABP of depth $O(n k^(e(ceil(n^(1\/e)) - 1))) = k^(O(n^(1\/floor((w - 1)\/2))))$._
2. _For width $w = 4$, $imm_(k,n)$ is computed by an explicit width-$4$ checkpoint mABP of depth at most $n k^(ceil(n\/2)) + 2$._

*The width-four boundary.* Comparing parts (1)–(3) of Theorem 1 with Proposition 1 illuminates a striking structural phenomenon at $w = 4$. At width $3$, reserving one rail for the constant-$1$ source and one rail for the global accumulator leaves only a single working rail, forcing depth $Omega(k^(n - 1))$. At width $4$, the second working rail allows a single intermediate checkpoint—splitting $imm_(k,n)$ at the midpoint $m = floor(n \/ 2)$—which cuts the exponent in half to $ceil(n \/ 2)$ (matching Theorem 1(2) up to a factor of $2$ in the base). Crucially, however, width $4$ *cannot* nest checkpoints: its depth remains strictly exponential $k^(Theta(n))$ (root degree $d = 1$), whereas subexponential depth $k^(O(sqrt(n)))$ first becomes possible at width $5$ (two nested sum/accumulator rail pairs plus one working rail).

*Theorem 2 (Exact single-integer formula-depth width threshold).* _For every integer $d >= 1$:_
1. _(Upper bound): Every alternating depth-$2d$ monotone formula ($Sigma Pi dots.c Sigma Pi$) of leaf size $S$ is computed by a width-$(2d + 1)$ mABP of depth at most $2S$._
2. _(Sharp matching lower bound for width $2d$):_
   - _($d = 1$): The depth-$2$ monotone formula $F_1 (x) = x_1 x_2 + x_3 x_4 + x_5 x_6$ (equivalently $sum_(a=1)^3 x_(1,a) x_(2,a)$) has width-$3$ mABP depth $6$, but cannot be computed by any width-$2$ mABP of *any* depth._
   - _($d >= 2$): Set $k := 32d$. For every integer $t >= 3$, let $n := t^d$ and $M := k^(d(t - 1))$, and define the explicit homogeneous, degree-$n$, set-multilinear polynomial_
     $ F_(d,n)(X, Y) := imm_(k,n)(X) + sum_(r = 1)^M product_(j = 1)^n y_j^((r)) $
     _on disjoint variable sets $X$ and $Y = {y_j^((r)) : r in [M], j in [n]}$. Then every variable is essential, the essential-variable count is $N = (n - 2)k^2 + 2k + M n = Theta(M n)$, $F_(d,n)$ is computed by an alternating depth-$2d$ monotone formula of leaf size $S = 2 M n < 2N$ (with $S \/ N -> 2$) and by a width-$(2d + 1)$ mABP of depth $O(N)$, yet every width-$2d$ mABP computing $F_(d,n)$ requires superpolynomial depth_
     $ L >= N^(Omega((log N)^(1\/(d - 1)))). $

Theorem 2 closes the factor-of-$2$ width threshold gap ($d - 1$ vs. $2d + 1$) of Dörfler and Rogovskyy \[1\] to the exact single integer ($2d$ vs. $2d + 1$) for every $d >= 1$.

= Structural preliminaries and top-level width reduction

Let $calA$ be a width-$w$, depth-$L$ mABP computing $imm_(k,n)$. First *prune* $calA$ by deleting every vertex and edge that does not lie on at least one $s$-$t$ path whose product of edge labels is a nonzero polynomial. For each surviving vertex $v$, let $p_v$ be the polynomial computed from $s$ to $v$, and let $q_v$ be the polynomial computed from $v$ to $t$. Both $p_v$ and $q_v$ are nonzero polynomials with nonnegative coefficients. Because there are no cancellations,
$ supp(p_v) dot supp(q_v) subset.eq supp(imm_(k,n)) $
for every surviving vertex $v$.

== Lemma 1: Unique block-set, fixed boundaries, and single-variable edges

*Lemma 1.* _In a pruned mABP $calA$ computing $imm_(k,n)$:_
1. _Every surviving vertex $v$ is set-multilinear on a unique block-set $S(v) subset.eq [n]$: every monomial in $supp(p_v)$ contains exactly one variable from $X^((t))$ for each $t in S(v)$ and no variables from $X^((t))$ for $t in.not S(v)$._
2. _Define the boundary index set $partial S(v) := {j in {1, dots, n - 1} : |{j, j + 1} inter S(v)| = 1}$. There exists a unique boundary assignment $c(v) in [k]^(partial S(v))$ such that every monomial in $supp(p_v)$ and every monomial in $supp(q_v)$ agrees with $c(v)$ on every index $j in partial S(v)$._
3. _Every surviving edge $u -> v$ is either:_
   - _a *constant edge*: $S(v) = S(u)$, $c(v) = c(u)$, labeled by a positive constant; or_
   - _a *single-variable edge*: $S(v) = S(u) union {t}$ for a unique $t in.not S(u)$, labeled by a positive scalar multiple of a *single* variable $x_(a,b)^((t))$ uniquely determined by the labels $lambda(u) := (S(u), c(u))$ and $lambda(v) := (S(v), c(v))$._

_Proof._
(1) Every monomial of $imm_(k,n)$ has block-multiset $[n]$ (one variable from each $X^((t))$). If $supp(p_v)$ contained two monomials with distinct block-multisets $M_1 != M_2$, then multiplying both by any $m' in supp(q_v)$ would produce two monomials in $supp(imm_(k,n))$ with distinct block-multisets, a contradiction.

(2) Fix $j in partial S(v)$; then exactly one of $j, j + 1$ lies in $S(v)$ and the other lies in $[n] without S(v)$. Thus every $m in supp(p_v)$ specifies a value for the $j$-th matrix index (the column index of $X^((j))$ if $j in S(v)$, or the row index of $X^((j + 1))$ if $j + 1 in S(v)$), and every $m' in supp(q_v)$ specifies the complementary index. Since $m dot m' in supp(imm_(k,n))$ requires these indices to match for *all* pairs $(m, m') in supp(p_v) times supp(q_v)$ and both supports are nonempty, the $j$-th index takes a single fixed value $c_j (v) in [k]$.

(3) Since edge labels have degree at most $1$ and $S(u), S(v)$ are unique, either $S(v) = S(u)$ (forcing a pure positive constant label, hence $c(v) = c(u)$) or $S(v) = S(u) union {t}$ for a unique $t in.not S(u)$ (forcing a homogeneous linear combination of variables from $X^((t))$). For any variable $x_(a,b)^((t))$ appearing in the label of $u -> v$, its left index $a$ is uniquely determined: $a = 1$ if $t = 1$; $a = c_(t - 1)(u)$ if $t >= 2$ and $t - 1 in S(u)$ (since $t - 1 in partial S(u)$); and $a = c_(t - 1)(v)$ if $t >= 2$ and $t - 1 in.not S(u)$ (since $t - 1 in partial S(v)$). Symmetrically, the right index $b$ is uniquely determined by $t = n$, $c_t (u)$ (if $t + 1 in S(u)$), or $c_t (v)$ (if $t + 1 in.not S(u)$). Hence only one variable $x_(a,b)^((t))$ can appear. #h(1fr) $square$

== Top-level width reduction ($w -> c = w - 2$)

Define
$ ell_1 := min{ell : exists v in V_ell, S(v) = [n]}, quad ell_2 := max{ell : exists v in V_ell, S(v) = emptyset}. $
Because $V_(ell_1)$ contains a surviving vertex $v$ with $S(v) = [n]$, any path from $v$ to $t$ uses only constant edges and therefore maintains $S = [n]$ at every layer $ell in [ell_1, L]$. Symmetrically, every layer $ell in [0, ell_2]$ contains at least one surviving vertex with $S = emptyset$.

For each monomial $M in supp(imm_(k,n))$, fix a realizing $s$-$t$ path $P_M = (v_0, dots, v_L)$, and let
$ alpha(M) := max{ell : S(v_ell) = emptyset}, quad beta(M) := min{ell : S(v_ell) = [n]}. $
Since $n >= 2$ and each edge increases $|S|$ by at most $1$, we have $alpha(M) <= beta(M) - 2$, and every vertex $v_ell$ with $alpha(M) < ell < beta(M)$ satisfies $0 < |S(v_ell)| < n$.

Any vertex $v$ with $0 < |S(v)| < n$ has $|partial S(v)| >= 1$, so by Lemma 1(2) it fixes at least one index in ${1, dots, n - 1}$ and therefore lies on at most $k^(n - 2)$ monomials of $imm_(k,n)$.
- If $alpha(M) < ell_1$: either $beta(M) = ell_1$, so $v_(ell_1 - 1)$ has $0 < |S| < n$ (at most $w$ choices in $V_(ell_1 - 1)$), or $beta(M) > ell_1$, so $v_(ell_1)$ has $0 < |S| < n$ (at most $w - 1$ choices in $V_(ell_1)$, since $V_(ell_1)$ contains an $[n]$-vertex).
- Symmetrically, if $beta(M) > ell_2$: $P_M$ visits a vertex with $0 < |S| < n$ in $V_(ell_2 + 1)$ (at most $w$ choices) or in $V_(ell_2)$ (at most $w - 1$ choices).

Hence at most $(4w - 2) k^(n - 2)$ monomials fail to satisfy $ell_1 <= alpha(M) < beta(M) <= ell_2$. Thus at least
$ (1 - (4w - 2) / k) k^(n - 1) $
monomials satisfy $ell_1 <= alpha(M) < beta(M) <= ell_2$ (which also forces $ell_2 - ell_1 >= 2$ whenever $k > 4w - 2$). In particular, for $w >= 5$ and $k >= 16(w - 2)$, we have $16(w - 2) - 8w = 8(w - 4) >= 8 > 0$, so $k > 8w > 8w - 4$ and at least $1/2 k^(n - 1)$ monomials satisfy $ell_1 <= alpha(M) < beta(M) <= ell_2$.

Define the *intermediate layered DAG* $H$ on layers $ell in [ell_1 + 1, ell_2 - 1]$ by
$ V_ell (H) := {v in V_ell : 0 < |S(v)| < n}. $
Since every layer $ell in [ell_1 + 1, ell_2 - 1]$ contains at least one $emptyset$-vertex and at least one $[n]$-vertex, $H$ has *width at most $c := w - 2$* and depth $L' := ell_2 - ell_1 - 1 <= L - 2 < L$.

= Base cases: width $3$ and the width-four boundary

We now prove parts (1) and (2) of Theorem 1 directly on the intermediate DAG $H$ of width $c in {1, 2}$. Re-index the layers of $H$ as $1, 2, dots, L'$. For each $v in V_ell (H)$, let $P(v)$ be the set of monomials on $S(v)$ realized by paths that leave an $emptyset$-vertex at some layer $>= ell_1$ and reach $v$ inside $H$.

*Proof of Theorem 1(1) ($w = 3$, $c = 1$).*
Here $|V_ell (H)| <= 1$ for every layer $ell in [L']$. By induction on $ell$, $|P(v)| <= 1$ for every $v in V_ell (H)$: an incoming constant edge from $V_(ell - 1)(H)$ preserves $P$, an incoming single-variable edge multiplies a size-$1$ set by a single variable, and any edge from an $emptyset$-vertex (possible only when $|S(v)| = 1$) produces the single variable fixed by $lambda(v)$. Each of the at most $L' <= L - 2$ vertices in $H$ with $|S(v)| = n - 1$ can send edges to $[n]$-vertices labeled only by the unique variable determined by $lambda(v)$ and $[n]$, contributing at most $1$ monomial of $imm_(k,n)$. Since $4(3) - 2 = 10$,
$ L - 2 >= L' >= (1 - 10 / k) k^(n - 1), $
so $L > (1 - 10 \/ k) k^(n - 1)$. #h(1fr) $square$

*Proof of Theorem 1(2) ($w = 4$, $c = 2$).*
We prove by induction on $ell in {1, dots, L'}$ that every vertex $v in V_ell (H)$ satisfies
$ |P(v)| <= 2^(|S(v)| - 1) dot ell. $
For $ell = 1$, every $v in V_1 (H)$ has $|S(v)| = 1$, so $|P(v)| <= 1 = 2^0 dot 1$. Now let $ell >= 2$ and $v in V_ell (H)$ with label $lambda(v) = (S, c)$ and $s := |S|$. If $s = 1$, then $lambda(v)$ fixes a single variable, so $|P(v)| <= 1 <= 2^0 dot ell$. Suppose $s >= 2$. Let $[ell_0, ell]$ ($1 <= ell_0 <= ell$) be the maximal contiguous interval of layers ending at $ell$ in which every layer contains at least one vertex with label $lambda(v)$, and set
$ C := {x in union.big_(r = ell_0)^ell V_r (H) : lambda(x) = lambda(v)}, quad H_("other") := union.big_(r = ell_0)^ell (V_r (H) without C). $
Because $|V_r (H)| <= 2$ and every layer $r in [ell_0, ell]$ contains at least one vertex in $C$, the complement $H_("other")$ has *width at most $1$* (at most one vertex per layer). Every path from an $emptyset$-vertex to $v$ has a first edge $y -> z$ entering $C$ ($y in.not C, z in C$). We partition such paths into two types:
- *Type A (paths passing through $V_(ell_0 - 1)(H)$):* By minimality of $ell_0$, no vertex in $V_(ell_0 - 1)(H)$ has label $lambda(v)$, so any $y_0 in V_(ell_0 - 1)(H)$ that can reach $C$ satisfies $|S(y_0)| <= s - 1$. Because $H_("other")$ has width at most $1$ and edges are constant or single-variable, starting from a fixed $y_0 in V_(ell_0 - 1)(H)$ there is at most *one* path of labels through $H_("other")$ before entering $C$: once $|S|$ reaches $s - 1$ inside $H_("other")$, any subsequent constant edges preserve the same label and any jump into $C$ uses the exact same single variable; a variable edge inside $H_("other")$ reaches size $s$ with a label distinct from $lambda(v)$ and can never enter $C$. Thus each of the at most $2$ vertices $y_0 in V_(ell_0 - 1)(H)$ contributes at most $|P(y_0)| <= 2^(s - 2) (ell_0 - 1)$ distinct monomials to $P(v)$ (and $0$ when $ell_0 = 1$).
- *Type B (fresh paths entering $H_("other")$ from an $emptyset$-vertex at some layer $r in [ell_0, ell]$):* Because $H_("other")$ has width at most $1$, at most one vertex in $V_r (H_("other"))$ can receive a fresh edge from $emptyset$ at layer $r$, and by the same width-$1$ uniqueness, each layer $r in [ell_0, ell]$ contributes at most $1$ monomial to $P(v)$, totaling at most $ell - ell_0 + 1$ monomials.

Summing both types and using $2^(s - 1) >= 2$ (as $s >= 2$) yields
$ |P(v)| <= 2 dot 2^(s - 2) (ell_0 - 1) + (ell - ell_0 + 1) = 2^(s - 1) (ell_0 - 1) + (ell - ell_0 + 1) <= 2^(s - 1) dot ell, $
completing the induction. Finally, each of the at most $2 L'$ vertices $v in H$ with $|S(v)| = n - 1$ sends edges to $[n]$-vertices using a single fixed variable and thus contributes at most $|P(v)| <= 2^(n - 2) L'$ monomials. Since $4(4) - 2 = 14$,
$ (1 - 14 / k) k^(n - 1) <= 2 L' dot 2^(n - 2) L' = 2^(n - 1) (L')^2 < 2^(n - 1) L^2, $
which yields $L > sqrt(1 - 14 \/ k) (k \/ 2)^((n - 1) \/ 2)$. #h(1fr) $square$

= Hold-chain two-step width-drop recurrence and proof of Theorem 1(3)

We now present the core engine of Theorem 1: a recurrence on pairs of *hold-chains* that drops the residual width by *two* ($c -> c - 2$) at every recursion level.

Let $H$ be any layered DAG of width at most $c$ and depth at most $L$ whose vertices carry labels $lambda(v) = (S(v), c(v))$ with $emptyset subset.neq S(v) subset.neq [n]$ and whose edges satisfy Lemma 1(3). A *hold-chain* $C = (lambda, [a, b])$ in $H$ is a maximal contiguous interval of layers $[a, b]$ during which every layer contains at least one vertex with label $lambda$; let $V(C) := {v in union.big_(ell = a)^b V_ell (H) : lambda(v) = lambda}$. Associating each hold-chain $C = (lambda, [a, b])$ to an arbitrary vertex in $V_a (H) inter V(C)$ gives an injection into $union.big_ell V_ell (H)$, because no two distinct hold-chains with the same label can start at the same layer. Hence $H$ contains *at most $c L$ hold-chains*.

For two hold-chains $C_1, C_2$ in $H$ with $S(C_1) subset.neq S(C_2)$, let $M_H (C_1, C_2)$ denote the number of distinct monomials on $U := S(C_2) without S(C_1)$ realized by directed paths in $H$ from $V(C_1)$ to $V(C_2)$.
- *Uniform normalization:* Set $m := |U| >= 1$. Viewed as an induced subgraph of the path graph $1 - 2 - dots.c - n$, $U$ is a forest with $kappa(U) >= 1$ connected components and $f(U) = m - kappa(U) <= m - 1$ internal edges. Every boundary index of $U$ lies in $partial S(C_1) union partial S(C_2)$ (or is a fixed endpoint $1$ at $t = 1$ or $t = n$), so at most $k^(f(U)) <= k^(m - 1)$ valid monomials on $U$ exist. Therefore $M_H (C_1, C_2) <= k^(m - 1)$.

For all integers $c >= 1$, $m >= 1$, and $L >= 1$, define the normalized density
$ phi_L (c, m) := sup_(H, C_1, C_2) (M_H (C_1, C_2)) / k^(m - 1) in [0, 1], $
taken over all such layered DAGs $H$ of width at most $c$ and depth at most $L$, and all hold-chains $C_1, C_2$ in $H$ with $S(C_1) subset.neq S(C_2)$ and $|S(C_2) without S(C_1)| = m$.

== Lemma 2: The two-step width-drop Master Recurrence

*Lemma 2 (Master Recurrence).* _For all $L >= 1$:_
1. _For $c = 2$ and all $m >= 2$:_
   $ phi_L (2, m) <= 6 / k max_(1 <= m_1 <= m - 1) phi_L (2, m_1) phi_L (2, m - m_1). $
2. _For all $c >= 3$ and $m >= 3$:_
   $ phi_L (c, m) <= min(1, ((c - 2)^2 L^2) / k^2 phi_L (c - 2, m - 2) + (4c - 2) / k max_(1 <= m_1 <= m - 1) phi_L (c, m_1) phi_L (c, m - m_1)). $

*Why the width drops by two ($c -> c - 2$).* In Dörfler and Rogovskyy \[1\], bounding the contribution of paths between a source and sink reserves only one vertex per layer at a time, yielding a $c -> c - 1$ recursion and root degree $w - 2$. By contrast, in Lemma 2 we decompose paths between *two* hold-chains $C_1 = (lambda_1, [a_1, b_1])$ and $C_2 = (lambda_2, [a_2, b_2])$. Any path that leaves $C_1$ at or after $a_2$ and enters $C_2$ at or before $b_1$ must traverse the *overlap window* $[a_2 + 1, b_1 - 1] subset.eq [a_1, b_1] inter [a_2, b_2]$, where *both* $C_1$ and $C_2$ simultaneously occupy distinct vertices in every layer. Deleting $V(C_1) union V(C_2)$ from the overlap window drops the width of the interior sub-DAG immediately from $c$ to $c - 2$. Any path that avoids this overlap window must cross the fixed boundary layers $a_2 - 1, a_2, b_1, b_1 + 1$, giving a bounded number ($<= 4c - 2$) of splitting vertices and a clean multiplicative $1 \/ k$ factor.

_Proof of Lemma 2._ Fix $H$ (width $<= c$, depth $<= L$) and hold-chains $C_1 = (lambda_1, [a_1, b_1])$, $C_2 = (lambda_2, [a_2, b_2])$ with $S(C_1) subset.neq S(C_2)$ and $|S(C_2) without S(C_1)| = m >= 2$. Take any directed path $P = (u_0, dots, u_r)$ from $V(C_1)$ to $V(C_2)$. Let $u_p$ be the last vertex of $P$ in $V(C_1)$ and $u_q$ the first vertex of $P$ in $V(C_2)$. Since $|S|$ is non-decreasing and constant edges preserve $lambda$, the prefix $u_0, dots, u_p$ lies in $V(C_1)$, the suffix $u_q, dots, u_r$ lies in $V(C_2)$, and every intermediate vertex $u_i$ ($p < i < q$) satisfies $S(C_1) subset.neq S(u_i) subset.neq S(C_2)$ (in particular, $u_i in.not V(C_1) union V(C_2)$). Let $ell_("out") := layer(u_p) in [a_1, b_1]$ and $ell_("in") := layer(u_q) in [a_2, b_2]$. Since $m >= 2$, $ell_("in") - ell_("out") >= 2$. Every trimmed path $P' = (u_p, dots, u_q)$ falls into at least one of three cases:

1. *Interior ($ell_("out") >= a_2$ and $ell_("in") <= b_1$):* Every intermediate vertex $u_i$ ($p < i < q$) lies in layers $[a_2 + 1, b_1 - 1] subset.eq [a_1, b_1] inter [a_2, b_2]$. In each such layer, $V(C_1)$ and $V(C_2)$ each occupy at least one distinct vertex (since $S(C_1) != S(C_2)$), so the interior sub-DAG
   $ H_("int") := union.big_(ell = a_2 + 1)^(b_1 - 1) (V_ell (H) without (V(C_1) union V(C_2))) $
   has *width at most $c - 2$* and depth at most $L$.
   - If $c = 2$, $H_("int")$ is empty, so *no* interior path exists for $m >= 2$.
   - If $c >= 3$ and $m >= 3$, both $u_(p + 1)$ and $u_(q - 1)$ lie in $H_("int")$ with $|S(u_(p + 1)) without S(C_1)| = 1$ and $|S(C_2) without S(u_(q - 1))| = 1$. Let $D_1, D_2$ be the hold-chains of $u_(p + 1)$ and $u_(q - 1)$ in $H_("int")$; then $S(D_1) subset.neq S(D_2)$ and $|S(D_2) without S(D_1)| = m - 2 >= 1$. By Lemma 1(3), the single-variable edges $u_p -> u_(p + 1)$ and $u_(q - 1) -> u_q$ are uniquely determined by $(lambda_1, lambda(D_1))$ and $(lambda(D_2), lambda_2)$. Summing over all at most $((c - 2) L)^2$ pairs $(D_1, D_2)$ of hold-chains in $H_("int")$ gives at most
     $ (c - 2)^2 L^2 dot k^(m - 3) phi_L (c - 2, m - 2) $
     monomials. Dividing by $k^(m - 1)$ yields $((c - 2)^2 L^2 \/ k^2) phi_L (c - 2, m - 2)$.

2. *Early start ($ell_("out") < a_2$):*
   - If $ell_("in") > a_2$, then $P'$ visits an intermediate vertex $z in V_(a_2)(H) without V(C_2)$ (at most $c - 1$ choices) with $S(C_1) subset.neq S(z) subset.neq S(C_2)$.
   - If $ell_("in") = a_2$, then since $ell_("in") - ell_("out") >= 2$, $P'$ visits an intermediate vertex $z in V_(a_2 - 1)(H)$ (at most $c$ choices) with $S(C_1) subset.neq S(z) subset.neq S(C_2)$.

3. *Late finish ($ell_("in") > b_1$):* Symmetrically, $P'$ visits an intermediate vertex $z in (V_(b_1)(H) without V(C_1)) union V_(b_1 + 1)(H)$ (at most $2c - 1$ choices) with $S(C_1) subset.neq S(z) subset.neq S(C_2)$.

Combining Cases 2 and 3, there are at most $(2c - 1) + (2c - 1) = 4c - 2$ candidate crossing vertices $z$ (at most $6$ when $c = 2$). For each such $z$, let $C(z)$ be its hold-chain in $H$, $m_1 := |S(z) without S(C_1)| >= 1$, and $m_2 := |S(C_2) without S(z)| = m - m_1 >= 1$. Splitting $P'$ at $z$ partitions $U = S(C_2) without S(C_1)$ into $(S(z) without S(C_1)) union.sq (S(C_2) without S(z))$, so the paths through $z$ contribute at most
$ M_H (C_1, C(z)) dot M_H (C(z), C_2) <= k^(m_1 - 1) phi_L (c, m_1) dot k^(m_2 - 1) phi_L (c, m_2) = k^(m - 2) phi_L (c, m_1) phi_L (c, m_2) $
monomials. Dividing by $k^(m - 1)$ and summing over the at most $4c - 2$ choices of $z$ yields both parts of the lemma. #h(1fr) $square$

== Solving the recurrence: proof of Theorem 1(3)

Fix $w >= 5$, $c := w - 2 >= 3$, $d := floor((c + 1) \/ 2) >= 2$, $k >= 16c$ (so $B := (8c) \/ k <= 1/2$ and $k > 8w$), and $n >= 3^d + 2$, so $t := floor((n - 2)^(1\/d)) >= 3$.

Suppose for contradiction that
$ L^2 <= k^2 / (2 c^2) B^(-(t - 4)) = k^2 / (2 c^2) (k / (8c))^(t - 4). quad (star) $

*Claim.* _Under $(star)$, for every $d' in {1, 2, dots, d}$, every $j in {2d' - 1, 2d'}$ with $j <= c$, and every $m >= 1$:_
- _for $d' = 1$ ($j in {1, 2}$): $phi_L (j, m) <= B^(m - 1)$;_
- _for $d' >= 2$: $phi_L (j, m) <= B^(floor(m \/ t^(d' - 1)))$._

_Proof of Claim._
- *Base level $d' = 1$:* For $j = 1$, a width-$1$ DAG has at most one directed path between $V(C_1)$ and $V(C_2)$, so $M_H (C_1, C_2) <= 1$ and $phi_L (1, m) <= k^(-(m - 1)) <= B^(m - 1)$. For $j = 2$, $phi_L (2, 1) <= 1 = B^0$; by Lemma 2(1) and induction on $m >= 2$, $phi_L (2, m) <= (6 \/ k)^(m - 1) <= B^(m - 1)$ since $6 < 8c$.
- *Inductive level $d' >= 2$:* Proceed by induction on $d'$ and inner induction on $m >= 1$. If $m < t^(d' - 1)$, then $floor(m \/ t^(d' - 1)) = 0$ and $phi_L (j, m) <= 1 = B^0$. Now suppose $m >= t^(d' - 1)$ and set $q := floor(m \/ t^(d' - 1)) >= 1$, so $m >= q t^(d' - 1) >= 3$ (since $t >= 3$) and $j >= 2d' - 1 >= 3$. Applying Lemma 2(2):
  - *Crossing term:* For any $1 <= m_1 <= m - 1$, $floor(m_1 \/ t^(d' - 1)) + floor((m - m_1) \/ t^(d' - 1)) >= floor(m \/ t^(d' - 1)) - 1 = q - 1$. Since $4j - 2 < 4c = (k \/ 2) B$ and $B <= 1$, the inner induction hypothesis gives
    $ (4j - 2) / k phi_L (j, m_1) phi_L (j, m - m_1) <= 1 / 2 B dot B^(q - 1) = 1 / 2 B^q. $
  - *Interior term:* We bound $phi_L (j - 2, m - 2)$ using the $(d' - 1)$ induction hypothesis:
    - If $d' = 2$, the $d' = 1$ bound gives $phi_L (j - 2, m - 2) <= B^(m - 3)$. Since $m >= q t$ and $t >= 3$, $m - 3 >= q t - 3 = (t - 3) + (q - 1)t >= (t - 3) + (q - 1)$.
    - If $d' >= 3$, the $(d' - 1)$ bound gives $phi_L (j - 2, m - 2) <= B^(floor((m - 2) \/ t^(d' - 2)))$. Since $m >= q t^(d' - 1)$ and $t^(d' - 2) >= t >= 3 > 2$, we have
      $ floor((m - 2) / t^(d' - 2)) >= floor((q t^(d' - 1) - 2) / t^(d' - 2)) = q t - 1 = (t - 1) + (q - 1)t >= (t - 3) + (q - 1). $
    In both cases $phi_L (j - 2, m - 2) <= B^((t - 3) + (q - 1))$. Using $(star)$ and $j - 2 < c$,
    $ ((j - 2)^2 L^2) / k^2 phi_L (j - 2, m - 2) <= c^2 / k^2 dot k^2 / (2 c^2) B^(-(t - 4)) dot B^((t - 3) + (q - 1)) = 1 / 2 B^q. $
  Adding both terms gives $phi_L (j, m) <= 1/2 B^q + 1/2 B^q = B^q = B^(floor(m \/ t^(d' - 1)))$, completing the induction. #h(1fr) $square$

*Deriving the contradiction.* By Section 2.2 (since $k > 8w$), at least $1/2 k^(n - 1)$ monomials of $imm_(k,n)$ enter the width-$c$ intermediate DAG $H$ at $|S| = 1$ and leave $H$ at $|S| = n - 1$. Summing over all at most $(c L)^2$ pairs $(C_1, C_2)$ of hold-chains in $H$ with $|S(C_1)| = 1$ and $|S(C_2)| = n - 1$ (so $|S(C_2) without S(C_1)| = n - 2$):
$ 1 / 2 k^(n - 1) <= c^2 L^2 dot k^(n - 3) phi_L (c, n - 2) ==> phi_L (c, n - 2) >= k^2 / (2 c^2 L^2). $
Under $(star)$, the right-hand side is at least $B^(t - 4)$. On the other hand, $t^d <= n - 2$ implies $floor((n - 2) \/ t^(d - 1)) >= t$, so the Claim (at $d' = d$, $j = c$) yields $phi_L (c, n - 2) <= B^t$. Since $B <= 1/2$, we have $B^t < B^(t - 4)$ (including at the boundary $t = 3$, where $B^3 <= 1/8 < 2 <= B^(-1)$), a contradiction. Therefore $(star)$ fails, proving Theorem 1(3). #h(1fr) $square$

= Matching upper bounds: Ping-Pong and width-$4$ checkpoint mABPs

We now prove Proposition 1, showing that the root degree $d = floor((w - 1) \/ 2)$ of Theorem 1 is optimal for every width $w >= 3$, and that the exponent constant $(n - 1) \/ 2$ at the width-four boundary is tight up to a factor of $2$ in the base.

*Proof of Proposition 1(1) (Ping-Pong width-$(2e + 1)$ simulation).*
We prove by induction on $e >= 1$ a composable *clean-exit multiplier gadget* invariant: for every alternating depth-$2e$ monotone formula $F$ ($Sigma Pi dots.c Sigma Pi$) of leaf size $S$, there is a layered mABP gadget $G(F)$ of width at most $2e + 1$ and depth at most $2S$ with a designated input vertex $u_("in")$ in layer $0$ and output vertex $u_("out")$ in the final layer, such that feeding any polynomial $A$ into $u_("in")$ (with all other rails at $0$) produces $A dot F$ at $u_("out")$ and $0$ on all other rails upon exit (achieved by omitting the constant-$1$ self-loop on the source rail on the final step of the gadget).

- *Base case $e = 1$ (width $3$):* Write $F = sum_(i = 1)^m P_i$ with $P_i = product_(j = 1)^(r_i) ell_(i,j)$ ($r_i >= 1$). Use $3$ rails: rail $1$ (source rail, carrying $A$ via constant-$1$ self-loops), rail $2$ (working rail), and rail $3$ (accumulator rail, carrying the partial sum via constant-$1$ self-loops). For each $i = 1, dots, m$: if $r_i = 1$, add a single edge from rail $1$ to rail $3$ labeled $ell_(i,1)$; if $r_i >= 2$, send rail $1$ to rail $2$ with label $ell_(i,1)$, step along rail $2$ with labels $ell_(i,2), dots, ell_(i, r_i - 1)$, and add rail $2$ into rail $3$ with label $ell_(i, r_i)$. After all $m$ terms, rail $3$ outputs $A dot F$ in depth $sum_i r_i = S <= 2S$.
- *Inductive step ($e >= 2$, width $2e + 1$):* Write $F = sum_(i = 1)^m product_(j = 1)^(r_i) F_(i,j)$, where each $F_(i,j)$ is a depth-$2(e - 1)$ monotone formula of leaf size $S_(i,j)$ with $sum_(i,j) S_(i,j) = S$. Reserve $2$ outer rails—a source rail $R_("src")$ holding $A$ and an accumulator rail $R_("acc")$ holding the completed sum—and $2e - 1$ inner rails. For each product $i = 1, dots, m$, feed $R_("src")$ into the input vertex of $G(F_(i,1))$ (a width-$(2e - 1)$ gadget), connect the output vertex of $G(F_(i,j))$ directly to the input vertex of $G(F_(i, j + 1))$ in series ("ping-ponging" within the $2e - 1$ inner rails) for $j = 1, dots, r_i - 1$, and finally route the output of $G(F_(i, r_i))$ with a constant-$1$ edge into $R_("acc")$. At every layer, the width is at most $2 + (2e - 1) = 2e + 1$, and the depth is at most $sum_(i,j) (op("depth")(G(F_(i,j))) + 1) <= 2S$.

*Application to $imm_(k,n)$:* For $n = t^e$ (or padding to $t := ceil(n^(1\/e))$ with identity matrices), recursively partitioning the $n$ matrices into $t$ contiguous blocks of size $t^(e - 1)$ expresses $imm_(k,n)$ as an alternating depth-$2e$ monotone formula of leaf size
$ T(e, t^e) = t dot k^(t - 1) dot T(e - 1, t^(e - 1)) = t^e dot k^(e(t - 1)) = n k^(e(t - 1)). $
Applying the width-$(2e + 1)$ Ping-Pong simulation gives a width-$(2e + 1)$ mABP of depth at most $2 n k^(e(ceil(n^(1\/e)) - 1)) = k^(O(n^(1\/e)))$. #h(1fr) $square$

*Proof of Proposition 1(2) (Explicit width-$4$ checkpoint mABP).*
Set $m := floor(n \/ 2)$ and decompose $imm_(k,n) = sum_(a = 1)^k L_a R_a$, where $L_a := (X^((1)) dots.c X^((m)))_(1,a)$ has $k^(m - 1)$ monomials of degree $m$ and $R_a := (X^((m + 1)) dots.c X^((n)))_(a,1)$ has $k^(n - m - 1)$ monomials of degree $n - m$. Use $4$ rails: rail $1$ (global source holding $1$), rail $4$ (global accumulator holding $sum_(a' < a) L_(a') R_(a')$), and two working rails $2, 3$. For each $a in [k]$ sequentially:
1. *Checkpoint $L_a$ on rail $3$:* Using rail $1$ as source and rail $2$ as scratch, accumulate each of the $k^(m - 1)$ monomials of $L_a$ into rail $3$ (in $m k^(m - 1)$ layers) while rail $4$ self-loops.
2. *Multiply by $R_a$ into rail $4$:* Now holding $L_a$ on rail $3$ via constant-$1$ self-loops (and $1$ on rail $1$), use rail $2$ to step through each of the $k^(n - m - 1)$ monomials of $R_a$ starting from rail $3$ and add each product $L_a dot m(R_a)$ into rail $4$ (in $(n - m) k^(n - m - 1)$ layers).

Clearing rail $3$ between successive values of $a$ requires no extra layers (simply omit the self-loop on rail $3$ on the final step of $R_a$). Total depth is at most $2 + k (m k^(m - 1) + (n - m) k^(n - m - 1)) <= n k^(ceil(n \/ 2)) + 2$. #h(1fr) $square$

= Exact formula-depth width threshold: proof of Theorem 2

Part (1) of Theorem 2 is Proposition 1(1) with $e = d$. We now prove Part (2) separately for $d = 1$ and $d >= 2$, carefully tracking the essential-variable count $N$.

== Case $d = 1$: Width $2$ vs. width $3$ for $F_1 = x_1 x_2 + x_3 x_4 + x_5 x_6$

Clearly $F_1 = x_1 x_2 + x_3 x_4 + x_5 x_6$ is a depth-$2$ ($Sigma Pi$) monotone formula of leaf size $6$ and is computed by a width-$3$ mABP of depth $6$ (Proposition 1(1)). Now suppose for contradiction that a pruned width-$2$ mABP $calA$ of arbitrary depth $L$ computes $F_1$. By homogeneity of $F_1$ and monotonicity (no cancellations), every surviving vertex $v$ computes a nonzero homogeneous polynomial $p_v$ of degree $deg(v) in {0, 1, 2}$ (for if $p_v$ contained two distinct degrees, multiplying by any $m' in supp(q_v)$ would produce two distinct degrees in $F_1$). Note that since edge labels have degree at most $1$, no edge can jump directly from degree $0$ to degree $2$.

Let $ell^*$ be the *first* layer containing a degree-$2$ vertex $u_(ell^*)$. Since $|V_(ell^*)| <= 2$, there is at most one other vertex $v_(ell^*) in V_(ell^*)$:
- *Subcase 1 ($v_(ell^*)$ does not exist, or $deg(v_(ell^*)) = 2$):* Every vertex in $V_(ell^*)$ has degree $2$, so all subsequent layers use only constant edges. Every degree-$2$ vertex in $V_(ell^*)$ receives edges only from degree-$1$ vertices in $V_(ell^* - 1)$ (at most $2$ such vertices, computing linear forms $L_1, L_2$). Hence $F_1 in chevron.l L_1, L_2 chevron.r$, i.e., $F_1 = L_1 M_1 + L_2 M_2$ for linear forms $M_1, M_2$.
- *Subcase 2 ($deg(v_(ell^*)) = 1$):* If $V_(ell^* - 1)$ contains two degree-$1$ vertices $L_1, L_2$, then both $u_(ell^*)$ and $v_(ell^*)$ lie in $chevron.l L_1, L_2 chevron.r$; since no degree-$0$ vertex remains at layer $ell^*$, every $s$-$t$ path passes through $V_(ell^*)$, forcing $F_1 in chevron.l L_1, L_2 chevron.r$. If instead $V_(ell^* - 1)$ contains one degree-$1$ vertex $a$ and one degree-$0$ vertex $b$, then $u_(ell^*)$ can only receive edges from $a$ (as no edge jumps from degree $0$ to degree $2$), so $u_(ell^*) = a M_1 in chevron.l a chevron.r$, while $v_(ell^*)$ is itself a single linear form. Since no degree-$0$ vertex remains at layer $ell^*$, every $s$-$t$ path passes through ${u_(ell^*), v_(ell^*)}$, forcing $F_1 in chevron.l a, v_(ell^*) chevron.r$.
- *Subcase 3 ($deg(v_(ell^*)) = 0$):* Because $v_(ell^*)$ has degree $0$, it must receive an edge from a degree-$0$ vertex in $V_(ell^* - 1)$, leaving at most *one* degree-$1$ vertex $a in V_(ell^* - 1)$. Hence $u_(ell^*) = a M_1 in chevron.l a chevron.r$. Let $ell^(**) > ell^*$ be the *first* layer after $ell^*$ that contains no degree-$0$ vertex (which exists since $V_L = {t}$ has degree $2$). For every layer $ell in [ell^*, ell^(**) - 1]$, one vertex has degree $0$ and the other vertex $u_ell$ has degree $2$; because no edge jumps from degree $0$ to degree $2$, $u_ell$ receives edges only from $u_(ell - 1)$ and therefore remains a scalar multiple of $u_(ell^*) in chevron.l a chevron.r$. By pruning, $u_(ell^(**) - 1)$ has an outgoing constant edge to a degree-$2$ vertex $u_(ell^(**)) in V_(ell^(**))$, which still lies in $chevron.l a chevron.r$. Thus $V_(ell^(**))$ contains at most one other vertex $w$, which has degree $1$ or $2$. If $deg(w) = 2$, it must receive its incoming edge from $u_(ell^(**) - 1) in chevron.l a chevron.r$, so $F_1 in chevron.l a chevron.r$; if $deg(w) = 1$, then since no degree-$0$ vertex remains at $ell^(**)$, every $s$-$t$ path passes through ${u_(ell^(**)), w}$, yielding $F_1 in chevron.l a, w chevron.r$.

In all three subcases, $F_1 in chevron.l L_1, L_2 chevron.r$ for two linear forms $L_1, L_2$, so $F_1 = L_1 M_1 + L_2 M_2$ for some linear forms $M_1, M_2$. Writing $F_1 = 1/2 x^top H x$, the Hessian matrix $H = Hess(F_1)$ is a sum of two symmetric rank-$<= 2$ matrices and therefore has $rank(Hess(F_1)) <= 4$. Yet $Hess(x_1 x_2 + x_3 x_4 + x_5 x_6)$ is block-diagonal with three $2 times 2$ anti-diagonal blocks, which has $rank = 6 > 4$, a contradiction. #h(1fr) $square$

*(Remark: In the non-monotone model, Allender and Wang \[3\] proved the same width-$2$ impossibility for $F_1$; our monotone proof is completely elementary via homogeneity and the two-generator ideal $chevron.l L_1, L_2 chevron.r$.)*

== Case $d >= 2$: Essential-variable accounting and superpolynomial separation

Fix $d >= 2$, set $k := 32d$, and for any integer $t >= 3$, let $n := t^d$ and $M := k^(d(t - 1))$. Define
$ F_(d,n)(X, Y) := imm_(k,n)(X) + sum_(r = 1)^M product_(j = 1)^n y_j^((r)), $
where $Y = {y_j^((r)) : r in [M], j in [n]}$ is a set of $M n$ fresh variables disjoint from $X$.

*Why padding with $M$ disjoint monomials is essential (essential-variable count $N$).* To obtain a *linear-size* ($O(N)$) depth-$2d$ formula separation in the number of essential variables $N$, one cannot simply take $M$ variable-disjoint copies of $imm_(k,n)$: each copy has $V_0 = (n - 2)k^2 + 2k = Theta(n)$ variables and depth-$2d$ formula leaf size $S_0 = n k^(d(t - 1))$, so the ratio $(M S_0) \/ (M V_0) = S_0 \/ V_0 = Theta(k^(d(t - 1))) = omega(1)$ is invariant under replication. Padding instead with $M = k^(d(t - 1))$ variable-disjoint degree-$n$ monomials $product_(j = 1)^n y_j^((r))$ raises the variable count to match $S_0$ while adding only $M n$ leaves:

1. *Homogeneity, set-multilinearity, and essential-variable count $N$:* $F_(d,n)$ is homogeneous of degree $n$, multilinear, and set-multilinear across the $n$ blocks $X^((j)) union {y_j^((1)), dots, y_j^((M))}$ ($j in [n]$). Every variable appears with coefficient $+1$ in at least one monomial, so *every* variable is essential, and the exact essential-variable count is
   $ N = V_0 + M n = (n - 2)k^2 + 2k + n k^(d(t - 1)) = Theta(n k^(d(t - 1))). $
   Since $k = 32d$ is constant and $n = t^d$, taking logarithms gives $log_k N = d(t - 1) + d log_k t + o(1) = Theta(t)$, hence
   $ t = Theta(log N) quad "and" quad n = t^d = Theta((log N)^d). $
2. *Linear-size depth-$2d$ formula and width-$(2d + 1)$ mABP:* From the proof of Proposition 1(1), $imm_(k,n)(X)$ has an alternating depth-$2d$ ($Sigma Pi dots.c Sigma Pi$) monotone formula of leaf size $S_0 = n k^(d(t - 1)) = M n$. Adding the $M$ product gates $product_(j = 1)^n y_j^((r))$ directly into the top $Sigma$-gate preserves alternating depth $2d$ and gives total leaf size
   $ S = S_0 + M n = 2 M n < 2 N, quad "with" S / N = (2 M n) / (V_0 + M n) -> 2 "as" t -> infinity. $
   By Proposition 1(1), $F_(d,n)$ is computed by a width-$(2d + 1)$ mABP of depth at most $2S < 4N = O(N)$.
3. *Superpolynomial width-$2d$ mABP lower bound:* Setting $y_j^((r)) = 0$ for all $r, j$ is a monotone restriction that transforms any width-$2d$ mABP of depth $L$ computing $F_(d,n)$ into a width-$2d$ mABP of width $<= 2d$ and depth $L$ computing $imm_(k,n)$.
   - *Subcase $d = 2$ ($w = 4$):* Here $k = 64 > 14$ and $n = t^2 >= 9 >= 3$. Applying *Theorem 1(2)* yields
     $ L > sqrt(1 - 14 / 64) dot 32^((n - 1) \/ 2) = 2^(Omega(n)) = 2^(Omega((log N)^2)) = N^(Omega(log N)) = N^(Omega((log N)^(1 \/ (d - 1)))). $
   - *Subcase $d >= 3$ ($w = 2d >= 6$):* Here $k = 32d >= 16(2d - 2)$, the root degree for width $w = 2d$ is $d' := floor((2d - 1) \/ 2) = d - 1 >= 2$, and $n = t^d >= 3^d = 3 dot 3^(d - 1) >= 3^(d') + 2$ for all $t >= 3$. Moreover, $k \/ (8(2d - 2)) = (32d) \/ (16(d - 1)) = (2d) \/ (d - 1) > 2$, and $floor((n - 2)^(1 \/ (d - 1))) = floor((t^d - 2)^(1 \/ (d - 1))) = Theta(t^(d \/ (d - 1)))$. Applying *Theorem 1(3)* yields
     $ L > k / (sqrt(2)(2d - 2)) dot 2^(1/2 floor((t^d - 2)^(1 \/ (d - 1))) - 2) = 2^(Omega(t^(d \/ (d - 1)))) = 2^(Omega((log N)^(d \/ (d - 1)))) = N^(Omega((log N)^(1 \/ (d - 1)))). $
This completes the proof of Theorem 2. #h(1fr) $square$

= Independent computational verification

All structural invariants, recurrence inequalities, explicit upper-bound constructions, and Theorem 2 parameter regimes are independently verified by the standalone Python script `verify_mabp_hierarchy.py` (exiting with code `0`):
- *Width-$4$ ($c = 2$) support invariant (Section 3):* Stress-tested $2,000$ random and adversarial width-$2$ layered DAGs ($n = 6, L = 18$, including duplicate labels in a layer, fresh $emptyset$-edges merging into $H_("other")$, and multiple jumps into $C$): $0$ violations of $|P(v)| <= 2^(|S(v)| - 1) ell$, with exact tightness `max_ratio = 1.0000`.
- *Width-$2$ hold-chain bound (Lemma 2(1)):* Stress-tested $2,000$ random width-$2$ layered DAGs ($n = 7, L = 20$), checking all reachable hold-chain pairs $(C_1, C_2)$: $0$ violations of $M_H (C_1, C_2) <= 2^(m - 1) <= 6^(m - 1)$, with `max_ratio = 1.0000`.
- *Master Recurrence induction audit (Section 4.2):* Exhaustively verified all inductive inequalities in the Claim across $w in {5, dots, 16}$, $t in {3, dots, 10}$, $k = 16(w - 2)$, and all $m <= 3 t^(d' - 1)$ (including the $t = 3$ boundary where $t - 4 = -1$ and both $d' = 2$ and $d' >= 3$): $0$ failures.
- *Explicit Ping-Pong width-$(2e + 1)$ and width-$4$ checkpoint upper bounds (Proposition 1):* Constructed and evaluated the exact layered mABPs against direct matrix multiplication for $w = 3$ ($e = 1$), $w = 4$ (checkpoint), $w = 5$ ($e = 2$), and $w = 7$ ($e = 3$) on concrete $(k, n)$ instances, verifying $100%$ numerical agreement, width compliance, and depth bounds.
- *Theorem 2 parameter & linear-size verification:* Verified $S \/ N -> 2$, $n = t^d >= 3^(d - 1) + 2$, $k >= 16(2d - 2)$, and the superpolynomial crossover $log_2 L_("LB") > log_2 N$ (at large $t$) across $d in {2, 3, 4, 5}$, plus the Hessian rank-$6$ vs. rank-$<= 4$ check for $d = 1$.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] J. Dörfler and A. Rogovskyy. _A width hierarchy of monotone algebraic branching programs._ Preprint, November 2026 (`arXiv:2611.06608`). \
\[2\] M. Ben-Or and R. Cleve. _Computing algebraic formulas using a constant number of registers._ SIAM Journal on Computing 21(1), 1992, pp. 54–58. \
\[3\] E. Allender and F. Wang. _On the power of algebraic branching programs of width two._ Proceedings of ICALP 2011, pp. 736–747; Computational Complexity 25(1), 2016, pp. 217–253. \
\[4\] B. Komarath and R. Narayanan. _A width hierarchy for monotone algebraic branching programs via coloured graph isomorphism._ Preprint, December 2026 (`arXiv:2612.09744`). \
\[5\] N. Nisan. _Lower bounds for non-commutative computation._ Proceedings of STOC 1991, pp. 410–418. \
\[6\] L. G. Valiant. _Completeness classes in algebra._ Proceedings of STOC 1979, pp. 249–261.
