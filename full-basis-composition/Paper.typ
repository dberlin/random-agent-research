#let author = "Daniel Berlin"
#let title = "Super-Counting Formula Lower Bounds Over the Full Binary Basis B_2: Random Outer Functions to (18/11)k via Kikuchi Graphs and Explicit MOD_m for All m >= 3"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.78in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let ZZ = $bb(Z)$
#let FF = $bb(F)$
#let F2 = $bb(F)_2$
#let RR = $bb(R)$
#let NN = $bb(N)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let calA = $cal(A)$
#let calC = $cal(C)$
#let calE = $cal(E)$
#let calF = $cal(F)$
#let calG = $cal(G)$
#let calN = $cal(N)$
#let calP = $cal(P)$
#let calR = $cal(R)$
#let calS = $cal(S)$
#let MOD = $upright("MOD")$
#let XOR = $upright("XOR")$
#let TV = $op("TV")$
#let wt = $op("wt")$
#let deg = $op("deg")$
#let tr = $op("Tr")$
#let leaves = $op("leaves")$
#let unif = $op("Unif")$
#let Bern = $op("Bern")$
#let langle = $chevron.l$
#let rangle = $chevron.r$

#align(center)[
  #text(size: 14.3pt, weight: "bold", hyphenate: false)[
    Super-Counting Formula Lower Bounds Over the Full Binary Basis $B_2$: \
    Random Outer Functions to $(18\/11) k$ via Kikuchi Graphs \
    and Explicit $MOD_m$ for All $m >= 3$
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #v(0.15em)
  #text(size: 9.2pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/full-basis-composition")[github.com/dberlin/random-agent-research/full-basis-composition]]
]

#v(0.45em)

*Abstract.* Let $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ ($N := 2^u$) be independent uniform random Boolean functions on disjoint $u$-bit blocks $x^((1)), dots, x^((k)) in {0, 1}^u$, and let $F_R (x) := h(R_1 (x^((1))), dots, R_k (x^((k))))$ be their composition with an outer Boolean function $h : {0, 1}^k -> {0, 1}$. Over the full binary basis $B_2$ of all $16$ two-input gates, Shannon counting yields a baseline leaf-size lower bound of $(k - o(1)) 2^u \/ log_2 (2 k u)$, which is tight for $h = XOR_k$ by Lupanov's construction. We establish super-counting $B_2$-formula lower bounds exceeding this baseline for both random outer functions—including breaking past the $1.5 k$ single 1-separator ceiling to $(18\/11 - tau) k$—and explicit $MOD_m$ predicates, together with three sharp barriers delineating the limits of the methods:
(1) *Random outer functions to the $1.5 k$ 1-separator limit (Theorem 1):* for every $tau in (0, 1\/2)$, there exist $k_0 (tau)$ and $u_0 (tau)$ (independent of $k$) such that for every $k >= k_0 (tau)$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy: for all $u >= u_0 (tau)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k$ satisfy $L_(B_2)(h(R)) > (3\/2 - tau) k dot 2^u \/ log_2 (2 k u)$. The proof combines a 1-separator bipartite reduction, Fannes–Audenaert continuity and McDiarmid concentration over an $N$-independent net, two-stage dyadic degree bucketing, spectral walk lower bounds via $tr((A^T A)^ell)$, and greedy walk counting.
(2) *Breaking the $1.5 k$ ceiling: random outer functions to $(18\/11 - tau) k$ (Theorem 2):* under the same quantifiers (with $u_0 (tau)$ independent of $k$), a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy $L_(B_2)(h(R)) > (18\/11 - tau) k dot 2^u \/ log_2 (2 k u) approx (1.6363 - tau) k dot 2^u \/ log_2 (2 k u)$ for a $1 - o_u (1)$ fraction of $R$. The proof introduces an adaptive 2-separator into four exhaustive formula types (balanced 1-separator, chain, and two fork types), uniform-in-$N$ Biased Key and Biased Pair Key Lemmas, a level-1 Kikuchi-graph walk-counting lemma for pure 3-way XOR hypergraphs with 3-way codegree bucketing, and per-vertex signed Cauchy–Schwarz to eliminate all five 2-hole gate regions (including nonlinear AND regions).
(3) *Explicit $MOD_m$ for every $m >= 3$ (Theorem 3):* for every integer $m >= 3$, there exist constants $k_0 (m)$ (a large absolute constant, roughly $10^8$ at $m = 3$) and $u_0 (m)$ (independent of $k$) such that for all $k >= k_0 (m)$ and all $u >= u_0 (m)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k$ satisfy $L_(B_2)(MOD_m (R)) > 1.037 k dot 2^u \/ log_2 (2 k u)$. The proof is purely algebraic and computer-free: Kővári–Sós–Turán extracts dense 4-cycles, Fourier stabilization on $ZZ_m^4$ isolates a subgroup $W <= ZZ_m^4$ with a coset $c + W subset.eq B_m$, a short algebraic classification forces $W$ to be a two-pair diagonal subgroup (or have no 4-point Boolean coset), and a 2-pair entropy bound contradicts the 4-cycle count.
(4) *Sharp barriers (Theorem 4):* we prove (a) an exact orthogonal-tuple entropy wall capping single-XOR / 2-regular hypergraph bounds for $MOD_3$ (and all symmetric outer functions) strictly below $1.5 k$, (b) the $1.5 k$ method limit of any single 1-separator bipartite reduction (which Theorem 2 overcomes via adaptive 2-separators and Kikuchi graphs), and (c) a first-moment Moore obstruction at $2 k$ in the random $r$-partite $r$-uniform hypergraph model.

= Introduction, model, and main results

For integers $k >= 2$ and $u >= 1$ (with $N := 2^u$), let $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ be independent uniform random Boolean functions acting on disjoint $u$-bit input blocks $x^((1)), dots, x^((k)) in {0, 1}^u$ (which we identify with $[N] := {1, dots, N}$). Given an outer Boolean function $h : {0, 1}^k -> {0, 1}$, define the composed function $F_R : [N]^k -> {0, 1}$ by
$ F_R (x) := h(R_1 (x^((1))), dots, R_k (x^((k)))). $
We study the formula complexity $L_(B_2)(F_R)$ over the *full binary basis* $B_2$ consisting of all $16$ binary Boolean connectives, measured by *leaf-size* $L(Phi)$ (the number of literal or constant leaves in the binary formula tree $Phi$).

*Shannon counting vs. full-basis composition.* Because the tuple $R = (R_1, dots, R_k)$ carries $k N = k 2^u$ bits of entropy and the number of $B_2$-formulas of leaf-size $L$ over $k u$ variables is at most $(O(k u))^L = 2^((1 + o_u (1)) L log_2 (2 k u))$, Shannon's counting argument yields only the baseline lower bound
$ L_(B_2)(F_R) >= (1 - o_u (1)) k dot (2^u) / (log_2 (2 k u)) $
for any outer function $h$ that makes $R |-> F_R$ almost injective. Over the De Morgan basis $U_2 = {and, or, not}$, the parity outer function $h = XOR_k$ already exhibits quadratic super-counting complexity $Theta(k^2 dot 2^u \/ log_2 u)$. Over the full binary basis $B_2$, however, $XOR_k$ has leaf-size $k$, so Lupanov's upper bound \[1\] for each $R_i$ gives
$ L_(B_2)(XOR_k (R_1, dots, R_k)) <= (k + o_u (1)) (2^u) / (log_2 u), $
matching the Shannon counting baseline. Achieving *super-counting* lower bounds over $B_2$—beating $k dot 2^u \/ log_2 (2 k u)$ by a constant multiplicative factor—therefore requires exploiting non-linearity of the outer function $h$ against arbitrary $B_2$-gates, where standard De Morgan tools (such as Khrapchenko's bound or approximate-degree/shrinkage arguments tuned to $U_2$) do not apply.

In this paper we establish super-counting $B_2$-formula lower bounds for uniformly random outer functions $h$ first up to $(3\/2 - tau) k$ (matching the $1.5 k$ method limit of single 1-separator reductions) and then *beyond* $1.5 k$ up to $(18\/11 - tau) k approx (1.6363 - tau) k$ via adaptive 2-separators and level-1 Kikuchi graphs, as well as for the explicit modular predicate
$ MOD_m (z_1, dots, z_k) := bold(1)[sum_(i=1)^k z_i equiv 0 (mod m)] $
for every integer $m >= 3$, together with three structural barriers that pinpoint where single 1-separator and hypergraph-even-cover techniques stop.

== Summary of main results

Table 1 summarizes our four main theorems, highlighting the quantifier separation between the random-outer results (Theorems 1 and 2) and the fixed explicit $MOD_m$ result (Theorem 3), as well as the exact scope of each barrier in Theorem 4.

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (0.72in, 1.38in, 1.55in, 1.25in, 1.60in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Result*], [*Outer function & quantifiers*], [*Bound / Barrier*], [*Parameters*], [*Core method*],
  [Theorem 1], [Random $h : {0, 1}^k -> {0, 1}$; $forall tau > 0, exists k_0 (tau), forall k >= k_0 (tau)$, $1 - o_k (1)$ of $h$], [$L_(B_2)(h(R)) > (3\/2 - tau) k dot 2^u \/ log_2 (2 k u)$ for $1 - o_u (1)$ of $R$], [$u >= u_0 (tau)$ independent of $k$; $ell = ceil(3\/tau)$], [1-separator + net/McDiarmid + dyadic bucketing + $tr((A^T A)^ell)$ + greedy walks],
  [Theorem 2], [Random $h : {0, 1}^k -> {0, 1}$; $forall tau > 0, exists k_0 (tau), forall k >= k_0 (tau)$, $1 - o_k (1)$ of $h$], [$L_(B_2)(h(R)) > (18\/11 - tau) k dot 2^u \/ log_2 (2 k u)$ for $1 - o_u (1)$ of $R$], [$u >= u_0 (tau)$ independent of $k$; $Delta = tau\/2$, $ell = ceil(4\/Delta)$], [Adaptive 2-separator + Biased Key/Pair Lemmas + level-1 Kikuchi walks + signed C–S],
  [Theorem 3], [Explicit $MOD_m$ ($forall m >= 3$); $exists k_0 (m)$, $forall k >= k_0 (m)$], [$L_(B_2)(MOD_m (R)) > 1.037 k dot 2^u \/ log_2 (2 k u)$ for $1 - o_u (1)$ of $R$], [$k_0 (m)$ large ($tilde 10^8$ at $m = 3$); $u >= u_0 (m)$ indep. of $k$], [1-separator + KST 4-cycles + $ZZ_m^4$ subgroup stabilization + algebraic classification],
  [Theorem 4(a)], [$MOD_3$ (and all symmetric $h$); fixed $ell >= 2$, $2^(ell + 1) | k$], [Orthogonal-tuple entropy wall: $2^((ell\/2 - o(1)) k N)$ XOR-cancelling $2 ell$-tuples], [All $binom(2 ell, 2)$ pairwise distances $= k N \/ 2$], [Fixed-half balanced orientations + free-half uniform joint type],
  [Theorem 4(b)], [All outer $h$ (single 1-separator reduction)], [1-separator method limit at $lambda = 1.5$ (overcome by Theorem 2)], [$1\/3$–$2\/3$ split gives $alpha_2 = 1.0$], [Context $C$ alone memorizes $R$; $G$ is a forest of stars (no cycles)],
  [Theorem 4(c)], [Random $r$-partite $r$-uniform hypergraph $H$], [First-moment Moore limit at $lambda = 2$ for fixed even-cover patterns $F$], [$|V_i| = 2^(alpha_i k N)$, $sum alpha_i = lambda > 2$], [Double counting $e >= 2 n_i$ gives $EE[\# F] <= 2^(e(1 - lambda\/2) k N) -> 0$],
)
#v(0.15em)
#text(size: 8.2pt)[*Table 1:* Summary of super-counting $B_2$-formula lower bounds and structural barriers proved in this paper.]
]
]

*Theorem 1 (Random Outer Functions Approaching the $1.5 k$ 1-Separator Limit).* _For every $tau in (0, 1\/2)$, there exist $k_0 (tau) in NN$ and $u_0 (tau) in NN$ (with $u_0 (tau)$ independent of $k$) such that for every $k >= k_0 (tau)$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy the following: for all $u >= u_0 (tau)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ (specifically, at least $1 - 2^(-c(tau) k 2^u)$ when $k <= 2^(2^(u - 1))$ and at least $1 - e^(-Omega(k))$ when $k > 2^(2^(u - 1))$) satisfy_
$ L_(B_2)(h(R_1 (x^((1))), dots, R_k (x^((k))))) > (3 / 2 - tau) k dot (2^u) / (log_2 (2 k u)). $

*Theorem 2 (Breaking the $1.5 k$ Ceiling: Random Outer Functions to $(18\/11 - tau) k$).* _For every $tau in (0, 1\/2)$, there exist $k_0 (tau) in NN$ and $u_0 (tau) in NN$ (with $u_0 (tau)$ independent of $k$) such that for every $k >= k_0 (tau)$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy the following: for all $u >= u_0 (tau)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ (specifically, at least $1 - 2^(-c(tau) k 2^u)$ when $k <= 2^(2^(u - 1))$ and at least $1 - e^(-Omega(k))$ when $k > 2^(2^(u - 1))$) satisfy_
$ L_(B_2)(h(R_1 (x^((1))), dots, R_k (x^((k))))) > (18 / 11 - tau) k dot (2^u) / (log_2 (2 k u)) approx (1.6363 - tau) k dot (2^u) / (log_2 (2 k u)). $

*Remark 1.1 (Bypassing the $1.5 k$ 1-separator limit and remaining open regime).* Theorem 1 establishes the clean 1-separator foundation and is invoked directly inside the proof of Theorem 2 (for both the balanced Type 0 branch and the 3-way codegree fallback). Theorem 2 then breaks past the $1.5 k$ single 1-separator ceiling (Theorem 4(b)) by combining an adaptive 2-separator with level-1 Kikuchi-graph walk counting. Determining whether random outer $h$ have $B_2$-formula complexity $(2 + Omega(1)) k dot 2^u \/ log_2 (2 k u)$—or even $omega(k dot 2^u \/ log_2 (2 k u))$—remains open and faces the random hypergraph Moore first-moment barrier at $2 k$ (Theorem 4(c)).

*Theorem 3 (Explicit $MOD_m$ for Every $m >= 3$, Purely Algebraic).* _For every integer $m >= 3$, there exist constants $k_0 (m) in NN$ and $u_0 (m) in NN$ (with $u_0 (m)$ independent of $k$) such that for all $k >= k_0 (m)$ and all $u >= u_0 (m)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ (specifically, at least $1 - 2^(-10^(-5) k 2^u)$ when $k <= 2^(2^(u - 1))$ and at least $1 - e^(-Omega(k))$ when $k > 2^(2^(u - 1))$) satisfy_
$ L_(B_2)(MOD_m (R_1 (x^((1))), dots, R_k (x^((k))))) > 1.037 k dot (2^u) / (log_2 (2 k u)). $
_Here $k_0 (m)$ is an explicit large absolute constant (roughly $10^8$ at $m = 3$, arising from the Cayley-diameter subgroup-stabilization tower on $ZZ_m^4$)._

*Theorem 4 (Sharp Structural Barriers).*
1. _(Orthogonal-tuple entropy wall for $MOD_3$ and symmetric $h$): For every fixed integer $ell >= 2$, every $k$ divisible by $2^(ell + 1)$, and every $u >= ell$ ($N = 2^u$), there exists a family of at least $2^((ell\/2) k N) \/ (k N \/ 2 + 1)^(2^ell) = 2^((ell\/2 - o_N (1)) k N)$ distinct $2 ell$-tuples $(R^((1)), dots, R^((2 ell))) in ({0, 1}^(k N))^(2 ell)$ such that:_
   - _for every $j in {1, dots, ell}$, $sum_(i=1)^k R_i^((2 j - 1))(x_i) = sum_(i=1)^k R_i^((2 j))(x_i)$ identically on $[N]^k$, so $plus.o.big_(t=1)^(2 ell) F_(R^((t)))(x) equiv 0$ for $MOD_3$ (and indeed for every symmetric outer function $h$); and_
   - _all $binom(2 ell, 2)$ pairwise Hamming distances satisfy $d_H (R^((t)), R^((t'))) = (1\/2) k N$ identically._
   _Consequently, comparing $2^((ell\/2) k N)$ against the spectral/cycle count $2^(ell (2 - lambda) k N)$ caps any pure single-XOR / 2-regular even-cover counting argument for $MOD_3$ strictly below $lambda = 1.5$._
2. _(1-separator $1.5 k$ method limit): At $lambda = 1.5$, a $1\/3$–$2\/3$ 1-separator split produces a bipartite graph $G = (calC, calP, E)$ with $|calC| = 2^(k N)$ ($alpha_2 = 1.0$) and $|E| = 2^(k N)$, allowing the 1-hole context $C$ alone to memorize every tuple $R = (R_1, dots, R_k)$ so that $G$ can be a forest of stars containing zero cycles of any length._
3. _(Random hypergraph Moore first-moment limit at $2 k$): Let $H = (V_1, dots, V_r, E)$ be a random $r$-partite $r$-uniform hypergraph with part sizes $|V_i| = 2^(alpha_i k N)$ ($sum_(i=1)^r alpha_i = lambda$) and $|E| = 2^(k N)$ i.i.d. uniform edges from $V_1 times dots times V_r$. For any fixed $r$-partite $r$-uniform pattern $F$ with $e$ edges and $n_i$ vertices in part $i$ in which every vertex has degree $>= 2$, the expected number of copies of $F$ in $H$ satisfies_
   $ EE[\# F "in" H] <= 2^(e(1 - lambda\/2) k N) -> 0 $
   _for every $lambda > 2$. (This is a first-moment obstruction in the random hypergraph model, not a claim that every worst-case hypergraph at density $lambda > 2$ forbids a small even cover.)_

= Preliminaries: 1-separators, entropy continuity, and dyadic bucketing

We collect three self-contained lemmas used in the proofs of Theorems 1, 2, and 3. Throughout, $H(p) := -sum_z p(z) log_2 p(z)$ denotes Shannon entropy in bits, $H_2 (p) := -p log_2 p - (1 - p) log_2 (1 - p)$ denotes binary entropy (with $H_2 (0) = H_2 (1) = 0$), and $TV(p, q) := (1\/2) sum_z |p(z) - q(z)|$ denotes total variation distance. For $x in [N]^k$, we write $mu(A) := |A| \/ N^k$ for the uniform measure on $[N]^k$.

*Lemma 2.1 (1-Separator Decomposition and Bipartite Reduction over $B_2$).* _Let $L >= 2$ and let $Phi$ be a $B_2$-formula of leaf-size $L$ over $k u$ variables. Then $Phi$ can be decomposed as $Phi(x) = C(x; Psi(x))$, where $Psi$ is a $B_2$-subformula of leaf-size $ell_1 in (L\/3, 2 L\/3]$ and $C[square]$ is a 1-hole $B_2$-context of ordinary leaf-size $ell_2 = L - ell_1 in [L\/3, 2 L\/3)$. Moreover:_
1. _(Dead/sensitive partition): For every $1$-hole $B_2$-context $C[square]$, $[N]^k$ partitions into the *dead set* $D(C) := {x in [N]^k : C(x; 0) = C(x; 1)}$ and the *sensitive set* $S(C) := [N]^k without D(C)$, on which $C(x; z) = s_C (x) plus.o z$ identically for $s_C (x) := C(x; 0) in {0, 1}$._
2. _(Counting): For every $ell >= 1$, the number of $B_2$-formulas of leaf-size $ell$ over $k u$ variables is at most $(128 k u)^ell = 2^((1 + o_u (1)) ell log_2 (2 k u))$, and the number of 1-hole $B_2$-contexts of ordinary leaf-size $ell$ is at most $4(ell + 1)(128 k u)^ell = 2^((1 + o_u (1)) ell log_2 (2 k u))$ (with $o_u (1)$ independent of $k$)._

*Proof.* Starting at the root of $Phi$ (which has $L > 2 L\/3$ leaves), repeatedly move to the child with the larger number of leaves until reaching a node $v$ with $ell_1 := leaves(v) <= 2 L\/3$. Since the parent of $v$ had $> 2 L\/3$ leaves, its heavier child satisfies $ell_1 > L\/3$. Replacing the subtree $Psi$ rooted at $v$ with a placeholder leaf $square$ produces a 1-hole context $C[square]$ of ordinary leaf-size $ell_2 = L - ell_1 in [L\/3, 2 L\/3)$.
For (1), at any fixed $x in [N]^k$, the map $z |-> C(x; z)$ is a unary Boolean function ${0, 1} -> {0, 1}$; it is either constant ($x in D(C)$) or bijective ($x in S(C)$), and the two bijections on ${0, 1}$ are $z |-> z$ and $z |-> 1 plus.o z$, i.e., $z |-> C(x; 0) plus.o z$.
For (2), a full binary tree with $ell$ leaves has at most $C_(ell - 1) <= 4^ell$ shapes, at most $16^(ell - 1)$ gate labels in $B_2$, and at most $(2 k u)^ell$ literal/constant leaf labels (for $k u >= 2$), giving at most $4^ell dot 16^ell dot (2 k u)^ell = (128 k u)^ell$. A 1-hole context of ordinary leaf-size $ell$ has $ell + 1$ leaves (one chosen as $square$), giving at most $(ell + 1) dot 4^(ell + 1) dot 16^ell dot (2 k u)^ell = 4(ell + 1)(128 k u)^ell$. Since $log_2 (128 k u) \/ log_2 (2 k u) = 1 + 6 \/ log_2 (2 k u) = 1 + o_u (1)$ uniformly in $k >= 1$, both bounds are $2^((1 + o_u (1)) ell log_2 (2 k u))$. #h(1fr) $square$

*Lemma 2.2 (Fannes–Audenaert Continuity Bound \[5, 6\]).* _Let $p, q$ be probability distributions on a finite alphabet $calA$ of size $M := |calA| >= 2$ with $delta := TV(p, q) in [0, 1]$. Then_
$ |H(p) - H(q)| <= delta log_2 (M - 1) + H_2 (delta). $
_In particular, for product distributions $p = (p_1, dots, p_k)$ and $tilde(p) = (tilde(p)_1, dots, tilde(p)_k)$ in $Delta({0, 1}^m)^k$ with $max_(i in [k]) TV(p_i, tilde(p)_i) <= eta$, we have $TV(p, tilde(p)) <= k eta$ and_
$ |(1) / (m k) sum_(i=1)^k H(p_i) - (1) / (m k) sum_(i=1)^k H(tilde(p)_i)| <= eta + (1) / m H_2 (eta). $

*Proof.* The classical Fannes–Audenaert inequality \[5, 6\] is achieved by coupling $X tilde p$ and $Y tilde q$ with $PP[X != Y] = delta$ and applying Fano's inequality to $I := bold(1)[X != Y]$: $H(X | Y) <= H(I) + PP[I = 1] log_2 (M - 1) = H_2 (delta) + delta log_2 (M - 1)$, whence $H(X) - H(Y) <= H(X | Y) <= delta log_2 (M - 1) + H_2 (delta)$, and symmetrically for $H(Y) - H(X)$. For product measures, $TV(p, tilde(p)) <= sum_(i=1)^k TV(p_i, tilde(p)_i) <= k eta$ by subadditivity, and averaging the coordinatewise bound with $M = 2^m$ (using $log_2 (2^m - 1) <= m$) yields the stated entropy difference bound. #h(1fr) $square$

*Lemma 2.3 (Two-Stage Dyadic Degree Bucketing).* _Let $G' = (calC', calP, E')$ be a bipartite graph with $|E'| >= 1$ and $max(|calC'|, |calP|) <= 2^(k N)$. Then $G'$ contains an induced subgraph $G'' = (calC_1, calP_1, E_2)$ with no isolated vertices such that:_
1. $|E_2| >= |E'| \/ (k N + 1)^2$ _(and $|calC_1| <= |E_2|$, $|calP_1| <= |E_2|$);_
2. $Delta_R (G'') := max_(Psi in calP_1) deg_(G'')(Psi) <= 2 |E_2| \/ |calP_1|$; _and_
3. $Delta_L (G'') := max_(C in calC_1) deg_(G'')(C) <= 2 (k N + 1) |E_2| \/ |calC_1|$.

*Proof.* Set $B := k N + 1$. Since every non-isolated vertex in $G'$ has degree in $[1, 2^(k N)]$, partition the non-isolated vertices of $calC'$ into $B$ dyadic degree buckets $calC'_a := {C in calC' : 2^(a - 1) <= deg_(G')(C) < 2^a}$ for $a = 1, dots, B$. By pigeonhole, some bucket $tilde(calC)_1 := calC'_(a^*)$ is incident to at least $|E'| \/ B$ edges; let $G_1 = (tilde(calC)_1, calP, E_1)$ be the subgraph of all edges incident to $tilde(calC)_1$. Then $|E_1| >= |E'| \/ B$ and $|E_1| >= |tilde(calC)_1| dot 2^(a^* - 1)$, so $Delta_L (G_1) < 2^(a^*) <= 2 |E_1| \/ |tilde(calC)_1|$.

Next, partition the non-isolated vertices of $calP$ in $G_1$ into $B$ dyadic degree buckets $calP_b := {Psi in calP : 2^(b - 1) <= deg_(G_1)(Psi) < 2^b}$ for $b = 1, dots, B$. By pigeonhole, some bucket $calP_1 := calP_(b^*)$ is incident to at least $|E_1| \/ B >= |E'| \/ B^2$ edges of $G_1$. Let $E_2$ be the set of edges in $G_1$ incident to $calP_1$, and let $calC_1 subset.eq tilde(calC)_1$ be the subset of vertices in $tilde(calC)_1$ that remain incident to at least one edge in $E_2$. Then $G'' := (calC_1, calP_1, E_2)$ has no isolated vertices (hence $|calC_1|, |calP_1| <= |E_2|$), $|E_2| >= |E'| \/ B^2$, and:
- every $Psi in calP_1$ has $deg_(G'')(Psi) = deg_(G_1)(Psi) < 2^(b^*) <= 2 |E_2| \/ |calP_1|$;
- every $C in calC_1$ has $deg_(G'')(C) <= deg_(G_1)(C) < 2^(a^*) <= 2 |E_1| \/ |tilde(calC)_1| <= 2 B |E_2| \/ |calC_1|$, using $|E_1| <= B |E_2|$ and $|calC_1| <= |tilde(calC)_1|$. #h(1fr) $square$

= Random outer functions to the $1.5 k$ 1-separator limit (Proof of Theorem 1)

Fix $tau in (0, 1\/2)$, and set $N := 2^u$, $lambda := 3\/2 - tau$, $ell := ceil(3\/tau) >= 7$, $gamma := tau\/10$, $epsilon := 1\/(100 ell)$, and $c := 10^(-7) min(1, 1\/(10 ell))$. We split into two regimes according to whether $k > 2^(N\/2)$ or $k_0 (tau) <= k <= 2^(N\/2)$.

== Case 0: $k > 2^(N\/2)$

For a uniformly random $h : {0, 1}^k -> {0, 1}$, every coordinate $i in [k]$ is essential (i.e., $h$ is not constant in coordinate $i$) with probability at least $1 - k dot 2^(-2^(k - 1)) = 1 - o_k (1)$. Fix any such $h$. When $k > 2^(N\/2)$, we have $log_2 (2 k u) > N\/2$, so the target leaf-size bound satisfies
$ L := floor(lambda k dot N / (log_2 (2 k u))) < 2 lambda k < 3 k. $
On the other hand, for each block $i in [k]$, a uniformly random $R_i : {0, 1}^u -> {0, 1}$ fails to depend on all $u$ of its variables with probability at most $u dot 2^(-2^(u - 1)) <= 5 dot 2^(-16) < 10^(-4)$ for all $u >= 5$. By Chernoff's bound across the $k$ independent blocks, with probability $1 - e^(-Omega(k)) = 1 - o_u (1)$ (since $k > 2^(N\/2) -> infinity$), at least $0.99 k$ blocks $R_i$ depend on all $u$ of their variables. Since every coordinate of $h$ is essential, every variable in such a block is essential for $F_R = h(R_1, dots, R_k)$, forcing $L_(B_2)(F_R) >= 0.99 k u > 3 k > L$ for all $u >= 5$.

== Case 1: $k_0 (tau) <= k <= 2^(N\/2)$

=== Step 1: Balanced $R$, subcube sensitivity, and 1-separator graph

Call a tuple $R = (R_1, dots, R_k) in ({0, 1}^N)^k$ *balanced* if at least $0.99 k$ blocks $i in [k]$ satisfy $|R_i^(-1)(1)| \/ N in [0.49, 0.51]$. For each block $i$, Hoeffding's inequality gives $PP[|R_i^(-1)(1)| \/ N in.not [0.49, 0.51]] <= 2 e^(-2 (0.01)^2 N) = 2 e^(-0.0002 N)$. Taking a union bound over all $binom(k, ceil(0.01 k)) <= 2^k$ subsets of $ceil(0.01 k)$ blocks, the fraction of non-balanced tuples $R$ is at most
$ 2^k (2 e^(-0.0002 N))^(0.01 k) <= 2^(-2 times 10^(-6) k N) << 2^(-c k N) $
for all $u >= u_1$ (independent of $k$, since $0.0002 times 0.01 \/ ln 2 approx 2.885 times 10^(-6)$).

Next, require that the outer function $h : {0, 1}^k -> {0, 1}$ is sensitive to every coordinate on every subcube of dimension $>= ceil(0.99 k) - 1$: specifically, for every $i in [k]$ and every subcube $Q subset.eq {0, 1}^([k] without {i})$ of dimension $>= ceil(0.99 k) - 1$ (fixing at most $floor(0.01 k)$ coordinates other than $i$, since the block $i$ being identified is itself removed), there exists $z_(-i) in Q$ with $h(0, z_(-i)) != h(1, z_(-i))$. Each such $Q$ contains at least $2^(ceil(0.99 k) - 1)$ points, so the failure probability over uniformly random $h$ is at most
$ k binom(k, floor(0.01 k) + 1) 2^(floor(0.01 k) + 1) dot 2^(-2^(ceil(0.99 k) - 1)) = o_k (1). $
For any such $h$, the map $R |-> F_R := h(R_1, dots, R_k)$ is at most $2^k$-to-1 on balanced $R$: for every non-constant block $R_i$, the remaining blocks include at least $ceil(0.99 k) - 1$ non-constant blocks whose images span a subcube $Q subset.eq {0, 1}^([k] without {i})$ of dimension $>= ceil(0.99 k) - 1$; choosing $x^((-i))$ attaining a sensitive point $z_(-i) in Q$ determines $R_i$ up to complementation (at most $2$ choices), while every constant block $R_i$ also has $2$ choices.

Now suppose for contradiction that at least $2^(-c k N) dot 2^(k N)$ tuples $R in {0, 1}^(k N)$ admit a $B_2$-formula of leaf-size $L := floor(lambda k dot N \/ log_2 (2 k u))$. Removing non-balanced $R$'s and keeping one representative $R$ per distinct function $F_R$ leaves at least $(1\/2) 2^(-k) dot 2^((1 - c) k N) = 2^((1 - c - o_u (1)) k N)$ balanced tuples $R$ with pairwise distinct $F_R$. Applying Lemma 2.1 to an optimal formula $Phi_R = C_R [Psi_R]$ for each surviving $R$ and pigeonholing over the at most $L <= k N$ choices of leaf-size split $(ell_1, ell_2)$ yields a simple bipartite graph $G = (calC, calP, E)$ such that:
- $|calC| <= 2^((alpha_2 + o_u (1)) k N)$ and $|calP| <= 2^((alpha_1 + o_u (1)) k N)$, where $alpha_1 + alpha_2 = lambda$ and $alpha_max := max(alpha_1, alpha_2) <= (2\/3) lambda = 1 - (2\/3) tau$;
- $|E| >= 2^((1 - c - o_u (1)) k N)$, and each edge $e = (C, Psi) in E$ corresponds to a unique balanced tuple $R^((e))$ with $F_(R^((e)))(x) = C(x; Psi(x))$.

=== Step 2: Key Lemma 1 for random $h$ (uniform in $N$) and dead-set pruning

For an outer function $h : {0, 1}^k -> {0, 1}$, integer $m >= 1$, and product distribution $p = (p_1, dots, p_k) in Delta({0, 1}^m)^k$, define the $m$-tuple agreement probability
$ q_h (p) := PP_(Z tilde p) [h(Z_(dot, 1)) = h(Z_(dot, 2)) = dots = h(Z_(dot, m))], $
where $Z_i = (Z_(i, 1), dots, Z_(i, m)) tilde p_i$ are independent across $i in [k]$ and $Z_(dot, t) := (Z_(1, t), dots, Z_(k, t)) in {0, 1}^k$.

*Lemma 3.1 (Key Lemma 1 for Random $h$, Uniform in $N$).* _Set $gamma' := gamma\/2$ and choose $m = m(gamma, epsilon) in NN$ large enough that $2^(-(gamma'\/4) m) < epsilon\/20$. Then for all $k >= k_1 (gamma, epsilon)$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy: for every product distribution $p = (p_1, dots, p_k) in Delta({0, 1}^m)^k$ with $(1\/(m k)) sum_(i=1)^k H(p_i) >= gamma$, we have $q_h (p) < epsilon$._

*Proof.* Construct an $(epsilon \/ (10 k))$-net $calN_1$ of $Delta({0, 1}^m)^k$ in per-coordinate TV distance by discretizing each of the $2^m$ coordinates of $Delta({0, 1}^m)$ to spacing $epsilon \/ (10 k dot 2^m)$; then $|calN_1| <= (20 k dot 2^m \/ epsilon)^(k dot 2^m) = exp(O_(m, epsilon)(k log k))$, completely independent of $N$. By Lemma 2.2 (Fannes–Audenaert), for $k >= k_1 (gamma, epsilon)$, every $p in Delta({0, 1}^m)^k$ with $(1\/(m k)) sum_(i=1)^k H(p_i) >= gamma$ is approximated by some $tilde(p) in calN_1$ with $TV(p, tilde(p)) <= epsilon\/10$ and
$ (1) / (m k) sum_(i=1)^k H(tilde(p)_i) >= gamma - (epsilon) / (10 k) - (1) / m H_2 ((epsilon) / (10 k)) >= gamma / 2 = gamma'. $

Fix any such $tilde(p) in calN_1$, and sample $Z_1, dots, Z_k in {0, 1}^m$ column-by-column ($t = 1, dots, m$) with filtration $calF_(t - 1) := sigma(Z_(dot, 1), dots, Z_(dot, t - 1))$. Let $p_(i, t) := PP[Z_(i, t) = 1 | calF_(t - 1)]$ (which depends only on $Z_(i, 1), dots, Z_(i, t - 1)$, so $p_(1, t), dots, p_(k, t)$ are independent across $i in [k]$), and set $V_t := sum_(i=1)^k H_2 (p_(i, t))$ and $G := {t in [m] : V_t >= (gamma'\/2) k}$. By the chain rule for entropy, $sum_(t=1)^m EE[V_t] = sum_(i=1)^k H(tilde(p)_i) >= gamma' m k$. Defining $T_"good" := {t in [m] : EE[V_t] >= (3 gamma'\/4) k}$, since $EE[V_t] <= k$ we have $gamma' m k <= |T_"good"| k + (m - |T_"good"|)(3 gamma'\/4) k$, giving $|T_"good"| >= (gamma'\/4) m$. For each $t in T_"good"$, Hoeffding's inequality applied to the $k$ independent $[0, 1]$-valued random variables $H_2 (p_(i, t))$ yields $PP[V_t < (gamma'\/2) k] <= exp(-(gamma')^2 k \/ 8)$, so by a union bound over $T_"good"$,
$ PP_(tilde(p)) [|G| < (gamma' / 4) m] <= m dot e^(-(gamma')^2 k \/ 8) < epsilon / 5 $
for $k >= k_1 (gamma, epsilon)$.

Next, for each $b in {0, 1}$, define the random variable (as a function of $h$)
$ X_b (h) := PP_(Z tilde tilde(p)) [forall t in G, space h(Z_(dot, t)) = b space and space |G| >= (gamma' / 4) m]. $
Whenever $t in G$, at least $(gamma'\/4) k$ indices $i in [k]$ satisfy $H_2 (p_(i, t)) >= gamma'\/4$, which implies $max(p_(i, t), 1 - p_(i, t)) <= 1 - c_2 (gamma')$ for a constant $c_2 (gamma') > 0$. Conditioned on $calF_(t - 1)$, independence across $i$ gives
$ max_(z in {0, 1}^k) PP[Z_(dot, t) = z | calF_(t - 1)] <= (1 - c_2 (gamma'))^((gamma'\/4) k) =: rho_k = 2^(-Omega_(gamma')(k)). $
Consequently, for any $t_1 < t_2$, conditioned on $calF_(t_2 - 1)$, the collision event ${Z_(dot, t_1) = Z_(dot, t_2) and t_2 in G}$ occurs with probability at most $rho_k$. If no two columns in $G$ collide, then the bits ${h(Z_(dot, t)) : t in G}$ are independent uniform bits over $h$, so
$ EE_h [X_b (h)] <= binom(m, 2) rho_k + 2^(-(gamma'\/4) m) < m^2 rho_k + epsilon / 20 < epsilon / 10 $
for large $k$. Moreover, changing a single truth-table entry $h(z)$ alters $X_b (h)$ by at most
$ c_z := sum_(t=1)^m PP_(tilde(p)) [Z_(dot, t) = z space and space t in G] <= m rho_k, $
while $sum_(z in {0, 1}^k) c_z <= m$, so $sum_z c_z^2 <= (max_z c_z) sum_z c_z <= m^2 rho_k$. By McDiarmid's bounded-differences inequality \[7\],
$ PP_h [X_b (h) >= epsilon / 5] <= exp(- (2 (epsilon\/10)^2) / (m^2 rho_k)) = exp(-2^(Omega_(gamma')(k))), $
which beats $2 |calN_1| = exp(O_(m, epsilon)(k log k))$ uniformly in $N$. Thus for a $1 - o_k (1)$ fraction of $h$, every such $tilde(p) in calN_1$ has $X_0 (h), X_1 (h) < epsilon\/5$, and hence every $p in Delta({0, 1}^m)^k$ with $(1\/(m k)) sum H(p_i) >= gamma$ satisfies
$ q_h (p) <= q_h (tilde(p)) + TV(p, tilde(p)) <= PP_(tilde(p)) [|G| < (gamma'\/4) m] + X_0 (h) + X_1 (h) + epsilon / 10 < (7 epsilon) / 10 < epsilon. $ #h(1fr) $square$

*Pruning high-dead-set contexts.* Fix an outer function $h$ satisfying Step 1 and Lemma 3.1. For any context $C in calC$ with $mu(D(C)) >= epsilon$, let $calE(C)$ be the set of tuples $R$ attached to $C$ in $G$. Every $m$-tuple $(R^((1)), dots, R^((m))) in calE(C)^m$ satisfies $h(R^((1))(x)) = dots = h(R^((m))(x)) = C(x; 0)$ for all $x in D(C)$, so its block empirical distribution $p = (p_1, dots, p_k) in Delta({0, 1}^m)^k$ obeys $q_h (p) >= mu(D(C)) >= epsilon$. By Lemma 3.1, $(1\/(m k)) sum_(i=1)^k H(p_i) < gamma$. By the method of types \[8\], there are at most $(N + 1)^(k dot 2^m)$ distinct empirical types $p$, and each type class has size at most $2^(N sum_(i=1)^k H(p_i)) < 2^(gamma m k N)$. Hence
$ |calE(C)|^m <= (N + 1)^(k dot 2^m) dot 2^(gamma m k N) ==> |calE(C)| <= (N + 1)^(k dot 2^m \/ m) dot 2^(gamma k N) = 2^((gamma + o_N (1)) k N), $
with $o_N (1) = (2^m log_2 (N + 1)) \/ (m N)$ independent of $k$. Pruning all contexts $C in calC$ with $mu(D(C)) >= epsilon$ removes at most $|calC| dot 2^((gamma + o_N (1)) k N) <= 2^((1 - (2\/3) tau + tau\/10 + o_u (1)) k N) << |E|$ edges, leaving a subgraph $G' = (calC', calP, E')$ with $|E'| >= 2^((1 - c - o_u (1)) k N)$ and $mu(S(C)) > 1 - epsilon$ for every $C in calC'$.

=== Step 3: Random-$h$ $2 r$-tuple pairing lemma (uniform in $N$)

*Lemma 3.2 (Random-$h$ $2 r$-Tuple Pairing Lemma).* _For all $k >= k_2 (tau)$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy: for every $r in {2, dots, ell}$ and every $2 r$-tuple $(R^((1)), dots, R^((2 r)))$ of balanced tuples in ${0, 1}^(k N)$ such that_
$ PP_(x tilde [N]^k) [plus.o.big_(t=1)^(2 r) h(R^((t))(x)) = 0] >= 1 - ell epsilon, $
_there exists a perfect pairing ${(a_j, b_j)}_(j=1)^r$ of ${1, dots, 2 r}$ satisfying_
$ d_H (R^((a_j)), R^((b_j))) <= D_ell N quad forall j in {1, dots, r}, quad "where" D_ell := ln(2 (2 ell - 1)!!). $

*Proof.* For each $r in {2, dots, ell}$, call $tilde(p) = (tilde(p)_1, dots, tilde(p)_k) in Delta({0, 1}^(2 r))^k$ *balanced* if at least $0.99 k$ coordinates $i in [k]$ have all $2 r$ single-bit marginals in $[0.48, 0.52]$. Take an $(epsilon \/ (10 k))$-net $calN_2^((r))$ of balanced distributions in $Delta({0, 1}^(2 r))^k$ in per-coordinate TV distance; then $|calN_2^((r))| = exp(O_ell (k log k))$ independently of $N$. For any $tilde(p) in calN_2^((r))$, every column marginal satisfies $max_(z in {0, 1}^k) PP_(tilde(p)) [Z_(dot, t) = z] <= (0.52)^(0.99 k)$.

Define $Y_r (h) := PP_(Z tilde tilde(p)) [plus.o.big_(t=1)^(2 r) h(Z_(dot, t)) = 0]$, and let $E_"pair"$ be the event that the multiset ${Z_(dot, 1), dots, Z_(dot, 2 r)}$ pairs up (every value $z in {0, 1}^k$ appears with even multiplicity). On $E_"pair"$, $plus.o.big_(t=1)^(2 r) h(Z_(dot, t)) = 0$ identically; on $overline(E_"pair")$, at least one $z^*$ appears with odd multiplicity, so the XOR is uniform in ${0, 1}$ over $h$. Hence $EE_h [Y_r (h)] = 1 - (1\/2) PP_(tilde(p)) [overline(E_"pair")]$. Changing one bit $h(z)$ alters $Y_r (h)$ by at most $c_z <= sum_(t=1)^(2 r) PP_(tilde(p)) [Z_(dot, t) = z] <= 2 r (0.52)^(0.99 k)$, with $sum_z c_z <= 2 r$, so $sum_z c_z^2 <= 4 r^2 (0.52)^(0.99 k)$. McDiarmid's inequality gives
$ PP_h [Y_r (h) - EE_h [Y_r (h)] >= epsilon] <= exp(- (2 epsilon^2) / (4 r^2 (0.52)^(0.99 k))) = exp(-2^(Omega(k))), $
beating $sum_(r=2)^ell |calN_2^((r))| = exp(O_ell (k log k))$ uniformly in $N$.

Fix any $h$ in this $1 - o_k (1)$ good set, and let $(R^((1)), dots, R^((2 r)))$ be a $2 r$-tuple of balanced tuples with empirical distribution $p in Delta({0, 1}^(2 r))^k$ satisfying $PP_p [plus.o.big_(t=1)^(2 r) h(Z_(dot, t)) = 0] >= 1 - ell epsilon$. Approximating $p$ by $tilde(p) in calN_2^((r))$ with $TV(p, tilde(p)) <= epsilon\/10$ gives
$ 1 - ell epsilon - epsilon / 10 <= Y_r (h) <= 1 - 1 / 2 PP_(tilde(p)) [overline(E_"pair")] + epsilon ==> PP_p [overline(E_"pair")] <= 2(ell + 1.1) epsilon + 0.1 epsilon <= 5 ell epsilon <= 1 / 2 $
(since $epsilon = 1\/(100 ell)$). Thus $PP_p [E_"pair"] >= 1\/2$. Since $E_"pair"$ is the union over the $(2 r - 1)!! <= (2 ell - 1)!!$ perfect pairings of $[2 r]$, pigeonhole yields a pairing ${(a_j, b_j)}_(j=1)^r$ such that $PP_x [forall j in [r], space R^((a_j))(x) = R^((b_j))(x)] >= 1 \/ (2(2 ell - 1)!!)$. In particular, for every $j in [r]$, letting $d_i := d_H (R_i^((a_j)), R_i^((b_j)))$,
$ (1) / (2(2 ell - 1)!!) <= PP_x [R^((a_j))(x) = R^((b_j))(x)] = product_(i=1)^k (1 - (d_i) / N) <= exp(- (1) / N sum_(i=1)^k d_i), $
so $d_H (R^((a_j)), R^((b_j))) = sum_(i=1)^k d_i <= D_ell N$. #h(1fr) $square$

=== Step 4: Dyadic bucketing, spectral lower bound, and greedy walk counting

Fix an outer function $h$ satisfying Step 1, Lemma 3.1, and Lemma 3.2 (a $1 - o_k (1)$ fraction of all $h$). Apply Lemma 2.3 (Two-Stage Dyadic Degree Bucketing) to $G' = (calC', calP, E')$, obtaining $G'' = (calC_1, calP_1, E_2)$ with no isolated vertices, $|E_2| =: 2^(alpha' k N)$ where $alpha' >= 1 - c - o_u (1)$, $|calC_1| =: 2^(beta_2 k N)$, $|calP_1| =: 2^(beta_1 k N)$ with $beta_i <= min(alpha', alpha_i + o_u (1)) <= 1 - (2\/3) tau + o_u (1)$, and
$ Delta_L (G'') <= 2(k N + 1) dot 2^((alpha' - beta_2) k N), quad Delta_R (G'') <= 2(k N + 1) dot 2^((alpha' - beta_1) k N). $
Set $beta_min := min(beta_1, beta_2)$ and $beta_max := max(beta_1, beta_2)$, noting $alpha' - beta_min >= 0$ and $alpha' - beta_max >= (2\/3) tau - c - o_u (1)$.

*Spectral lower bound on closed walks of length $2 ell$.* Let $A in {0, 1}^(|calC_1| times |calP_1|)$ be the biadjacency matrix of $G''$. The number of closed walks of length $2 ell$ in $G''$ starting and ending in $calC_1$ is $tr((A^T A)^ell)$. Since $A^T A$ is positive semidefinite with largest eigenvalue $sigma_1 (A)^2 >= (bold(1)^T A bold(1))^2 \/ (|calC_1| dot |calP_1|) = |E_2|^2 \/ (|calC_1| dot |calP_1|)$,
$ tr((A^T A)^ell) >= sigma_1 (A)^(2 ell) >= (|E_2|^(2 ell)) / (|calC_1|^ell |calP_1|^ell) = 2^(ell(2 alpha' - beta_1 - beta_2) k N). $

*Greedy upper bound via pairing.* Let $W$ be any closed walk of length $2 ell$ in $G''$ starting in $calC_1$, and let $H_W$ be its connected underlying simple subgraph. Partition the edges of $H_W$ into $E_"odd"(W)$ (traversed an odd number of times by $W$) and $E_"even"(W)$ (traversed an even number $>= 2$ of times). Since every vertex of $E_"odd"(W)$ has even degree in $E_"odd"(W)$ and $G''$ is a simple bipartite graph, $|E_"odd"(W)| = 2 r$ with $r in {0, 2, 3, dots, ell}$ ($r = 1$ is impossible in a simple graph), and $s := |E_"even"(W)| <= ell - r$.

When $r >= 2$, every vertex in $E_"odd"(W)$ has degree $>= 2$ in $E_"odd"(W)$, so $E_"odd"(W)$ touches at most $r <= ell$ contexts $C in calC_1$. On the intersection $I_W := inter.big_(C in V_(calC_1)(E_"odd"(W))) S(C)$—which has density $mu(I_W) > 1 - r epsilon >= 1 - ell epsilon$—every edge $e = (C, Psi) in E_"odd"(W)$ satisfies $F_(R^((e)))(x) = s_C (x) plus.o Psi(x)$, and each $s_C (x)$ and $Psi(x)$ appears an even number of times in $plus.o.big_(e in E_"odd"(W)) F_(R^((e)))(x)$. Hence $plus.o.big_(e in E_"odd"(W)) F_(R^((e)))(x) = 0$ on $I_W$. By Lemma 3.2, $E_"odd"(W)$ admits a perfect pairing ${(e_j, e'_j)}_(j=1)^r$ with $d_H (R^((e_j)), R^((e'_j))) <= D_ell N$ for all $j in [r]$. Since each $R$ uniquely determines its edge in $G''$, once $e_j$ is chosen, its partner $e'_j$ has at most
$ sum_(d=0)^(floor(D_ell N)) binom(k N, d) <= (D_ell N + 1) ((e k) / (D_ell))^(D_ell N) = 2^(((D_ell log_2 (e k \/ D_ell)) / k + o_u (1)) k N) = 2^((o_k (1) + o_u (1)) k N) $
possible choices (with $o_k (1)$ independent of $N$).

Now count all closed walks $W$ of length $2 ell$. Fixing the isomorphism type of the walk $W$ on an abstract rooted graph of at most $2 ell$ vertices and the pairing on $E_"odd"(W)$ takes $O_ell (1)$ choices. We then realize $H_W$ inside $G''$ greedily in $r + s <= ell$ steps:
- *Step 1:* Pick the first edge $e_1$ of $W$ ($|E_2| = 2^(alpha' k N)$ choices). If $e_1 in E_"odd"(W)$, immediately pick its partner edge ($<= 2^((o_k (1) + o_u (1)) k N)$ choices).
- *Steps $j = 2, dots, r + s$:* Because $H_W$ is connected, the fixed combinatorial pattern designates a canonical unchosen edge $e_j$ incident to an already-discovered vertex; choosing $e_j$ takes at most $max(Delta_L, Delta_R) <= 2(k N + 1) dot 2^((alpha' - beta_min) k N)$ choices, and if $e_j in E_"odd"(W)$, we immediately pick its partner ($<= 2^((o_k (1) + o_u (1)) k N)$ choices).

Since $r + s <= ell$ and $alpha' - beta_min >= 0$, the total number of closed walks of length $2 ell$ is at most
$ O_ell (1) dot 2^(alpha' k N) dot (2^((alpha' - beta_min + o_u (1)) k N))^(r + s - 1) dot (2^((o_k (1) + o_u (1)) k N))^r <= O_ell (1) dot 2^((ell alpha' - (ell - 1) beta_min + o_k (1) + o_u (1)) k N). $

*Contradiction.* Subtracting the upper-bound exponent from the spectral lower-bound exponent gives
$ ell(2 alpha' - beta_1 - beta_2) - (ell alpha' - (ell - 1) beta_min) - o_k (1) - o_u (1) = ell(alpha' - beta_max) - beta_min - o_k (1) - o_u (1). $
Since $ell = ceil(3\/tau) >= 3\/tau$, $alpha' - beta_max >= (2\/3) tau - c - o_u (1)$, and $beta_min <= 1$, this gap is at least
$ (3) / tau ((2) / 3 tau - c - o_u (1)) - 1 - o_k (1) - o_u (1) = 1 - (3 c) / tau - o_k (1) - o_u (1) > 0.9 $
for all $k >= k_0 (tau)$ and $u >= u_0 (tau)$ (independent of $k$), contradicting the upper bound. #h(1fr) $square$

*Corollary 3.3 (General 2-Part XOR Bipartite Contradiction).* _The argument of Steps 2–4 depends only on the part-size bound $max(alpha_1, alpha_2) <= 1 - delta^*$ (for any fixed $delta^* > 0$, even when $alpha_1 + alpha_2 in [1.5, 2)$) and not on $lambda < 1.5$. Specifically, for any $delta^* > 0$, setting $ell^* := ceil(3\/delta^*)$ and $epsilon^* := 1\/(100 ell^*)$, a $1 - o_k (1)$ fraction of outer functions $h$ satisfy the following for all $u >= u_0 (delta^*)$: no simple bipartite graph $G = (U, V, E)$ with $|U|, |V| <= 2^((1 - delta^* + o_u (1)) k N)$, $|E| >= 2^((1 - c^* - o_u (1)) k N)$ ($c^* <= delta^* \/ 100$), and a unique balanced tuple $R^((e))$ per edge $e = (u, v) in E$ can satisfy either_
1. _$F_(R^((e)))(x) = C(x; Psi(x))$ for 1-hole contexts $u = C$ and subformulas $v = Psi$ (using Lemma 3.1 with $gamma^* = delta^* \/ 10$ to prune $mu(D(C)) >= epsilon^*$), or_
2. _$F_(R^((e)))(x) = f_1 (u, x) plus.o f_2 (v, x)$ outside a bad set $D(e) subset.eq [N]^k$ of measure $mu(D(e)) <= epsilon^* \/ 4$ (requiring no dead-set pruning, since any $2 r$-edge odd cover with $r <= ell^*$ has total bad measure at most $2 ell^* dot (epsilon^* \/ 4) = 0.005 < ell^* epsilon^*$)._

= Breaking the $1.5 k$ ceiling: random outer functions to $(18\/11 - tau) k$ (Proof of Theorem 2)

Fix $tau in (0, 1\/2)$ and write $N := 2^u$, $M := k N$. To ensure that all constants and uniform-in-$N$ nets are non-circular, we fix the parameters in the following explicit dependency order:
$ tau &-> lambda := 18 / 11 - tau, quad Delta := tau / 2, quad delta_1 := tau / 10, quad ell := ceil(4 / Delta), quad delta_0 := Delta / 10, quad ell_"2way" := ceil(3 / delta_0) \
  &-> epsilon_2 := 1 / (1000 ell_"2way"), quad epsilon_A := epsilon_2 / 2, quad delta_2 := epsilon_2^2 / 4, quad epsilon_1 := delta_2 / 10, quad delta_3 := ((0.49 epsilon_A)^2) / 4 \
  &-> gamma := Delta / 10, quad c := 10^(-7) min(delta_1, Delta \/ (10 ell_"2way")) \
  &-> m " (integer parameter for the Biased Key and Biased Pair Key Lemmas below)" \
  &-> D := ln((100 m) / (eta_min delta_min)), quad D_(2 ell) := 4 ell D \
  &-> "uniform-in-" N " nets " calN -> k_0 (tau) -> u_0 (tau), $
where $delta_min := min(delta_2, delta_3, epsilon_A)$ and $eta_min := min(0.01, 0.245, 0.4, delta_3 \/ 2)$ are the smallest domain measure and smallest bias invoked in Lemmas 4.2–4.3 (all depending solely on $tau$). Notice in particular that $D >= ln(4 ell)$, so the pairing radius of Lemma 3.2 at $2 r <= 4 ell$ satisfies $ln(2(4 ell - 1)!!) <= 4 ell ln(4 ell) <= 4 ell D = D_(2 ell)$.

== Step 1: Case 0 and adaptive 2-separator decomposition (4 exhaustive types)

*Case 0 ($k > 2^(N\/2)$).* Identical to Section 3.1: here $L := floor(lambda k N \/ log_2 (2 k u)) < 2 lambda k < 4 k$, whereas for every $h$ with all coordinates essential ($1 - o_k (1)$ of $h$) and $u >= 5$, with probability $1 - e^(-Omega(k))$ at least $0.99 k$ blocks depend on all $u$ variables, forcing $L_(B_2)(F_R) >= 0.99 k u > 4 k > L$.

*Case 1 ($k_0 (tau) <= k <= 2^(N\/2)$).* Restrict to balanced tuples $R$ and keep one representative $R$ per distinct $F_R$ (as in Section 3.2.1, leaving $>= 2^((1 - c - o_u (1)) M)$ balanced tuples $R$ with pairwise distinct $F_R$ for any $h$ in the $1 - o_k (1)$ subcube-sensitive family). Define the *effective density*
$ lambda_"eff" := (L log_2 (2 k u)) / (k N) <= lambda = 18 / 11 - tau, $
and for any formula piece $X$ of leaf-size $L(X)$, write $alpha(X) := L(X) log_2 (2 k u) \/ (k N)$ for its normalized size.

*Lemma 4.1 (Adaptive 2-Separator into 4 Exhaustive Types).* _Every $B_2$-formula $Phi$ of leaf-size $L >= 6$ over $k u$ variables falls into at least one of the following four types:_
1. _*Type 0 (Balanced 1-Separator):* $Phi = C[Psi]$ with $alpha(C) + alpha(Psi) = lambda_"eff"$ and $max(alpha(C), alpha(Psi)) <= 1 - delta_1$._
2. _*Type 2A (Fork from large $Psi$):* $Phi = C_0 [Psi_1, Psi_2]$ where $C_0 [square_1, square_2]$ is a 2-hole $B_2$-context of non-hole leaf-size $L(C_0)$, with $alpha_0 + alpha_1 + alpha_2 = lambda_"eff"$ ($alpha_0 = alpha(C_0)$, $alpha_i = alpha(Psi_i)$), $alpha_1, alpha_2 <= (1\/3) lambda_"eff"$, and $alpha_0 < lambda_"eff" - 1 + delta_1$._
3. _*Type 1 (Chain from large $C$):* $Phi = C_1 [C_2 [Psi]]$ where $C_1, C_2$ are 1-hole $B_2$-contexts, with $alpha_1 + alpha_2 + alpha_3 = lambda_"eff"$ ($alpha_1 = alpha(C_1)$, $alpha_2 = alpha(C_2)$, $alpha_3 = alpha(Psi)$), $alpha_1, alpha_2 in [(1\/3) alpha(C), (2\/3) alpha(C)]$, $alpha(C) := alpha_1 + alpha_2 <= (2\/3) lambda_"eff"$, and $alpha_3 < lambda_"eff" - 1 + delta_1$._
4. _*Type 2B (Fork from large $C$):* $Phi = C_0 [Psi_1, Psi_2]$ where $C_0$ is a 2-hole $B_2$-context, with $alpha_0 + alpha_1 + alpha_2 = lambda_"eff"$ ($alpha_0 = alpha(C_0)$, $alpha_1 = alpha(Psi_1)$, $alpha_2 = alpha(Psi_2)$), $alpha_0, alpha_2 in [(1\/3) alpha(C), (2\/3) alpha(C)]$, $alpha(C) := alpha_0 + alpha_2 <= (2\/3) lambda_"eff"$, and $alpha_1 < lambda_"eff" - 1 + delta_1$._

_Moreover, the number of 2-hole $B_2$-contexts of non-hole leaf-size $ell_0$ is at most $(ell_0 + 2)^2 dot 64 dot (128 k u)^(ell_0) = 2^((1 + o_u (1)) ell_0 log_2 (2 k u))$, and for every non-Type-0 decomposition (Types 1, 2A, 2B), all individual pieces satisfy $alpha_i <= 1 - Delta$ and all required pair/triple bounds hold with margin at least $Delta$:_
- _*Type 2A:* $2 alpha_0 + alpha_1, space 2 alpha_0 + alpha_2 < 2 - Delta$ and $2 max(alpha_1, alpha_2) + alpha_0 < 2 - Delta$;_
- _*Type 1:* $alpha_1 + 2 alpha_2 < 2 - Delta$ and $2 max(alpha_1, alpha_2) + alpha_3 < 2 - Delta$;_
- _*Type 2B:* $2 alpha_0 + alpha_2 < 2 - Delta$ and $2 alpha_0 + alpha_1 <= 2 max(alpha_0, alpha_2) + alpha_1 < 2 - Delta$._

*Proof.* Choose a minimal subtree $Psi$ of $Phi$ with $L(Psi) > L\/3$; then $Phi = C[Psi]$ with $L(Psi) in (L\/3, 2 L\/3]$ and $L(C) in [L\/3, 2 L\/3)$, so $alpha(C) + alpha(Psi) = lambda_"eff"$.
- If $max(alpha(C), alpha(Psi)) <= 1 - delta_1$, we have *Type 0*.
- If $alpha(Psi) > 1 - delta_1$, then by minimality of $Psi$, its root gate $g in B_2$ has children $Psi_1, Psi_2$ with $L(Psi_1), L(Psi_2) <= L\/3$, so $alpha_1, alpha_2 <= (1\/3) lambda_"eff"$, while $alpha_0 := alpha(C) = lambda_"eff" - alpha(Psi) < lambda_"eff" - 1 + delta_1$. Absorbing $g$ into $C$ gives the 2-hole context $C_0 [square_1, square_2] := C[g(square_1, square_2)]$ of non-hole leaf-size $L(C)$ (*Type 2A*).
- If $alpha(C) > 1 - delta_1$, choose a minimal subtree $T$ of $C$ containing $> L(C)\/3$ non-hole leaves (assigning weight $0$ to the placeholder leaf $square$). Then $T$ and $C without T$ each have non-hole leaf-size in $[L(C)\/3, 2 L(C)\/3]$, while $alpha(C) <= (2\/3) lambda_"eff"$ and $alpha(Psi) = lambda_"eff" - alpha(C) < lambda_"eff" - 1 + delta_1$. If $square in T$, then $Phi = (C without T)[T[Psi]]$ is *Type 1* with $C_1 := C without T$ and $C_2 := T$. If $square in.not T$, then replacing $T$ by a second hole $square_2$ turns $C without T$ into a 2-hole context $C_0 [square_1, square_2]$ with $Phi = C_0 [Psi, T]$, which is *Type 2B* ($Psi_1 := Psi$, $Psi_2 := T$).

For the counting bound, a 2-hole context of non-hole leaf-size $ell_0$ is a full binary tree with $ell_0 + 2$ leaves ($<= 4^(ell_0 + 2)$ shapes, $<= 16^(ell_0 + 1)$ gate labels, $<= (ell_0 + 2)^2$ ordered hole placements, and $<= (2 k u)^(ell_0)$ literal/constant labels), giving $<= (ell_0 + 2)^2 dot 64 dot (128 k u)^(ell_0) = 2^((1 + o_u (1)) ell_0 log_2 (2 k u))$.

Finally, since every upper bound below is non-decreasing in $lambda_"eff"$ and $lambda_"eff" <= lambda = 18\/11 - tau$ (with $Delta = tau\/2$, $delta_1 = tau\/10$), all bounds tighten when replacing $lambda_"eff"$ by $lambda$:
- Individual pieces: in Type 2A, $alpha_1, alpha_2 <= (1\/3) lambda = 6\/11 - tau\/3 < 1 - Delta$ and $alpha_0 < lambda - 1 + delta_1 = 7\/11 - 0.9 tau < 1 - Delta$; in Types 1 and 2B, $alpha(T), alpha(C without T) <= (2\/3) alpha(C) <= (4\/9) lambda = 8\/11 - (4\/9) tau < 1 - Delta$ and $alpha(Psi) < 7\/11 - 0.9 tau < 1 - Delta$.
- *Type 2A:* $2 alpha_0 + alpha_1, space 2 alpha_0 + alpha_2 < (7\/3) lambda - 2 + 2 delta_1 = 20\/11 - (32\/15) tau < 2 - Delta$, and $2 max(alpha_1, alpha_2) + alpha_0 < (5\/3) lambda - 1 + delta_1 = 19\/11 - (47\/30) tau < 2 - Delta$.
- *Type 1:* $alpha_1 + 2 alpha_2 = alpha(C) + alpha_2 <= (5\/3) alpha(C) <= (10\/9) lambda = 20\/11 - (10\/9) tau < 2 - Delta$. Moreover, since $max(alpha_1, alpha_2) - min(alpha_1, alpha_2) <= (1\/3) alpha(C) <= (2\/9) lambda_"eff"$,
  $ 2 max(alpha_1, alpha_2) + alpha_3 = (alpha_1 + alpha_2 + alpha_3) + (max(alpha_1, alpha_2) - min(alpha_1, alpha_2)) <= 11 / 9 lambda_"eff" <= 11 / 9 lambda = 2 - 11 / 9 tau < 2 - Delta. $
- *Type 2B:* $2 alpha_0 + alpha_2 = alpha(C) + alpha_0 <= (5\/3) alpha(C) <= (10\/9) lambda < 2 - Delta$, and identically $2 alpha_0 + alpha_1 <= 2 max(alpha_0, alpha_2) + alpha_1 <= (11\/9) lambda_"eff" <= (11\/9) lambda = 2 - (11\/9) tau < 2 - Delta$. #h(1fr) $square$

By pigeonhole over the $4$ types and the at most $L^2 <= M^2$ leaf-size splits, one type and one leaf-size triple accounts for at least $2^((1 - c - o_u (1)) M)$ surviving balanced tuples $R$. Note carefully the scope of the slack parameters: *Type 0* has slack $delta_1 = tau\/10$ ($max(alpha(C), alpha(Psi)) <= 1 - delta_1$) and is eliminated immediately by Corollary 3.3(1), whereas the $Delta = tau\/2$ piece, pair, and triple bounds of Lemma 4.1 govern the three non-Type-0 branches (Types 1, 2A, 2B).

== Step 2: Biased Key Lemma and Biased Pair Key Lemma (uniform in $N$)

*Lemma 4.2 (Biased Key Lemma, Uniform in $N$).* _Fix $gamma, epsilon, eta in (0, 1\/4)$. There exist $m = O(eta^(-2) log(1\/(eta epsilon)))$, $k_1 (gamma, epsilon, eta)$, and $N_1 (gamma, epsilon, eta)$ (independent of $k$) such that for all $k >= k_1$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy: for all $N >= N_1$, every subset $D_"set" subset.eq [N]^k$ with $mu(D_"set") >= epsilon$, and every target function $c : D_"set" -> {0, 1}$,_
$ |{R in {0, 1}^(k N) : PP_(x in D_"set") [h(R(x)) = c(x)] >= 1 / 2 + eta}| <= 2^(gamma k N). $

*Proof.* Suppose for contradiction that this set $calS$ has size $|calS| > 2^(gamma k N)$. Choose $R^((1)), dots, R^((m)) in calS$ inductively so that $(1\/k) sum_(i=1)^k H(R_i^((t)) | R_i^((< t))) >= gamma\/2$ for every $t in [m]$: given $R^((< t))$, the number of $R^((t)) in {0, 1}^(k N)$ violating this conditional-entropy bound is at most $(N + 1)^(k dot 2^(t - 1)) dot 2^((gamma\/2) k N) < 2^(gamma k N)$ for all $N >= N_1 (gamma, m)$ (independent of $k$).

For each $x in D_"set"$, let $A(x) := (1\/m) sum_(t=1)^m bold(1)[h(R^((t))(x)) = c(x)]$. Then $EE_(x in D_"set")[A(x)] >= 1\/2 + eta$. Applying Markov's inequality to $1 - A(x) >= 0$ gives $PP_(x in D_"set")[A(x) >= 1\/2 + eta\/2] >= (eta\/2) \/ (1\/2 - eta\/2) >= eta$, so by pigeonhole on the constant value $b = c(x) in {0, 1}$,
$ PP_(x tilde [N]^k) [sum_(t=1)^m bold(1)[h(R^((t))(x)) = b] >= (1 / 2 + eta / 2) m] >= (eta epsilon) / 2. $

Let $p in Delta({0, 1}^m)^k$ be the block empirical distribution of $(R^((1)), dots, R^((m)))$. Take an $(eta epsilon \/ (20 k))$-net $calN$ of $Delta({0, 1}^m)^k$ in per-coordinate TV distance ($|calN| = exp(O_(m, eta, epsilon)(k log k))$, independent of $N$). By Lemma 2.2, $p$ is approximated by some $tilde(p) in calN$ with $TV(p, tilde(p)) <= eta epsilon \/ 20$ and $(1\/k) sum_(i=1)^k H(tilde(Z)_(i, t) | tilde(Z)_(i, < t)) >= gamma\/4$ for every $t in [m]$. For any fixed such $tilde(p) in calN$, Hoeffding's inequality applied to $V_t := sum_(i=1)^k H_2 (PP[tilde(Z)_(i, t) = 1 | calF_(t - 1)])$ gives $PP_(tilde(p))[exists t in [m] : V_t < (gamma\/8) k] <= m e^(-Omega_gamma (k))$. Conditioning on $G_"all" := {forall t in [m], space V_t >= (gamma\/8) k}$, each column satisfies $max_z PP[tilde(Z)_(dot, t) = z | calF_(t - 1)] <= rho_k := 2^(-Omega_gamma (k))$, so the columns $tilde(Z)_(dot, 1), dots, tilde(Z)_(dot, m)$ are pairwise distinct with probability at least $1 - m^2 rho_k$. On that collision-free event, $h(tilde(Z)_(dot, 1)), dots, h(tilde(Z)_(dot, m))$ are i.i.d. uniform bits over $h$, so Chernoff's bound gives
$ EE_h [X_b (h)] <= e^(-(eta^2 \/ 2) m) + m^2 rho_k < (eta epsilon) / 20 $
for $m = ceil(2 eta^(-2) ln(40 \/ (eta epsilon)))$ and $k >= k_1$, where $X_b (h) := PP_(tilde(p))[G_"all" and sum_(t=1)^m bold(1)[h(tilde(Z)_(dot, t)) = b] >= (1\/2 + eta\/2) m]$. Changing one entry $h(z)$ alters $X_b (h)$ by at most $c_z <= m rho_k$ with $sum_z c_z <= m$ (hence $sum_z c_z^2 <= m^2 rho_k$), so McDiarmid's inequality gives $PP_h [X_b (h) >= eta epsilon \/ 4] <= exp(-2^(Omega_gamma (k)))$, beating $2 |calN| = exp(O_(m, eta, epsilon)(k log k))$ uniformly in $N$. For any $h$ in this $1 - o_k (1)$ good set, the probability under $p$ is at most $X_b (h) + m e^(-Omega_gamma (k)) + eta epsilon \/ 20 < eta epsilon \/ 2$, a contradiction. #h(1fr) $square$

*Lemma 4.3 (Biased Pair Key Lemma, Uniform in $N$).* _Fix $gamma, delta, eta in (0, 1\/4)$, and set $m := ceil(2 eta^(-2) ln(40 \/ (eta delta)))$ and $D := ln(100 m \/ (eta delta))$. There exist $k_2 (gamma, delta, eta)$ and $N_2 (gamma, delta, eta)$ (independent of $k$) such that for all $k >= k_2$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy: for all $N >= N_2$, every $D_"set" subset.eq [N]^k$ with $mu(D_"set") >= delta$, and every $g : D_"set" -> {0, 1}$,_
$ |{(R, R') " balanced" : d_H (R, R') > D N, space PP_(x in D_"set") [h(R(x)) plus.o h(R'(x)) = g(x)] >= 1 / 2 + eta}| <= 2^(gamma k N). $

*Proof.* Suppose for contradiction that this set $calS_"pair"$ has size $> 2^(gamma k N)$. Inductively pick $m$ pairs $(R^((t)), R'^((t))) in calS_"pair"$ with $(1\/k) sum_(i=1)^k H(R_i^((t)), R_i'^((t)) | calF_(t - 1)) >= gamma\/2$ for all $t in [m]$ (where $calF_(t - 1)$ records all previous pairs; the number of bad pairs is at most $(N + 1)^(4 k dot 4^(t - 1)) dot 2^((gamma\/2) k N) < 2^(gamma k N)$ for $N >= N_2 (gamma, m)$). By Markov and pigeonhole on $b = g(x) in {0, 1}$,
$ PP_(x tilde [N]^k) [sum_(t=1)^m bold(1)[h(R^((t))(x)) plus.o h(R'^((t))(x)) = b] >= (1 / 2 + eta / 2) m] >= (eta delta) / 2. $

By the chain rule for entropy, at each step $t in [m]$, either (a) $(1\/k) sum_(i=1)^k H(R_i^((t)) | calF_(t - 1)) >= gamma\/4$ or (b) $(1\/k) sum_(i=1)^k H(R_i'^((t)) | R_i^((t)), calF_(t - 1)) >= gamma\/4$. In case (a) designate the *pivot* $u_t := Z_(dot, t)$ and companion $v_t := Z'_(dot, t)$; in case (b) designate $u_t := Z'_(dot, t)$ and $v_t := Z_(dot, t)$. Take an $(eta delta \/ (100 m k))$-net $calN_"pair"$ of balanced distributions in $Delta({0, 1}^(2 m))^k$ (all $2 m$ single-bit marginals in $[0.48, 0.52]$ on at least $0.99 k$ blocks; $|calN_"pair"| = exp(O_(m, eta, delta)(k log k))$ independent of $N$). Approximating the empirical distribution $p$ of the $m$ pairs by $tilde(p) in calN_"pair"$ preserves $TV(p, tilde(p)) <= eta delta \/ (100 m)$ and the pivot conditional entropy $>= gamma\/8$ for every $t in [m]$.

For each fixed $tilde(p) in calN_"pair"$ and pivot choice (at most $2^m$ patterns), the distance hypothesis $d_H (R^((t)), R'^((t))) > D N$ implies $PP_p [Z_(dot, t) = Z'_(dot, t)] <= e^(-D) = eta delta \/ (100 m)$, whence $PP_(tilde(p)) [exists t in [m] : u_t = v_t] <= eta delta \/ 50$. Meanwhile, Hoeffding on the pivot conditional entropy at step $t$ shows that $u_t in.not {u_(< t), v_(< t)}$ for all $t in [m]$ with probability at least $1 - 2 m^2 rho_k$ ($rho_k = 2^(-Omega_gamma (k))$). On the event $E_"ind" := {forall t in [m], space u_t in.not {u_(< t), v_(< t), v_t}}$, the pivots $u_1, dots, u_m$ are fresh in order (upper-triangular independence), so conditioned on $(u_t, v_t)_(t=1)^m$, the bits $Y_t := h(u_t) plus.o h(v_t)$ are exact i.i.d. uniform bits over $h$. Hence Chernoff yields $EE_h [X_b (h)] <= e^(-(eta^2 \/ 2) m) + eta delta \/ 50 + 2 m^2 rho_k < eta delta \/ 20$. Because $tilde(p)$ is balanced, each entry $h(z)$ has sensitivity $c_z <= 2 m (0.52)^(0.99 k)$ and $sum_z c_z <= 2 m$, so McDiarmid's inequality gives $PP_h [X_b (h) >= eta delta \/ 4] <= exp(-2^(Omega(k)))$, crushing $2^(m + 1) |calN_"pair"|$ uniformly in $N$ and yielding a contradiction. #h(1fr) $square$

== Step 3: Pure 3-Way XOR Kikuchi Lemma

*Lemma 4.4 (Pure 3-Way XOR Level-1 Kikuchi Lemma).* _Fix $h$ in the $1 - o_k (1)$ good family satisfying Step 1, Lemma 3.2 (up to $2 r <= 4 ell$ and $2 r <= 2 ell_"2way"$), and Corollary 3.3(2) (with $delta^* = delta_0$). Then for all $u >= u_0 (tau)$, there is no 3-partite 3-uniform hypergraph $H = (V_1, V_2, V_3, E)$ with:_
- _$|V_i| <= 2^((alpha_i + o_u (1)) M)$, $alpha_i <= 1 - Delta$, and $2 max(alpha_1, alpha_2) + alpha_3 <= 2 - Delta$;_
- _$|E| >= 2^((1 - c - o_u (1)) M)$, with a unique balanced tuple $R^((e))$ per edge $e = (v_1, v_2, v_3) in E$; and_
- _$F_(R^((e)))(x) = f_1 (v_1, x) plus.o f_2 (v_2, x) plus.o f_3 (v_3, x)$ outside a bad set $D(e) subset.eq [N]^k$ of measure $mu(D(e)) < 2 epsilon_2$._

*Proof.* Suppose for contradiction that such a hypergraph $H$ exists.

*Stage A (3-way codegree bucketing and 2-way fallback).* Bucket the edges $e = (v_1, v_2, v_3) in E$ by the triple of dyadic codegree intervals containing $(deg_H (v_1, v_2), deg_H (v_1, v_3), deg_H (v_2, v_3))$ into $(M + 1)^3$ buckets, and keep the largest bucket $E_1$ ($|E_1| =: 2^(alpha M)$ with $alpha >= 1 - c - o_u (1)$). Let $(d_(1 2), d_(1 3), d_(2 3))$ be the lower endpoints of the three dyadic intervals of $E_1$. If any $d_(i j) >= 2^(delta_0 M)$ (say $d_(1 2) >= 2^(delta_0 M)$), then the set $P_(1 2)$ of pairs $(v_1, v_2)$ appearing in $E_1$ satisfies $|P_(1 2)| <= |E| \/ d_(1 2) <= 2^((1 - delta_0) M)$ while $|V_3| <= 2^((1 - Delta + o_u (1)) M) <= 2^((1 - delta_0 + o_u (1)) M)$. Treating $E_1$ as a bipartite graph between $P_(1 2)$ and $V_3$ with $f_(1 2)((v_1, v_2), x) := f_1 (v_1, x) plus.o f_2 (v_2, x)$, the per-edge bad measure satisfies $2 epsilon_2 = 2 \/ (1000 ell_"2way") < epsilon^* \/ 4$ (for $epsilon^* = 1\/(100 ell_"2way")$, so any $2 ell_"2way"$-edge odd cover has total bad measure at most $4 ell_"2way" epsilon_2 = 0.004 < 0.01$), contradicting Corollary 3.3(2).

*Stage B (Level-1 Kikuchi graph $K = (V_1^2, V_2^2, E_K)$).* Hence all three pairwise codegrees in $E_1$ are at most $2 dot 2^(delta_0 M)$. Form all ordered cherries $(e, e') in E_1 times E_1$ sharing their $V_3$-vertex $c in V_3$: by Cauchy–Schwarz over $c in V_3$, there are at least $|E_1|^2 \/ |V_3| >= 2^((2 alpha - alpha_3 - o_u (1)) M)$ such cherries. Delete all *close* cherries with $d_H (R^((e)), R^((e'))) <= D_(2 ell) N$; since each $e in E_1$ has at most $2^((o_k (1) + o_u (1)) M)$ tuples within Hamming distance $D_(2 ell) N$, this removes at most $2^((alpha + o_k (1) + o_u (1)) M) << 2^((2 alpha - alpha_3 - o_u (1)) M)$ cherries (as $alpha - alpha_3 >= Delta - c - o_u (1) > 0$). Now project each surviving cherry $((a, b, c), (a', b', c))$ to the bipartite pair $((a, a'), (b, b')) in V_1^2 times V_2^2$. Since $(a, b)$ fixes $c$ up to at most $deg_(E_1)(a, b) <= 2 dot 2^(delta_0 M)$ choices, each image has multiplicity at most $2 dot 2^(delta_0 M)$. Keeping one representative cherry per image yields a simple bipartite graph $K = (V_1^2, V_2^2, E_K)$ with $|V_1^2| <= 2^((2 alpha_1 + o_u (1)) M)$, $|V_2^2| <= 2^((2 alpha_2 + o_u (1)) M)$, and $|E_K| >= 2^((2 alpha - alpha_3 - delta_0 - o_u (1)) M)$.

*Stage C (Dyadic bucketing and spectral lower bound).* Applying Lemma 2.3 to $K$ (with $2 M + 1$ dyadic buckets, since $|V_1^2|, |V_2^2| <= 2^(2 M)$) produces a subgraph $K'' = (U_L, U_R, E_K'')$ with no isolated vertices, $|E_K''| =: 2^(gamma_K M)$ ($gamma_K >= 2 alpha - alpha_3 - delta_0 - o_u (1)$), $|U_L| =: 2^(beta_L M)$ ($beta_L <= min(gamma_K, 2 alpha_1 + o_u (1))$), $|U_R| =: 2^(beta_R M)$ ($beta_R <= min(gamma_K, 2 alpha_2 + o_u (1))$), and $max(Delta_L (K''), Delta_R (K'')) <= 2(2 M + 1) dot 2^((gamma_K - beta_min) M)$ (where $beta_min := min(beta_L, beta_R)$ and $beta_max := max(beta_L, beta_R)$). Note that
$ gamma_K - beta_max >= (2 alpha - alpha_3 - delta_0) - 2 max(alpha_1, alpha_2) - o_u (1) >= Delta - delta_0 - 2 c - o_u (1) >= 0.8 Delta > 2 delta_0. $
Letting $B$ be the biadjacency matrix of $K''$, the number of closed $2 ell$-walks in $K''$ starting in $U_L$ satisfies
$ tr((B^T B)^ell) >= (|E_K''|^(2 ell)) / (|U_L|^ell |U_R|^ell) = 2^(ell(2 gamma_K - beta_L - beta_R) M). $

*Stage D (Closed $2 ell$-walk upper bound).* Let $W = (k_1, dots, k_(2 ell))$ be any closed $2 ell$-walk in $K''$ starting in $U_L$, where each edge $k_j = ((a_j, b_j, c_j), (a'_j, b'_j, c_j))$ carries two $H$-edges $e_j = (a_j, b_j, c_j)$ and $e'_j = (a'_j, b'_j, c_j)$ with $d_H (R^((e_j)), R^((e'_j))) > D_(2 ell) N$. Because $W$ is a closed walk in $K''$, every vertex $(a, a') in U_L$ and $(b, b') in U_R$ is entered and left equally often, so every $v_1 in V_1$ and $v_2 in V_2$ appears with even total multiplicity across the $4 ell$ $H$-edges of $W$, and each cherry contributes $c_j in V_3$ twice. Cancelling identical pairs of $H$-edges leaves an odd-multiplicity set $E_"odd"(W)$ of size $2 r <= 4 ell$ on which $plus.o.big_(e in E_"odd"(W)) F_(R^((e)))(x) = 0$ outside $union.big_(e in E_"odd"(W)) D(e)$, which has measure $< 4 ell dot 2 epsilon_2 = 8 ell epsilon_2 < 0.002$. By Lemma 3.2 (since $ln(2(4 ell - 1)!!) <= 4 ell D = D_(2 ell)$), the $2 r$ odd slots admit a perfect pairing within Hamming distance $D_(2 ell) N$; because every cherry $k_j in E_K''$ has $d_H (R^((e_j)), R^((e'_j))) > D_(2 ell) N$, *no cherry is self-paired*.

Fix the combinatorial equality and pairing pattern on the $4 ell$ slots ($O_ell (1)$ choices) and traverse $W = (k_1, dots, k_(2 ell))$ in order, immediately revealing the partner of any newly discovered $H$-edge at cost at most $2^((o_k (1) + o_u (1)) M)$:
- *Step 1:* Pick $k_1 in E_K''$ ($2^(gamma_K M)$ choices), revealing both halves and their $2$ partners (distinct since $k_1$ is not self-paired).
- *Step $j >= 2$:* The starting endpoint of $k_j$ in $K''$ is fixed by step $j - 1$. Classify step $j$ by how many of the two halves $e_j, e'_j$ of $k_j$ were already revealed at earlier steps:
  - _Case A (both halves revealed):_ $k_j$ is uniquely fixed ($O(1)$ choices; $0$ new pairs).
  - _Case B (exactly one half revealed):_ Without loss of generality suppose $e_j = (a_j, b_j, c_j)$ is already revealed and $e'_j = (a'_j, b'_j, c_j)$ is unrevealed (the symmetric case is identical). The already-revealed half $e_j$ determines the shared vertex $c_j in V_3$, while the starting endpoint of $k_j$ in $K''$ (from step $j - 1$) already fixes either $a'_j in V_1$ (if step $j$ starts in $U_L$, fixing $(a_j, a'_j)$) or $b'_j in V_2$ (if step $j$ starts in $U_R$, fixing $(b_j, b'_j)$). Hence the unrevealed half $e'_j$ has two of its three coordinates fixed, so the 3-way codegree bound of Stage A applies directly: there are at most $2 dot 2^(delta_0 M)$ choices for $e'_j$ (and thus for $k_j$), revealing $1$ new pair.
  - _Case C (neither half revealed):_ Choosing $k_j$ incident to its fixed starting endpoint takes at most $max(Delta_L (K''), Delta_R (K'')) <= 2(2 M + 1) dot 2^((gamma_K - beta_min) M)$ choices, revealing $2$ new pairs.

Let $n_A, n_B, n_C$ be the counts of Cases A, B, C among steps $2, dots, 2 ell$. Since every one of the $2 ell$ pairs of $H$-edges is revealed once, $2 + n_B + 2 n_C = 2 ell$, i.e., $n_C = ell - 1 - n_B \/ 2$. Because $gamma_K - beta_min >= gamma_K - beta_max >= 0.8 Delta > 2 delta_0$, the upper-bound exponent is
$ gamma_K + n_B delta_0 + n_C (gamma_K - beta_min) + o_k (1) + o_u (1) &= ell gamma_K - (ell - 1) beta_min - (n_B) / 2 (gamma_K - beta_min - 2 delta_0) + o_k (1) + o_u (1) \
  &<= ell gamma_K - (ell - 1) beta_min + o_k (1) + o_u (1). $
Subtracting this from the spectral lower-bound exponent gives
$ ell(2 gamma_K - beta_L - beta_R) &- (ell gamma_K - (ell - 1) beta_min) - o_k (1) - o_u (1) \
  &= ell(gamma_K - beta_max) - beta_min - o_k (1) - o_u (1) \
  &>= 0.8 Delta ell - 2 - o_k (1) - o_u (1) >= 1.2 - o_k (1) - o_u (1) > 1, $
using $ell = ceil(4\/Delta)$ and $beta_min <= 2$. Contradiction. #h(1fr) $square$

== Step 4: Killing Type 1 (Chain) and Type 2 (Fork: Types 2A & 2B)

Fix $h$ in the $1 - o_k (1)$ good family satisfying Step 1, Lemma 3.1, Lemma 3.2, Corollary 3.3, Lemma 4.2, and Lemma 4.3 (for all finitely many parameter tuples determined by $tau$).

=== Killing Type 1 (Chain $C_1 [C_2 [Psi]]$)

Let $H = (calC_1, calC_2, calP, E)$ be the 3-partite hypergraph of Type 1 formulas ($|E| >= 2^((1 - c - o_u (1)) M)$, $|calC_1| <= 2^((alpha_1 + o_u (1)) M)$, $|calC_2| <= 2^((alpha_2 + o_u (1)) M)$, $|calP| <= 2^((alpha_3 + o_u (1)) M)$). First prune all $C_1 in calC_1$ with $mu(D(C_1)) >= epsilon_1$: by Lemma 3.1 (with $gamma = Delta\/10$), each such $C_1$ has at most $2^((gamma + o_N (1)) M)$ edges, removing at most $|calC_1| dot 2^((gamma + o_N (1)) M) <= 2^((1 - 0.9 Delta + o_u (1)) M) << |E|$ edges. Let $calC'_1$ be the surviving $C_1$'s. Partition $calC_2$ into $calC_2^"good" := {C_2 : mu(D(C_2)) < epsilon_2}$ and $calC_2^"bad" := {C_2 : mu(D(C_2)) >= epsilon_2}$, and keep the denser side.

- *$calC_2^"good"$ case:* For every surviving edge $e = (C_1, C_2, Psi)$, on $S(C_1) inter S(C_2)$ (whose complement has measure $< epsilon_1 + epsilon_2 < 2 epsilon_2$), $F_(R^((e)))(x) = s_(C_1)(x) plus.o s_(C_2)(x) plus.o Psi(x)$. Since $alpha_i <= 1 - Delta$ and $2 max(alpha_1, alpha_2) + alpha_3 < 2 - Delta$ by Lemma 4.1, Lemma 4.4 yields an immediate contradiction.
- *$calC_2^"bad"$ case:* For every surviving edge $e = (C_1, C_2, Psi)$, on $S(C_1) inter D(C_2)$ (measure $>= epsilon_2 - epsilon_1 > 0.9 epsilon_2$), $F_(R^((e)))(x) = s_(C_1)(x) plus.o C_2 (x; 0)$ is independent of $Psi$. By Lemma 3.1, each pair $(C_1, C_2)$ carries at most $2^((gamma + o_N (1)) M)$ edges. Projecting to the simple bipartite graph $G_"bad" = (calC'_1, calC_2^"bad", E_"proj")$ leaves $|E_"proj"| >= 2^((1 - c - gamma - o_u (1)) M)$. Delete all vertices $C_1 in calC'_1$ of degree $< 4\/epsilon_2^2$, removing at most $(4\/epsilon_2^2) |calC'_1| = 2^((alpha_1 + o_u (1)) M) << |E_"proj"|$ edges (since $alpha_1 <= 1 - Delta$ and $gamma = Delta\/10$), and let $E_"rem"$ be the remaining edges ($|E_"rem"| =: 2^(alpha' M)$, $alpha' >= 1 - c - gamma - o_u (1)$).

  Apply Cauchy–Schwarz over $x in [N]^k$ *per surviving vertex $C_1$*:
  $ sum_(C_2, C'_2 tilde C_1) mu(D(C_2) inter D(C'_2)) = EE_x [(sum_(C_2 tilde C_1) bold(1)[x in D(C_2)])^2] >= deg(C_1)^2 epsilon_2^2. $
  Subtracting the diagonal ($<= deg(C_1) <= (1\/4) epsilon_2^2 deg(C_1)^2$) leaves total non-diagonal overlap $>= (3\/4) epsilon_2^2 deg(C_1)^2$. Since pairs with overlap $< delta_2 := epsilon_2^2 \/ 4$ contribute $< delta_2 deg(C_1)^2$, at least $(epsilon_2^2 \/ 4) deg(C_1)^2$ ordered non-diagonal cherries $(C_1; C_2, C'_2)$ satisfy $mu(D(C_2) inter D(C'_2)) >= delta_2$. Summing over surviving $C_1$ via Cauchy–Schwarz produces at least
  $ (epsilon_2^2) / 4 dot (|E_"rem"|^2) / (|calC'_1|) = 2^((2 alpha' - alpha_1 - o_u (1)) M) $
  heavy cherries $(C_1; C_2, C'_2)$. On each heavy cherry, $D_"set" := D(C_2) inter D(C'_2)$ has $mu(D_"set") >= delta_2$, and on $D_"set" inter S(C_1)$ (fraction $>= 1 - epsilon_1 \/ delta_2 = 0.9$ of $D_"set"$) we have $h(R) plus.o h(R') = C_2 (x; 0) plus.o C'_2 (x; 0)$. Close cherries ($d_H (R, R') <= D N$) number at most $|E_"rem"| dot 2^(o_k (1) M) = 2^((alpha' + o_k (1)) M) << 2^((2 alpha' - alpha_1 - o_u (1)) M)$. By Lemma 4.3 (Biased Pair Key Lemma with $delta = delta_2$, $eta = 0.4$), each ordered pair $(C_2, C'_2)$ accounts for at most $2^(gamma M)$ far cherries ($d_H > D N$), giving at most $|calC_2^"bad"|^2 dot 2^(gamma M) = 2^((2 alpha_2 + gamma + o_u (1)) M)$ far cherries. Comparing exponents yields $alpha_1 + 2 alpha_2 >= 2 - 2 c - 3 gamma - o_u (1) = 2 - 0.3 Delta - 2 c - o_u (1)$, contradicting $alpha_1 + 2 alpha_2 < 2 - Delta$.

=== Killing Type 2 (Fork $C_0 [Psi_1, Psi_2]$: unifying Types 2A & 2B)

For every 2-hole $B_2$-context $C_0 [square_1, square_2]$, partition $[N]^k$ into five disjoint regions according to the 2-input Boolean function $(z_1, z_2) |-> C_0 (x; z_1, z_2)$:
$ [N]^k = D_"const" (C_0) union.sq D_1 (C_0) union.sq D_2 (C_0) union.sq D_"xor" (C_0) union.sq D_"and" (C_0), $
where $C_0 (x; z_1, z_2)$ is constant on $D_"const"$, depends only on $z_1$ on $D_1$, depends only on $z_2$ on $D_2$, equals $c_(C_0)(x) plus.o z_1 plus.o z_2$ on $D_"xor"$, and equals $c_(C_0)(x) plus.o ((z_1 plus.o a_(1, C_0)(x)) and (z_2 plus.o a_(2, C_0)(x)))$ on $D_"and"$. Recall $epsilon_A := epsilon_2 \/ 2$, and note from Lemma 4.1 that *both* Type 2A and Type 2B satisfy $alpha_i <= 1 - Delta$, $2 alpha_0 + alpha_1 < 2 - Delta$, and $2 alpha_0 + alpha_2 < 2 - Delta$.

1. *$D_"const"$ ($mu(D_"const"(C_0)) >= epsilon_A$):* Pruned by Lemma 3.1, removing $<= |calC_0| dot 2^((gamma + o_N (1)) M) << |E|$ edges.
2. *$D_1$ or $D_2$ ($mu(D_1 (C_0)) >= epsilon_A$ or $mu(D_2 (C_0)) >= epsilon_A$):* On $D_1 (C_0)$, $F_R (x) = s_(C_0, 1)(x) plus.o Psi_1 (x)$ is independent of $Psi_2$. Applying the exact per-vertex cherry argument from the $calC_2^"bad"$ case above—projecting onto $calC_0 times calP_1$ (multiplicity $<= 2^((gamma + o_N (1)) M)$ by Lemma 3.1), deleting $Psi_1$ of degree $< 4\/epsilon_A^2$, and applying Cauchy–Schwarz per surviving $Psi_1$—produces $>= 2^((2 alpha' - alpha_1 - o_u (1)) M)$ cherries $(Psi_1; C_0, C'_0)$ with $mu(D_1 (C_0) inter D_1 (C'_0)) >= epsilon_A^2 \/ 4$ on which $h(R) plus.o h(R') = s_(C_0, 1)(x) plus.o s_(C'_0, 1)(x)$ identically. Lemma 4.3 bounds far cherries by $|calC_0|^2 dot 2^(gamma M) = 2^((2 alpha_0 + gamma + o_u (1)) M)$, contradicting $2 alpha_0 + alpha_1 < 2 - Delta$ (and symmetrically $2 alpha_0 + alpha_2 < 2 - Delta$ for $D_2$).
3. *$D_"xor"$ ($mu(D_"const"), mu(D_1), mu(D_2), mu(D_"and") < epsilon_A$):* Here $mu(D_"xor"(C_0)) > 1 - 4 epsilon_A = 1 - 2 epsilon_2$, so $F_R (x) = c_(C_0)(x) plus.o Psi_1 (x) plus.o Psi_2 (x)$ outside a bad set of measure $< 2 epsilon_2$. Invoking Lemma 4.4 with $(V_1, V_2, V_3) = (calP_1, calP_2, calC_0)$ for Type 2A (where $2 max(alpha_1, alpha_2) + alpha_0 < 2 - Delta$) and $(V_1, V_2, V_3) = (calC_0, calP_2, calP_1)$ for Type 2B (where $2 max(alpha_0, alpha_2) + alpha_1 < 2 - Delta$) yields a contradiction.
4. *$D_"and"$ ($mu(D_"and"(C_0)) >= epsilon_A$ — Per-Vertex Signed Cauchy–Schwarz):* For each surviving edge $e = (C_0, Psi_1, Psi_2)$, let $p_(u v)$ ($u, v in {0, 1}$) be the fraction of $x in D_"and"(C_0)$ where $(Psi_1 (x) plus.o a_(1, C_0)(x), space Psi_2 (x) plus.o a_(2, C_0)(x)) = (u, v)$.
   - If $|p_(1 1) - 1\/2| >= 0.01$, then $PP_(x in D_"and"(C_0))[h(R(x)) = c_(C_0)(x)] = 1 - p_(1 1)$ has bias $>= 0.01$ away from $1\/2$; by Lemma 4.2 (Biased Key Lemma), each $C_0$ carries at most $2^(gamma M)$ such edges, totaling $<= |calC_0| dot 2^(gamma M) << |E|$.
   - Otherwise $p_(1 1) in (0.49, 0.51)$, so $p_(1 0) + p_(0 1) <= 1 - p_(1 1) < 0.51$ and hence $min(p_(1 0), p_(0 1)) < 0.255$. By pigeonhole (and symmetry between $Psi_1, Psi_2$, as both $2 alpha_0 + alpha_1 < 2 - Delta$ and $2 alpha_0 + alpha_2 < 2 - Delta$ hold in Types 2A and 2B), we may assume at least half of the remaining edges satisfy $p_(1 0) < 0.255$. For every such edge, $F_R (x)$ agrees with $Psi_1 (x) plus.o a_(1, C_0)(x) plus.o c_(C_0)(x)$ on a $1 - p_(1 0) > 0.745$ fraction of $D_"and"(C_0)$.
   - Project onto $G_(0 1) = (calC_0^"and", calP_1, E_(0 1))$: by Lemma 4.2 (with $epsilon = epsilon_A$, $eta = 0.245$), each pair $(C_0, Psi_1)$ has multiplicity $<= 2^(gamma M)$, giving $|E_(0 1)| >= 2^((1 - c - gamma - o_u (1)) M)$. Delete vertices $Psi_1 in calP_1$ of degree $< 4 \/ (0.49 epsilon_A)^2$ (removing $<< |E_(0 1)|$ edges), leaving $E_"rem"$ of size $2^(alpha' M)$ ($alpha' >= 1 - c - gamma - o_u (1)$).
   - For each $e = (C_0, Psi_1) in E_"rem"$, define the signed indicator
     $ chi_e (x) := bold(1)[x in D_"and"(C_0)] (-1)^(h(R^((e))(x)) plus.o Psi_1 (x) plus.o a_(1, C_0)(x) plus.o c_(C_0)(x)) in {-1, 0, 1}, $
     which satisfies $EE_x [chi_e (x)] = mu(D_"and"(C_0))(1 - 2 p_(1 0)) > 0.49 epsilon_A$. Applying Cauchy–Schwarz over $x in [N]^k$ *per surviving vertex $Psi_1$*,
     $ sum_(C_0, C'_0 tilde Psi_1) EE_x [chi_((C_0, Psi_1))(x) chi_((C'_0, Psi_1))(x)] = EE_x [(sum_(C_0 tilde Psi_1) chi_((C_0, Psi_1))(x))^2] >= (0.49 epsilon_A)^2 deg(Psi_1)^2. $
     Subtracting the diagonal ($<= deg(Psi_1) <= (1\/4)(0.49 epsilon_A)^2 deg(Psi_1)^2$) leaves non-diagonal weight $>= (3\/4)(0.49 epsilon_A)^2 deg(Psi_1)^2$. Setting $w(Psi_1; C_0, C'_0) := EE_x [chi_((C_0, Psi_1))(x) chi_((C'_0, Psi_1))(x)] in [-1, 1]$ and $delta_3 := (0.49 epsilon_A)^2 \/ 4$, at least $delta_3 deg(Psi_1)^2$ ordered non-diagonal cherries $(Psi_1; C_0, C'_0)$ satisfy $w(Psi_1; C_0, C'_0) >= delta_3$. Summing over $Psi_1$ via Cauchy–Schwarz yields at least $delta_3 |E_"rem"|^2 \/ |calP_1| = 2^((2 alpha' - alpha_1 - o_u (1)) M)$ such cherries.
   - For every such cherry, $Psi_1 (x)$ cancels identically in $chi_((C_0, Psi_1))(x) chi_((C'_0, Psi_1))(x) = bold(1)[x in D_"and"(C_0) inter D_"and"(C'_0)] (-1)^(h(R(x)) plus.o h(R'(x)) plus.o g_(C_0, C'_0)(x))$ (where $g_(C_0, C'_0) := a_(1, C_0) plus.o c_(C_0) plus.o a_(1, C'_0) plus.o c_(C'_0)$ depends only on $(C_0, C'_0)$). Hence $w(Psi_1; C_0, C'_0) >= delta_3$ simultaneously forces
     $ mu(D_"and"(C_0) inter D_"and"(C'_0)) >= delta_3 quad "and" quad PP_(x in D_"and"(C_0) inter D_"and"(C'_0)) [h(R(x)) plus.o h(R'(x)) = g_(C_0, C'_0)(x)] >= 1 / 2 + (delta_3) / 2. $
     Close cherries ($d_H <= D N$) number at most $2^((alpha' + o_k (1)) M) << 2^((2 alpha' - alpha_1 - o_u (1)) M)$, while far cherries ($d_H > D N$) are bounded by $|calC_0^"and"|^2 dot 2^(gamma M) = 2^((2 alpha_0 + gamma + o_u (1)) M)$ via Lemma 4.3 (with $delta = delta_3$, $eta = delta_3 \/ 2$), contradicting $2 alpha_0 + alpha_1 < 2 - Delta$.

Every branch leads to a contradiction, completing the proof of Theorem 2. #h(1fr) $square$

= Explicit $MOD_m$ for every $m >= 3$ (Proof of Theorem 3)

Fix an integer $m >= 3$, and set $eta := 0.038$, $delta := 0.037$, $c := 10^(-5)$, $gamma := 0.2$, and $epsilon := 1\/(4 m^4)$. Case 0 ($k > 2^(N\/2)$) is identical to Theorem 1: here $L := floor((1 + delta) k dot N \/ log_2 (2 k u)) < 2.08 k$, while w.p. $1 - e^(-Omega(k))$ at least $0.99 k$ blocks depend on all $u$ variables, and every coordinate of $MOD_m$ is essential, yielding $L_(B_2)(F_R) >= 0.99 k u > L$ for all $u >= 5$. We therefore focus on Case 1: $k_0 (m) <= k <= 2^(N\/2)$.

== Step 1: Non-degeneracy and 1-separator reduction

Call $R = (R_1, dots, R_k)$ *non-degenerate* if at least $m + 1$ blocks $R_i$ are non-constant. This fails with probability at most $binom(k, m)(2^(1 - N))^(k - m) <= 2^k dot 2^(-(N - 1)(k - m)) <= 2^(-(N - 3) k) << 2^(-c k N)$ for all $k >= 2 m$ and $u >= 3$. On non-degenerate $R$, the map $R |-> F_R := MOD_m (R_1, dots, R_k)$ is at most $2^k$-to-1: for any non-constant block $R_i$, the remaining blocks contain at least $m$ non-constant blocks whose values in ${0, 1}$ can achieve every residue in $ZZ_m$; choosing $x^((-i))$ so the remaining blocks sum to $0 (mod m)$ gives $F_R (x) = 1 - R_i (x_i)$, determining $R_i$ uniquely (and each constant block has $2$ choices).

Suppose for contradiction that at least $2^(-c k N) dot 2^(k N)$ tuples $R$ admit a $B_2$-formula of leaf-size $L := floor((1 + delta) k dot N \/ log_2 (2 k u))$. Restricting to non-degenerate $R$, keeping one $R$ per distinct $F_R$, and applying Lemma 2.1 yields a bipartite graph $G = (calC, calP, E)$ with $|calC| <= 2^((alpha_2 + o_u (1)) k N)$, $|calP| <= 2^((alpha_1 + o_u (1)) k N)$, $alpha_1 + alpha_2 = 1 + delta$, $alpha_i in [(1 + delta)\/3, 2(1 + delta)\/3]$, $|E| >= 2^((1 - c - o_u (1)) k N)$, and a unique $R$ per edge.

== Step 2: Key Lemma 1 for $MOD_m$ and dead-set pruning

*Lemma 5.1 (Key Lemma 1 for $MOD_m$).* _There exist $m_0 = m_0 (m, gamma, epsilon) in NN$ and $k_1 = k_1 (m, gamma, epsilon) in NN$ such that for all $k >= k_1$ and every product distribution $p = (p_1, dots, p_k) in Delta({0, 1}^(m_0))^k$ with $(1\/(m_0 k)) sum_(i=1)^k H(p_i) >= gamma$, we have $q_(MOD_m)(p) < epsilon$._

*Proof.* Sample $Z_1, dots, Z_k in {0, 1}^(m_0)$ column-by-column ($t = 1, dots, m_0$) with filtration $calF_(t - 1) := sigma(Z_(dot, 1), dots, Z_(dot, t - 1))$, $p_(i, t) := PP[Z_(i, t) = 1 | calF_(t - 1)]$, $V_t := sum_(i=1)^k H_2 (p_(i, t))$, and $G := {t in [m_0] : V_t >= (gamma\/2) k}$. As in Lemma 3.1, $T_"good" := {t : EE[V_t] >= (3 gamma\/4) k}$ has size $|T_"good"| >= (gamma\/4) m_0$, and Hoeffding's inequality gives $PP[|G| < (gamma\/4) m_0] <= m_0 e^(-gamma^2 k \/ 8) < epsilon\/2$ for $k >= k_1$.

Let $omega := e^(2 pi i \/ m)$. For every $r in {1, dots, m - 1}$ and $p in [0, 1]$,
$ |1 - p + p omega^r|^2 = 1 - 2 p(1 - p)(1 - cos(2 pi r \/ m)) <= 1 - 2 p(1 - p)(1 - cos(2 pi \/ m)). $
When $t in G$, at least $(gamma\/4) k$ indices $i$ satisfy $H_2 (p_(i, t)) >= gamma\/4$, forcing $p_(i, t)(1 - p_(i, t)) >= c_1 (gamma) > 0$. By independence across $i$ conditioned on $calF_(t - 1)$,
$ |EE[omega^(r sum_(i=1)^k Z_(i, t)) | calF_(t - 1)]| <= (1 - 2 c_1 (gamma)(1 - cos(2 pi \/ m)))^((gamma\/8) k) <= (0.01) / m $
for $k >= k_1$. By Fourier inversion on $ZZ_m$, $PP[MOD_m (Z_(dot, t)) = 1 | calF_(t - 1)] = (1\/m) + (1\/m) sum_(r=1)^(m - 1) EE[omega^(r sum Z_(i, t)) | calF_(t - 1)] in [0.99\/m, 1.01\/m]$, so for both $b in {0, 1}$ (using $m >= 3$),
$ PP[MOD_m (Z_(dot, t)) = b | calF_(t - 1)] <= max((1.01) / m, 1 - (0.99) / m) <= 1 - (1) / (2 m). $
Therefore $M_t := (1 - 1\/(2 m))^(-|G inter [t]|) bold(1)[forall s <= t, space MOD_m (Z_(dot, s)) = b]$ is a nonnegative supermartingale with $M_0 = 1$, whence $EE[M_(m_0)] <= 1$ and
$ PP[forall t in [m_0], space MOD_m (Z_(dot, t)) = b space and space |G| >= (gamma / 4) m_0] <= (1 - (1) / (2 m))^((gamma\/4) m_0). $
Choosing $m_0$ large enough that $2(1 - 1\/(2 m))^((gamma\/4) m_0) < epsilon\/2$ yields $q_(MOD_m)(p) < epsilon\/2 + epsilon\/2 = epsilon$. #h(1fr) $square$

By the method of types (as in Section 3.2.2), pruning all $C in calC$ with $mu(D(C)) >= epsilon$ removes at most $|calC| dot 2^((gamma + o_N (1)) k N) <= 2^((2(1 + delta)\/3 + 0.2 + o_u (1)) k N) <= 2^((0.892 + o_u (1)) k N) << |E|$ edges, leaving $G' = (calC', calP, E')$ with $|E'| >= 2^((1 - c - o_u (1)) k N)$ and $mu(S(C)) > 1 - epsilon$ for every $C in calC'$.

== Step 3: 4-cycles and near-equal / near-complementary filtering

By Kővári–Sós–Turán \[4\] (applying Cauchy–Schwarz twice on cherries in $G'$), the number of non-degenerate 4-cycles $(R^((1)), R^((2)), R^((3)), R^((4)))$ in $G'$ (with $R^((1)) = (C_1, Psi_1)$, $R^((2)) = (C_1, Psi_2)$, $R^((3)) = (C_2, Psi_1)$, $R^((4)) = (C_2, Psi_2)$, $C_1 != C_2$, $Psi_1 != Psi_2$) satisfies
$ C_4^"nd" (G') >= 2^((4 - 4 c - 2 alpha_1 - 2 alpha_2 - o_u (1)) k N) = 2^((2 - 2 delta - 4 c - o_u (1)) k N) = 2^((1.925960 - o_u (1)) k N). $

Call a 4-cycle *near-related* if some pair $(R^((a)), R^((b)))$ ($1 <= a < b <= 4$) satisfies $min(d_H (R^((a)), R^((b))), space d_H (R^((a)), overline(R^((b))))) <= eta k N$. To bound the number of near-related 4-cycles:
- If $(R^((a)), R^((b)))$ are adjacent in the 4-cycle (say sharing $C_1$), there are at most $|E'| <= 2^(k N)$ choices for $R^((a))$ (fixing $C_1, Psi_1$), at most $2 dot 2^((H_2 (eta) + o_u (1)) k N)$ choices for $R^((b))$ (fixing $Psi_2$), and at most $max(|calC'|, |calP|) <= 2^((2(1 + delta)\/3 + o_u (1)) k N)$ choices for the remaining vertex $C_2$ (determining $R^((3)), R^((4))$).
- If $(R^((a)), R^((b)))$ are opposite in the 4-cycle, choosing $R^((a))$ and $R^((b))$ already fixes all four vertices $(C_1, C_2, Psi_1, Psi_2)$, giving at most $2 dot 2^((1 + H_2 (eta) + o_u (1)) k N)$ choices.

Summing over all $binom(4, 2) = 6$ pairs gives at most
$ C_4^"near" (G') <= 12 dot 2^((5 / 3 + H_2 (eta) + (2) / 3 delta + o_u (1)) k N) <= 2^((1.924379 + o_u (1)) k N) $
near-related 4-cycles (since $5\/3 + H_2 (0.038) + 2(0.037)\/3 approx 1.924378 < 1.924379$). Hence at least $2^((1.925960 - o_u (1)) k N)$ non-near-related 4-cycles survive in $G'$.

== Step 4: Subgroup stabilization on $ZZ_m^4$

Consider any surviving non-near-related 4-cycle $(R^((1)), R^((2)), R^((3)), R^((4)))$ in $G'$. On $S(C_1) inter S(C_2)$ (density $> 1 - 2 epsilon = 1 - 1\/(2 m^4)$), we have $plus.o.big_(t=1)^4 F_(R^((t)))(x) = 0$. Let $S = (S_1, S_2, S_3, S_4) in ZZ_m^4$ be the random residue vector $S_t := sum_(i=1)^k R_i^((t))(x_i) mod m$ for $x tilde unif([N]^k)$, with law $mu_S$, and let
$ B_m := {s in ZZ_m^4 : |{t in {1, 2, 3, 4} : s_t = 0}| in {0, 2, 4}}. $
Then $PP[S in B_m] > 1 - 1\/(2 m^4)$. Let $p_i in Delta({0, 1}^4)$ be the empirical distribution of $(R_i^((1))(x_i), dots, R_i^((4))(x_i))$ over $x_i in [N]$. For each $a in ZZ_m^4$, define
$ q_i (a) := max_(r in ZZ_m) PP_(z tilde p_i) [langle a, z rangle equiv r (mod m)], quad phi(a) := sum_(i=1)^k (1 - q_i (a)). $

*Lemma 5.2 (Subgroup Stabilization and Minimal-Generator Bound).* _There exist a subgroup $W <= ZZ_m^4$, a coset $c + W subset.eq B_m$, and a constant $M(m)$ depending only on $m$ such that, setting $q_i := max_(c' in ZZ_m^4 \/ W) PP_(z tilde p_i) [z in c' + W]$,_
$ sum_(i=1)^k (1 - q_i) <= (4 log_2 m) M(m). $

*Proof.* Set $c_m := (1 - cos(2 pi \/ m))\/2 > 0$. For any distribution $nu$ on $ZZ_m$ with maximum atom $q$, $|sum_r nu(r) omega^r|^2 = sum_(r, r') nu(r) nu(r') cos(2 pi (r - r') \/ m) <= 1 - 2 c_m (1 - sum_r nu(r)^2) <= 1 - 2 c_m (1 - q) <= e^(-2 c_m (1 - q))$. Taking products over $i in [k]$ gives $|hat(mu)_S (a)| = |EE[omega^(langle a, S rangle)]| <= e^(-c_m phi(a))$ for every $a in ZZ_m^4$. Moreover, $phi$ is symmetric ($phi(-a) = phi(a)$) and subadditive ($phi(a + b) <= phi(a) + phi(b)$, since $1 - q_i (a + b) <= (1 - q_i (a)) + (1 - q_i (b))$).

Choose $T_0 := M_0 (m)$ so that $m^2 e^(-c_m M_0 (m)) < 1\/(4 m^4)$, and define $T_(r + 1) := m^4 T_r$ for $r = 0, dots, floor(4 log_2 m) + 1$. Let $S_r := {a in ZZ_m^4 : phi(a) <= T_r}$ and $V_r := langle S_r rangle <= ZZ_m^4$. Since every element of $V_r$ is a sum of at most $|V_r| - 1 <= m^4 - 1$ elements of $S_r$ (the Cayley diameter bound), subadditivity of $phi$ yields $S_r subset.eq V_r subset.eq S_(r + 1)$. By Lagrange's theorem, every strict inclusion $V_r subset.neq V_(r + 1)$ at least doubles the subgroup order, so there can be at most $floor(log_2 (m^4)) = floor(4 log_2 m)$ strict inclusions. Hence $V := V_r = V_(r + 1)$ for some $r <= floor(4 log_2 m)$; set $M(m) := T_r$ and $W := V^perp = {w in ZZ_m^4 : langle a, w rangle = 0 space forall a in V}$.

Then $V = S_(r + 1)$, so every $a in.not V$ has $phi(a) > T_(r + 1)$ and $|hat(mu)_S (a)| <= e^(-c_m T_(r + 1))$. Letting $tilde(mu)_W$ be the $W$-averaging of $mu_S$ ($hat(tilde(mu))_W (a) = hat(mu)_S (a) bold(1)[a in V]$), Cauchy–Schwarz and Parseval on $ZZ_m^4$ give
$ norm(mu_S - tilde(mu)_W)_(ell_1) <= m^2 norm(mu_S - tilde(mu)_W)_(ell_2) = m^2 ((1) / (m^4) sum_(a in.not V) |hat(mu)_S (a)|^2)^(1\/2) <= m^2 e^(-c_m T_(r + 1)) < (1) / (4 m^4). $
Thus $tilde(mu)_W (overline(B_m)) <= mu_S (overline(B_m)) + norm(mu_S - tilde(mu)_W)_(ell_1) < 1\/(2 m^4) + 1\/(4 m^4) = 3\/(4 m^4)$. Because $tilde(mu)_W$ is constant on cosets of $W$, if every coset of $W$ intersected $overline(B_m)$, then each coset would put at least $1\/|W| >= 1\/m^4$ of its mass in $overline(B_m)$, forcing $tilde(mu)_W (overline(B_m)) >= 1\/m^4$, a contradiction. Hence there exists a coset $c + W subset.eq B_m$.

Finally, choose a minimal generating set ${a_1, dots, a_d} subset.eq S_r$ of $V = V_r = langle S_r rangle$ by adding generators one at a time while strictly increasing the generated subgroup; by Lagrange's theorem, $d <= floor(log_2 |V|) <= floor(4 log_2 m)$. Since membership in a $W$-coset is determined by the values of $langle a_j, z rangle mod m$ for $j = 1, dots, d$, a union bound gives $1 - q_i <= sum_(j=1)^d (1 - q_i (a_j))$, and summing over $i in [k]$ yields
$ sum_(i=1)^k (1 - q_i) <= sum_(j=1)^d phi(a_j) <= d dot T_r <= (4 log_2 m) M(m). $ #h(1fr) $square$

*Remark 5.1 (Magnitude of $k_0 (m)$).* Because $T_(r + 1) = m^4 T_r$ can step up to $floor(4 log_2 m)$ times, $M(m)$—and hence the threshold $k_0 (m)$ needed to make $(4 log_2 m) M(m) \/ k$ negligible in Step 6—is a large absolute constant depending on $m$ (roughly $10^8$ at $m = 3$).

== Step 5: Purely algebraic classification of $W <= ZZ_m^4$ with $c + W subset.eq B_m$

*Lemma 5.3 (Algebraic Classification of Cosets in $B_m$).* _Let $m >= 3$, $W <= ZZ_m^4$, and $c in ZZ_m^4$ satisfy $c + W subset.eq B_m$. If some coset $c' + W$ satisfies $|(c' + W) inter {0, 1}^4| >= 4$, then there exist a partition ${{a, b}, {c_0, d_0}}$ of ${1, 2, 3, 4}$ and signs $sigma_1, sigma_2 in {plus.minus 1}$ such that_
$ W = {z in ZZ_m^4 : z_a = sigma_1 z_b, space z_(c_0) = sigma_2 z_(d_0)}. $

*Proof.* First observe a parity constraint on any $w in W inter {-1, 0, 1}^4$ with support $J(w) := {j in [4] : w_j != 0}$. For each $j in J(w)$, there is a unique $t_j equiv -w_j c_j (mod m)$ such that $c_j + t_j w_j equiv 0 (mod m)$. For every $t in ZZ_m$, the number of zeros of $c + t w in B_m$ is $|Z(c + t w)| = |{j in.not J(w) : c_j = 0}| + m(t)$, where $m(t) := |{j in J(w) : t_j = t}|$. Since $|Z(c + t w)|$ is even for all $t in ZZ_m$, all multiplicities $m(t)$ ($t in ZZ_m$) must share the same parity. Since $sum_(t in ZZ_m) m(t) = |J(w)| <= 4$:
- $|J(w)| = 1$ is impossible (as $m >= 3$ forces $m(t_1) = 1$ and $m(t) = 0$ for $t != t_1$);
- $|J(w)| = 2$ forces $t_(j_1) = t_(j_2)$ (otherwise two values have $m(t) = 1$ and the rest $0$);
- $|J(w)| = 3$ is impossible for $m >= 4$ (at least one $t$ has $m(t) = 0$ while the sum is odd), and for $m = 3$ forces ${t_j : j in J(w)} = {0, 1, 2}$ (all three $m(t) = 1$).

Now let $S := (c' + W) inter {0, 1}^4$ with $|S| >= 4$, and pick $x_0 in S$. For every coordinate $j$ with $(x_0)_j = 1$, apply $tau_j (z)_j := 1 - z_j$ to $S$ (preserving ${0, 1}^4$ and sending $x_0 |-> 0$) and the sign flip $sigma_j (z)_j := -z_j$ to $c + W subset.eq B_m$ (preserving $B_m$). Letting $tilde(W) := sigma(W)$, $tilde(c) := sigma(c)$, and $tilde(S) := tilde(W) inter {0, 1}^4$, we still have $tilde(c) + tilde(W) subset.eq B_m$, $0 in tilde(S)$, and $|tilde(S)| = |S| >= 4$. Moreover, since $tilde(W)$ contains no vector of support size $1$, any two distinct vectors in $tilde(S)$ have Hamming distance $>= 2$.

- *Case 1: $tilde(S)$ contains a weight-2 vector.* WLOG $u := (1, 1, 0, 0) in tilde(W)$, so $|J(u)| = 2$ yields $tilde(c)_1 equiv tilde(c)_2 (mod m)$. We claim every $v in tilde(S)$ satisfies $v_1 = v_2$. Suppose for contradiction that $v in tilde(S)$ has $v_1 != v_2$; WLOG $v = (1, 0, v_3, v_4)$ (otherwise replace $v$ by $u - v$ or swap coordinates $1, 2$). Since $wt(v) >= 2$, either $wt(v) = 2$ or $wt(v) = 3$:
  - _Subcase 1a ($wt(v) = 2$):_ WLOG $v = (1, 0, 1, 0) in tilde(W)$. Applying the $|J| = 2$ rule to $v$ gives $tilde(c)_1 equiv tilde(c)_3 (mod m)$, and applying it to $v - u = (0, -1, 1, 0) in tilde(W)$ gives $tilde(c)_2 equiv -tilde(c)_3 (mod m)$. Combining with $tilde(c)_1 equiv tilde(c)_2$ yields $2 tilde(c)_1 equiv 0 (mod m)$.
    - If $tilde(c)_1 equiv tilde(c)_2 equiv tilde(c)_3 equiv 0 (mod m)$, then $tilde(c) in B_m$ fixes $tilde(c)_4 equiv 0 (mod m)$ (so $tilde(c)$ has $4$ zeros). Then $tilde(c) + u + v = (2, 1, 1, 0) (mod m)$ has *exactly 1 zero* (since $m >= 3 => 2 equiv.not 0 (mod m)$), contradicting $tilde(c) + tilde(W) subset.eq B_m$.
    - If $m$ is even ($m >= 4$) and $tilde(c)_1 equiv tilde(c)_2 equiv tilde(c)_3 equiv m\/2 (mod m)$, then $tilde(c) in B_m$ fixes $tilde(c)_4 equiv.not 0 (mod m)$ (so $tilde(c)$ has $0$ zeros). Then $tilde(c) + (m\/2 - 1) u + v = (0, -1, m\/2 + 1, tilde(c)_4) (mod m)$ has *exactly 1 zero* (since $m >= 4 => -1, m\/2 + 1 equiv.not 0 (mod m)$), again contradicting $tilde(c) + tilde(W) subset.eq B_m$.
  - _Subcase 1b ($wt(v) = 3$):_ Here $v = (1, 0, 1, 1) in tilde(W)$ and $v - u = (0, -1, 1, 1) in tilde(W)$. For $m >= 4$, $|J(v)| = 3$ is impossible. For $m = 3$, the $|J| = 3$ rule on $v$ and $v - u$ forces ${-tilde(c)_1, -tilde(c)_3, -tilde(c)_4} = {tilde(c)_2, -tilde(c)_3, -tilde(c)_4} = {0, 1, 2}$, so $-tilde(c)_1 equiv tilde(c)_2 (mod 3)$; together with $tilde(c)_1 equiv tilde(c)_2$ this gives $tilde(c)_1 = tilde(c)_2 = 0$ and ${tilde(c)_3, tilde(c)_4} = {1, 2}$. Then $tilde(c) + u + v = (2, 1, tilde(c)_3 + 1, tilde(c)_4 + 1) (mod 3)$ has ${tilde(c)_3 + 1, tilde(c)_4 + 1} = {2, 0} (mod 3)$, hence *exactly 1 zero*, contradiction.

  Thus every $v in tilde(S)$ satisfies $v_1 = v_2$. Because $0 in tilde(S)$, $|tilde(S)| >= 4$, and distinct elements of $tilde(S)$ have Hamming distance $>= 2$, $tilde(S)$ must be ${(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)}$, so $u_1 := (1, 1, 0, 0)$ and $u_2 := (0, 0, 1, 1)$ both lie in $tilde(W)$ (and $tilde(c)_1 equiv tilde(c)_2$, $tilde(c)_3 equiv tilde(c)_4 (mod m)$). Finally, if any $w = (w_1, w_2, w_3, w_4) in tilde(W)$ had $w_1 != w_2$ (or symmetrically $w_3 != w_4$), then for every $t in ZZ_m$ the vector $tilde(c) + w - (tilde(c)_1 + w_1) u_1 + (t - tilde(c)_3) u_2 = (0, w_2 - w_1, t + w_3, t + w_4)$ lies in $tilde(c) + tilde(W) subset.eq B_m$; since $m >= 3$, picking $t in ZZ_m without {-w_3, -w_4}$ gives a vector with *exactly 1 zero*, contradiction. Hence $tilde(W) = {(a, a, b, b) : a, b in ZZ_m}$, and undoing $sigma$ yields the stated form for $W$.
- *Case 2: $tilde(S) without {0}$ contains no weight-2 vectors.* For $m >= 4$, no weight-3 vectors exist either, so $tilde(S) subset.eq {0, (1, 1, 1, 1)}$ has size $<= 2$. For $m = 3$, the difference of any two distinct weight-3 vectors in ${0, 1}^4$ has support size $2$ (reducing to Case 1 after shifting one to $0$), so $tilde(S)$ contains at most one weight-3 vector and thus $|tilde(S)| <= 3$, contradicting $|tilde(S)| >= 4$. #h(1fr) $square$

== Step 6: 2-pair entropy bound and contradiction

For each block $i in [k]$, let $C_i^*$ be a $W$-coset maximizing $PP_(z tilde p_i) [z in C_i^*] = q_i$. Splitting $p_i$ into $C_i^* inter {0, 1}^4$ (mass $q_i$) and its complement in ${0, 1}^4$ (mass $1 - q_i$, at most $16$ outcomes) gives
$ H(p_i) <= H_2 (1 - q_i) + log_2 |C_i^* inter {0, 1}^4| + 4(1 - q_i). $
Set $overline(delta) := (1\/k) sum_(i=1)^k (1 - q_i) <= (4 log_2 m) M(m) \/ k = o_k (1)$ by Lemma 5.2.
- If $W$ has no 4-point Boolean coset, then $|C_i^* inter {0, 1}^4| <= 3$ for all $i$, so concavity of $H_2$ gives $(1\/k) sum_(i=1)^k H(p_i) <= log_2 3 + H_2 (overline(delta)) + 4 overline(delta) < 1.59$ for $k >= k_0 (m)$.
- Otherwise, by Lemma 5.3, $W = {z in ZZ_m^4 : z_a = sigma_1 z_b, space z_(c_0) = sigma_2 z_(d_0)}$, so each heaviest coset factors as $C_i^* = C_(i, 1)^* times C_(i, 2)^*$, where $|C_(i, 1)^* inter {0, 1}^2| <= 2$ (equalling $2$ only when $z_a = z_b$ for $sigma_1 = +1$, or $z_a = 1 - z_b$ for $sigma_1 = -1$) and similarly for $C_(i, 2)^*$. Let $I_1 := {i in [k] : |C_(i, 1)^* inter {0, 1}^2| <= 1}$ and $I_2 := {i in [k] : |C_(i, 2)^* inter {0, 1}^2| <= 1}$, so $log_2 |C_i^* inter {0, 1}^4| <= 2 - bold(1)[i in I_1] - bold(1)[i in I_2]$. For every $i in.not I_1$, the pair $(R_i^((a)), R_i^((b)))$ agrees (if $sigma_1 = +1$) or is complementary (if $sigma_1 = -1$) on all $x_i$ falling in $C_i^*$, so its disagreements on block $i$ are at most $(1 - q_i) N$. Since the 4-cycle is non-near-related,
  $ eta k N < |I_1| N + sum_(i=1)^k (1 - q_i) N <= |I_1| N + (4 log_2 m) M(m) N ==> |I_1| >= eta k - (4 log_2 m) M(m), $
  and symmetrically $|I_2| >= eta k - (4 log_2 m) M(m)$. Averaging $H(p_i)$ over $i in [k]$ and using concavity of $H_2$ yields
  $ (1) / k sum_(i=1)^k H(p_i) <= 2 - (|I_1| + |I_2|) / k + H_2 (overline(delta)) + 4 overline(delta) <= 2 - 2 eta + (2 (4 log_2 m) M(m)) / k + H_2 (overline(delta)) + 4 overline(delta) <= 2 - 1.99 eta = 1.924380 $
  for all $k >= k_0 (m)$.

In both cases, every surviving non-near-related 4-cycle has empirical block entropy $(1\/k) sum_(i=1)^k H(p_i) <= 1.924380$. By the method of types \[8\], the total number of 4-tuples in $({0, 1}^(k N))^4$ with empirical block entropy at most $1.924380$ is at most
$ (N + 1)^(16 k) dot 2^(1.924380 k N) = 2^((1.924380 + o_N (1)) k N) << 2^((1.925960 - o_u (1)) k N) <= C_4^"nd" (G') - C_4^"near" (G') $
for all $u >= u_0 (m)$ (independent of $k$), a contradiction. #h(1fr) $square$

= Sharp barriers and method limits (Proof of Theorem 4)

== Barrier 1: Orthogonal-tuple entropy wall for $MOD_3$ and symmetric outer functions

Fix $ell >= 2$, let $k$ be divisible by $2^(ell + 1)$, and let $u >= ell$ ($N = 2^u$). Partition the $k$ blocks into a *fixed half* $I_"fix"$ of size $k\/2$ and a *free half* $I_"free"$ of size $k\/2$.

- *Construction on $I_"fix"$:* Partition $I_"fix"$ into $2^ell$ equal groups of size $k \/ 2^(ell + 1)$, indexed by orientation patterns $epsilon = (epsilon_1, dots, epsilon_ell) in {0, 1}^ell$. For every block $i$ in the group of pattern $epsilon$ and every $j in {1, dots, ell}$, set the $j$-th partner pair constantly on block $i$:
  $ (R_i^((2 j - 1))(x_i), space R_i^((2 j))(x_i)) equiv (epsilon_j, space 1 - epsilon_j) quad forall x_i in [N]. $
  Then: (i) every column $t in {1, dots, 2 ell}$ has $R_i^((t)) equiv 1$ on exactly $2^(ell - 1) dot (k \/ 2^(ell + 1)) = k\/4$ blocks of $I_"fix"$, so all $2 ell$ columns have the identical constant sum $k\/4$ on $I_"fix"$; (ii) every partner pair $(2 j - 1, 2 j)$ disagrees on all $(1\/2) k N$ positions of $I_"fix"$; and (iii) any two non-partner columns $(t, t')$ disagree on exactly half of the $2^ell$ patterns, i.e., on exactly $(1\/4) k N$ positions of $I_"fix"$.
- *Construction on $I_"free"$:* Set $R_i^((2 j - 1))(x_i) = R_i^((2 j))(x_i)$ for all $i in I_"free"$, $x_i in [N]$, and $j in {1, dots, ell}$. Across the $M := (1\/2) k N$ positions $(i, x_i) in I_"free" times [N]$, choose the shared $ell$-bit vectors $v(i, x_i) := (R_i^((1))(x_i), R_i^((3))(x_i), dots, R_i^((2 ell - 1))(x_i)) in {0, 1}^ell$ to have *exact uniform joint type* across ${0, 1}^ell$ (each of the $2^ell$ patterns appearing exactly $M \/ 2^ell = k N \/ 2^(ell + 1)$ times).

We verify all three claimed properties:
1. *Exact XOR cancellation:* For every $j in [ell]$ and every $x in [N]^k$,
   $ sum_(i=1)^k R_i^((2 j - 1))(x_i) = k / 4 + sum_(i in I_"free") R_i^((2 j - 1))(x_i) = sum_(i=1)^k R_i^((2 j))(x_i), $
   so $F_(R^((2 j - 1)))(x) = F_(R^((2 j)))(x)$ identically for $MOD_3$ (and for every symmetric outer function $h$). Hence $plus.o.big_(t=1)^(2 ell) F_(R^((t)))(x) equiv 0$ identically on $[N]^k$.
2. *Exact pairwise distance $(1\/2) k N$:* Every partner pair $(2 j - 1, 2 j)$ disagrees on $(1\/2) k N + 0 = (1\/2) k N$ positions; every non-partner pair disagrees on $(1\/4) k N + (1\/4) k N = (1\/2) k N$ positions (by uniform joint type on $I_"free"$). Thus all $binom(2 ell, 2)$ pairs are at exact Hamming distance $(1\/2) k N$.
3. *Type-class size:* By the standard lower bound on a uniform type class over an alphabet of size $2^ell$ \[8\], the number of such $2 ell$-tuples is at least
   $ (2^(ell M)) / ((M + 1)^(2^ell)) = (2^((ell\/2) k N)) / ((k N \/ 2 + 1)^(2^ell)) = 2^((ell\/2 - o_N (1)) k N). $

Comparing this family size against the $2 ell$-cycle spectral lower bound $2^(ell(2 - lambda) k N)$ in a bipartite graph with $|E| = 2^(k N)$ and $|calC| dot |calP| = 2^(lambda k N)$ yields $ell(2 - lambda) > ell\/2 <==> lambda < 3\/2$. Thus no counting argument relying solely on pairwise distance and single-XOR cancellation on $2 ell$-tuples can surpass $lambda = 1.5$ for $MOD_3$ (or any symmetric outer function). #h(1fr) $square$

== Barrier 2: The 1-separator $1.5 k$ method limit

In any single 1-separator reduction at formula size $L = lambda k dot N \/ log_2 (2 k u)$, Lemma 2.1 guarantees only $ell_1 in (L\/3, 2 L\/3]$ and $ell_2 = L - ell_1 in [L\/3, 2 L\/3)$, giving $|calC| <= 2^(alpha_2 k N)$ and $|calP| <= 2^(alpha_1 k N)$ with $alpha_1 + alpha_2 = lambda$ and $max(alpha_1, alpha_2) <= (2\/3) lambda$. At $lambda = 1.5$, the worst-case $1\/3$–$2\/3$ split sets $alpha_1 = 0.5$ and $alpha_2 = 1.0$, so $|calC| = 2^(k N) = |E|$. Consequently, the bipartite graph $G = (calC, calP, E)$ can assign each tuple $R in {0, 1}^(k N)$ its own dedicated context $C_R in calC$ (forming a forest of stars centered in $calP$), which contains zero cycles of any length. This shows that $1.5 k$ is an inherent limit of single 1-separator bipartite reductions—independent of the outer function $h$—which Theorem 2 overcomes by moving to adaptive 2-separators and level-1 Kikuchi graphs. #h(1fr) $square$

== Barrier 3: Random hypergraph Moore first-moment limit at $2 k$

To go beyond a single 1-separator, one naturally decomposes a $B_2$-formula into $r >= 3$ pieces, producing an $r$-partite $r$-uniform hypergraph $H = (V_1, dots, V_r, E)$ with $|V_i| = 2^(alpha_i k N)$, $sum_(i=1)^r alpha_i = lambda$, and $|E| = 2^(k N)$. In the random model where the $|E| = 2^(k N)$ hyperedges are drawn i.i.d. uniformly from $V_1 times dots times V_r$, consider any *fixed* $r$-partite $r$-uniform pattern $F$ with $e$ edges and $n_i$ vertices in part $i$ in which every vertex has degree $>= 2$ (as required for all piece contributions to cancel modulo $2$ in an even cover). Double-counting incidences in part $i$ yields $e >= 2 n_i$ for every $i in [r]$. Hence the expected number of copies of $F$ in $H$ satisfies
$ EE[\# F "in" H] <= (product_(i=1)^r |V_i|^(n_i)) dot ((|E|) / (product_(i=1)^r |V_i|))^e = 2^((sum_(i=1)^r alpha_i n_i + e(1 - lambda)) k N) <= 2^(((e) / 2 sum_(i=1)^r alpha_i + e(1 - lambda)) k N) = 2^(e(1 - lambda\/2) k N) -> 0 $
as $k N -> infinity$, for every $lambda > 2$. Note carefully that this is a *first-moment obstruction in the random hypergraph model*—it shows that fixed-size even covers vanish in typical hypergraphs once $lambda > 2$, rather than claiming that every worst-case hypergraph of that density forbids a small even cover. #h(1fr) $square$

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] O. B. Lupanov. _On the synthesis of contact networks._ Dokl. Akad. Nauk SSSR 119(1), 1958, pp. 23–26; and _On a method of circuit synthesis._ Izv. VUZ Radiofizika 1(1), 1958, pp. 120–140. \
\[2\] P. M. Spira. _On time-hardware complexity tradeoffs for Boolean functions._ Proceedings of the 4th Hawaii International Symposium on System Sciences, 1971, pp. 525–527. \
\[3\] R. P. Brent. _The parallel evaluation of general arithmetic expressions._ Journal of the ACM 21(2), 1974, pp. 201–206. \
\[4\] T. Kővári, V. T. Sós and P. Turán. _On a problem of K. Zarankiewicz._ Colloquium Mathematicum 3(1), 1954, pp. 50–57. \
\[5\] M. Fannes. _A continuity property of the entropy density for spin lattice systems._ Communications in Mathematical Physics 31(4), 1973, pp. 291–294. \
\[6\] K. M. R. Audenaert. _A sharp continuity estimate for the von Neumann entropy._ Journal of Physics A: Mathematical and Theoretical 40(28), 2007, pp. 8127–8136. \
\[7\] C. McDiarmid. _On the method of bounded differences._ In _Surveys in Combinatorics, 1989_, London Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989, pp. 148–188. \
\[8\] I. Csiszár and J. Körner. _Information Theory: Coding Theorems for Discrete Memoryless Systems._ 2nd edition, Cambridge University Press, 2011.
