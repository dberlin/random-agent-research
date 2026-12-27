#let author = "Daniel Berlin"
#let title = "Super-Counting Formula Lower Bounds Over the Full Binary Basis B_2: Random Outer Functions to (16/9)k via Kikuchi Graphs, Explicit TC^0 to 1.5k, and Explicit MOD_m for All m >= 3"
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
#let calT = $cal(T)$
#let MOD = $upright("MOD")$
#let XOR = $upright("XOR")$
#let RM = $upright("RM")$
#let TC0 = $sans("TC")^0$
#let clP = $sans("P")$
#let TV = $op("TV")$
#let wt = $op("wt")$
#let deg = $op("deg")$
#let tr = $op("Tr")$
#let rank = $op("rank")$
#let leaves = $op("leaves")$
#let unif = $op("Unif")$
#let Bern = $op("Bern")$
#let langle = $chevron.l$
#let rangle = $chevron.r$

#align(center)[
  #text(size: 13.8pt, weight: "bold", hyphenate: false)[
    Super-Counting Formula Lower Bounds Over the Full Binary Basis $B_2$: \
    Random Outer Functions to $(16\/9) k$ via Kikuchi Graphs, \
    Explicit $TC0$ to $1.5 k$, and Explicit $MOD_m$ for All $m >= 3$
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #v(0.15em)
  #text(size: 9.2pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/full-basis-composition")[github.com/dberlin/random-agent-research/full-basis-composition]]
]

#v(0.45em)

*Abstract.* Let $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ ($N := 2^u$) be independent uniform random Boolean functions on disjoint $u$-bit blocks $x^((1)), dots, x^((k)) in {0, 1}^u$, and let $F_R (x) := h(R_1 (x^((1))), dots, R_k (x^((k))))$ be their composition with an outer Boolean function $h : {0, 1}^k -> {0, 1}$. Over the full binary basis $B_2$ of all $16$ two-input gates, Shannon counting yields a baseline leaf-size lower bound of $(k - o(1)) 2^u \/ log_2 (2 k u)$, which is tight for $h = XOR_k$ by Lupanov's construction. We establish super-counting $B_2$-formula lower bounds exceeding this baseline for random outer functions—breaking past the $1.5 k$ single 1-separator ceiling to $(16\/9 - tau) k$—as well as for an explicit $TC0 subset.eq clP$ family reaching the full $1.5 k$ ceiling and explicit $MOD_m$ predicates for all $m >= 3$, together with three sharp barriers delineating the limits of the methods:
(1) *Random outer functions to the $1.5 k$ 1-separator limit (Theorem 1):* for every $tau in (0, 1\/2)$, there exist $k_0 (tau)$ and $u_0 (tau)$ (independent of $k$) such that for every $k >= k_0 (tau)$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy: for all $u >= u_0 (tau)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k$ satisfy $L_(B_2)(h(R)) > (3\/2 - tau) k dot 2^u \/ log_2 (2 k u)$. The proof combines a 1-separator bipartite reduction, Fannes–Audenaert continuity and McDiarmid concentration over an $N$-independent net, two-stage dyadic degree bucketing, spectral walk lower bounds via $tr((A^T A)^ell)$, and greedy walk counting.
(2) *Breaking the $1.5 k$ ceiling: random outer functions to $(16\/9 - tau) k$ (Theorem 2):* under the same quantifiers (with $u_0 (tau)$ independent of $k$), a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy $L_(B_2)(h(R)) > (16\/9 - tau) k dot 2^u \/ log_2 (2 k u) approx (1.7778 - tau) k dot 2^u \/ log_2 (2 k u)$ for a $1 - o_u (1)$ fraction of $R$. The proof combines an asymmetric adaptive 2-separator ($t_0 = 2\/3$, $t_1 = 4\/9$) into four exhaustive formula types, uniform-in-$N$ Biased Key and Biased Pair Key Lemmas, a balanced 3-part level-1 Kikuchi-graph walk-counting lemma killing all pure 3-way XOR hypergraphs up to $(2 - tau) k$, and per-vertex signed Cauchy–Schwarz (augmented by a binary subtree split in the Type 2A nonlinear AND branch).
(3) *Explicit $h_d in TC0 subset.eq clP$ reaching the $1.5 k$ ceiling (Theorem 3 & Corollary 3.1):* for every $tau in (0, 1\/2)$, setting $ell := ceil(3\/tau)$ and $d := floor(log_2 ell) + 1$, the explicit $O(k log k)$-time Boolean function $h_d (z) := sum_(b=1)^n binom(sum_(i=1)^k (v_i)_b z_i, d) mod 2 in TC0 subset.eq clP$ satisfies $L_(B_2)(h_d (R)) > (3\/2 - tau) k dot 2^u \/ log_2 (2 k u)$ for all $k >= k_0 (tau)$, $u >= u_0 (tau)$ (independent of $k$), and a $1 - o_u (1)$ fraction of $R$. Moreover, for each fixed $d >= 2$, taking $ell = 2^d - 1$ gives $L_(B_2)(h_d (R)) > (3(2^d - 1)\/(2^(d+1) - 1) - tau) k dot 2^u \/ log_2 (2 k u)$ (e.g., $(9\/7 - tau) k$ for the single quadratic function $h_2$, and $(7\/5 - tau) k$ for $h_3$). The proof combines Weyl differencing with full-rank linear anti-concentration over $F2$, per-coordinate subspace stabilization on $F2^(2 r)$, and a Reed–Muller dual-distance pairing lemma ($RM(d, m)^perp = RM(m - d - 1, m)$ has minimum weight $2^(d+1)$).
(4) *Explicit $MOD_m$ for every $m >= 3$ (Theorem 4):* for every integer $m >= 3$, there exist constants $k_0 (m)$ (a large absolute constant, roughly $10^8$ at $m = 3$) and $u_0 (m)$ (independent of $k$) such that for all $k >= k_0 (m)$ and all $u >= u_0 (m)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k$ satisfy $L_(B_2)(MOD_m (R)) > 1.037 k dot 2^u \/ log_2 (2 k u)$. The proof is purely algebraic and computer-free: Kővári–Sós–Turán extracts dense 4-cycles, Fourier stabilization on $ZZ_m^4$ isolates a subgroup $W <= ZZ_m^4$ with a coset $c + W subset.eq B_m$, a short algebraic classification forces $W$ to be a two-pair diagonal subgroup (or have no 4-point Boolean coset), and a 2-pair entropy bound contradicts the 4-cycle count.
(5) *Sharp barriers (Theorem 5):* we prove (a) an exact orthogonal-tuple entropy wall capping single-XOR / 2-regular hypergraph bounds for $MOD_3$ (and all symmetric outer functions) strictly below $1.5 k$, (b) the $1.5 k$ method limit of any single 1-separator bipartite reduction (which Theorem 2 overcomes via adaptive 2-separators and Kikuchi graphs), and (c) a first-moment Moore obstruction at $2 k$ in the random $r$-partite $r$-uniform hypergraph model.

= Introduction, model, and main results

For integers $k >= 2$ and $u >= 1$ (with $N := 2^u$), let $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ be independent uniform random Boolean functions acting on disjoint $u$-bit input blocks $x^((1)), dots, x^((k)) in {0, 1}^u$ (which we identify with $[N] := {1, dots, N}$). Given an outer Boolean function $h : {0, 1}^k -> {0, 1}$, define the composed function $F_R : [N]^k -> {0, 1}$ by
$ F_R (x) := h(R_1 (x^((1))), dots, R_k (x^((k)))). $
We study the formula complexity $L_(B_2)(F_R)$ over the *full binary basis* $B_2$ consisting of all $16$ binary Boolean connectives, measured by *leaf-size* $L(Phi)$ (the number of literal or constant leaves in the binary formula tree $Phi$).

*Shannon counting vs. full-basis composition.* Because the tuple $R = (R_1, dots, R_k)$ carries $k N = k 2^u$ bits of entropy and the number of $B_2$-formulas of leaf-size $L$ over $k u$ variables is at most $(O(k u))^L = 2^((1 + o_u (1)) L log_2 (2 k u))$, Shannon's counting argument yields only the baseline lower bound
$ L_(B_2)(F_R) >= (1 - o_u (1)) k dot (2^u) / (log_2 (2 k u)) $
for any outer function $h$ that makes $R |-> F_R$ almost injective. Over the De Morgan basis $U_2 = {and, or, not}$, the parity outer function $h = XOR_k$ already exhibits quadratic super-counting complexity $Theta(k^2 dot 2^u \/ log_2 u)$. Over the full binary basis $B_2$, however, $XOR_k$ has leaf-size $k$, so Lupanov's upper bound \[1\] for each $R_i$ gives
$ L_(B_2)(XOR_k (R_1, dots, R_k)) <= (k + o_u (1)) (2^u) / (log_2 u), $
matching the Shannon counting baseline. Achieving *super-counting* lower bounds over $B_2$—beating $k dot 2^u \/ log_2 (2 k u)$ by a constant multiplicative factor—therefore requires exploiting non-linearity of the outer function $h$ against arbitrary $B_2$-gates, where standard De Morgan tools (such as Khrapchenko's bound or approximate-degree/shrinkage arguments tuned to $U_2$) do not apply.

In this paper we establish super-counting $B_2$-formula lower bounds for uniformly random outer functions $h$ first up to $(3\/2 - tau) k$ (matching the $1.5 k$ method limit of single 1-separator reductions) and then *beyond* $1.5 k$ up to $(16\/9 - tau) k approx (1.7778 - tau) k$ via asymmetric adaptive 2-separators and balanced level-1 Kikuchi graphs; for an explicit $O(k log k)$-time outer family $h_d in TC0 subset.eq clP$ matching the full $(3\/2 - tau) k$ 1-separator ceiling (with fixed-degree $h_d$ already reaching $(3(2^d - 1)\/(2^(d+1) - 1) - tau) k$); and for the explicit modular predicate
$ MOD_m (z_1, dots, z_k) := bold(1)[sum_(i=1)^k z_i equiv 0 (mod m)] $
for every integer $m >= 3$, together with three structural barriers that pinpoint where single 1-separator and hypergraph-even-cover techniques stop.

== Summary of main results

Table 1 summarizes our five main theorems, highlighting the quantifier separation between the random-outer results (Theorems 1 and 2) and the explicit results (Theorems 3 and 4), as well as the exact scope of each barrier in Theorem 5.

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
  [Theorem 2], [Random $h : {0, 1}^k -> {0, 1}$; $forall tau > 0, exists k_0 (tau), forall k >= k_0 (tau)$, $1 - o_k (1)$ of $h$], [$L_(B_2)(h(R)) > (16\/9 - tau) k dot 2^u \/ log_2 (2 k u)$ for $1 - o_u (1)$ of $R$], [$u >= u_0 (tau)$ independent of $k$; $t_0 = 2\/3$, $t_1 = 4\/9$, $Delta = tau\/2$], [Asymmetric 2-separator + Biased Key/Pair + balanced 3-part Kikuchi + signed C–S],
  [Theorem 3 & Cor. 3.1], [Explicit $h_d in TC0 subset.eq clP$; $forall tau > 0, forall k >= k_0 (tau)$ (or fixed $d >= 2$)], [$L_(B_2)(h_d (R)) > (3\/2 - tau) k dot 2^u \/ log_2 (2 k u)$ (fixed $d$: $(3(2^d - 1))\/(2^(d + 1) - 1) - tau$)], [$ell = ceil(3\/tau)$, $d = floor(log_2 ell) + 1$; $u >= u_0 (tau)$ indep. of $k$], [1-separator + Weyl differencing + $F2^(2 r)$ stabilization + Reed–Muller dual distance],
  [Theorem 4], [Explicit $MOD_m$ ($forall m >= 3$); $exists k_0 (m)$, $forall k >= k_0 (m)$], [$L_(B_2)(MOD_m (R)) > 1.037 k dot 2^u \/ log_2 (2 k u)$ for $1 - o_u (1)$ of $R$], [$k_0 (m)$ large ($tilde 10^8$ at $m = 3$); $u >= u_0 (m)$ indep. of $k$], [1-separator + KST 4-cycles + $ZZ_m^4$ subgroup stabilization + algebraic classification],
  [Theorem 5(a)], [$MOD_3$ (and all symmetric $h$); fixed $ell >= 2$, $2^(ell + 1) | k$], [Orthogonal-tuple entropy wall: $2^((ell\/2 - o(1)) k N)$ XOR-cancelling $2 ell$-tuples], [All $binom(2 ell, 2)$ pairwise distances $= k N \/ 2$], [Fixed-half balanced orientations + free-half uniform joint type],
  [Theorem 5(b)], [All outer $h$ (single 1-separator reduction)], [Abstract cardinality limit at $lambda = 1.5$ (overcome by Theorem 2)], [Limiting $1\/3$–$2\/3$ split permits $alpha_2 = 1.0$], [Cardinality bounds permit $|calC| = |E|$ and a forest of stars (no cycles forced)],
  [Theorem 5(c)], [Random $r$-partite $r$-uniform hypergraph $H$], [First-moment Moore limit at $lambda = 2$ for fixed even-cover patterns $F$], [$|V_i| = 2^(alpha_i k N)$, $sum alpha_i = lambda > 2$], [Double counting $e >= 2 n_i$ gives $EE[\# F] <= 2^(e(1 - lambda\/2) k N) -> 0$],
)
#v(0.15em)
#text(size: 8.2pt)[*Table 1:* Summary of super-counting $B_2$-formula lower bounds and structural barriers proved in this paper.]
]
]

*Theorem 1 (Random Outer Functions Approaching the $1.5 k$ 1-Separator Limit).* _For every $tau in (0, 1\/2)$, there exist $k_0 (tau) in NN$ and $u_0 (tau) in NN$ (with $u_0 (tau)$ independent of $k$) such that for every $k >= k_0 (tau)$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy the following: for all $u >= u_0 (tau)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ (specifically, at least $1 - 2^(-c(tau) k 2^u)$ when $k <= 2^(2^(u - 1))$ and at least $1 - e^(-Omega(k))$ when $k > 2^(2^(u - 1))$) satisfy_
$ L_(B_2)(h(R_1 (x^((1))), dots, R_k (x^((k))))) > (3 / 2 - tau) k dot (2^u) / (log_2 (2 k u)). $

*Theorem 2 (Breaking the $1.5 k$ Ceiling: Random Outer Functions to $(16\/9 - tau) k$).* _For every $tau in (0, 1\/2)$, there exist $k_0 (tau) in NN$ and $u_0 (tau) in NN$ (with $u_0 (tau)$ independent of $k$) such that for every $k >= k_0 (tau)$, a $1 - o_k (1)$ fraction of outer functions $h : {0, 1}^k -> {0, 1}$ satisfy the following: for all $u >= u_0 (tau)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ (specifically, at least $1 - 2^(-c(tau) k 2^u)$ when $k <= 2^(2^(u - 1))$ and at least $1 - e^(-Omega(k))$ when $k > 2^(2^(u - 1))$) satisfy_
$ L_(B_2)(h(R_1 (x^((1))), dots, R_k (x^((k))))) > (16 / 9 - tau) k dot (2^u) / (log_2 (2 k u)) approx (1.7778 - tau) k dot (2^u) / (log_2 (2 k u)). $

*Remark 1.1 (Bypassing the $1.5 k$ 1-separator limit and remaining open regime).* Theorem 1 establishes the clean 1-separator foundation and is invoked directly inside the proof of Theorem 2 (for both the balanced Type 0 branch and the 3-way codegree fallback). Theorem 2 then breaks past the $1.5 k$ single 1-separator ceiling (Theorem 5(b)) by combining an asymmetric adaptive 2-separator with balanced level-1 Kikuchi-graph walk counting (which kills all pure 3-way XOR hypergraphs up to $(2 - tau) k$). Determining whether random outer $h$ have $B_2$-formula complexity $(2 + Omega(1)) k dot 2^u \/ log_2 (2 k u)$—or even $omega(k dot 2^u \/ log_2 (2 k u))$—remains open and faces the random hypergraph Moore first-moment barrier at $2 k$ (Theorem 5(c)).

*Theorem 3 (Explicit $h_d in TC0 subset.eq clP$ Reaching the $1.5 k$ 1-Separator Ceiling).* _For every $tau in (0, 1\/2)$, setting $ell := ceil(3\/tau)$ and $d := floor(log_2 ell) + 1$, there exist constants $k_0 (tau), u_0 (tau) in NN$ (with $u_0 (tau)$ independent of $k$) such that for every $k >= k_0 (tau)$ and every $u >= u_0 (tau)$, the explicit $O(k log k)$-time Boolean function $h_d : {0, 1}^k -> {0, 1}$ in $TC0 subset.eq clP$ defined in Section 5 satisfies: a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ (specifically, at least $1 - 2^(-c(tau) k 2^u)$ when $k <= 2^(2^(u - 1))$ and at least $1 - e^(-Omega_tau (k))$ when $k > 2^(2^(u - 1))$) satisfy_
$ L_(B_2)(h_d (R_1 (x^((1))), dots, R_k (x^((k))))) > (3 / 2 - tau) k dot (2^u) / (log_2 (2 k u)). $

*Corollary 3.1 (Fixed-Degree Explicit Functions $h_d$).* _For every fixed integer $d >= 2$ (independent of $tau$), setting $ell := 2^d - 1$, for every $tau in (0, 1\/2)$ there exist $k_0 (d, tau), u_0 (d, tau) in NN$ (with $u_0$ independent of $k$) such that for all $k >= k_0 (d, tau)$ and all $u >= u_0 (d, tau)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k$ satisfy_
$ L_(B_2)(h_d (R_1 (x^((1))), dots, R_k (x^((k))))) > ((3 ell) / (2 ell + 1) - tau) k dot (2^u) / (log_2 (2 k u)) = ((3(2^d - 1)) / (2^(d + 1) - 1) - tau) k dot (2^u) / (log_2 (2 k u)). $
_In particular, the single quadratic function $h_2$ reaches $(9\/7 - tau) k approx (1.2857 - tau) k$, and the single cubic function $h_3$ reaches $(7\/5 - tau) k = (1.4 - tau) k$._

*Theorem 4 (Explicit $MOD_m$ for Every $m >= 3$, Purely Algebraic).* _For every integer $m >= 3$, there exist constants $k_0 (m) in NN$ and $u_0 (m) in NN$ (with $u_0 (m)$ independent of $k$) such that for all $k >= k_0 (m)$ and all $u >= u_0 (m)$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ (specifically, at least $1 - 2^(-10^(-5) k 2^u)$ when $k <= 2^(2^(u - 1))$ and at least $1 - e^(-Omega(k))$ when $k > 2^(2^(u - 1))$) satisfy_
$ L_(B_2)(MOD_m (R_1 (x^((1))), dots, R_k (x^((k))))) > 1.037 k dot (2^u) / (log_2 (2 k u)). $
_Here $k_0 (m)$ is an explicit large absolute constant (roughly $10^8$ at $m = 3$, arising from the Cayley-diameter subgroup-stabilization tower on $ZZ_m^4$)._

*Theorem 5 (Sharp Structural Barriers).*
1. _(Orthogonal-tuple entropy wall for $MOD_3$ and symmetric $h$): For every fixed integer $ell >= 2$, every $k$ divisible by $2^(ell + 1)$, and every $u >= ell$ ($N = 2^u$), there exists a family of at least $2^((ell\/2) k N) \/ (k N \/ 2 + 1)^(2^ell) = 2^((ell\/2 - o_N (1)) k N)$ distinct $2 ell$-tuples $(R^((1)), dots, R^((2 ell))) in ({0, 1}^(k N))^(2 ell)$ such that:_
   - _for every $j in {1, dots, ell}$, $sum_(i=1)^k R_i^((2 j - 1))(x_i) = sum_(i=1)^k R_i^((2 j))(x_i)$ identically on $[N]^k$, so $plus.o.big_(t=1)^(2 ell) F_(R^((t)))(x) equiv 0$ for $MOD_3$ (and indeed for every symmetric outer function $h$); and_
   - _all $binom(2 ell, 2)$ pairwise Hamming distances satisfy $d_H (R^((t)), R^((t'))) = (1\/2) k N$ identically._
   _Consequently, comparing $2^((ell\/2) k N)$ against the spectral/cycle count $2^(ell (2 - lambda) k N)$ caps any pure single-XOR / 2-regular even-cover counting argument for $MOD_3$ strictly below $lambda = 1.5$._
2. _(1-separator $1.5 k$ abstract graph cardinality obstruction): At $lambda = 1.5$, the upper bounds of a single $1\/3$–$2\/3$ 1-separator split ($|calC| <= 2^((alpha_2 + o_u (1)) k N)$, $|calP| <= 2^((alpha_1 + o_u (1)) k N)$ with $alpha_1 + alpha_2 = lambda$ and $max(alpha_1, alpha_2) <= (2\/3) lambda$) permit a bipartite graph $G = (calC, calP, E)$ with $|calC| = |E| = 2^(k N)$ (at the limiting exponent $alpha_2 = 1.0$, up to strict split endpoints and $o_u (1)$ factors), which can be a forest of stars containing zero cycles of any length. Thus cardinality bounds from a single 1-separator alone cannot force a cycle at $lambda >= 1.5$ (note that this is an abstract graph cardinality obstruction rather than a claim that an upper bound on $|calC|$ implies equality or a realizable memorizing formula)._
3. _(Random hypergraph Moore first-moment limit at $2 k$): Let $H = (V_1, dots, V_r, E)$ be a random $r$-partite $r$-uniform hypergraph with part sizes $|V_i| = 2^(alpha_i k N)$ ($sum_(i=1)^r alpha_i = lambda$) and $|E| = 2^(k N)$ i.i.d. uniform edges from $V_1 times dots times V_r$. For any fixed $r$-partite $r$-uniform pattern $F$ with $e$ edges and $n_i$ vertices in part $i$ in which every vertex has degree $>= 2$, the expected number of copies of $F$ in $H$ satisfies_
   $ EE[\# F "in" H] <= 2^(e(1 - lambda\/2) k N) -> 0 $
   _for every $lambda > 2$. (This is a first-moment obstruction in the random hypergraph model, not a claim that every worst-case hypergraph at density $lambda > 2$ forbids a small even cover.)_

= Preliminaries: 1-separators, entropy continuity, and dyadic bucketing

We collect three self-contained lemmas used in the proofs of Theorems 1, 2, 3, and 4. Throughout, $H(p) := -sum_z p(z) log_2 p(z)$ denotes Shannon entropy in bits, $H_2 (p) := -p log_2 p - (1 - p) log_2 (1 - p)$ denotes binary entropy (with $H_2 (0) = H_2 (1) = 0$), and $TV(p, q) := (1\/2) sum_z |p(z) - q(z)|$ denotes total variation distance. For $x in [N]^k$, we write $mu(A) := |A| \/ N^k$ for the uniform measure on $[N]^k$.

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

= Breaking the $1.5 k$ ceiling: random outer functions to $(16\/9 - tau) k$ (Proof of Theorem 2)

Fix $tau in (0, 1\/2)$; replacing $tau$ by $min(tau, 1\/10)$ only strengthens the lower bound, so without loss of generality $tau in (0, 1\/10]$. Write $N := 2^u$ and $M := k N$. To ensure that all constants and uniform-in-$N$ nets are non-circular, we fix the parameters in the following explicit dependency order:
$ tau &-> lambda := 16 / 9 - tau, quad Delta := tau / 2, quad delta_1 := tau / 10, quad ell := ceil(4 / Delta), quad delta_0 := Delta / 10, quad ell_"2way" := ceil(3 / delta_0) \
  &-> epsilon_2 := 1 / (1000 ell_"2way"), quad epsilon_A := epsilon_2 / 2, quad delta_2 := epsilon_2^2 / 4, quad epsilon_1 := delta_2 / 10 \
  &-> delta_3 := ((0.49 epsilon_A)^2) / 4, quad delta_4 := epsilon_2^2 / 16, quad gamma := Delta / 20, quad c := 10^(-7) min(delta_1, Delta \/ (10 ell_"2way")) \
  &-> m " (integer parameter for the Biased Key and Biased Pair Key Lemmas below)" \
  &-> D := ln((100 m) / (eta_min delta_min)), quad D_(2 ell) := 4 ell D \
  &-> "uniform-in-" N " nets " calN -> k_0 (tau) -> u_0 (tau), $
where $delta_min := min(delta_2, delta_3, delta_4, epsilon_A)$ and $eta_min := min(epsilon_2 \/ 8, 0.01, 0.245, 0.4, delta_3 \/ 2, delta_4 \/ 2)$ are the smallest domain measure and smallest bias invoked in Lemmas 4.2–4.3 (all depending solely on $tau$). Notice in particular that $D >= ln(4 ell)$, so the pairing radius of Lemma 3.2 at $2 r <= 4 ell$ satisfies $ln(2(4 ell - 1)!!) <= 4 ell ln(4 ell) <= 4 ell D = D_(2 ell)$.

== Step 1: Case 0 and asymmetric adaptive 2-separator decomposition (4 exhaustive types)

*Case 0 ($k > 2^(N\/2)$).* Identical to Section 3.1: here $L := floor(lambda k N \/ log_2 (2 k u)) < 2 lambda k < 4 k$, whereas for every $h$ with all coordinates essential ($1 - o_k (1)$ of $h$) and $u >= 5$, with probability $1 - e^(-Omega(k))$ at least $0.99 k$ blocks depend on all $u$ variables, forcing $L_(B_2)(F_R) >= 0.99 k u > 4 k > L$.

*Case 1 ($k_0 (tau) <= k <= 2^(N\/2)$).* Restrict to balanced tuples $R$ and keep one representative $R$ per distinct $F_R$ (as in Section 3.2.1, leaving $>= 2^((1 - c - o_u (1)) M)$ distinct balanced tuples $R$ with pairwise distinct $F_R$ for any $h$ in the $1 - o_k (1)$ subcube-sensitive family). Let $L := floor(lambda k N \/ log_2 (2 k u))$ be the true floored target leaf-size, define the *effective density*
$ lambda_"eff" := (L log_2 (2 k u)) / (k N) <= lambda = 16 / 9 - tau, $
and for any formula piece $X$ of leaf-size $L(X)$, write $alpha(X) := L(X) log_2 (2 k u) \/ (k N)$ for its normalized size.

*Lemma 4.1 (Asymmetric Adaptive 2-Separator into 4 Exhaustive Types).* _Every $B_2$-formula $Phi$ of leaf-size $L$ (with $lambda_"eff" <= 16\/9 - tau$ and $L >= 6$) over $k u$ variables falls into at least one of the following four types:_
1. _*Type 0 (Balanced 1-Separator):* $Phi = C[Psi]$ with $alpha(C) + alpha(Psi) = lambda_"eff"$ and $max(alpha(C), alpha(Psi)) <= 1 - delta_1$._
2. _*Type 2A (Fork from large $Psi$):* $Phi = C[g(Psi_1, Psi_2)]$ where $C[square]$ is a 1-hole $B_2$-context and $g in B_2$ is a single binary gate, with $alpha_0 + alpha_1 + alpha_2 = lambda_"eff"$ ($alpha_0 = alpha(C)$, $alpha_i = alpha(Psi_i)$), $alpha_1, alpha_2 <= 2\/3$, and $alpha_0 < lambda_"eff" - 1 + delta_1 <= 7\/9 - tau + delta_1$._
3. _*Type 1 (Chain from large $C$):* $Phi = C_1 [T[Psi]]$ where $C_1, T$ are 1-hole $B_2$-contexts, with $alpha_1 + alpha_2 + alpha_3 = lambda_"eff"$ ($alpha_1 = alpha(C_1)$, $alpha_2 = alpha(T)$, $alpha_3 = alpha(Psi)$), $alpha_2 in (4\/9, 8\/9]$, $alpha_1 in (1\/9 - delta_1, 2\/3 - tau)$, $alpha(C) := alpha_1 + alpha_2 in (1 - delta_1, 10\/9 - tau)$, and $alpha_3 in (2\/3, 7\/9 - tau + delta_1)$._
4. _*Type 2B (Fork from large $C$):* $Phi = C_0 [Psi, T]$ where $C_0 [square_1, square_2]$ is a 2-hole $B_2$-context, with $alpha_0 + alpha_1 + alpha_2 = lambda_"eff"$ ($alpha_0 = alpha(C_0)$, $alpha_1 = alpha(Psi)$, $alpha_2 = alpha(T)$), $alpha_0 in (1\/9 - delta_1, 2\/3 - tau)$, $alpha_1 in (2\/3, 7\/9 - tau + delta_1)$, $alpha_2 in (4\/9, 8\/9]$, and $alpha(C) := alpha_0 + alpha_2 in (1 - delta_1, 10\/9 - tau)$._

_Moreover, the number of 2-hole $B_2$-contexts of non-hole leaf-size $ell_0$ is at most $(ell_0 + 2)^2 dot 64 dot (128 k u)^(ell_0) = 2^((1 + o_u (1)) ell_0 log_2 (2 k u))$, and for every non-Type-0 decomposition (Types 1, 2A, 2B), all individual pieces satisfy $alpha_i <= 8\/9 < 1 - Delta$, the sum of the three piece sizes satisfies $lambda_"eff" <= 16\/9 - tau < 2 - Delta$, and all required pair/triple bounds hold with explicit slack:_
- _*Type 2A:* $3 alpha_0 + 4 alpha_j < 5 - 3 tau + 3 delta_1 < 5 - 3 Delta - 10 gamma$ for both $j in {1, 2}$;_
- _*Type 1:* $alpha_1 + 2 alpha_2 = alpha(C) + alpha_2 < (10\/9 - tau) + 8\/9 = 2 - tau < 2 - Delta$;_
- _*Type 2B:* $2 alpha_0 + alpha_1 = lambda_"eff" + alpha(C) - 2 alpha_2 < 2 - 2 tau < 2 - Delta$ and $2 alpha_0 + alpha_2 = 2 alpha(C) - alpha_2 < 16\/9 - 2 tau < 2 - Delta$._

*Proof.* If $lambda_"eff" <= 1 - delta_1$, then splitting at the root gives Type 0 directly. Otherwise $lambda_"eff" > 1 - delta_1 > 2\/3$, so we may choose a minimal subtree $Psi$ of $Phi$ with $alpha(Psi) > t_0 := 2\/3$. By minimality, its two children $Psi_1, Psi_2$ each satisfy $alpha(Psi_1), alpha(Psi_2) <= 2\/3$, so $alpha(Psi) = alpha(Psi_1) + alpha(Psi_2) in (2\/3, 4\/3]$ and $alpha(C) = lambda_"eff" - alpha(Psi) < 16\/9 - tau - 2\/3 = 10\/9 - tau$.
- If $max(alpha(C), alpha(Psi)) <= 1 - delta_1$, we have *Type 0*.
- If $alpha(Psi) > 1 - delta_1$, then writing $Psi = g(Psi_1, Psi_2)$ at the root gate $g in B_2$ of $Psi$ yields *Type 2A* with $alpha_1, alpha_2 <= 2\/3$ and $alpha_0 := alpha(C) = lambda_"eff" - alpha(Psi) < lambda_"eff" - 1 + delta_1 <= 7\/9 - tau + delta_1$.
- If $alpha(C) > 1 - delta_1$, then $alpha(C) in (1 - delta_1, 10\/9 - tau)$ and $alpha(Psi) = lambda_"eff" - alpha(C) in (2\/3, 7\/9 - tau + delta_1)$. Since $alpha(C) > 1 - delta_1 > 4\/9$, choose a minimal subtree $T$ of $C$ with $alpha(T) > t_1 := 4\/9$ (assigning weight $0$ to the placeholder leaf $square$). By minimality, the two children of $T$ each have normalized non-hole size $<= 4\/9$, so $alpha(T) in (4\/9, 8\/9]$ and $alpha(C without T) = alpha(C) - alpha(T) in (1\/9 - delta_1, 2\/3 - tau)$. If $square in T$, then $Phi = (C without T)[T[Psi]]$ is *Type 1* with $C_1 := C without T$. If $square in.not T$, then replacing $T$ by a second hole $square_2$ turns $C without T$ into a 2-hole context $C_0 [square_1, square_2]$ with $Phi = C_0 [Psi, T]$, which is *Type 2B*.

For the counting bound, a 2-hole context of non-hole leaf-size $ell_0$ is a full binary tree with $ell_0 + 2$ leaves ($<= 4^(ell_0 + 2)$ shapes, $<= 16^(ell_0 + 1)$ gate labels, $<= (ell_0 + 2)^2$ ordered hole placements, and $<= (2 k u)^(ell_0)$ literal/constant labels), giving $<= (ell_0 + 2)^2 dot 64 dot (128 k u)^(ell_0) = 2^((1 + o_u (1)) ell_0 log_2 (2 k u))$.

Finally, since $tau in (0, 1\/10]$, $Delta = tau\/2$, $delta_1 = tau\/10$, and $gamma = tau\/40$, every individual piece in Types 1, 2A, 2B has size $<= 8\/9 < 1 - Delta$, and the pair/triple bounds follow directly from the intervals above:
- *Type 2A:* $3 alpha_0 + 4 alpha_j < 3(7\/9 - tau + delta_1) + 4(2\/3) = 5 - 2.7 tau < 5 - 1.75 tau = 5 - 3 Delta - 10 gamma$.
- *Type 1:* $alpha_1 + 2 alpha_2 = alpha(C) + alpha_2 < (10\/9 - tau) + 8\/9 = 2 - tau < 2 - Delta$.
- *Type 2B:* $2 alpha_0 + alpha_1 = (alpha_0 + alpha_1 + alpha_2) + (alpha_0 + alpha_2) - 2 alpha_2 = lambda_"eff" + alpha(C) - 2 alpha_2 < (16\/9 - tau) + (10\/9 - tau) - 8\/9 = 2 - 2 tau < 2 - Delta$, and $2 alpha_0 + alpha_2 = 2 alpha(C) - alpha_2 < 2(10\/9 - tau) - 4\/9 = 16\/9 - 2 tau < 2 - Delta$. #h(1fr) $square$

By pigeonhole over the $4$ types and the at most $L^2 <= M^2$ leaf-size splits, one type and one leaf-size triple accounts for at least $2^((1 - c - o_u (1)) M)$ surviving distinct balanced tuples $R$. *Type 0* has slack $delta_1 = tau\/10$ ($max(alpha(C), alpha(Psi)) <= 1 - delta_1$) and is eliminated immediately by Corollary 3.3(1), whereas the $Delta = tau\/2$ bounds of Lemma 4.1 govern Types 1, 2A, and 2B.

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

== Step 3: Balanced Pure 3-Way XOR Level-1 Kikuchi Lemma (up to $(2 - tau) k$)

*Lemma 4.4 (Balanced Pure 3-Way XOR Level-1 Kikuchi Lemma).* _Fix $h$ in the $1 - o_k (1)$ good family satisfying Step 1, Lemma 3.2 (up to $2 r <= 4 ell$ and $2 r <= 2 ell_"2way"$), and Corollary 3.3(2) (with $delta^* = delta_0$). Then for all $u >= u_0 (tau)$, there is no 3-partite 3-uniform hypergraph $H = (V_1, V_2, V_4, E)$ with:_
- _$|V_i| <= 2^((alpha_i + o_u (1)) M)$ for $i in {1, 2, 4}$, $max(alpha_1, alpha_2, alpha_4) <= 1 - Delta$, and $alpha_1 + alpha_2 + alpha_4 <= 2 - Delta$;_
- _$|E| >= 2^((1 - c - o_u (1)) M)$, with a distinct balanced tuple $R^((e))$ per edge $e = (v_1, v_2, v_4) in E$; and_
- _$F_(R^((e)))(x) = f_1 (v_1, x) plus.o f_2 (v_2, x) plus.o f_4 (v_4, x)$ outside a bad set $D(e) subset.eq [N]^k$ of measure $mu(D(e)) < 2 epsilon_2$._

*Proof.* Suppose for contradiction that such a hypergraph $H$ exists.

*Stage A (3-way codegree bucketing and 2-way fallback).* Bucket the edges $e = (v_1, v_2, v_4) in E$ by the triple of dyadic codegree intervals containing $(deg_H (v_1, v_2), deg_H (v_1, v_4), deg_H (v_2, v_4))$ into $(M + 1)^3$ buckets, and keep the largest bucket $E_1$ ($|E_1| =: 2^(alpha M)$ with $alpha >= 1 - c - o_u (1)$). Let $(d_(1 2), d_(1 4), d_(2 4))$ be the lower endpoints of the three dyadic intervals of $E_1$. If any $d_(i j) >= 2^(delta_0 M)$ (say $d_(1 2) >= 2^(delta_0 M)$), then the set $P_(1 2)$ of pairs $(v_1, v_2)$ appearing in $E_1$ satisfies $|P_(1 2)| <= |E| \/ d_(1 2) <= 2^((1 - delta_0) M)$ while $|V_4| <= 2^((1 - Delta + o_u (1)) M) <= 2^((1 - delta_0 + o_u (1)) M)$. Treating $E_1$ as a simple bipartite graph between $P_(1 2)$ and $V_4$ (preserving the distinct balanced labels $R^((e))$) with $f_(1 2)((v_1, v_2), x) := f_1 (v_1, x) plus.o f_2 (v_2, x)$, the per-edge bad measure satisfies $2 epsilon_2 = 2 \/ (1000 ell_"2way") < epsilon^* \/ 4$ (for $epsilon^* = 1\/(100 ell_"2way")$, so any $2 ell_"2way"$-edge odd cover has total bad measure at most $4 ell_"2way" epsilon_2 = 0.004 < 0.01$), contradicting Corollary 3.3(2).

*Stage B (Balanced Level-1 Kikuchi graph $K = (U_L, U_R, E_K)$).* Hence all three pairwise codegrees in $E_1$ are at most $2 dot 2^(delta_0 M)$. Form all ordered cherries $(e, e') in E_1 times E_1$ sharing their $V_1$-vertex $v_1 in V_1$: by Cauchy–Schwarz over $v_1 in V_1$, there are at least $|E_1|^2 \/ |V_1| >= 2^((2 alpha - alpha_1 - o_u (1)) M)$ such cherries. Delete all *close* cherries with $d_H (R^((e)), R^((e'))) <= D_(2 ell) N$; since each $e in E_1$ has at most $2^((o_k (1) + o_u (1)) M)$ tuples within Hamming distance $D_(2 ell) N$, this removes at most $2^((alpha + o_k (1) + o_u (1)) M) << 2^((2 alpha - alpha_1 - o_u (1)) M)$ cherries (as $alpha - alpha_1 >= Delta - c - o_u (1) > 0$). Now apply the *balanced 3-part Kikuchi projection* sending each surviving cherry $((v_1, v_2, v_4), (v_1, v'_2, v'_4))$ to
$ ((v_2, v'_4), (v'_2, v_4)) in U_L times U_R, quad "where " U_L = U_R := V_2 times V_4. $
Since the image fixes $(v_2, v_4)$ (and $(v'_2, v'_4)$), the shared coordinate $v_1$ has at most $deg_(E_1)(v_2, v_4) <= 2 dot 2^(delta_0 M)$ choices, so each image has multiplicity at most $2 dot 2^(delta_0 M)$. Keeping one representative cherry per image yields a simple bipartite graph $K = (U_L, U_R, E_K)$ with both sides symmetrically bounded by $|U_L|, |U_R| <= 2^((alpha_2 + alpha_4 + o_u (1)) M)$ and $|E_K| >= 2^((2 alpha - alpha_1 - delta_0 - o_u (1)) M)$.

*Stage C (Dyadic bucketing and spectral lower bound).* Applying Lemma 2.3 to $K$ (with $2 M + 1$ dyadic buckets, since $|U_L|, |U_R| <= 2^(2 M)$) produces a subgraph $K'' = (U'_L, U'_R, E_K'')$ with no isolated vertices, $|E_K''| =: 2^(gamma_K M)$ ($gamma_K >= 2 alpha - alpha_1 - delta_0 - o_u (1)$), $|U'_L| =: 2^(beta_L M)$, $|U'_R| =: 2^(beta_R M)$ ($beta_L, beta_R <= min(gamma_K, alpha_2 + alpha_4 + o_u (1))$), and $max(Delta_L (K''), Delta_R (K'')) <= 2(2 M + 1) dot 2^((gamma_K - beta_min) M)$ (where $beta_min := min(beta_L, beta_R)$ and $beta_max := max(beta_L, beta_R)$). Crucially, $alpha_1$ cancels identically in the density gap:
$ gamma_K - beta_max >= (2 alpha - alpha_1 - delta_0) - (alpha_2 + alpha_4) - o_u (1) = 2 alpha - (alpha_1 + alpha_2 + alpha_4) - delta_0 - o_u (1) >= Delta - delta_0 - 2 c - o_u (1) >= 0.8 Delta > 2 delta_0. $
Letting $B$ be the biadjacency matrix of $K''$, the number of closed $2 ell$-walks in $K''$ starting in $U'_L$ satisfies
$ tr((B^T B)^ell) >= (|E_K''|^(2 ell)) / (|U'_L|^ell |U'_R|^ell) = 2^(ell(2 gamma_K - beta_L - beta_R) M). $

*Stage D (Closed $2 ell$-walk upper bound).* Let $W = (k_1, dots, k_(2 ell))$ be any closed $2 ell$-walk in $K''$ starting in $U'_L$, where each edge $k_j = ((v_(1, j), v_(2, j), v_(4, j)), (v_(1, j), v'_(2, j), v'_(4, j)))$ has $U'_L$-endpoint $(v_(2, j), v'_(4, j))$, $U'_R$-endpoint $(v'_(2, j), v_(4, j))$, and carries two $H$-edges $e_j = (v_(1, j), v_(2, j), v_(4, j))$ and $e'_j = (v_(1, j), v'_(2, j), v'_(4, j))$ with $d_H (R^((e_j)), R^((e'_j))) > D_(2 ell) N$. Because $W$ is a closed walk in $K''$, every $u in U'_L$ and every $w in U'_R$ is entered and left equally often:
- every $v_1 in V_1$ appears twice per cherry $k_j$, hence with even total multiplicity;
- the multiset of $V_2$-vertices across all $4 ell$ $H$-edges is the union of the first coordinates of the visited $U'_L$-endpoints (each even) and the first coordinates of the visited $U'_R$-endpoints (each even), hence every $v_2 in V_2$ appears with even total multiplicity;
- symmetrically, the multiset of $V_4$-vertices is the union of the second coordinates of the visited $U'_L$- and $U'_R$-endpoints, hence every $v_4 in V_4$ appears with even total multiplicity.
Cancelling identical pairs of $H$-edges leaves an odd-multiplicity set $E_"odd"(W)$ of size $2 r <= 4 ell$ on which $plus.o.big_(e in E_"odd"(W)) F_(R^((e)))(x) = 0$ outside $union.big_(e in E_"odd"(W)) D(e)$, which has measure $< 4 ell dot 2 epsilon_2 = 8 ell epsilon_2 < 0.002$. By Lemma 3.2 (since $ln(2(4 ell - 1)!!) <= 4 ell D = D_(2 ell)$), the $2 r$ odd slots admit a perfect pairing within Hamming distance $D_(2 ell) N$; because every cherry $k_j in E_K''$ has $d_H (R^((e_j)), R^((e'_j))) > D_(2 ell) N$, *no cherry is self-paired*.

Fix the combinatorial equality and pairing pattern on the $4 ell$ slots ($O_ell (1)$ choices) and traverse $W = (k_1, dots, k_(2 ell))$ in order, immediately revealing the partner of any newly discovered $H$-edge at cost at most $2^((o_k (1) + o_u (1)) M)$:
- *Step 1:* Pick $k_1 in E_K''$ ($2^(gamma_K M)$ choices), revealing both halves and their $2$ partners (distinct since $k_1$ is not self-paired).
- *Step $j >= 2$:* The starting endpoint of $k_j$ in $K''$ is fixed by step $j - 1$. Classify step $j$ by how many of the two halves $e_j, e'_j$ of $k_j$ were already revealed at earlier steps:
  - _Case A (both halves revealed):_ $k_j$ is uniquely fixed ($O(1)$ choices; $0$ new pairs).
  - _Case B (exactly one half revealed):_ Without loss of generality suppose $e_j = (v_1, v_2, v_4)$ is already revealed and $e'_j = (v_1, v'_2, v'_4)$ is unrevealed (the symmetric case is identical). The already-revealed half $e_j$ determines the shared vertex $v_1 in V_1$, while the starting endpoint of $k_j$ in $K''$ (from step $j - 1$) fixes either $(v_2, v'_4) in U'_L$ (giving $v'_4$, so $(v_1, v'_4)$ is fixed) or $(v'_2, v_4) in U'_R$ (giving $v'_2$, so $(v_1, v'_2)$ is fixed). Hence the unrevealed half $e'_j$ has two of its three coordinates fixed, so the 3-way codegree bound of Stage A gives at most $2 dot 2^(delta_0 M)$ choices for $e'_j$ (and thus for $k_j$), revealing $1$ new pair.
  - _Case C (neither half revealed):_ Choosing $k_j$ incident to its fixed starting endpoint takes at most $max(Delta_L (K''), Delta_R (K'')) <= 2(2 M + 1) dot 2^((gamma_K - beta_min) M)$ choices, revealing $2$ new pairs.

Let $n_A, n_B, n_C$ be the counts of Cases A, B, C among steps $2, dots, 2 ell$. Since every one of the $2 ell$ pairs of $H$-edges is revealed once, $2 + n_B + 2 n_C = 2 ell$, i.e., $n_C = ell - 1 - n_B \/ 2$. Because $gamma_K - beta_min >= gamma_K - beta_max >= 0.8 Delta > 2 delta_0$, the upper-bound exponent is
$ gamma_K + n_B delta_0 + n_C (gamma_K - beta_min) + o_k (1) + o_u (1) &= ell gamma_K - (ell - 1) beta_min - (n_B) / 2 (gamma_K - beta_min - 2 delta_0) + o_k (1) + o_u (1) \
  &<= ell gamma_K - (ell - 1) beta_min + o_k (1) + o_u (1). $
Subtracting this from the spectral lower-bound exponent gives
$ ell(2 gamma_K - beta_L - beta_R) &- (ell gamma_K - (ell - 1) beta_min) - o_k (1) - o_u (1) \
  &= ell(gamma_K - beta_max) - beta_min - o_k (1) - o_u (1) \
  &>= 0.8 Delta ell - 2 - o_k (1) - o_u (1) >= 1.2 - o_k (1) - o_u (1) > 1, $
using $ell = ceil(4\/Delta)$ and $beta_min <= 2$. Contradiction. #h(1fr) $square$

== Step 4: Killing Type 1 (Chain), Type 2A (Fork from large $Psi$), and Type 2B (Fork from large $C$)

Fix $h$ in the $1 - o_k (1)$ good family satisfying Step 1, Lemma 3.1, Lemma 3.2, Corollary 3.3, Lemma 4.2, and Lemma 4.3 (for all finitely many parameter tuples determined by $tau$). Every hypergraph below inherits distinct balanced tuples $R^((e))$ per edge, and whenever we project onto a smaller tuple of formula pieces we retain one representative balanced $R^((e))$ per projected image so that distinct balanced labels are preserved throughout.

=== Killing Type 1 (Chain $C_1 [T[Psi]]$)

Let $H = (calC_1, calT, calP, E)$ be the 3-partite hypergraph of Type 1 formulas ($|E| >= 2^((1 - c - o_u (1)) M)$, $|calC_1| <= 2^((alpha_1 + o_u (1)) M)$, $|calT| <= 2^((alpha_2 + o_u (1)) M)$, $|calP| <= 2^((alpha_3 + o_u (1)) M)$). First prune all $C_1 in calC_1$ with $mu(D(C_1)) >= epsilon_1$: by Lemma 3.1 (with $gamma = Delta\/20$), each such $C_1$ has at most $2^((gamma + o_N (1)) M)$ edges, removing at most $|calC_1| dot 2^((gamma + o_N (1)) M) <= 2^((1 - 0.95 Delta + o_u (1)) M) << |E|$ edges. Let $calC'_1$ be the surviving $C_1$'s. Partition $calT$ into $calT^"good" := {T : mu(D(T)) < epsilon_2}$ and $calT^"bad" := {T : mu(D(T)) >= epsilon_2}$, and keep the denser side.

- *$calT^"good"$ case:* For every surviving edge $e = (C_1, T, Psi)$, on $S(C_1) inter S(T)$ (whose complement has measure $< epsilon_1 + epsilon_2 < 2 epsilon_2$), $F_(R^((e)))(x) = s_(C_1)(x) plus.o s_T (x) plus.o Psi(x)$. Since $max(alpha_1, alpha_2, alpha_3) <= 8\/9 < 1 - Delta$ and $alpha_1 + alpha_2 + alpha_3 = lambda_"eff" <= 16\/9 - tau < 2 - Delta$ by Lemma 4.1, Lemma 4.4 yields an immediate contradiction.
- *$calT^"bad"$ case:* For every surviving edge $e = (C_1, T, Psi)$, on $S(C_1) inter D(T)$ (measure $>= epsilon_2 - epsilon_1 > 0.9 epsilon_2$), $F_(R^((e)))(x) = s_(C_1)(x) plus.o T(x; 0)$ is independent of $Psi$. By Lemma 3.1, each pair $(C_1, T)$ carries at most $2^((gamma + o_N (1)) M)$ edges. Projecting to the simple bipartite graph $G_"bad" = (calC'_1, calT^"bad", E_"proj")$ (keeping one representative balanced $R$ per edge) leaves $|E_"proj"| >= 2^((1 - c - gamma - o_u (1)) M)$. Delete all vertices $C_1 in calC'_1$ of degree $< 4\/epsilon_2^2$, removing at most $(4\/epsilon_2^2) |calC'_1| = 2^((alpha_1 + o_u (1)) M) << |E_"proj"|$ edges (since $alpha_1 < 1 - Delta$ and $gamma = Delta\/20$), and let $E_"rem"$ be the remaining edges ($|E_"rem"| =: 2^(alpha' M)$, $alpha' >= 1 - c - gamma - o_u (1)$).

  Apply Cauchy–Schwarz over $x in [N]^k$ *per surviving vertex $C_1$*:
  $ sum_(T, T' tilde C_1) mu(D(T) inter D(T')) = EE_x [(sum_(T tilde C_1) bold(1)[x in D(T)])^2] >= deg(C_1)^2 epsilon_2^2. $
  Subtracting the diagonal ($<= deg(C_1) <= (1\/4) epsilon_2^2 deg(C_1)^2$) leaves total non-diagonal overlap $>= (3\/4) epsilon_2^2 deg(C_1)^2$. Since pairs with overlap $< delta_2 := epsilon_2^2 \/ 4$ contribute $< delta_2 deg(C_1)^2$, at least $(epsilon_2^2 \/ 4) deg(C_1)^2$ ordered non-diagonal cherries $(C_1; T, T')$ satisfy $mu(D(T) inter D(T')) >= delta_2$. Summing over surviving $C_1$ via Cauchy–Schwarz produces at least
  $ (epsilon_2^2) / 4 dot (|E_"rem"|^2) / (|calC'_1|) = 2^((2 alpha' - alpha_1 - o_u (1)) M) $
  heavy cherries $(C_1; T, T')$. On each heavy cherry, $D_"set" := D(T) inter D(T')$ has $mu(D_"set") >= delta_2$, and on $D_"set" inter S(C_1)$ (fraction $>= 1 - epsilon_1 \/ delta_2 = 0.9$ of $D_"set"$) we have $h(R) plus.o h(R') = T(x; 0) plus.o T'(x; 0)$. Close cherries ($d_H (R, R') <= D N$) number at most $|E_"rem"| dot 2^(o_k (1) M) = 2^((alpha' + o_k (1)) M) << 2^((2 alpha' - alpha_1 - o_u (1)) M)$. By Lemma 4.3 (Biased Pair Key Lemma with $delta = delta_2$, $eta = 0.4$), each ordered pair $(T, T')$ accounts for at most $2^(gamma M)$ far cherries ($d_H > D N$), giving at most $|calT^"bad"|^2 dot 2^(gamma M) = 2^((2 alpha_2 + gamma + o_u (1)) M)$ far cherries. Comparing exponents yields $alpha_1 + 2 alpha_2 >= 2 - 2 c - 3 gamma - o_u (1) = 2 - 0.15 Delta - 2 c - o_u (1)$, contradicting $alpha_1 + 2 alpha_2 < 2 - Delta$ from Lemma 4.1.

=== Killing Type 2A (Fork $C[g(Psi_1, Psi_2)]$ from large $Psi$)

Here $Phi_R = C[g(Psi_1, Psi_2)]$ with $alpha_0 < 7\/9 - tau + delta_1$, $alpha_1, alpha_2 <= 2\/3$, and $alpha_0 + alpha_1 + alpha_2 = lambda_"eff" <= 16\/9 - tau < 2 - Delta$. Pigeonhole over the $16$ choices of the root gate $g in B_2$, and prune all $C in calC$ with $mu(D(C)) >= epsilon_1$ via Lemma 3.1 ($alpha_0 < 1 - Delta$). On $S(C)$ (measure $> 1 - epsilon_1$), $F_R (x) = s_C (x) plus.o g(Psi_1 (x), Psi_2 (x))$, where $s_C (x) := C(x; 0)$ is defined globally on $[N]^k$.
- *If $g$ is constant or depends on at most $1$ input:* Killed immediately by Lemma 3.1 or Corollary 3.3(1) (since $alpha_0, alpha_1, alpha_2 < 1 - Delta$).
- *If $g$ is XOR-type:* $F_R (x) = s_C (x) plus.o Psi_1 (x) plus.o Psi_2 (x) plus.o c_g$ outside $D(C)$ (measure $< epsilon_1 < 2 epsilon_2$); killed directly by Lemma 4.4.
- *If $g$ is AND-type*, i.e., $g(z_1, z_2) = ((z_1 plus.o a_1) and (z_2 plus.o a_2)) plus.o c_g$ for constants $a_1, a_2, c_g in {0, 1}$: for each surviving edge $e = (C, Psi_1, Psi_2)$, let $p_(u v) := PP_(x in [N]^k)[Psi_1 (x) plus.o a_1 = u, space Psi_2 (x) plus.o a_2 = v]$. Partition the surviving edges into three subcases and keep the largest:
  - _Subcase A ($|p_(1 1) - 1\/2| >= epsilon_2 \/ 4$):_ Then $PP_(x in [N]^k)[F_R (x) = s_C (x) plus.o c_g]$ differs from $1\/2$ by at least $epsilon_2 \/ 4 - epsilon_1 > epsilon_2 \/ 8$. By Lemma 4.2 (Biased Key Lemma with $epsilon = 1$, $eta = epsilon_2 \/ 8$), each $C$ carries at most $2^(gamma M)$ such edges, totaling $<= |calC| dot 2^(gamma M) <= 2^((1 - 0.95 Delta + o_u (1)) M) << |E|$.
  - _Subcase B1 ($|p_(1 1) - 1\/2| < epsilon_2 \/ 4$ and $p_(0 0) < epsilon_2$):_ Because $(u and v) = u plus.o v plus.o 1$ for all $(u, v) != (0, 0)$, we have $F_R (x) = s_C (x) plus.o Psi_1 (x) plus.o Psi_2 (x) plus.o c'$ outside a bad set of measure $< epsilon_1 + epsilon_2 < 2 epsilon_2$, contradicting Lemma 4.4.
  - _Subcase B2 ($|p_(1 1) - 1\/2| < epsilon_2 \/ 4$ and $p_(0 0) >= epsilon_2$):_ Then $p_(1 0) + p_(0 1) = 1 - p_(1 1) - p_(0 0) <= 1\/2 - (3\/4) epsilon_2$, so $min(p_(1 0), p_(0 1)) <= 1\/4 - (3\/8) epsilon_2$. By symmetry between $Psi_1$ and $Psi_2$, assume at least half of these edges satisfy $p_(1 0) <= 1\/4 - (3\/8) epsilon_2$, giving
    $ PP_(x in [N]^k) [F_R (x) != s_C (x) plus.o Psi_1 (x) plus.o c'] <= 1 / 4 - (3) / 8 epsilon_2 + epsilon_1 <= 1 / 4 - (epsilon_2) / 4 $
    for the fixed constant $c' := a_1 plus.o c_g$.
    - If $min(2 alpha_0 + alpha_1, alpha_0 + 2 alpha_1) < 2 - Delta - 3 gamma$, project $E -> calC times calP_1$ (keeping one representative balanced $R$ per pair; multiplicity $<= 2^(gamma M)$ by Lemma 4.2 with $epsilon = 1$, $eta = 1\/4$) and apply per-vertex signed Cauchy–Schwarz centered at $Psi_1$ (if $2 alpha_0 + alpha_1 < 2 - Delta - 3 gamma$) or at $C$ (if $alpha_0 + 2 alpha_1 < 2 - Delta - 3 gamma$), contradicting Lemma 4.3 exactly as in the $D_"and"$ argument below.
    - Otherwise $alpha_0 + 2 alpha_1 >= 2 - Delta - 3 gamma$. Set $L_"cut" := alpha_0 + 2 alpha_1 - 2 + Delta + 4 gamma >= gamma > 0$ and $R_"cut" := 1 - alpha_0 - Delta - 2 gamma$. By Lemma 4.1, $3 alpha_0 + 4 alpha_1 < 5 - 3 Delta - 10 gamma$, which is equivalent to $2 L_"cut" < R_"cut"$, and $alpha_0 + alpha_1 < 7\/9 + 2\/3 - 0.9 tau = 13\/9 - 0.9 tau < 2 - Delta - 4 gamma$, giving $L_"cut" < alpha_1$. For each surviving $Psi_1$, choose a minimal subtree $Psi'_1$ with $alpha(Psi'_1) > L_"cut"$, writing $Psi_1 = C'[Psi'_1]$ with $alpha(Psi'_1) in (L_"cut", 2 L_"cut"] subset (L_"cut", R_"cut")$ and $alpha(C') = alpha_1 - alpha(Psi'_1)$. Pigeonhole over the at most $L <= M$ leaf-size splits $(L(Psi'_1), L(C'))$ and over whether $mu(D(C')) >= 1\/2$ or $mu(S(C')) > 1\/2$:
      - _If $mu(D(C')) >= 1\/2$:_ On $D(C')$, $F_R (x)$ agrees with $s_C (x) plus.o C'(x; 0) plus.o c'$ with probability at least $1 - (1\/4 - epsilon_2 \/ 4) \/ (1\/2) = 1\/2 + epsilon_2 \/ 2$. Project $E -> calC times calC'$ (retaining one representative balanced $R$ per pair; multiplicity $<= 2^(gamma M)$ by Lemma 4.2 with $epsilon = 1\/2$, $eta = epsilon_2 \/ 2$). Set $chi_((C, C'))(x) := bold(1)[x in D(C')] (-1)^(F_R (x) plus.o s_C (x) plus.o C'(x; 0) plus.o c')$, which has $EE_x [chi_((C, C'))(x)] >= epsilon_2 \/ 2$. Deleting $C in calC$ of degree $< 16 \/ epsilon_2^2$ (removing $<< |E_"proj"|$ edges since $alpha_0 < 1 - Delta$) and applying per-vertex signed Cauchy–Schwarz centered at $C$ (with threshold $delta_4 := epsilon_2^2 \/ 16$) produces $>= 2^((2 alpha' - alpha_0 - o_u (1)) M)$ cherries $(C; C', C'')$ on which $s_C (x)$ cancels, giving $mu(D(C') inter D(C'')) >= delta_4$ and $PP_(x in D(C') inter D(C''))[h(R) plus.o h(R') = C'(x; 0) plus.o C''(x; 0)] >= 1\/2 + delta_4 \/ 2$. Bounding far cherries by $|calC'|^2 dot 2^(gamma M)$ via Lemma 4.3 forces $alpha_0 + 2 alpha(C') + 3 gamma + 2 c >= 2 - o_u (1)$, contradicting $alpha_0 + 2 alpha(C') + 3 gamma + 2 c < alpha_0 + alpha(Psi'_1) + 2 alpha(C') + 3 gamma + 2 c = alpha_0 + 2 alpha_1 - alpha(Psi'_1) + 3 gamma + 2 c < 2 - Delta$.
      - _If $mu(D(C')) < 1\/2$ (so $mu(S(C')) > 1\/2$):_ On $S(C')$, $F_R (x)$ agrees with $(s_C (x) plus.o Psi'_1 (x)) plus.o s_(C')(x) plus.o c'$ with probability at least $1\/2 + epsilon_2 \/ 2$. Project $E -> (calC times calP'_1) times calC'$ (retaining one representative balanced $R$ per pair; multiplicity $<= 2^(gamma M)$ by Lemma 4.2). Applying the identical per-vertex signed Cauchy–Schwarz centered at $u = (C, Psi'_1)$ (noting $alpha(u) = alpha_0 + alpha(Psi'_1) < alpha_0 + R_"cut" = 1 - Delta - 2 gamma < 1 - Delta$) yields a contradiction since $(alpha_0 + alpha(Psi'_1)) + 2 alpha(C') + 3 gamma + 2 c = alpha_0 + 2 alpha_1 - alpha(Psi'_1) + 3 gamma + 2 c < 2 - Delta$.

=== Killing Type 2B (Fork $C_0 [Psi, T]$ from large $C$)

For every 2-hole $B_2$-context $C_0 [square_1, square_2]$, partition $[N]^k$ into five disjoint regions according to the 2-input Boolean function $(z_1, z_2) |-> C_0 (x; z_1, z_2)$:
$ [N]^k = D_"const" (C_0) union.sq D_1 (C_0) union.sq D_2 (C_0) union.sq D_"xor" (C_0) union.sq D_"and" (C_0), $
where $C_0 (x; z_1, z_2)$ is constant on $D_"const"$, depends only on $z_1$ on $D_1$, depends only on $z_2$ on $D_2$, equals $c_(C_0)(x) plus.o z_1 plus.o z_2$ on $D_"xor"$, and equals $c_(C_0)(x) plus.o ((z_1 plus.o a_(1, C_0)(x)) and (z_2 plus.o a_(2, C_0)(x)))$ on $D_"and"$. Recall $epsilon_A := epsilon_2 \/ 2$, and note from Lemma 4.1 that Type 2B satisfies $max(alpha_0, alpha_1, alpha_2) <= 8\/9 < 1 - Delta$, $alpha_0 + alpha_1 + alpha_2 = lambda_"eff" <= 16\/9 - tau < 2 - Delta$, $2 alpha_0 + alpha_1 < 2 - Delta$, and $2 alpha_0 + alpha_2 < 2 - Delta$.

1. *$D_"const"$ ($mu(D_"const"(C_0)) >= epsilon_A$):* Pruned by Lemma 3.1, removing $<= |calC_0| dot 2^((gamma + o_N (1)) M) << |E|$ edges.
2. *$D_1$ or $D_2$ ($mu(D_1 (C_0)) >= epsilon_A$ or $mu(D_2 (C_0)) >= epsilon_A$):* On $D_1 (C_0)$, $F_R (x) = s_(C_0, 1)(x) plus.o Psi(x)$ is independent of $T$. Applying the exact per-vertex cherry argument from the $calT^"bad"$ case above—projecting onto $calC_0 times calP$ (retaining distinct balanced $R$; multiplicity $<= 2^((gamma + o_N (1)) M)$ by Lemma 3.1), deleting $Psi$ of degree $< 4\/epsilon_A^2$, and applying Cauchy–Schwarz per surviving $Psi$—produces $>= 2^((2 alpha' - alpha_1 - o_u (1)) M)$ cherries $(Psi; C_0, C'_0)$ with $mu(D_1 (C_0) inter D_1 (C'_0)) >= epsilon_A^2 \/ 4$ on which $h(R) plus.o h(R') = s_(C_0, 1)(x) plus.o s_(C'_0, 1)(x)$ identically. Lemma 4.3 bounds far cherries by $|calC_0|^2 dot 2^(gamma M) = 2^((2 alpha_0 + gamma + o_u (1)) M)$, contradicting $2 alpha_0 + alpha_1 < 2 - Delta$ (and symmetrically $2 alpha_0 + alpha_2 < 2 - Delta$ for $D_2$).
3. *$D_"xor"$ ($mu(D_"const"), mu(D_1), mu(D_2), mu(D_"and") < epsilon_A$):* Here $mu(D_"xor"(C_0)) > 1 - 4 epsilon_A = 1 - 2 epsilon_2$, so $F_R (x) = c_(C_0)(x) plus.o Psi(x) plus.o T(x)$ outside a bad set of measure $< 2 epsilon_2$. Invoking Lemma 4.4 on $(calC_0, calP, calT)$ yields an immediate contradiction.
4. *$D_"and"$ ($mu(D_"and"(C_0)) >= epsilon_A$ — Per-Vertex Signed Cauchy–Schwarz):* For each surviving edge $e = (C_0, Psi, T)$, let $p_(u v)$ ($u, v in {0, 1}$) be the fraction of $x in D_"and"(C_0)$ where $(Psi(x) plus.o a_(1, C_0)(x), space T(x) plus.o a_(2, C_0)(x)) = (u, v)$.
   - If $|p_(1 1) - 1\/2| >= 0.01$, then $PP_(x in D_"and"(C_0))[h(R(x)) = c_(C_0)(x)] = 1 - p_(1 1)$ has bias $>= 0.01$ away from $1\/2$; by Lemma 4.2, each $C_0$ carries at most $2^(gamma M)$ such edges, totaling $<= |calC_0| dot 2^(gamma M) << |E|$.
   - Otherwise $p_(1 1) in (0.49, 0.51)$, so $p_(1 0) + p_(0 1) <= 1 - p_(1 1) < 0.51$ and hence $min(p_(1 0), p_(0 1)) < 0.255$. By pigeonhole (and symmetry, as both $2 alpha_0 + alpha_1 < 2 - Delta$ and $2 alpha_0 + alpha_2 < 2 - Delta$), assume at least half of the remaining edges satisfy $p_(1 0) < 0.255$. For every such edge, $F_R (x)$ agrees with $Psi(x) plus.o a_(1, C_0)(x) plus.o c_(C_0)(x)$ on a $1 - p_(1 0) > 0.745$ fraction of $D_"and"(C_0)$.
   - Project onto $G_(0 1) = (calC_0^"and", calP, E_(0 1))$ (retaining one representative balanced $R$ per pair): by Lemma 4.2 (with $epsilon = epsilon_A$, $eta = 0.245$), each pair $(C_0, Psi)$ has multiplicity $<= 2^(gamma M)$, giving $|E_(0 1)| >= 2^((1 - c - gamma - o_u (1)) M)$. Delete vertices $Psi in calP$ of degree $< 4 \/ (0.49 epsilon_A)^2$ (removing $<< |E_(0 1)|$ edges), leaving $E_"rem"$ of size $2^(alpha' M)$ ($alpha' >= 1 - c - gamma - o_u (1)$).
   - For each $e = (C_0, Psi) in E_"rem"$, define the signed indicator
     $ chi_e (x) := bold(1)[x in D_"and"(C_0)] (-1)^(h(R^((e))(x)) plus.o Psi(x) plus.o a_(1, C_0)(x) plus.o c_(C_0)(x)) in {-1, 0, 1}, $
     which satisfies $EE_x [chi_e (x)] = mu(D_"and"(C_0))(1 - 2 p_(1 0)) > 0.49 epsilon_A$. Applying Cauchy–Schwarz over $x in [N]^k$ *per surviving vertex $Psi$*,
     $ sum_(C_0, C'_0 tilde Psi) EE_x [chi_((C_0, Psi))(x) chi_((C'_0, Psi))(x)] = EE_x [(sum_(C_0 tilde Psi) chi_((C_0, Psi))(x))^2] >= (0.49 epsilon_A)^2 deg(Psi)^2. $
     Subtracting the diagonal ($<= deg(Psi) <= (1\/4)(0.49 epsilon_A)^2 deg(Psi)^2$) leaves non-diagonal weight $>= (3\/4)(0.49 epsilon_A)^2 deg(Psi)^2$. Setting $w(Psi; C_0, C'_0) := EE_x [chi_((C_0, Psi))(x) chi_((C'_0, Psi))(x)] in [-1, 1]$ and $delta_3 := (0.49 epsilon_A)^2 \/ 4$, at least $delta_3 deg(Psi)^2$ ordered non-diagonal cherries $(Psi; C_0, C'_0)$ satisfy $w(Psi; C_0, C'_0) >= delta_3$. Summing over $Psi$ via Cauchy–Schwarz yields at least $delta_3 |E_"rem"|^2 \/ |calP| = 2^((2 alpha' - alpha_1 - o_u (1)) M)$ such cherries.
   - For every such cherry, $Psi(x)$ cancels identically in $chi_((C_0, Psi))(x) chi_((C'_0, Psi))(x) = bold(1)[x in D_"and"(C_0) inter D_"and"(C'_0)] (-1)^(h(R(x)) plus.o h(R'(x)) plus.o g_(C_0, C'_0)(x))$ (where $g_(C_0, C'_0) := a_(1, C_0) plus.o c_(C_0) plus.o a_(1, C'_0) plus.o c_(C'_0)$ depends only on $(C_0, C'_0)$). Hence $w(Psi; C_0, C'_0) >= delta_3$ simultaneously forces
     $ mu(D_"and"(C_0) inter D_"and"(C'_0)) >= delta_3 quad "and" quad PP_(x in D_"and"(C_0) inter D_"and"(C'_0)) [h(R(x)) plus.o h(R'(x)) = g_(C_0, C'_0)(x)] >= 1 / 2 + (delta_3) / 2. $
     Close cherries ($d_H <= D N$) number at most $2^((alpha' + o_k (1)) M) << 2^((2 alpha' - alpha_1 - o_u (1)) M)$, while far cherries ($d_H > D N$) are bounded by $|calC_0^"and"|^2 dot 2^(gamma M) = 2^((2 alpha_0 + gamma + o_u (1)) M)$ via Lemma 4.3 (with $delta = delta_3$, $eta = delta_3 \/ 2$), contradicting $2 alpha_0 + alpha_1 < 2 - Delta$.

Every branch leads to a contradiction, completing the proof of Theorem 2. #h(1fr) $square$

*Remark 4.1 (Diagnosis of the remaining gap between $(16\/9) k$ and $2 k$).* Lemma 4.4 resolves all pure 3-way XOR hypergraphs all the way to $lambda = 2 - tau$. The exact remaining bottleneck between $(16\/9) k$ and the $2 k$ Moore barrier (Theorem 5(c)) is the *biased 2-way XOR barrier*: when a nonlinear AND-gate forces $F_R (x)$ to agree with a 2-way XOR $U(x) plus.o V(x)$ only with probability $1\/2 + eta$ or $3\/4 + eta$ (rather than $1 - epsilon$), union-bound walk counting fails even for 4-cycles, leaving only per-vertex signed Cauchy–Schwarz (cherries, $ell = 1$), which requires $alpha(U) + alpha(V) < 3\/2$ (and with one binary split of $Psi_1$, $3 alpha_0 + 4 alpha_1 < 5$). Reaching $(2 - tau) k$ over full $B_2$ therefore reduces to establishing a biased 2-way XOR walk lemma for $(1\/2 + eta)$-agreement when $alpha(U) + alpha(V) in [3\/2, 2)$.

= Explicit $h_d in TC0 subset.eq clP$ to the $1.5 k$ ceiling (Proof of Theorem 3 & Corollary 3.1)

== Construction of $h_d in TC0 subset.eq clP$ and linear-algebraic lemmas

Fix an integer $d >= 2$. For every $k >= 10 d$, define
$ n := floor(log_2 (k / d)) >= 3, quad "so " k / (2 d) < 2^n <= k / d " and " 2^n - 1 < k / d. $
For each coordinate $i in {1, dots, k}$, let $v_i in F2^n without {0^n}$ be the $n$-bit binary representation of $((i - 1) mod (2^n - 1)) + 1$, and let $X in F2^(k times n)$ be the matrix whose $i$-th row is $v_i$. Because $k >= 10 d$ and $2^n - 1 in [k \/ (2.5 d), k \/ d)$, every nonzero vector $v in F2^n without {0^n}$ appears with multiplicity
$ m(v) := |{i in [k] : v_i = v}| in [floor(k / (2^n - 1)), ceil(k / (2^n - 1))] subset.eq [d, 3 d]. $
Define the explicit outer function $h_d : {0, 1}^k -> {0, 1}$ by
$ h_d (z) := sum_(b=1)^n binom(sum_(i=1)^k (v_i)_b z_i, d) mod 2 = sum_(1 <= i_1 < dots < i_d <= k) T_(i_1, dots, i_d) z_(i_1) dots.c z_(i_d) mod 2, $
where $T_(i_1, dots, i_d) := sum_(b=1)^n (v_(i_1))_b (v_(i_2))_b dots.c (v_(i_d))_b mod 2$. Since $z_i, (v_i)_b in {0, 1}$, expanding $binom(sum_i (v_i)_b z_i, d)$ for each $b in [n]$ and summing mod $2$ yields the exact multilinear tensor representation above. By Lucas' theorem, $binom(S, d) equiv 1 (mod 2)$ if and only if every $1$-bit in the binary representation of $d$ is also a $1$-bit of $S$; hence $h_d (z)$ is computable in $O(k log k)$ time and constant-depth threshold circuits ($TC0 subset.eq clP$).

Throughout this section, $norm(y)_0 := |{i : y_i != 0}|$ denotes Hamming weight over $F2$.

*Lemma 5.1 (Submatrix $F2$-Rank of $X$).* _Let $U subset.eq [k]$ satisfy $|U| >= delta k$ for some $delta in (0, 1]$. Then $rank_(F2)(X_U) >= n - log_2 (3\/delta)$. Consequently, for any $d$ subsets $U_1, dots, U_d subset.eq [k]$ each of size at least $delta k$, choosing a column basis $B_a subset.eq [n]$ of $X_(U_a)$ ($|B_a| = rank_(F2)(X_(U_a))$) for each $a in [d]$, their intersection $B := inter.big_(a=1)^d B_a$ satisfies $r_0 := |B| >= n - d log_2 (3\/delta)$._

*Proof.* Since every $v in F2^n without {0^n}$ appears at most $3 d$ times among $v_1, dots, v_k$, the set ${v_i : i in U}$ contains at least $|U| \/ (3 d) >= (delta k) \/ (3 d) >= (delta \/ 3) 2^n$ distinct vectors. Its $F2$-linear span $V_U <= F2^n$ has size $2^(dim(V_U)) >= (delta \/ 3) 2^n$, so $rank_(F2)(X_U) = dim(V_U) >= n - log_2 (3\/delta)$. Thus $|[n] without B_a| <= log_2 (3\/delta)$ for each $a in [d]$, and a union bound yields $|[n] without B| <= d log_2 (3\/delta)$. #h(1fr) $square$

*Lemma 5.2 (Anti-Concentration and Weight of Full-Rank Linear Maps on Biased Bits).* _Let $A in F2^(m times s)$ have full row rank $m$, and let $xi_1, dots, xi_s in {0, 1}$ be independent $Bern(q_j)$ random variables with $q_j in [theta, 1 - theta]$ for some $theta in (0, 1\/2]$. Then:_
1. _For every fixed $y in F2^m$, $PP[A xi = y] <= (1 - theta)^m <= 2^(-(theta \/ ln 2) m)$._
2. _Letting $alpha(theta) in (0, 1\/2)$ satisfy $H_2 (alpha(theta)) <= theta \/ (2 ln 2)$, for every fixed shift $c in F2^m$,_
   $ PP[norm(A xi + c)_0 < alpha(theta) m] <= 2^(-(theta \/ (2 ln 2)) m). $

*Proof.* For (1), pick a subset $J subset.eq [s]$ of $m$ linearly independent columns of $A$, so $A_(dot, J)$ is invertible over $F2$. Conditioned on $xi_([s] without J)$, the equation $A xi = y$ has the unique solution $xi_J = (A_(dot, J))^(-1) (y + A_(dot, overline(J)) xi_(overline(J)))$, which occurs with probability $product_(j in J) PP[xi_j = (xi_J)_j] <= (1 - theta)^m <= e^(-theta m) = 2^(-(theta \/ ln 2) m)$. For (2), the number of vectors in $F2^m$ of Hamming weight $< alpha(theta) m$ is at most $2^(H_2 (alpha(theta)) m)$; applying (1) to $y = w + c$ for each such $w$ and taking a union bound yields $2^(H_2 (alpha(theta)) m) dot 2^(-(theta \/ ln 2) m) <= 2^(-(theta \/ (2 ln 2)) m)$. #h(1fr) $square$

== Unified proof of Theorem 3 and Corollary 3.1

We prove the following unified statement: for every integer $d >= 2$, every integer $ell in {2, dots, 2^d - 1}$, and every $tau in (0, 1\/2)$, there exist $k_0 (d, ell, tau), u_0 (d, ell, tau) in NN$ (with $u_0$ independent of $k$) such that for all $k >= k_0$ and all $u >= u_0$, a $1 - o_u (1)$ fraction of i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ satisfy
$ L_(B_2)(h_d (R_1 (x^((1))), dots, R_k (x^((k))))) > ((3 ell) / (2 ell + 1) - tau) k dot (2^u) / (log_2 (2 k u)). $
Setting $ell := 2^d - 1$ immediately yields *Corollary 3.1*. For *Theorem 3*, given $tau in (0, 1\/2)$, set $ell := ceil(3\/tau)$ and $d := floor(log_2 ell) + 1$ (so $ell <= 2^d - 1$); then $3 ell \/ (2 ell + 1) = 3\/2 - 3\/(2(2 ell + 1)) > 3\/2 - tau\/4$, so applying the unified bound with $tau\/2$ in place of $tau$ gives $L_(B_2)(h_d (R)) > (3\/2 - tau) k dot 2^u \/ log_2 (2 k u)$.

Fix $d >= 2$, $ell in {2, dots, 2^d - 1}$, and $tau in (0, 1\/2)$; without loss of generality $tau < (ell - 1)\/(2 ell + 1)$ (so $lambda := 3 ell \/ (2 ell + 1) - tau in (1, 3\/2)$). Set $N := 2^u$, and choose parameters in non-circular order:
$ gamma := (1) / 10 (1 - (2) / 3 lambda) > 0, quad epsilon := (1) / (100 ell), quad rho := (1) / (10 d), quad c := 10^(-7) min(1, (tau) / (10 ell)) $
$ -> eta > 0 " with " H_2 (2 eta) <= (tau) / (10 ell), quad m in NN " with " 2(0.51)^((gamma\/4) m) < (epsilon) / 2 -> k_0 (d, ell, tau) -> u_0 (d, ell, tau). $

=== Case 0: $k > 2^(N\/2)$

When $k > 2^(N\/2)$, $log_2 (2 k u) > N\/2$, so $L := floor(lambda k N \/ log_2 (2 k u)) < 2 lambda k < 3 k$. Choose $u_0 (d, ell, tau) >= 5$ large enough that $u dot 2^(-2^(u - 1)) <= (1\/2) min(rho, 0.01)$ for all $u >= u_0$. For each block $i in [k]$, a uniform $R_i : {0, 1}^u -> {0, 1}$ depends on all $u$ of its variables (and in particular is non-constant) with probability at least $1 - u dot 2^(-2^(u - 1)) >= 1 - (1\/2) min(rho, 0.01)$. By Chernoff's bound across the $k$ independent blocks, with probability $1 - e^(-Omega_d (k)) = 1 - o_u (1)$, at least $(1 - min(rho, 0.01)) k$ blocks $R_i$ depend on all $u$ of their variables. This simultaneously guarantees that (i) at most $rho k$ blocks are constant (so $R$ is non-degenerate in the sense of Step 1 below, whence every non-constant block $R_i$ is sensitive on the subcube spanned by the remaining non-constant blocks), and (ii) at least $0.99 k$ blocks depend on all $u$ variables. Every variable in those $>= 0.99 k$ blocks is therefore essential for $F_R$, forcing $L_(B_2)(F_R) >= 0.99 k u > 3 k > L$.

=== Case 1: $k_0 (d, ell, tau) <= k <= 2^(N\/2)$

==== Step 1: Non-degeneracy, subcube sensitivity, and 1-separator reduction

Call $R = (R_1, dots, R_k) in ({0, 1}^N)^k$ *non-degenerate* if at least $(1 - rho) k$ blocks $R_i$ are non-constant. Since a uniform $R_i$ is constant with probability $2^(1 - N)$, a union bound over subsets of size $ceil(rho k)$ bounds the failure probability by $binom(k, ceil(rho k)) (2^(1 - N))^(rho k) <= 2^k dot 2^(-(N - 1) rho k) << 2^(-c k N)$ for all $u >= u_1 (d, ell, tau)$ (independent of $k$).

On non-degenerate $R$, the map $R |-> F_R := h_d (R_1, dots, R_k)$ is at most $2^k$-to-1: for any non-constant block $R_i$, at most $rho k = k \/ (10 d)$ other blocks are constant. Out of the $2^(n - 1) > k \/ (4 d)$ nonzero vectors $v in F2^n without {0^n}$ satisfying $langle v_i, v rangle_(F2) = 1$, at most $rho k = k \/ (10 d) < 2^(n - 1)$ can have any of their copies constant (besides possibly $i$ itself if $v = v_i$, which still leaves $m(v_i) - 1 >= d - 1$ other copies). Thus there exist $d - 1$ distinct non-constant blocks $j_1, dots, j_(d - 1) != i$ with $v_(j_1) = dots = v_(j_(d - 1)) = v$ and $langle v_i, v rangle_(F2) = 1$. On the subcube $Q subset.eq {0, 1}^([k] without {i})$ spanned by the images of the non-constant blocks other than $i$, the partial derivative $(partial h_d \/ partial z_i)|_Q$ is a multilinear polynomial of degree $d - 1$ in the free variables whose top-degree monomial $z_(j_1) dots.c z_(j_(d - 1))$ has coefficient $T_(i, j_1, dots, j_(d - 1)) = langle v_i, v rangle_(F2) = 1$; fixing the constant blocks only alters terms of degree $<= d - 2$ and cannot cancel this monomial. Hence $(partial h_d \/ partial z_i)|_Q equiv.not 0$, so choosing $x^((-i))$ attaining a sensitive point $z_(-i) in Q$ determines $R_i$ up to complementation (at most $2$ choices per block, at most $2^k$ overall).

Suppose for contradiction that at least $2^(-c k N) dot 2^(k N)$ tuples $R$ admit a $B_2$-formula of leaf-size $L := floor(lambda k N \/ log_2 (2 k u))$. Restricting to non-degenerate $R$, keeping one representative $R$ per distinct $F_R$, and applying Lemma 2.1 yields a simple bipartite graph $G = (calC, calP, E)$ with $|calC| <= 2^((alpha_2 + o_u (1)) k N)$, $|calP| <= 2^((alpha_1 + o_u (1)) k N)$, $alpha_1 + alpha_2 = lambda_"eff" <= lambda$, $alpha_max := max(alpha_1, alpha_2) <= (2\/3) lambda = 1 - 10 gamma$, $|E| >= 2^((1 - c - o_u (1)) k N)$, and a unique non-degenerate tuple $R^((e))$ per edge $e = (C, Psi) in E$ with $F_(R^((e)))(x) = C(x; Psi(x))$.

==== Step 2: Key Lemma 1 for $h_d$ (uniform in $N$) and dead-set pruning

*Lemma 5.3 (Key Lemma 1 for $h_d$).* _For all $k >= k_1 (d, ell, tau)$ and every product distribution $p = (p_1, dots, p_k) in Delta({0, 1}^m)^k$ with $(1\/(m k)) sum_(i=1)^k H(p_i) >= gamma$, we have $q_(h_d)(p) := PP_(Z tilde p)[h_d (Z_(dot, 1)) = dots = h_d (Z_(dot, m))] < epsilon$._

*Proof.* Sample $Z_1, dots, Z_k in {0, 1}^m$ column-by-column ($t = 1, dots, m$) with filtration $calF_(t - 1) := sigma(Z_(dot, 1), dots, Z_(dot, t - 1))$, $p_(i, t) := PP[Z_(i, t) = 1 | calF_(t - 1)]$, $V_t := sum_(i=1)^k H_2 (p_(i, t))$, and $G := {t in [m] : V_t >= (gamma\/2) k}$. As in Lemma 3.1, $PP[|G| < (gamma\/4) m] <= m e^(-gamma^2 k \/ 8) < epsilon\/2$ for $k >= k_1$.

Fix $t in G$ and condition on $calF_(t - 1)$. Then $Z_(1, t), dots, Z_(k, t)$ are independent $Bern(p_(i, t))$, and the active set $A_t := {i in [k] : H_2 (p_(i, t)) >= gamma\/4}$ has size $|A_t| >= (gamma\/4) k$, with $p_(i, t) in [c_2 (gamma), 1 - c_2 (gamma)]$ for a constant $c_2 (gamma) > 0$. Partition $A_t$ into $d$ disjoint subsets $U_1, dots, U_d$ of size $floor(|A_t|\/d) >= (gamma\/(5 d)) k$ (for $k >= 20 d \/ gamma$), and condition on all $Z_(i, t)$ for $i in.not U_1 union dots union U_d$ (call this fixed assignment $Z_"rest"$).

Apply $(d - 1)$ iterated Cauchy–Schwarz (Weyl-differencing) steps over $Z_(U_2), dots, Z_(U_d)$ in turn, keeping $Z_(U_1)$ inside the inner expectation. At each step $a in {2, dots, d}$, squaring replaces $Z_(U_a)$ by two independent copies $Z_(U_a), Z'_(U_a)$ and XORs the exponents. Track how each monomial of $h_d$ behaves under this $(d - 1)$-fold differencing:
- Every term of $h_d$ that does *not* involve any variable from $U_1$ (including terms of degree $>= 2$ in some $U_a$ or involving $Z_"rest"$) is *independent of $Z_(U_1)$*, so it factors out of $EE_(Z_(U_1))[dot]$ as a $plus.minus 1$ phase and drops out identically inside $|EE_(Z_(U_1))[dot]|$.
- Every term of $h_d$ that *does* involve $U_1$ has total degree $d$; if it has $U_1$-degree $>= 2$, involves $Z_"rest"$, or misses any of the $d - 1$ sets $U_2, dots, U_d$, then it misses at least one of $U_2, dots, U_d$ and therefore cancels identically when that set is differenced.
- Consequently, only *surviving* terms involving $U_1$ have $U_1$-degree $1$—namely, the multilinear $(U_1, U_2, dots, U_d)$ cross-terms—giving
  $ |EE[(-1)^(h_d (Z_(dot, t))) | calF_(t - 1)]|^(2^(d - 1)) <= EE_(D^((2)), dots, D^((d))) [|EE_(Z_(U_1)) [(-1)^(sum_(i_1 in U_1) Z_(i_1, t) sum_(b=1)^n (v_(i_1))_b eta_b)]|], $
  where $D_j^((a)) := Z_(j, t) plus.o Z'_(j, t)$ ($j in U_a$) are independent $Bern(q_j)$ with $q_j = 2 p_(j, t)(1 - p_(j, t)) in [c_2 (gamma), 1\/2]$, and $eta_b := product_(a=2)^d (X_(U_a)^T D^((a)))_b in {0, 1}$.
Since $Z_(i_1, t)$ ($i_1 in U_1$) are independent with $|1 - 2 p_(i_1, t)| <= 1 - 2 c_2 (gamma)$, the inner expectation is at most $(1 - 2 c_2 (gamma))^(norm(X_(U_1) eta)_0)$.

By Lemma 5.1 (with $delta = gamma\/(5 d)$), each $X_(U_a)$ has a column basis $B_a subset.eq [n]$ with $n - |B_a| <= c_0 := log_2 (15 d \/ gamma)$, and $B := inter.big_(a=1)^d B_a$ has size $r_0 := |B| >= n - d c_0$. Set $B'_d := B$. Inductively for $a = d, d - 1, dots, 3$ (empty when $d = 2$), since $B'_a subset.eq B subset.eq B_a$, $(X_(U_a)^T)_(B'_a, dot)$ has full row rank $|B'_a|$; by Lemma 5.2(2) with $theta = c_2 (gamma)$, the set $B'_(a - 1) := {b in B'_a : (X_(U_a)^T D^((a)))_b = 1}$ satisfies $|B'_(a - 1)| >= alpha(c_2) |B'_a|$ with probability at least $1 - 2^(-(c_2 \/ (2 ln 2)) |B'_a|)$. Conditioning on this event across $a = d, dots, 3$ (total failure probability $<= d dot 2^(-(c_2 \/ (2 ln 2)) c_1 r_0)$ where $c_1 := alpha(c_2)^(d - 2)$) yields $B'_2 subset.eq B subset.eq B_1$ with $|B'_2| >= c_1 r_0$ such that $eta_b = (X_(U_2)^T D^((2)))_b$ for all $b in B'_2$.

Now pick $U'_1 subset.eq U_1$ of size $|B_1|$ such that $(X_(U_1))_(U'_1, B_1)$ is invertible over $F2$. For any fixed $y_0 in F2^(|B_1|)$, taking a union bound over all $2^(n - |B_1|) <= 2^(c_0)$ values $z in F2^(n - |B_1|)$ of $eta_(overline(B_1))$ uniquely determines $eta_(B_1) = (X_(U_1))_(U'_1, B_1)^(-1) (y_0 + (X_(U_1))_(U'_1, overline(B_1)) z)$ and hence $eta_(B'_2)$, so Lemma 5.2(1) gives
$ PP_(D^((2))) [(X_(U_1) eta)_(U'_1) = y_0] <= 2^(c_0) (1 - c_2)^(|B'_2|). $
Choosing $beta > 0$ small enough that $H_2 (beta) <= (c_2 c_1) \/ (4 ln 2)$, for $k >= k_1$ (so $r_0 >= (3\/4) n$ and $c_0 <= (c_2 c_1) \/ (8 ln 2) n$),
$ PP_(D^((2))) [norm(X_(U_1) eta)_0 < beta |B_1|] <= 2^(H_2 (beta) |B_1| + c_0) dot 2^(-(c_2 \/ ln 2) dot (3\/4) c_1 n) <= 2^(-(c_2 c_1 \/ (4 ln 2)) n) = k^(-Omega_(d, gamma)(1)). $
Thus $|EE[(-1)^(h_d (Z_(dot, t))) | calF_(t - 1)]| <= k^(-Omega_(d, gamma)(1)) <= 0.01$ for $k >= k_1$, so $PP[h_d (Z_(dot, t)) = b | calF_(t - 1)] <= 0.51$ for both $b in {0, 1}$. Therefore $M_t := (0.51)^(-|G inter [t]|) bold(1)[forall s <= t, space h_d (Z_(dot, s)) = b]$ is a nonnegative supermartingale with $M_0 = 1$, yielding $PP[forall t in [m], space h_d (Z_(dot, t)) = b space and space |G| >= (gamma\/4) m] <= (0.51)^((gamma\/4) m)$. Summing over $b in {0, 1}$ and adding $PP[|G| < (gamma\/4) m] < epsilon\/2$ gives $q_(h_d)(p) < epsilon$. #h(1fr) $square$

By the method of types (as in Section 3.2.2), pruning all $C in calC$ with $mu(D(C)) >= epsilon$ removes at most $|calC| dot 2^((gamma + o_N (1)) k N) <= 2^(((2\/3) lambda + gamma + o_u (1)) k N) = 2^((1 - 9 gamma + o_u (1)) k N) << |E|$ edges, leaving $G' = (calC', calP, E')$ with $|E'| >= 2^((1 - c - o_u (1)) k N)$ and $mu(S(C)) > 1 - epsilon$ for every $C in calC'$.

==== Step 3: Reed–Muller dual-distance pairing and explicit $2 r$-tuple pairing lemma

Denote bitwise AND in $F2^(2 r)$ by $dot.o$. We first isolate the sharp algebraic pairing lemma governing $d$-wise isotropic subspaces of $F2^(2 r)$.

*Lemma 5.4 (Reed–Muller Dual-Distance Pairing Lemma).* _Let $d >= 1$, $r >= 1$, and let $V^* <= F2^(2 r)$ be a subspace satisfying $langle v_1, v_2 dot.o dots.c dot.o v_d rangle_(F2) = 0$ for all $v_1, dots, v_d in V^*$. Let $m := dim(V^*)$, let $G in F2^(m times 2 r)$ be a generator matrix of $V^*$ with columns $g_1, dots, g_(2 r) in F2^m$, and let $D subset.eq F2^m$ be the set of vectors appearing with odd multiplicity among $g_1, dots, g_(2 r)$. Then the indicator $bold(1)_D : F2^m -> F2$ lies in $RM(d, m)^perp = RM(m - d - 1, m)$, and if $D != emptyset$ then $|D| >= 2^(d + 1)$. Consequently, whenever $2 r < 2^(d + 1)$, we have $D = emptyset$, so there exists a perfect pairing ${(a_j, b_j)}_(j=1)^r$ of ${1, dots, 2 r}$ with $g_(a_j) = g_(b_j)$ (i.e., $v_(a_j) = v_(b_j)$ for all $v in V^*$). This threshold is sharp: taking the $2^(d + 1)$ columns to be all of $F2^(d + 1)$ gives a $d$-wise isotropic subspace with no repeated columns._

*Proof.* Every vector in $V^*$ has the form $(langle a, g_1 rangle, dots, langle a, g_(2 r) rangle)$ ($a in F2^m$). Every monomial $M(x) = x_(j_1) dots.c x_(j_s)$ of degree $s in {1, dots, d}$ on $F2^m$ (using $x_j^2 = x_j$ in $F2$) is a product of $d$ linear forms $product_(a=1)^s langle e_(j_a), x rangle dot langle e_(j_s), x rangle^(d - s)$, so $d$-wise isotropy gives $sum_(g in D) M(g) = sum_(t=1)^(2 r) M(g_t) = 0 (mod 2)$; for the degree-$0$ monomial $1$, $sum_(g in D) 1 = |D| equiv 2 r equiv 0 (mod 2)$. Hence $bold(1)_D in RM(d, m)^perp = RM(m - d - 1, m)$ is orthogonal to all polynomials of degree $<= d$ on $F2^m$.

We prove by induction on $d >= 0$ that any nonempty $D subset.eq F2^m$ orthogonal to all polynomials of degree $<= d$ satisfies $|D| >= 2^(d + 1)$. For $d = 0$, $|D| equiv 0 (mod 2)$ and $D != emptyset$ give $|D| >= 2$. For $d >= 1$, since $|D| >= 2$, pick distinct $u, v in D$ and a coordinate $j in [m]$ with $u_j != v_j$, and split $D = D_0 union.sq D_1$ according to $g_j in {0, 1}$ (both nonempty). For every polynomial $Q$ of degree $<= d - 1$ on the remaining $m - 1$ coordinates, both $x_j Q$ and $(1 + x_j) Q$ have degree $<= d$, so $sum_(g in D_1) Q(g) = sum_(g in D) g_j Q(g) = 0 (mod 2)$ and $sum_(g in D_0) Q(g) = sum_(g in D) (1 + g_j) Q(g) = 0 (mod 2)$; by induction, $|D_0|, |D_1| >= 2^d$, so $|D| = |D_0| + |D_1| >= 2^(d + 1)$. Finally, if $2 r < 2^(d + 1)$, then $|D| <= 2 r < 2^(d + 1)$ forces $D = emptyset$, so every column appears with even multiplicity and pairs up. #h(1fr) $square$

*Lemma 5.5 (Explicit $2 r$-Tuple Pairing Lemma for $h_d$, All $2 <= r <= ell < 2^d$).* _For all $k >= k_2 (d, ell, tau)$, every $r in {2, dots, ell}$, and every $2 r$-tuple $(R^((1)), dots, R^((2 r)))$ in ${0, 1}^(k N)$ satisfying_
$ PP_(x tilde [N]^k) [plus.o.big_(t=1)^(2 r) h_d (R^((t))(x)) = 0] >= 1 - ell epsilon = 0.99, $
_there exists a perfect pairing ${(a_j, b_j)}_(j=1)^r$ of ${1, dots, 2 r}$ such that for every $j in {1, dots, r}$,_
$ sum_(i=1)^k min(d_H (R_i^((a_j)), R_i^((b_j))), space N - d_H (R_i^((a_j)), R_i^((b_j)))) <= 2 eta k N. $

*Proof.* Let $p_i in Delta(F2^(2 r))$ be the empirical distribution of $Z_i (x_i) := (R_i^((1))(x_i), dots, R_i^((2 r))(x_i))$ over $x_i tilde unif([N])$, and let $hat(p_i)(u) := EE_(z tilde p_i)[(-1)^(langle u, z rangle_(F2))]$ for $u in F2^(2 r)$.

_1. Per-coordinate finite stabilization tower on $F2^(2 r)$._ For each $i in [k]$ and $u in F2^(2 r)$, set $epsilon_i (u) := min(PP[langle u, Z_i rangle = 0], PP[langle u, Z_i rangle = 1]) = (1\/2)(1 - |hat(p_i)(u)|)$, noting $epsilon_i (u + v) <= epsilon_i (u) + epsilon_i (v)$. Define $theta_s := eta \/ (2 r)^(2 r + 2 - s)$ for $s = 0, 1, dots, 2 r + 1$ (so $theta_(s + 1) = 2 r dot theta_s$ and $theta_(2 r + 1) = eta \/ (2 r)$), $S_s^((i)) := {u in F2^(2 r) : epsilon_i (u) <= theta_s}$, and $W_s^((i)) := langle S_s^((i)) rangle <= F2^(2 r)$. Since every element of $W_s^((i))$ is a sum of at most $dim(F2^(2 r)) = 2 r$ elements of $S_s^((i))$, $S_s^((i)) subset.eq W_s^((i)) subset.eq S_(s + 1)^((i))$. Because $W_0^((i)) <= dots <= W_(2 r + 1)^((i))$ is an ascending chain in a $2 r$-dimensional space, there exists $s_i in {0, dots, 2 r}$ with $W_(s_i)^((i)) = W_(s_i + 1)^((i)) =: W_i$. Set $V_i := W_i^perp <= F2^(2 r)$. Choosing a basis $u_1, dots, u_(m_i)$ of $W_i$ ($m_i <= 2 r$) and a shift $c_i in F2^(2 r)$ matching the majority value of $langle u_a, Z_i rangle$ for all $a$, a union bound gives $PP[Z_i in.not c_i + V_i] <= 2 r dot theta_(2 r + 1) = eta$. Meanwhile, for every $u in.not W_i$, $u in.not S_(s_i + 1)^((i))$, so $epsilon_i (u) > theta_1$, $|hat(p_i)(u)| < 1 - 2 theta_1$, and for an independent copy $Z'_i tilde p_i$ with $D_i := Z_i plus.o Z'_i$, $PP[langle u, D_i rangle = 1] = 2 epsilon_i (u)(1 - epsilon_i (u)) in [theta_1, 1\/2]$.

_2. $d$-wise isotropy of frequent subspaces._ Partition $[k] = union.sq.big_(V <= F2^(2 r)) I_V$ where $I_V := {i in [k] : V_i = V}$. Let $N_r$ be the finite number of subspaces of $F2^(2 r)$, set $zeta := eta \/ N_r$, and call $V$ *frequent* if $|I_V| >= zeta k$. We claim that for every $d$-tuple of frequent subspaces $(V_1, dots, V_d)$ (not necessarily distinct),
$ langle v_1, v_2 dot.o dots.c dot.o v_d rangle_(F2) = 0 quad forall v_1 in V_1, dots, v_d in V_d. $
Suppose for contradiction there exist $v_1 in V_1, dots, v_d in V_d$ with $langle v_1, v_2 dot.o dots.c dot.o v_d rangle_(F2) = 1$. Pick disjoint subsets $U_1 subset.eq I_(V_1), dots, U_d subset.eq I_(V_d)$ of size $floor((zeta\/d) k) >= (zeta\/(2 d)) k$ (splitting any repeated $I_V$ into disjoint parts). Using the exact identity
$ plus.o.big_(t=1)^(2 r) h_d (Z_(dot, t)) = sum_(1 <= i_1 < dots < i_d <= k) T_(i_1, dots, i_d) langle Z_(i_1), Z_(i_2) dot.o dots.c dot.o Z_(i_d) rangle_(F2) mod 2, $
condition on $Z_"rest" := (Z_l)_(l in.not U_1 union dots union U_d)$ and apply $(d - 1)$ Cauchy–Schwarz (Weyl-differencing) steps over $Z_(U_2), dots, Z_(U_d)$ in turn, keeping $Z_(U_1)$ inside. Exactly as in Lemma 5.3, every term not involving $Z_(U_1)$ is independent of $Z_(U_1)$ and drops out as a $plus.minus 1$ phase inside $|EE_(Z_(U_1))[dot]|$, while any term involving $Z_(U_1)$ that has $U_1$-degree $>= 2$, involves $Z_"rest"$, or misses any of $U_2, dots, U_d$ cancels identically under $(d - 1)$-fold differencing; hence only *surviving* terms involving $Z_(U_1)$ have $U_1$-degree $1$ (the multilinear $(U_1, dots, U_d)$ cross-terms). Since $|EE[(-1)^(plus.o.big_(t=1)^(2 r) h_d (Z_(dot, t)))]| >= 1 - 2 ell epsilon = 0.98$, Jensen's inequality over $Z_"rest"$ yields
$ (0.98)^(2^(d - 1)) <= EE_(D^((2)), dots, D^((d))) [product_(i_1 in U_1) |hat(p_(i_1))((X_(U_1) Y)_(i_1))|], $
where $Y_b := S_b^((2)) dot.o dots.c dot.o S_b^((d)) in F2^(2 r)$ and $S_b^((a)) := (X_(U_a)^T D^((a)))_b in F2^(2 r)$.

Set $u^* := v_1 in V_1 = W_1^perp$ and $eta_b := langle u^*, Y_b rangle_(F2) in {0, 1}$. For every $i_1 in U_1 subset.eq I_(V_1)$, whenever $(X_(U_1) eta)_(i_1) = langle u^*, (X_(U_1) Y)_(i_1) rangle = 1$, we have $(X_(U_1) Y)_(i_1) in.not W_1$, so $|hat(p_(i_1))((X_(U_1) Y)_(i_1))| < 1 - 2 theta_1$. Hence the right-hand side is at most $EE[(1 - 2 theta_1)^(norm(X_(U_1) eta)_0)]$.

By Lemma 5.1 (with $delta = zeta\/(2 d)$), $X_(U_a)$ has column basis $B_a subset.eq [n]$ with $n - |B_a| <= c_0 := log_2 (6 d \/ zeta)$, and $B := inter.big_(a=1)^d B_a$ has size $r_0 := |B| >= n - d c_0$. Initialize $B'_d := B$ and $w^((d)) := u^*$. Inductively for $a = d, d - 1, dots, 3$ (empty if $d = 2$), given $B'_a subset.eq B$ and $w^((a)) in F2^(2 r)$ satisfying (i) $u^* dot.o S_b^((a + 1)) dot.o dots.c dot.o S_b^((d)) = w^((a))$ for all $b in B'_a$ and (ii) $langle w^((a)), v_2 dot.o dots.c dot.o v_a rangle = 1$: set $u_a^* := w^((a)) dot.o v_2 dot.o dots.c dot.o v_(a - 1)$. By (ii), $langle u_a^*, v_a rangle = 1$, so $u_a^* in.not V_a^perp = W_a$, whence $xi_j^((a)) := langle u_a^*, D_j^((a)) rangle$ ($j in U_a$) are independent $Bern(q_j)$ with $q_j in [theta_1, 1\/2]$. Since $langle u_a^*, S_b^((a)) rangle = ((X_(U_a)^T)_(B'_a, dot) xi^((a)))_b$, Lemma 5.2(2) guarantees that $C_(a - 1) := {b in B'_a : langle u_a^*, S_b^((a)) rangle = 1}$ has size $|C_(a - 1)| >= alpha(theta_1) |B'_a|$ with probability at least $1 - 2^(-(theta_1 \/ (2 ln 2)) |B'_a|)$. By pigeonhole over the $2^(2 r)$ values of $w^((a)) dot.o S_b^((a)) in F2^(2 r)$, some $w^((a - 1)) in F2^(2 r)$ is attained on a subset $B'_(a - 1) subset.eq C_(a - 1)$ of size $|B'_(a - 1)| >= (alpha(theta_1) \/ 2^(2 r)) |B'_a|$, preserving (i) and (ii).

After $a = 3$, with probability at least $1 - d dot 2^(-(theta_1 \/ (2 ln 2)) c_1 r_0)$ (where $c_1 := (alpha(theta_1) \/ 2^(2 r))^(d - 2)$), we have $B'_2 subset.eq B subset.eq B_1$ of size $|B'_2| >= c_1 r_0$ and $w^((2)) in.not V_2^perp$ such that $eta_b = langle w^((2)), S_b^((2)) rangle = ((X_(U_2)^T)_(B'_2, dot) xi^((2)))_b$ for all $b in B'_2$, where $xi_j^((2)) := langle w^((2)), D_j^((2)) rangle$ are independent $Bern(q_j)$ with $q_j in [theta_1, 1\/2]$. Picking $U'_1 subset.eq U_1$ of size $|B_1|$ with $(X_(U_1))_(U'_1, B_1)$ invertible and union-bounding over the $<= 2^(c_0)$ values of $eta_(overline(B_1))$, Lemma 5.2(1) gives $PP[(X_(U_1) eta)_(U'_1) = y_0] <= 2^(c_0) (1 - theta_1)^(|B'_2|)$ for every $y_0 in F2^(|B_1|)$. Choosing $beta > 0$ with $H_2 (beta) <= (theta_1 c_1) \/ (4 ln 2)$ yields $PP[norm(X_(U_1) eta)_0 < beta |B_1|] = k^(-Omega_(d, r, theta_1)(1))$, forcing $(0.98)^(2^(d - 1)) <= k^(-Omega_(d, r, theta_1)(1))$, a contradiction for $k >= k_2$.

_3. Pairing via Lemma 5.4 and block-wise complementation distance bound._ Let $V^* := sum_(|I_V| >= zeta k) V <= F2^(2 r)$. By multilinearity over $F2$, $langle v_1, v_2 dot.o dots.c dot.o v_d rangle_(F2) = 0$ for all $v_1, dots, v_d in V^*$. Since $2 r <= 2 ell < 2^(d + 1)$, Lemma 5.4 yields a perfect pairing ${(a_j, b_j)}_(j=1)^r$ of ${1, dots, 2 r}$ with $v_(a_j) = v_(b_j)$ for all $v in V^*$. The number of coordinates in rare subspaces ($|I_V| < zeta k$) is at most $N_r dot zeta k = eta k$. On every non-rare coordinate $i$ (at least $(1 - eta) k$ of them), $V_i subset.eq V^*$, so $PP_(x_i tilde [N])[R_i^((a_j))(x_i) plus.o R_i^((b_j))(x_i) != c_(i, a_j) plus.o c_(i, b_j)] <= PP[Z_i in.not c_i + V_i] <= eta$. Summing over all $i in [k]$ (the $<= eta k$ rare coordinates contribute at most $eta k N$) gives $sum_(i=1)^k min(d_H (R_i^((a_j)), R_i^((b_j))), N - d_H (R_i^((a_j)), R_i^((b_j)))) <= 2 eta k N$ for all $j in [r]$. #h(1fr) $square$

==== Step 4: Dyadic bucketing, spectral lower bound, and greedy walk counting

Apply Lemma 2.3 to $G' = (calC', calP, E')$, obtaining $G'' = (calC_1, calP_1, E_2)$ with $|E_2| = 2^(alpha' k N)$ ($alpha' >= 1 - c - o_u (1)$), $|calC_1| = 2^(beta_2 k N)$, $|calP_1| = 2^(beta_1 k N)$ (with $beta_1 + beta_2 <= lambda + o_u (1)$ and $beta_max <= (2\/3) lambda + o_u (1)$), and $max(Delta_L, Delta_R) <= 2(k N + 1) 2^((alpha' - beta_min) k N)$. The number of closed $2 ell$-walks in $G''$ starting in $calC_1$ is at least $tr((A^T A)^ell) >= 2^(ell(2 alpha' - beta_1 - beta_2) k N)$.

For any closed $2 ell$-walk $W$ in $G''$, its odd-multiplicity edge set $E_"odd"(W)$ has size $2 r$ ($r in {0, 2, dots, ell}$) and touches at most $r <= ell$ contexts in $calC_1$, so $plus.o.big_(e in E_"odd"(W)) F_(R^((e)))(x) = 0$ on $inter.big_(C in V_(calC_1)(E_"odd"(W))) S(C)$ (density $> 1 - ell epsilon$). By Lemma 5.5, $E_"odd"(W)$ admits a perfect pairing ${(e_j, e'_j)}_(j=1)^r$ within block-wise complementation distance $2 eta k N$. Given $R^((e_j))$, choosing the $k$ block-complementation bits ($2^k$ choices) and at most $2 eta k N$ flip positions ($<= 2^(H_2 (2 eta) k N)$ choices) yields at most $2^k dot 2^(H_2 (2 eta) k N) <= 2^((tau\/(10 ell) + o_u (1)) k N)$ choices for $R^((e'_j))$ (and hence for $e'_j$). Building $H_W$ greedily in $r + s <= ell$ steps (identical to Section 3.2.4) bounds the total number of closed $2 ell$-walks by
$ O_ell (1) dot 2^(alpha' k N) dot (2^((alpha' - beta_min + o_u (1)) k N))^(r + s - 1) dot (2^((tau\/(10 ell) + o_u (1)) k N))^r <= O_ell (1) dot 2^((ell alpha' - (ell - 1) beta_min + tau\/10 + o_u (1)) k N). $
Subtracting the upper-bound exponent from the spectral lower-bound exponent gives
$ ell(alpha' - beta_max) - beta_min - (tau) / 10 - o_u (1) &= ell alpha' - (ell - 1) beta_max - (beta_max + beta_min) - (tau) / 10 - o_u (1) \
  &>= ell(1 - c) - (ell - 1) (2) / 3 lambda - lambda - (tau) / 10 - o_u (1) \
  &= ell - (2 ell + 1) / 3 lambda - (tau) / 10 - ell c - o_u (1) = (2 ell + 1) / 3 tau - (tau) / 10 - ell c - o_u (1) > 0.5 tau > 0 $
for all $k >= k_0 (d, ell, tau)$ and $u >= u_0 (d, ell, tau)$ (independent of $k$), a contradiction. #h(1fr) $square$

*Remark 5.1 (Why simpler explicit candidates fail at $1.0 k$).* Natural simpler explicit functions do not beat Shannon counting under raw global 4-tuple comparison arguments at $lambda > 1$: (i) for $upright("GIP")_d (z) := plus.o.big_(j=1)^(k\/d) and.big_(a=1)^d z_(j, a)$ (or any XOR of disjoint blocks), partitioning the $k\/d$ blocks into $3$ equal groups (when $3 d | k$) and assigning the $3$ pairings $(1, 2)(3, 4)$, $(1, 3)(2, 4)$, $(1, 4)(2, 3)$ yields $2^(2 k N)$ unrestricted 4-tuples with $plus.o.big_(t=1)^4 upright("GIP")_d (R^((t))) equiv 0$ and typical pairwise distances $k N \/ 3 plus.minus o(k N)$ (or at least $2^(2 k N) \/ (k N \/ 3 + 1)^3$ tuples at exact pairwise distance $k N \/ 3$ when $3 d | k$, e.g., restricting each of the three groups to exact Hamming distance $k N \/ 6$ between its two independent words), blocking the raw global 4-tuple comparison $C_4 >= 2^((4 - 2 lambda) k N)$ for all $lambda > 1$ (though this displayed construction does not preclude refinements beyond global 4-tuple counting); (ii) for bipartite quadratic forms $h(x, y) = x^T A y mod 2$, setting $X_i in {0000, 1111}$ (dim $1$) and $Y_j in {"even weight"}$ (dim $3$) gives $V_X perp V_Y$ with entropy $2 k N$ and exact 4-tuple XOR cancellation.

= Explicit $MOD_m$ for every $m >= 3$ (Proof of Theorem 4)

Fix an integer $m >= 3$, and set $eta := 0.038$, $delta := 0.037$, $c := 10^(-5)$, $gamma := 0.2$, and $epsilon := 1\/(4 m^4)$. Case 0 ($k > 2^(N\/2)$) is identical to Theorem 1: here $L := floor((1 + delta) k dot N \/ log_2 (2 k u)) < 2.08 k$, while w.p. $1 - e^(-Omega(k))$ at least $0.99 k$ blocks depend on all $u$ variables, and every coordinate of $MOD_m$ is essential, yielding $L_(B_2)(F_R) >= 0.99 k u > L$ for all $u >= 5$. We therefore focus on Case 1: $k_0 (m) <= k <= 2^(N\/2)$.

== Step 1: Non-degeneracy and 1-separator reduction

Call $R = (R_1, dots, R_k)$ *non-degenerate* if at least $m + 1$ blocks $R_i$ are non-constant. This fails with probability at most $binom(k, m)(2^(1 - N))^(k - m) <= 2^k dot 2^(-(N - 1)(k - m)) <= 2^(-(N - 3) k) << 2^(-c k N)$ for all $k >= 2 m$ and $u >= 3$. On non-degenerate $R$, the map $R |-> F_R := MOD_m (R_1, dots, R_k)$ is at most $2^k$-to-1: for any non-constant block $R_i$, the remaining blocks contain at least $m$ non-constant blocks whose values in ${0, 1}$ can achieve every residue in $ZZ_m$; choosing $x^((-i))$ so the remaining blocks sum to $0 (mod m)$ gives $F_R (x) = 1 - R_i (x_i)$, determining $R_i$ uniquely (and each constant block has $2$ choices).

Suppose for contradiction that at least $2^(-c k N) dot 2^(k N)$ tuples $R$ admit a $B_2$-formula of leaf-size $L := floor((1 + delta) k dot N \/ log_2 (2 k u))$. Restricting to non-degenerate $R$, keeping one $R$ per distinct $F_R$, and applying Lemma 2.1 yields a bipartite graph $G = (calC, calP, E)$ with $|calC| <= 2^((alpha_2 + o_u (1)) k N)$, $|calP| <= 2^((alpha_1 + o_u (1)) k N)$, $alpha_1 + alpha_2 = 1 + delta$, $alpha_i in [(1 + delta)\/3, 2(1 + delta)\/3]$, $|E| >= 2^((1 - c - o_u (1)) k N)$, and a unique $R$ per edge.

== Step 2: Key Lemma 1 for $MOD_m$ and dead-set pruning

*Lemma 6.1 (Key Lemma 1 for $MOD_m$).* _There exist $m_0 = m_0 (m, gamma, epsilon) in NN$ and $k_1 = k_1 (m, gamma, epsilon) in NN$ such that for all $k >= k_1$ and every product distribution $p = (p_1, dots, p_k) in Delta({0, 1}^(m_0))^k$ with $(1\/(m_0 k)) sum_(i=1)^k H(p_i) >= gamma$, we have $q_(MOD_m)(p) < epsilon$._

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

*Lemma 6.2 (Subgroup Stabilization and Minimal-Generator Bound).* _There exist a subgroup $W <= ZZ_m^4$, a coset $c + W subset.eq B_m$, and a constant $M(m)$ depending only on $m$ such that, setting $q_i := max_(c' in ZZ_m^4 \/ W) PP_(z tilde p_i) [z in c' + W]$,_
$ sum_(i=1)^k (1 - q_i) <= (4 log_2 m) M(m). $

*Proof.* Set $c_m := (1 - cos(2 pi \/ m))\/2 > 0$. For any distribution $nu$ on $ZZ_m$ with maximum atom $q$, $|sum_r nu(r) omega^r|^2 = sum_(r, r') nu(r) nu(r') cos(2 pi (r - r') \/ m) <= 1 - 2 c_m (1 - sum_r nu(r)^2) <= 1 - 2 c_m (1 - q) <= e^(-2 c_m (1 - q))$. Taking products over $i in [k]$ gives $|hat(mu)_S (a)| = |EE[omega^(langle a, S rangle)]| <= e^(-c_m phi(a))$ for every $a in ZZ_m^4$. Moreover, $phi$ is symmetric ($phi(-a) = phi(a)$) and subadditive ($phi(a + b) <= phi(a) + phi(b)$, since $1 - q_i (a + b) <= (1 - q_i (a)) + (1 - q_i (b))$).

Choose $T_0 := M_0 (m)$ so that $m^2 e^(-c_m M_0 (m)) < 1\/(4 m^4)$, and define $T_(r + 1) := m^4 T_r$ for $r = 0, dots, floor(4 log_2 m) + 1$. Let $S_r := {a in ZZ_m^4 : phi(a) <= T_r}$ and $V_r := langle S_r rangle <= ZZ_m^4$. Since every element of $V_r$ is a sum of at most $|V_r| - 1 <= m^4 - 1$ elements of $S_r$ (the Cayley diameter bound), subadditivity of $phi$ yields $S_r subset.eq V_r subset.eq S_(r + 1)$. By Lagrange's theorem, every strict inclusion $V_r subset.neq V_(r + 1)$ at least doubles the subgroup order, so there can be at most $floor(log_2 (m^4)) = floor(4 log_2 m)$ strict inclusions. Hence $V := V_r = V_(r + 1)$ for some $r <= floor(4 log_2 m)$; set $M(m) := T_r$ and $W := V^perp = {w in ZZ_m^4 : langle a, w rangle = 0 space forall a in V}$.

Then $V = S_(r + 1)$, so every $a in.not V$ has $phi(a) > T_(r + 1)$ and $|hat(mu)_S (a)| <= e^(-c_m T_(r + 1))$. Letting $tilde(mu)_W$ be the $W$-averaging of $mu_S$ ($hat(tilde(mu))_W (a) = hat(mu)_S (a) bold(1)[a in V]$), Cauchy–Schwarz and Parseval on $ZZ_m^4$ give
$ norm(mu_S - tilde(mu)_W)_(ell_1) <= m^2 norm(mu_S - tilde(mu)_W)_(ell_2) = m^2 ((1) / (m^4) sum_(a in.not V) |hat(mu)_S (a)|^2)^(1\/2) <= m^2 e^(-c_m T_(r + 1)) < (1) / (4 m^4). $
Thus $tilde(mu)_W (overline(B_m)) <= mu_S (overline(B_m)) + norm(mu_S - tilde(mu)_W)_(ell_1) < 1\/(2 m^4) + 1\/(4 m^4) = 3\/(4 m^4)$. Because $tilde(mu)_W$ is constant on cosets of $W$, if every coset of $W$ intersected $overline(B_m)$, then each coset would put at least $1\/|W| >= 1\/m^4$ of its mass in $overline(B_m)$, forcing $tilde(mu)_W (overline(B_m)) >= 1\/m^4$, a contradiction. Hence there exists a coset $c + W subset.eq B_m$.

Finally, choose a minimal generating set ${a_1, dots, a_d} subset.eq S_r$ of $V = V_r = langle S_r rangle$ by adding generators one at a time while strictly increasing the generated subgroup; by Lagrange's theorem, $d <= floor(log_2 |V|) <= floor(4 log_2 m)$. Since membership in a $W$-coset is determined by the values of $langle a_j, z rangle mod m$ for $j = 1, dots, d$, a union bound gives $1 - q_i <= sum_(j=1)^d (1 - q_i (a_j))$, and summing over $i in [k]$ yields
$ sum_(i=1)^k (1 - q_i) <= sum_(j=1)^d phi(a_j) <= d dot T_r <= (4 log_2 m) M(m). $ #h(1fr) $square$

*Remark 6.1 (Magnitude of $k_0 (m)$).* Because $T_(r + 1) = m^4 T_r$ can step up to $floor(4 log_2 m)$ times, $M(m)$—and hence the threshold $k_0 (m)$ needed to make $(4 log_2 m) M(m) \/ k$ negligible in Step 6—is a large absolute constant depending on $m$ (roughly $10^8$ at $m = 3$).

== Step 5: Purely algebraic classification of $W <= ZZ_m^4$ with $c + W subset.eq B_m$

*Lemma 6.3 (Algebraic Classification of Cosets in $B_m$).* _Let $m >= 3$, $W <= ZZ_m^4$, and $c in ZZ_m^4$ satisfy $c + W subset.eq B_m$. If some coset $c' + W$ satisfies $|(c' + W) inter {0, 1}^4| >= 4$, then there exist a partition ${{a, b}, {c_0, d_0}}$ of ${1, 2, 3, 4}$ and signs $sigma_1, sigma_2 in {plus.minus 1}$ such that_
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
Set $overline(delta) := (1\/k) sum_(i=1)^k (1 - q_i) <= (4 log_2 m) M(m) \/ k = o_k (1)$ by Lemma 6.2.
- If $W$ has no 4-point Boolean coset, then $|C_i^* inter {0, 1}^4| <= 3$ for all $i$, so concavity of $H_2$ gives $(1\/k) sum_(i=1)^k H(p_i) <= log_2 3 + H_2 (overline(delta)) + 4 overline(delta) < 1.59$ for $k >= k_0 (m)$.
- Otherwise, by Lemma 6.3, $W = {z in ZZ_m^4 : z_a = sigma_1 z_b, space z_(c_0) = sigma_2 z_(d_0)}$, so each heaviest coset factors as $C_i^* = C_(i, 1)^* times C_(i, 2)^*$, where $|C_(i, 1)^* inter {0, 1}^2| <= 2$ (equalling $2$ only when $z_a = z_b$ for $sigma_1 = +1$, or $z_a = 1 - z_b$ for $sigma_1 = -1$) and similarly for $C_(i, 2)^*$. Let $I_1 := {i in [k] : |C_(i, 1)^* inter {0, 1}^2| <= 1}$ and $I_2 := {i in [k] : |C_(i, 2)^* inter {0, 1}^2| <= 1}$, so $log_2 |C_i^* inter {0, 1}^4| <= 2 - bold(1)[i in I_1] - bold(1)[i in I_2]$. For every $i in.not I_1$, the pair $(R_i^((a)), R_i^((b)))$ agrees (if $sigma_1 = +1$) or is complementary (if $sigma_1 = -1$) on all $x_i$ falling in $C_i^*$, so its disagreements on block $i$ are at most $(1 - q_i) N$. Since the 4-cycle is non-near-related,
  $ eta k N < |I_1| N + sum_(i=1)^k (1 - q_i) N <= |I_1| N + (4 log_2 m) M(m) N ==> |I_1| >= eta k - (4 log_2 m) M(m), $
  and symmetrically $|I_2| >= eta k - (4 log_2 m) M(m)$. Averaging $H(p_i)$ over $i in [k]$ and using concavity of $H_2$ yields
  $ (1) / k sum_(i=1)^k H(p_i) <= 2 - (|I_1| + |I_2|) / k + H_2 (overline(delta)) + 4 overline(delta) <= 2 - 2 eta + (2 (4 log_2 m) M(m)) / k + H_2 (overline(delta)) + 4 overline(delta) <= 2 - 1.99 eta = 1.924380 $
  for all $k >= k_0 (m)$.

In both cases, every surviving non-near-related 4-cycle has empirical block entropy $(1\/k) sum_(i=1)^k H(p_i) <= 1.924380$. By the method of types \[8\], the total number of 4-tuples in $({0, 1}^(k N))^4$ with empirical block entropy at most $1.924380$ is at most
$ (N + 1)^(16 k) dot 2^(1.924380 k N) = 2^((1.924380 + o_N (1)) k N) << 2^((1.925960 - o_u (1)) k N) <= C_4^"nd" (G') - C_4^"near" (G') $
for all $u >= u_0 (m)$ (independent of $k$), a contradiction. #h(1fr) $square$

= Sharp barriers and method limits (Proof of Theorem 5)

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

== Barrier 2: The 1-separator $1.5 k$ abstract graph cardinality obstruction

In any single 1-separator reduction at formula size $L = floor(lambda k dot N \/ log_2 (2 k u))$, Lemma 2.1 guarantees only $ell_1 in (L\/3, 2 L\/3]$ and $ell_2 = L - ell_1 in [L\/3, 2 L\/3)$, yielding upper bounds $|calC| <= 2^((alpha_2 + o_u (1)) k N)$ and $|calP| <= 2^((alpha_1 + o_u (1)) k N)$ with $alpha_1 + alpha_2 = lambda_"eff" <= lambda$ and $max(alpha_1, alpha_2) <= (2\/3) lambda$. At $lambda = 1.5$, the limiting $1\/3$–$2\/3$ split has exponents $alpha_1 = 0.5$ and $alpha_2 = 1.0$, so the cardinality upper bounds permit an abstract bipartite graph $G = (calC, calP, E)$ with $|calC| = |E| = 2^(k N)$ (up to strict split endpoints and $o_u (1)$ factors), which can be a forest of stars centered in $calP$ containing zero cycles of any length. Note carefully that this is an *abstract graph cardinality obstruction*—an upper bound on $|calC|$ does not imply equality or the existence of a realizable memorizing formula, and strict split endpoints and $o_u (1)$ terms do not give literal equality—showing that vertex- and edge-cardinality bounds from a single 1-separator alone cannot force a cycle at $lambda >= 1.5$. Theorem 2 overcomes this obstruction by moving to asymmetric adaptive 2-separators and balanced level-1 Kikuchi graphs. #h(1fr) $square$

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
