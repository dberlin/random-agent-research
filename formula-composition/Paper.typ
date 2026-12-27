#let author = "Daniel Berlin"
#let title = "Near-Optimal Quadratic Super-Counting and Strong Average-Case De Morgan Formula Lower Bounds for Composed Random Functions"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.78in), numbering: "1")
#set text(size: 10.2pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.53em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.6pt)
#show heading.where(level: 2): set text(size: 10.8pt)
#show heading.where(level: 3): set text(size: 10.2pt)

#let FF = $bb(F)$
#let F2 = $bb(F)_2$
#let RR = $bb(R)$
#let NN = $bb(N)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let calE = $cal(E)$
#let calF = $cal(F)$
#let calG = $cal(G)$
#let calM = $cal(M)$
#let calP = $cal(P)$
#let calQ = $cal(Q)$
#let calR = $cal(R)$
#let DM = $upright("DM")$
#let Adv = $op("Adv")$
#let VC = $op("VC")$
#let proj = $op("proj")$
#let rank = $op("rank")$
#let wt = $op("wt")$
#let supp = $op("supp")$
#let leaves = $op("leaves")$
#let LCA = $op("LCA")$
#let artanh = $op("artanh")$
#let TV = $op("TV")$
#let dist = $op("dist")$
#let deg = $op("deg")$
#let unif = $op("Unif")$
#let langle = $chevron.l$
#let rangle = $chevron.r$

#align(center)[
  #text(size: 14.6pt, weight: "bold", hyphenate: false)[
    Near-Optimal Quadratic Super-Counting and Strong Average-Case \
    De Morgan Formula Lower Bounds for Composed Random Functions
  ]

  #v(0.35em)
  #author \
  27 December 2026
]

#v(0.45em)

*Abstract.* Let $G_k (x^((1)), dots, x^((k))) := plus.o.big_(j=1)^k R_j (x^((j)))$ be the $k$-way disjoint XOR of independent uniform random Boolean functions $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ ($N = 2^u$), and more generally let $h(R_1 (x^((1))), dots, R_k (x^((k))))$ be their composition with an outer function $h : {0, 1}^k -> {0, 1}$. Information-theoretic (Shannon) counting yields a baseline De Morgan formula leaf-size lower bound of $(k - o(1)) 2^u \/ log_2 (k u)$—which is tight over the full binary basis $B_2$—whereas over the De Morgan basis $U_2 = {and, or, not}$ the best upper bound is $O(k^2 dot 2^u \/ log_2 u)$. We establish a suite of super-counting De Morgan formula lower bounds spanning all regimes of $k$:
(1) *Near-optimal quadratic strong average-case hardness (Theorem 1):* for every constant $gamma > 0$, there exist $c(gamma) > 0$, $k_0 (gamma)$, and $u_0$ such that uniformly for *all* $k >= k_0$ and $u >= u_0$ (with no upper growth constraint on $k$), with probability $1 - 2^(-Omega(k 2^u))$, every De Morgan formula $Psi$ of leaf-size $L(Psi) <= c (k^2 \/ log_2 k) dot (2^u \/ log_2 (2 k u))$ satisfies $|EE_x [Psi(x) (-1)^(G_k (x))]| <= gamma$ and $PP_x [Psi(x) = G_k (x)] <= 1\/2 + gamma$; this matches the $O(k^2 dot 2^u \/ log_2 u)$ upper bound up to a single $log k$ factor (for $k = u^(O(1))$) and separates $U_2$ from $B_2$ by $Omega(k \/ log k)$ at exponential scale.
(2) *Elementary $2 times$ Shannon counting for all $k >= 2$ (Theorem 3) and general/random outer $h$ (Theorem 4):* using zero external quantum or approximate-degree theorems, we prove $L_DM (G_k) > (1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$ for $k^3 u^2 = o(2^u)$ (and $(2k - 1 - epsilon) 2^u \/ log_2 u$ for fixed $k >= 2$) via a general Robust Corank-Ball Lemma and 3-piece decomposition, and extend this to every outer $h$ with complete 3-XOR hypergraph $H_(plus.o, 3)(h) = binom([k], 3)$—including uniform random $h$ with probability $1 - 2^(-Omega(2^k))$—via Non-Linear and Robust Non-Linear Corank-Ball Lemmas.
(3) *Full $+1$ jump to $(2k - epsilon)$ for $k >= 5$ (Theorem 5) and moderate-$k$ breaking of $2k$ to $(2.2 - o_k (1))k$ (Theorem 2):* via two-level robust slicing we obtain noisy-$G_k$ hardness up to $(2k - epsilon) 2^u \/ log_2 u$ for every fixed $k >= 5$, and via a pure union bound combining a 3-piece decomposition, a 3-line conjunction identity, a Rank-Density Lemma, and a Correlation Tail Lemma we surpass $2k$ starting at $k >= 36$ (Bonami–Beckner) and $k >= 56$ (purely elementary), approaching $(2.2 - o_k (1)) k dot 2^u \/ log_2 u$; a disjoint-block partition lifts both bounds to all growing $k -> infinity$ with $log_2 u$ in the denominator and no upper bound on $k$ for both $G_k$ and random outer $h$.
(4) *Fixed-$k$ strict improvements past $2k - 1$ for $k = 2, 3, 4$ (Theorem 6):* building on the companion entropy analysis for $k = 2$, we establish $L_DM (G_3) >= (5 + 10^(-26)) 2^u \/ log_2 u$ (w.p. $1 - o(1)$) and $L_DM (G_k) >= (2k - 1 + 10^(-11)) 2^u \/ log_2 u$ (w.p. $1 - 2^(-10^(-12) 2^u)$) for all fixed $k >= 4$. We also summarize a partial Lean 4.36 formalization (`FormulaComposition`) covering the core algebraic and combinatorial lemmas.

= Introduction, model, and main results

A central problem in Boolean complexity is understanding how De Morgan formula size behaves under function composition. For integers $k >= 2$ and $u >= 1$ (with $N := 2^u$), let $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ be independent uniform random Boolean functions on disjoint $u$-bit blocks $x^((1)), dots, x^((k)) in {0, 1}^u$, which we also identify with $[N] := {1, dots, N}$. Given an outer Boolean function $h : {0, 1}^k -> {0, 1}$, we study the composed function
$ (h compose R)(x^((1)), dots, x^((k))) := h(R_1 (x^((1))), dots, R_k (x^((k)))), $
and in particular the $k$-way disjoint parity function
$ G_k (R)(x^((1)), dots, x^((k))) := plus.o.big_(j=1)^k R_j (x^((j))). $

We measure complexity by *leaf-size* $L(Phi)$ of a Boolean formula $Phi$, i.e., the number of literal leaves in $Phi$. Write $L_DM (f) = L_(U_2)(f)$ for the minimum leaf-size of a De Morgan formula over the basis $U_2 = {and, or, not}$ computing $f$, and $L_(B_2)(f)$ for the minimum leaf-size over the full binary basis $B_2$ (which includes $plus.o$).

*Baseline counting vs. upper bounds.* Because $(R_1, dots, R_k)$ carries $k 2^u$ bits of entropy and there are $(O(k u))^L = 2^((1 + o(1)) L log_2 (k u))$ De Morgan formulas of leaf-size $L$ over $k u$ variables, naive Shannon counting yields only
$ L_DM (G_k) >= (k - o(1)) (2^u) / (log_2 (k u)) quad ("and" (k - o(1)) (2^u) / (log_2 u) "for fixed" k). $
Over the full basis $B_2$, this counting bound is asymptotically tight: Lupanov's construction \[1\] computes each $R_j$ in leaf-size $(1 + o(1)) 2^u \/ log_2 u$, and combining them with $k - 1$ binary $plus.o$ gates gives $L_(B_2)(G_k) <= (k + o(1)) 2^u \/ log_2 u$. Over the De Morgan basis $U_2$, however, Khrapchenko's theorem \[2\] shows that the $k$-bit parity function itself requires leaf-size $k^2$ (matching the $O(k^2)$ recursive upper bound), so composing an optimal De Morgan parity formula with Lupanov-optimal formulas for $R_1, dots, R_k$ yields the upper bound
$ L_DM (G_k) <= O(k^2 dot (2^u) / (log_2 u)). $
Any lower bound strictly exceeding $k dot 2^u \/ log_2 (k u)$ is therefore a *super-counting* phenomenon specific to the De Morgan basis, separating $U_2$ from $B_2$ at exponential scale.

== Summary of main theorems

We establish six theorems covering the full spectrum from $k = 2$ to arbitrarily growing $k$. Table 1 summarizes the parameter regimes, probability guarantees, and proof techniques.

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (0.72in, 1.15in, 1.50in, 1.18in, 1.95in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.8pt,
  [*Result*], [*Regime of $k$*], [*Lower bound on $L_DM$*], [*Probability*], [*Core method & dependencies*],
  [Theorem 1], [All $k >= k_0 (gamma)$, $u >= u_0$ (no upper bound)], [$Omega((k^2 \/ log k) dot 2^u \/ log_2 (2 k u))$, strong avg-case ($<= 1\/2 + gamma$)], [$1 - 2^(-Omega(k 2^u))$], [Read-once cluster decomposition + Reichardt \[3\] / BBCMW \[4\] + Correlation Tail],
  [Theorem 2], [Fixed $k >= 36$ (BB) / $k >= 56$ (elem); all $k -> infinity$], [$(2.2 - o_k (1)) k dot 2^u \/ log_2 u$ (and $(2.2 - epsilon) k dot 2^u \/ log_2 u$)], [$1 - 2^(-Omega_k (2^u))$ (lift: $1 - 2^(-Omega_epsilon (k 2^u))$)], [Pure union bound: 3-piece split, 3-line identity, Rank-Density, Correlation Tail, disjoint blocks],
  [Theorem 3], [All $k >= 2$ ($k^3 u^2 = o(2^u)$); fixed $k >= 2$], [$(1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$; fixed $k$: $(2k - 1 - epsilon) 2^u \/ log_2 u$], [$1 - 2^(-Omega(epsilon k 2^u))$; fixed: $1 - 2^(-Omega(epsilon 2^u))$], [Completely elementary: Robust Corank-Ball Lemma + 3-piece split],
  [Theorem 4], [Outer $h$ with $H_(plus.o, 3)(h) = binom([k], 3)$ (incl. random $h$)], [$(2k - 1 - epsilon) 2^u \/ log_2 u$ (fixed $k$); $(1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$], [$1 - 2^(-Omega(epsilon 2^u))$ (random $h$: $- 2^(-Omega(2^k))$)], [Completely elementary: Non-Linear & Robust Non-Linear Corank-Ball Lemmas],
  [Theorem 5], [Fixed $k >= 5$ (noisy $G_k$); all $k -> infinity$ lift], [$(2k - epsilon) 2^u \/ log_2 u$; lift: $(2 - o(1)) k dot 2^u \/ log_2 u$], [$1 - 2^(-(epsilon\/25) 2^u)$ (lift: $1 - 2^(-Omega_epsilon (k 2^u))$)], [Completely elementary: 2-level general $lambda N^(m-1)$ robust slicing + disjoint quintets],
  [Theorem 6], [Fixed $k = 2, 3, 4$], [$k=2$: $3 + 4 times 10^(-25)$; $k=3$: $5 + 10^(-26)$; $k=4$: $7 + 10^(-11)$ ($dot 2^u \/ log_2 u$)], [$k=2, 3$: $1 - o(1)$; $k >= 4$: $1 - 2^(-10^(-12) 2^u)$], [Companion $k=2$ entropy proof + pre-restriction sub-bucket pigeonholing],
)
#v(0.15em)
#text(size: 8.4pt)[*Table 1:* Overview of super-counting De Morgan formula lower bounds proved in this paper.]
]
]

*Theorem 1 (Near-Optimal Quadratic Strong Average-Case Lower Bound for $G_k$).* _For every constant $gamma > 0$, there exist constants $c = c(gamma) > 0$, $k_0 = k_0 (gamma) in NN$, and $u_0 in NN$ such that for *all* $k >= k_0$ and *all* $u >= u_0$ (with $N = 2^u$, and no upper bound on $k$), with probability $1 - 2^(-Omega(k 2^u))$ over i.i.d. uniform $R_1, dots, R_k : [N] -> {0, 1}$, *every* De Morgan formula $Psi$ of leaf-size_
$ L(Psi) <= c dot (k^2) / (log_2 k) dot (2^u) / (log_2 (2 k u)) $
_satisfies:_
1. _(Strong average-case hardness): $|EE_(x in [N]^k) [Psi(x) (-1)^(G_k (R)(x))]| <= gamma$ and $PP_(x in [N]^k) [Psi(x) = G_k (R)(x)] <= 1\/2 + gamma$._
2. _(One-sided dense hardness): If $PP_x [Psi(x) = 1 "and" G_k (R)(x) = 0] <= Delta$, then $PP_x [Psi(x) = 1] <= gamma + 2 Delta$._

_In particular, for all fixed $k >= k_0$ (and all $k = u^(O(1))$), $L_DM (G_k) = Omega((k^2 \/ log k) dot 2^u \/ log_2 u)$ w.p. $1 - 2^(-Omega(k 2^u))$; and for general $k >= k_0$, $L_(U_2)(G_k) \/ L_(B_2)(G_k) = Omega(k \/ log k)$._

*Theorem 2 (Breaking the $2k$ Ceiling at Moderate $k$ via Pure Union Bound).*
1. _(Fixed $k >= 36$): For every fixed $k >= 36$ and every $delta in (0, delta_max (k))$, where $delta_max (k) = 0.2 - o_k (1)$ (explicitly: $delta_max (36) >= 0.0032$, $delta_max (40) >= 0.018$, $delta_max (50) >= 0.046$, $delta_max (100) >= 0.110$, $delta_max (200) >= 0.148$, $delta_max (500) >= 0.175$, $delta_max (1000) >= 0.186$), and all sufficiently large $u$, with probability $1 - 2^(-Omega_k (2^u))$,_
   $ L_DM (G_k) > (2 + delta) k dot (2^u) / (log_2 u). $
   _A purely elementary version (using zero external theorems) holds for all $k >= 50$ (with grid refinement) and all $k >= 56$ (with four fixed size caps alone)._
2. _(All growing $k -> infinity$, for both $G_k$ and random outer $h$): For every $epsilon > 0$, there exist $k_1 (epsilon)$ and $u_1 (epsilon)$ such that for all $k >= k_1 (epsilon)$ and $u >= u_1 (epsilon)$ (with no upper growth constraint on $k$),_
   $ L_DM (G_k) > (2.2 - epsilon) k dot (2^u) / (log_2 u) quad "w.p." 1 - 2^(-Omega_epsilon (k 2^u)), $
   _and for a uniform random outer function $h : {0, 1}^k -> {0, 1}$ independent of $R$, for any fixed $delta' in (0, 1)$,_
   $ L_DM (h(R_1, dots, R_k)) > (2.2 - epsilon) k dot (2^u) / (log_2 u) quad "w.p." 1 - 2^(-Omega_epsilon (k 2^u)) - 2^(-Omega(2^((1 - delta') k))). $

*Theorem 3 (Elementary $2 times$ Shannon Counting for All $k >= 2$).* _Let $N = 2^u$, $k >= 2$ with $k^3 u^2 = o(2^u)$, and let $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ be i.i.d. uniform. Using completely elementary methods (zero external quantum or approximate-degree theorems):_
1. _(Growing $k$): For every fixed $epsilon > 0$ and all sufficiently large $u$, w.p. $1 - 2^(-Omega(epsilon k 2^u))$, $L_DM (G_k) > (1 - epsilon)(2k - 1) dot 2^u \/ log_2 (k u)$._
2. _(Fixed $k >= 2$): For every fixed $epsilon > 0$ and all sufficiently large $u$, w.p. $1 - 2^(-Omega(epsilon 2^u))$, $L_DM (G_k) > (2k - 1 - epsilon) dot 2^u \/ log_2 u$._

*Theorem 4 (Elementary $2 times$ Shannon Counting for General and Random Outer Functions $h$).* _For $h : {0, 1}^k -> {0, 1}$ ($k >= 3$), let $H_(plus.o, 3)(h)$ be the 3-uniform hypergraph of triples ${i, j, ell} subset.eq [k]$ for which some restriction of $h$ on $[k] without {i, j, ell}$ equals $z_i plus.o z_j plus.o z_ell$ or its negation, and let $G_plus.o (h)$ be the graph of pairs ${i, j}$ for which some restriction equals $z_i plus.o z_j$ or its negation._
1. _(Complete 3-XOR hypergraph & random outer $h$): Whenever $H_(plus.o, 3)(h) = binom([k], 3)$—which holds w.p. $>= 1 - binom(k, 3)(127\/128)^(2^(k-3)) = 1 - 2^(-Omega(2^k))$ for a uniform random $h$—we have $L_DM (h(R_1, dots, R_k)) > (2k - 1 - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$ for fixed $k >= 3$, and $L_DM (h(R_1, dots, R_k)) > (1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$ w.p. $1 - 2^(-Omega(2^u))$ whenever $3^k k^3 u^2 = o(2^u)$._
2. _(Arbitrary outer $h$ & 3-uniform Hypergraph-XOR): For every $h$ depending on all $k$ inputs (with vertex connectivity $kappa(G_plus.o (h))$ and fractional matching number $nu^*(G_plus.o (h))$), $L_DM (h(R_1, dots, R_k)) > (min((3\/2)k, k + kappa(G_plus.o (h))) - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$, and (for fixed $k$, w.p. $1 - o(1)$) $L_DM (h(R_1, dots, R_k)) >= (k + (1 + 4 times 10^(-25)) nu^*(G_plus.o (h)) - o(1)) 2^u \/ log_2 u$. For 3-uniform complete Hypergraph-XOR $F_(K_d^((3)))(e, x, y, z) = R_(a(e))(x) plus.o R_(b(e))(y) plus.o R_(c(e))(z)$, $L_DM (F_(K_d^((3)))) > (2d - 1 - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$._

*Theorem 5 (Full $+1$ Jump to $(2k - epsilon)$ for $k >= 5$ and Disjoint-Quintet Lift).*
1. _(Fixed $k >= 5$, noisy $G_k$): For every fixed $k >= 5$, every $epsilon in (0, 1)$, and $eta_k = N^(1\/40)$, for all sufficiently large $u$, w.p. $1 - 2^(-(epsilon\/25) 2^u)$, no De Morgan formula of leaf-size $<= (2k - epsilon) 2^u \/ log_2 u$ disagrees with $G_k$ (or $not G_k$) on at most $eta_k N^(k-1)$ inputs. In particular, $L_DM (G_k) > (2k - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-(epsilon\/25) 2^u)$._
2. _(Disjoint-quintet lift to all growing $k$): Partitioning $[k]$ into $floor(k\/5)$ disjoint quintets yields, for every $epsilon > 0$ and all sufficiently large $k >= k_1 (epsilon)$ and $u >= u_1 (epsilon)$ (with no upper bound on $k$), $L_DM (G_k) > (2 - epsilon) k dot 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega_epsilon (k 2^u))$, and likewise for uniform random outer $h$ w.p. $1 - 2^(-Omega_epsilon (k 2^u)) - 2^(-Omega(2^((1 - delta') k)))$._

*Theorem 6 (Fixed-$k$ Strict Improvements Past $2k - 1$ for $k = 2, 3, 4$).* _For i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ and all sufficiently large $u$:_
- _($k = 2$, companion entropy theorem \[5\]): w.p. $1 - o(1)$, $L_DM (G_2) >= (3 + 4 times 10^(-25)) 2^u \/ log_2 u$._
- _($k = 3$): w.p. $1 - o(1)$, $L_DM (G_3) >= (5 + 10^(-26)) 2^u \/ log_2 u$._
- _($k >= 4$): for every fixed $k >= 4$, w.p. $1 - 2^(-10^(-12) 2^u)$, $L_DM (G_k) >= (2k - 1 + 10^(-11)) 2^u \/ log_2 u$._

*Organization.* Section 2 proves Theorem 1 and the Correlation Tail Lemma (both elementary and Bonami–Beckner forms). Section 3 develops the elementary Corank-Ball machinery, records the exact $2k - 1$ and $2k$ barriers, and proves Theorem 3. Section 4 proves Theorem 4 via the Non-Linear and Robust Non-Linear Corank-Ball Lemmas. Section 5 proves the noisy-$G_m$ lemma, Theorem 5, and the general Disjoint-Block Partition Lemma. Section 6 proves Theorem 2 via a pure union bound. Section 7 proves Theorem 6. Section 8 documents provenance and the Lean 4.36 formalization.

= Near-optimal quadratic strong average-case lower bound (Proof of Theorem 1)

Throughout this section we write the proof of Theorem 1 for $gamma = 0.11$; for any constant $gamma > 0$, replacing the approximation error $1\/10$ by $gamma\/2$ in Step 2 scales the universal constant $C_0$ by $O(log(1\/gamma))$ and leaves every remaining step unchanged. Before decomposing any De Morgan formula $Psi$, we simplify away all constant leaves $0, 1$ (which never increases leaf-size; constant formulas $0, 1$ are handled trivially via the empty monomial $chi_emptyset equiv 1$). Set
$ L := a dot k (N) / (log_2 (2 k u)), quad a := c (k) / (log_2 k) >= 1 / 20, quad s := floor(beta k (N) / (log_2 (2 k u))), quad beta := 1 / (40 C_0^2 a). $
Notice that $k$ cancels in $beta k = (log_2 k) \/ (40 C_0^2 c)$, so $s >= 1$ holds uniformly for all $k >= k_0$ and $u >= u_0$ with no upper bound on $k$.

== Read-once cluster decomposition

*Lemma 2.1 (Read-Once Cluster Decomposition).* _Let $Psi$ be a De Morgan formula of leaf-size $L(Psi) <= L$ with no constant leaves, and let $s >= 1$. Then there exist a read-once monotone De Morgan formula $H(y_1, dots, y_M)$ with $M < 10 L \/ (s + 1)$ (and $M = 1$ if $L(Psi) <= s$) and Boolean functions $v_1 (x), dots, v_M (x) in {0, 1}$ such that $Psi(x) = H(v_1 (x), dots, v_M (x))$ pointwise, where the inputs $v_1, dots, v_M$ are grouped into clusters: each 0-input cluster contributes one variable $a_i (x)$ computed by a De Morgan subformula of leaf-size $<= s$, and each 1-input cluster contributes two variables $(a_i (x), b_i (x))$ obtained as $a_i = T_i [0]$ and $b_i = T_i [1]$ from a 1-hole monotone De Morgan context $T_i [z]$ of ordinary leaf-size $<= s$._

*Proof.* Push all negations in $Psi$ to the leaves by De Morgan's laws; this preserves leaf-size $L(Psi)$ and makes every internal gate $and$ or $or$.
- If $L(Psi) <= s$, take $H(y_1) = y_1$ and $v_1 = Psi$ (a single 0-input cluster, $M = 1$).
- If $L(Psi) > s$, let $A$ be the set of minimal nodes $v$ of $Psi$ with $leaves(v) > s$ (so both children of every $v in A$ have $<= s$ leaves). The subtrees rooted at nodes of $A$ are pairwise disjoint, so $|A| <= L \/ (s + 1)$. Let $B := LCA(A) union {upright("root")}$ be the lowest-common-ancestor closure of $A$ together with the root. Since $A$ is an antichain of size $|A|$, $|LCA(A)| <= 2|A| - 1$ and hence $|B| <= 2|A| <= 2 L \/ (s + 1)$. Every $v in B$ is a single $and$ or $or$ gate.
  - Consider the compressed tree on $B$. Each of its $|B| - 1$ edges corresponds to a directed path $P$ in $Psi$ between two nodes of $B$ whose hanging side-subtrees all have $<= s$ leaves (if any side-subtree had $> s$ leaves, it would contain a node of $A$, forcing its attachment vertex on $P$ into $B$). Greedily chop $P$ into maximal contiguous segments of ordinary leaf-size $<= s$. Every adjacent pair of segments sums to $>= s + 1$ leaves, so $P$ is partitioned into $q_P <= 1 + 2 dot leaves(P) \/ (s + 1)$ segments. Summing over all $|B| - 1$ compressed edges yields $sum_P q_P <= |B| - 1 + 2 L \/ (s + 1)$.
  - Each segment $T_i$ is a 1-hole monotone context with $<= s$ ordinary leaves and one placeholder input wire $z$. By monotonicity in $z$, $T_i (x; z) = a_i (x) or (b_i (x) and z)$ pointwise on ${0, 1}$, where $a_i := T_i [0]$ and $b_i := T_i [1]$ introduce $2$ fresh variables.
  - Each vertex $v in B$ has $2$ child-wires, and $|B| - 1$ of them lead to another node of $B$, leaving $|B| + 1$ hanging 0-input subtrees of leaf-size $<= s$, each introducing $1$ fresh variable $a_i$.
  - Replacing each 0-input cluster by $a_i$ and each 1-input cluster by $a_i or (b_i and z)$ produces a read-once monotone De Morgan formula $H(y_1, dots, y_M)$ satisfying $H(v(x)) = Psi(x)$ pointwise with
    $ M <= (|B| + 1) + 2(|B| - 1 + (2 L) / (s + 1)) = 3|B| - 1 + (4 L) / (s + 1) <= (10 L) / (s + 1) - 1 < (10 L) / (s + 1). $
    #h(1fr) $square$

For our parameters $L = a k N \/ log_2 (2 k u)$ and $s + 1 > beta k N \/ log_2 (2 k u)$, Lemma 2.1 gives $M < 10 a \/ beta$.

== Approximate degree and $L_1$-norm bound

By *Reichardt* (SODA 2011 \[3\]), every (arbitrarily unbalanced) read-once De Morgan formula $H$ of leaf-size $M$ has bounded-error quantum query complexity $Q_(1\/10)(H) = O(Adv^(plus.minus)(H)) = O(sqrt(M))$. Combined with *Beals–Buhrman–Cleve–Mosca–de Wolf* (JACM 2001 \[4\]), there exists a universal constant $C_0 > 0$ such that $H$, viewed as a function ${-1, +1}^M -> {0, 1}$ under $y_j = (-1)^(v_j)$, admits a multilinear real polynomial
$ P(y) = sum_(T subset.eq [M], space |T| <= d) c_T product_(j in T) y_j, quad d <= C_0 sqrt(M), $
satisfying $|H(y) - P(y)| <= 1\/10$ for all $y in {-1, +1}^M$. With $beta = 1 \/ (40 C_0^2 a)$, we obtain
$ M < M_max := 400 C_0^2 a^2, quad d <= d_max := 20 C_0^2 a, quad d dot s <= 1 / 2 k (N) / (log_2 (2 k u)). $
Because $|P(y)| <= 1.1$ for every $y in {-1, +1}^M$, Parseval's identity gives $sum_T c_T^2 = EE_y [P(y)^2] <= 1.21$. If $d = 0$, then $L_1 (P) <= 1.1$; otherwise Cauchy–Schwarz and the monotonicity of $(e M \/ d)^(d\/2)$ in $M$ and in $d <= M$ (valid for $a >= 1\/20$) yield
$ L_1 (P) := sum_(|T| <= d) |c_T| <= 1.1 sqrt(sum_(j=0)^d binom(M, j)) <= 2 ((e M) / d)^(d\/2) <= 2 (20 e dot a)^(10 C_0^2 a). $

== Correlation tail lemma for $G_k$

The following lemma powers both Theorem 1 (via its elementary half) and Theorem 2 (via both its elementary and Bonami–Beckner halves). Let $h(p) := -p log_2 p - (1 - p) log_2 (1 - p)$ denote binary entropy.

*Lemma 2.2 (Correlation Tail Lemma for $G_k$).* _Fix $k >= 1$, $b in (0, k)$, and any function $g : [N]^k -> [-1, 1]$ with $norm(g)_2^2 = EE_x [g(x)^2]$. Let $tau in (0, 1)$ satisfy either:_
- _(Elementary): $k(1 - h((1 - tau^(1\/k))\/2)) > b$, or_
- _(Bonami–Beckner): $tau = (1 - 2 d)^k$ where $inf_(rho in (0, 1)) (-d log_2 ((1 - rho)\/(1 + rho)) - log_2 (1 + rho) + (b\/k)(2 rho)\/(1 + rho)) < 0$._

_Then for any $epsilon > norm(g)_2 sqrt(tau)$ and all sufficiently large $N$,_
$ PP_(R tilde F2^(k N)) [|EE_(x in [N]^k) [g(x) (-1)^(G_k (R)(x))]| >= epsilon] <= 2 dot 2^(-b N). $
_(In the elementary case, if $k(1 - h((1 - tau^(1\/k))\/2)) - b >= eta k$ with $eta > 0$, then the bound holds uniformly for all $k >= 1$ once $(N + 1) dot 2^(-eta N) < (epsilon^2 \/ norm(g)_2^2 - tau)^(1\/k)$.)_

*Proof.* By symmetry of $R |-> -R$, it suffices to bound the upper tail $A := {R in F2^(k N) : EE_x [g(x)(-1)^(G_k (R)(x))] >= epsilon}$ by $|A| <= 2^((k - b) N)$. Suppose for contradiction that $|A| > 2^((k - b) N)$. Averaging over $R in A$ and applying Cauchy–Schwarz over $x in [N]^k$ gives
$ (epsilon^2) / (norm(g)_2^2) <= EE_x [(EE_(R in A) [(-1)^(G_k (R)(x))])^2] = EE_(R, R' in A) [product_(j=1)^k (1 - (2 |R_j plus.o R'_j|) / N)] <= EE_(R, R' in A) [product_(j=1)^k t_j], $
where $t_j := |1 - 2|R_j plus.o R'_j| \/ N| in [0, 1]$.

- _Elementary branch:_ Set $u_j := ln t_j in (-infinity, 0]$ and define $psi(u) := h((1 - e^u)\/2)$. Differentiating on $(-infinity, 0)$ yields
  $ psi'(u) = - (t) / (ln 2) artanh(t) < 0, quad psi''(u) = - (t) / (ln 2) (artanh(t) + (t) / (1 - t^2)) < 0, $
  where $t = e^u in (0, 1)$. Thus $psi$ is strictly decreasing and strictly concave. For any Hamming weight tuple $w = (w_1, dots, w_k) in {0, dots, N}^k$ with $product_(j=1)^k t_j > tau$, Jensen's inequality gives
  $ (1) / k sum_(j=1)^k h((w_j) / N) = (1) / k sum_(j=1)^k psi(u_j) <= psi((1) / k sum_(j=1)^k u_j) <= h((1 - tau^(1\/k)) / 2), $
  so the number of pairs $(R, R')$ with weight tuple $w$ is at most $|A| dot product_(j=1)^k binom(N, w_j) <= |A| dot 2^(k N h((1 - tau^(1\/k))\/2))$. Summing over all $(N + 1)^k$ weight tuples and dividing by $|A|^2$ (using $|A| > 2^((k - b) N)$) yields
  $ PP_(R, R' in A) [product_(j=1)^k t_j > tau] <= (N + 1)^k dot 2^(-(k(1 - h((1 - tau^(1\/k))\/2)) - b) N). $
  Therefore $EE_(R, R' in A) [product t_j] <= tau + (N + 1)^k dot 2^(-(k(1 - h((1 - tau^(1\/k))\/2)) - b) N) < epsilon^2 \/ norm(g)_2^2$ for sufficiently large $N$, a contradiction.

- _Bonami–Beckner branch:_ Symmetrize $A$ to $tilde(A) := {(R_1 plus.o c_1 bold(1), dots, R_k plus.o c_k bold(1)) : R in A, c in {0, 1}^k}$, so $|A| <= |tilde(A)| <= 2^k |A|$ and $mu(tilde(A)) := |tilde(A)| \/ 2^(k N) > 2^(-b N)$. For every $(R, R') in A times A$, define $R''_j := R'_j plus.o bold(1)_(|R_j plus.o R'_j| > N\/2) dot bold(1) in tilde(A)$, so $|R_j plus.o R''_j| <= N\/2$ and $t_j = 1 - 2|R_j plus.o R''_j|\/N$. By AM-GM, $product_(j=1)^k t_j <= (1 - 2|R plus.o R''| \/ (k N))^k$, and the map $(R, R') |-> (R, R'')$ is at most $2^k$-to-1. For any $rho in (0, 1)$, let $lambda := (1 - rho)\/(1 + rho)$ and let $T_rho$ be the Bonami–Beckner noise operator on $F2^(k N)$ \[6\]. By hypercontractivity, $langle bold(1)_(tilde(A)), T_rho bold(1)_(tilde(A)) rangle <= norm(bold(1)_(tilde(A)))_(1 + rho)^2 = mu(tilde(A))^(2\/(1 + rho))$, whence
  $ EE_(R, R'' in tilde(A)) [lambda^(|R plus.o R''|)] = (1 + rho)^(-k N) mu(tilde(A))^(-2) langle bold(1)_(tilde(A)), T_rho bold(1)_(tilde(A)) rangle <= (1 + rho)^(-k N) mu(tilde(A))^(-(2 rho)\/(1 + rho)) <= (1 + rho)^(-k N) 2^((2 rho)\/(1 + rho) dot b N). $
  By Markov's inequality,
  $ PP_(R, R'' in tilde(A)) [|R plus.o R''| < d k N] <= lambda^(-d k N) EE_(tilde(A) times tilde(A)) [lambda^(|R plus.o R''|)] <= 2^(k N (-d log_2 ((1 - rho)\/(1 + rho)) - log_2 (1 + rho) + (b\/k)(2 rho)\/(1 + rho))) = 2^(-Omega(N)). $
  Since $|tilde(A)| \/ |A| <= 2^k$ and the map is at most $2^k$-to-1, $PP_(A times A) [product t_j > (1 - 2 d)^k] <= 2^(3 k) PP_(tilde(A) times tilde(A)) [|R plus.o R''| < d k N] = 2^(-Omega(N))$, contradicting $epsilon^2 \/ norm(g)_2^2 > tau$. #h(1fr) $square$

== Monomial counting and completion of Proof of Theorem 1

Every monomial $chi_T (x) := product_(j in T) y_j (x) in {-1, +1}$ ($|T| <= d$) depends on $r in {0, dots, d}$ clusters of total ordinary leaf-size at most $L' := d dot s <= (1\/2) k N \/ log_2 (2 k u)$, together with $p <= r$ placeholder leaves $z$, giving total leaf count $L'' = L' + p <= L' + d$. Each touched 1-input cluster contributes one of three factors ${(-1)^(a_i), (-1)^(b_i), (-1)^(a_i plus.o b_i)}$ (and each 0-input cluster contributes $(-1)^(a_i)$). Counting all distinct functions $chi_T$ realizable across *all* De Morgan formulas $Psi$ of leaf-size $<= L$:
- Ordered binary forests on $r$ roots with $L''$ leaves: $(r \/ (2 L'' - r)) binom(2 L'' - r, L'' - r) <= 2^(2 L'')$ (and $1$ for $r = 0$).
- Internal gate labels ($and, or$): at most $2^(L'')$.
- Placeholder positions: $sum_(p=0)^r binom(L'', p) <= 2^(L'')$.
- Literal labels on the $L'$ ordinary leaves: $(2 k u)^(L') = 2^(L' log_2 (2 k u)) <= 2^((1\/2) k N)$.
- Cluster factor choices: at most $3^r <= 3^d$.

Thus the total number of distinct monomials $chi_T$ (including $chi_emptyset equiv 1$) is at most
$ |calF| <= (d + 1) 3^d sum_(L'' <= L' + d) 2^(4 L'') (2 k u)^(L') = 2^((1\/2 + o_u (1)) k N), $
uniformly in $k >= k_0$ (since $d = O(k \/ log k) = o_u (k N)$ and $4 L' = O(k N \/ log_2 (2 k u)) = o_u (k N)$).

Apply the elementary branch of Lemma 2.2 with $b = 0.51 k$ and $tau^(1\/k) = 0.79$: since $1 - h((1 - 0.79)\/2) = 1 - h(0.105) = 0.515352 > 0.51$ and $sqrt(tau) = 0.79^(k\/2) = 2^(-0.170038 k) < 2^(-0.17 k)$, every fixed $chi_T in calF$ violates $|EE_x [chi_T (x) (-1)^(G_k (R)(x))]| < 2^(-0.17 k)$ with probability at most $2 dot 2^(-0.51 k N)$ (uniformly for all $u >= 12$ and all $k >= 1$, since $(N + 1)^k 2^(-0.005352 k N) < 2^(-0.34 k) - 2^(-0.340076 k)$). By a union bound over $|calF| <= 2^(0.505 k N)$ (for $u >= u_0$), *every* $chi_T in calF$ simultaneously satisfies $|EE_x [chi_T (x) (-1)^(G_k (R)(x))]| <= 2^(-0.17 k)$ with probability $1 - 2^(-Omega(k N))$.

On this event, for every De Morgan formula $Psi$ of leaf-size $<= L$,
$ |EE_x [Psi(x) (-1)^(G_k (R)(x))]| <= 1 / 10 + L_1 (P) dot 2^(-0.17 k) <= 1 / 10 + 2 (20 e dot a)^(10 C_0^2 a) dot 2^(-0.17 k). $
Setting $a = c k \/ log_2 k$ with $c := 0.015 \/ C_0^2$ ensures $10 C_0^2 a log_2 (20 e dot a) < 0.16 k$ for all $k >= k_0$, so the second term is at most $2 dot 2^(-0.01 k) < 0.005$, giving $|EE_x [Psi(x) (-1)^(G_k (R)(x))]| <= 0.105 < 0.11$.
1. Because $chi_emptyset equiv 1 in calF$ gives $|1 - 2 mu(G_k)| <= 2^(-0.17 k)$, the exact identity $PP[Psi = G_k] = (1 - mu(G_k)) - EE[Psi (-1)^(G_k)]$ implies $PP[Psi = G_k] <= 1\/2 + (1\/2) 2^(-0.17 k) + 0.105 <= 0.61$.
2. For one-sided error $Delta = PP[Psi = 1, G_k = 0]$, the identity $mu(Psi) = 2 PP[Psi = 1, G_k = 0] - EE[Psi (-1)^(G_k)]$ yields $mu(Psi) <= 2 Delta + 0.11$. #h(1fr) $square$

= Elementary $2 times$ Shannon counting for all $k >= 2$ (Proof of Theorem 3)

In this section we prove Theorem 3 by completely elementary combinatorial methods (requiring zero external quantum or approximate-degree theorems). We first record the exact sharpness barriers at $2k - 1$ and $2k$, then establish the general Robust Corank-Ball Lemma and the 2-piece bound, and finally prove Theorem 3 via a 3-piece decomposition.

== Sharpness and structural barriers at $2k - 1$ and $2k$

- *Exact 2-piece and 3-piece black-box ceiling ($2k - 1$):*
  - _2-piece:_ $Phi[square.stroked] = (R_1 and not G_(k-1)) or (not R_1 and square.stroked)$ has entropy $H(Phi) = k N$, and $Psi = G_(k-1)$ has entropy $H(Psi) = (k - 1) N$; total $(2k - 1) N$.
  - _3-piece ($C[Psi_L or Psi_R]$):_ $C[square.stroked] = square.stroked$, $Psi_L = bold(1)_(x_1 in H_L) and G_k$, $Psi_R = bold(1)_(x_1 in H_R) and G_k$ for a fixed half-partition $[N] = H_L union.sq H_R$; then $H(Psi_L) = H(Psi_R) = (k - 1\/2) N$, total $(2k - 1) N$.
- *Exact 4-piece black-box ceiling ($2k$):* A balanced split $G_k = (G_A and not G_B) or (not G_A and G_B)$ ($|A| = |B| = k\/2$) uses four pieces of entropy $(k\/2) N$ each, total $2k N$.
- *Case-1 corank barrier at $2k$:* For odd $k >= 3$, the 1-hole context $C[square.stroked] = (and.big_(j=1)^k R_j) or ((or.big_(j=1)^k R_j) and square.stroked)$ has De Morgan leaf-size $(2k + o(1)) 2^u \/ log_2 (k u)$, satisfies $C[G_k] = G_k$ identically, and its determined set $G_D (C) := {x : C[0](x) = C[1](x)}$ has $F2$-corank $2k - 2 = O(k) << theta N$.

== General robust corank-ball lemma and 2-piece bound

For a 1-hole monotone context $C[square.stroked]$ over $[N]^k$ (obtained after pushing negations to leaves), let $G_D (C) := {x in [N]^k : C[0](x) = C[1](x)}$ be its *determined set* and $F_C (x) := C[0](x)$ its determined value on $G_D (C)$; outside $G_D (C)$, monotonicity forces $C[z](x) = z$. For any $E subset.eq [N]^m$, let $A_E in F2^(|E| times m N)$ be the incidence matrix whose row for $y = (y_1, dots, y_m) in E$ has $1$'s in positions $(j, y_j)$ ($j in [m]$), and let $d(E) := m N - rank_(F2)(A_E) = dim ker(A_E)$ be its $F2$-corank.

*Lemma 3.1 (Exact Hypergraph Corank-Ball Lemma).* _Let $m >= 2$, $N >= 1$, $theta in (0, m]$, and let $E subset.eq [N]^m$ have basis $V = [V^((1)) | dots | V^((m))] in F2^(d times m N)$ of $ker(A_E)$. If some coordinate $j^* in [m]$ satisfies $rank(V^((j^*))) > (theta\/m) N$, then there exists $z^* in [N]$ such that $|E inter {x_(j^*) = z^*}| < (m\/theta) N^(m-2)$. Consequently, for any $Psi : [N]^m -> {0, 1}$ agreeing with $G_m (R)$ outside $E$, the tuple $R^((-j^*))$ is determined by $(Psi, j^*, z^*, R_(j^*)(z^*))$ up to at most $2^(m-1) N^((m-1)(m-2)) (N + 1)^((m-1) floor(m\/theta))$ choices._

*Proof.* Let $r := rank(V^((j^*))) > (theta\/m) N$. Choose $r$ linearly independent columns of $V^((j^*))$, indexed by $z_1, dots, z_r in [N]$; they are pairwise distinct. For each $i in [r]$, every $y in E_i := {y in [N]^(m-1) : (y, z_i) in E}$ satisfies $plus.o.big_(j != j^*) v_j (y_j) = v_(j^*)(z_i)$ (where $v_j (x_j)$ denotes the $(j, x_j)$-column of $V$). Hence $E_1, dots, E_r$ are pairwise disjoint subsets of $[N]^(m-1)$, so some $z^* = z_(i^*)$ has $|E_(i^*)| <= N^(m-1) \/ r < (m\/theta) N^(m-2)$. For each $j != j^*$, averaging $|E_(i^*)|$ over $y^((-j)) in [N]^(m-2)$ yields a 1D fiber along coordinate $j$ intersecting $E_(i^*)$ in at most $floor(m\/theta)$ points; specifying the fiber coordinates, parity bit, and error locations/values pins $R_j$. #h(1fr) $square$

We now state the error-resilient upgrade in general $(lambda, m, theta)$ form, which handles both Theorem 3 ($lambda = k\/theta$) and Theorem 5 / Lemma 5.1 (general $lambda N^(m-1)$ error budgets).

*Lemma 3.2 (General Robust Corank-Ball Lemma).* _Let $m >= 2$, $E subset.eq [N]^m$, $lambda > 0$, and set $eta := 2 lambda$. Define the error-resilient kernel_
$ K_eta (E) := {v in F2^(m N) : |{y in E : plus.o.big_(j=1)^m v_j (y_j) = 1}| <= eta N^(m-1)}. $
1. _For any fixed $F : E -> {0, 1}$, if $R, R' in F2^(m N)$ satisfy $plus.o.big_(j=1)^m R_j (y_j) = F(y)$ on $E without Delta_R$ and $plus.o.big_(j=1)^m R'_j (y_j) = F(y)$ on $E without Delta_(R')$ for some (possibly distinct) sets $Delta_R, Delta_(R') subset.eq [N]^m$ with $|Delta_R|, |Delta_(R')| <= lambda N^(m-1)$, then $R plus.o R' in K_eta (E)$. Hence, for every $T subset.eq [m]$, fixing $(E, F)$ leaves at most $|proj_T (K_eta (E))|$ consistent tuples $R_T$._
2. _For any set $Delta subset.eq [N]^m$ with $|Delta| <= lambda N^(m-1)$ and any $theta in (0, m\/4]$, if some coordinate $j_1 in [m]$ satisfies $|proj_(j_1)(K_eta (E))| > 2^((theta\/m) N)$, then there exists $z_(i^*) in [N]$ such that_
   $ |(E union Delta) inter {y_(j_1) = z_(i^*)}| <= D(m, theta, lambda) dot N^(m-2), quad D(m, theta, lambda) := (2 m log_2 (2 e m \/ theta)) / theta dot (1 + 9 lambda). $
   _(In particular, for $m = k - 1 >= 2$ and $lambda = k\/theta >= 1$, $D(k - 1, theta, k\/theta) <= (20 k^2 log_2 (2 e k \/ theta)) \/ theta^2$.)_

*Proof.*
1. Every $y in E$ with $plus.o.big_j (R_j plus.o R'_j)(y_j) = 1$ lies in $Delta_R union Delta_(R')$, which has size $<= 2 lambda N^(m-1) = eta N^(m-1)$. Fixing one consistent $R^((0))$, every consistent $R_T$ has the form $R_T^((0)) plus.o proj_T (v)$ with $v in K_eta (E)$.
2. Let $calF := proj_(j_1)(K_eta (E)) subset.eq {0, 1}^N$ and $r := VC(calF) >= 1$. By Sauer–Shelah \[7\], $2^((theta\/m) N) < |calF| <= sum_(i=0)^r binom(N, i) <= (e N \/ r)^r$, which forces $r > theta N \/ (2 m log_2 (2 e m \/ theta))$. Let $Z = {z_1, dots, z_r} subset.eq [N]$ be shattered by $calF$. For each $p in {0, 1}^r$, pick $v^((p)) in K_eta (E)$ with $v_(j_1)^((p))|_Z = p$ ($M := 2^r$ vectors). Define orthogonal vectors $chi_i in {plus.minus 1}^M$ by $(chi_i)_p = (-1)^(p_i)$ (so $langle chi_i, chi_(i') rangle = M delta_(i, i')$), and for each $y^((-j_1)) in [N]^(m-1)$ define $chi(y^((-j_1)))_p := (-1)^(plus.o.big_(j != j_1) v_j^((p))(y_j))$.
   Let $S(y^((-j_1))) := {i in [r] : (y^((-j_1)), z_i) in E}$ and $s := |S(y^((-j_1)))|$. By Bessel's inequality, $sum_(i in S) langle chi_i, chi(y^((-j_1))) rangle^2 <= M^2$, so Cauchy–Schwarz gives $sum_(i in S) langle chi_i, chi(y^((-j_1))) rangle <= sqrt(s) M$. Since $(s - sqrt(s))\/2 >= (s - 1)\/4$ for all $s >= 0$ (as $2(s - sqrt(s)) - (s - 1) = (sqrt(s) - 1)^2 >= 0$ for $s >= 1$, and $0 >= -1\/4$ at $s = 0$),
   $ sum_(i in S) (M - langle chi_i, chi(y^((-j_1))) rangle) / 2 >= (s - sqrt(s)) / 2 M >= (s - 1) / 4 M. $
   Summing over all $y^((-j_1)) in [N]^(m-1)$ and using $v^((p)) in K_eta (E)$ yields
   $ (M) / 4 sum_(y^((-j_1))) (|S(y^((-j_1)))| - 1) <= sum_(p in {0, 1}^r) |{y in E : plus.o.big_j v_j^((p))(y_j) = 1}| <= M eta N^(m-1). $
   Dividing by $M\/4$ gives $sum_(i=1)^r |E inter {y_(j_1) = z_i}| <= (1 + 4 eta) N^(m-1)$. Adding $sum_(i=1)^r |Delta inter {y_(j_1) = z_i}| <= |Delta| <= lambda N^(m-1)$ gives $sum_(i=1)^r |(E union Delta) inter {y_(j_1) = z_i}| <= (1 + 9 lambda) N^(m-1)$. Averaging over $i in [r]$ produces $z_(i^*) in Z$ with $|(E union Delta) inter {y_(j_1) = z_(i^*)}| <= (1 + 9 lambda) N^(m-1) \/ r <= D(m, theta, lambda) N^(m-2)$. #h(1fr) $square$

*Lemma 3.3 (Elementary 2-Piece Counting Bound).* _Let $k >= 2$, $theta in (0, 1)$ with $k^2 u \/ theta = o(N)$ and $theta = o(1)$, and consider pairs $(tilde(C), tilde(Psi))$ of a 1-hole monotone context $tilde(C)$ (normalized leaf weight $beta = s_(tilde(C)) log_2 (k u) \/ N$) and subformula $tilde(Psi)$ (normalized weight $gamma = s_(tilde(Psi)) log_2 (k u) \/ N$) with $tilde(C)[tilde(Psi)] = G_k (R)$. The number of tuples $R in F2^(k N)$ realized by such pairs is at most_
$ 2^((max(beta, space gamma, space (1 + beta + gamma) / 2) + theta + o(k)) N) $
_(with $o(1)$ in place of $o(k)$ and $log_2 u$ in place of $log_2 (k u)$ for fixed $k$). In particular, all pairs with $beta < k - epsilon\/4$, $gamma < k - epsilon\/4$, and $beta + gamma <= 2k - 1 - epsilon + o(1)$ realize at most $2^((k - epsilon\/4 + theta + o(1)) N)$ tuples $R$._

*Proof.* Let $V = [V^((1)) | dots | V^((k))]$ be a basis of $ker(A_(G_D (tilde(C))))$ of dimension $d = d(G_D (tilde(C)))$.
- _Case 1 ($d <= theta N$):_ Each $tilde(C)$ allows at most $2^(theta N)$ consistent tuples $R$, giving $<= 2^((beta + theta + o(k)) N)$.
- _Case 2 ($d > theta N$):_ Pick $j^* = arg max_j rank(V^((j)))$, so $rank(V^((j^*))) >= d\/k > (theta\/k) N$. By Lemma 3.1, $tilde(Psi)$ pins $R^((-j^*))$ up to $B = 2^(o(N))$ choices (since $k^2 u \/ theta = o(N)$). Let $d^((-j^*)) := rank(V^((-j^*)))$ (so fixed $tilde(C)$ allows $<= 2^(d^((-j^*)))$ consistent $R^((-j^*))$'s).
  - _Subcase 2a ($d^((-j^*)) > theta N$):_ Some $j^(**) != j^*$ also satisfies $rank(V^((j^(**)))) > (theta\/k) N$, so applying Lemma 3.1 to both $j^*$ and $j^(**)$ pins all $k$ functions from $tilde(Psi)$ up to $2^(o(N))$ choices: count $<= 2^((gamma + o(k)) N)$.
  - _Subcase 2b ($d^((-j^*)) <= theta N$):_ Let $calQ(R^((-j^*)))$ be the set of $tilde(Psi)$ compatible with $R^((-j^*))$ via Lemma 3.1, so $sum_(R^((-j^*))) |calQ(R^((-j^*)))| <= |calP_(s_(tilde(Psi)))| dot 2^(o(N)) = 2^((gamma + o(k)) N)$. Set $delta := max(0, (1 + gamma - beta)\/2)$ and split $R^((-j^*))$ into Heavy ($|calQ(R^((-j^*)))| >= 2^(delta N)$) and Light ($< 2^(delta N)$):
    - _Heavy:_ at most $2^((gamma - delta + o(k)) N)$ tuples $R^((-j^*))$, each paired with $2^N$ choices of $R_(j^*)$, giving $<= 2^((1 + gamma - delta + o(k)) N)$.
    - _Light:_ fix $tilde(C)$ ($2^((beta + o(k)) N)$ choices), a consistent Light $R^((-j^*))$ ($<= 2^(theta N)$ choices), and $tilde(Psi) in calQ(R^((-j^*)))$ ($< 2^(delta N)$ choices); together $(tilde(C), tilde(Psi), R^((-j^*)))$ determines $R_(j^*)$ on the non-determined slice, giving $<= 2^((beta + delta + theta + o(k)) N)$.
    Both exponents are at most $max((1 + beta + gamma)\/2, beta) + theta + o(k)$ (at $delta = 0$, $1 + gamma < beta$). #h(1fr) $square$

== Complete proof of Theorem 3

For $k = 2$, $2k - 1 = 3$ follows directly from Lemma 3.3 via a $1\/3$–$2\/3$ separator on $L' <= (3 - epsilon) N \/ log_2 u$, which yields $beta, gamma <= 2 - (2\/3) epsilon + o(1)$ and $beta + gamma <= 3 - epsilon + o(1)$, so $max(beta, gamma, (1 + beta + gamma)\/2) <= 2 - epsilon\/2 + o(1) < 2$.

Now fix $k >= 3$ and push negations to leaves. We write the proof for fixed $k$; for growing $k$ with $k^3 u^2 = o(N)$, replace $epsilon$ by $epsilon k$ (noting $(1 - epsilon)(2k - 1) <= 2k - 1 - epsilon k$) and $log_2 u$ by $log_2 (k u)$ throughout: every $2^((a + o(1)) N)$ formula-counting factor becomes $2^((a + o(k)) N)$ (since $O(L') = O(k N \/ log_2 (k u)) = o(k N)$), absorbed together with all $o(N) = o(k N)$ corank/fiber overheads by the $Omega(epsilon k N)$ slack. Set $theta := (k^3 u^2 \/ N)^(1\/3) = o(1)$, so $D := (20 k^2 log_2 (2 e k \/ theta))\/theta^2$ satisfies $k D u = O((k^3 u^2)^(1\/3) N^(2\/3)) = O(theta N) = o(N)$ and $k^2 u \/ theta = o(N)$.

*Step 1 (3-piece tree decomposition).* Let $L' <= L := floor((2k - 1 - epsilon) N \/ log_2 u)$ and set $T := floor((k - epsilon\/2) N \/ log_2 u)$. If $L' < T$, direct formula counting gives $<= 2^((k - epsilon\/2 + o(1)) N)$. Otherwise walk down from the root to a node $v$ with $s(v) >= T$ whose children $v_L, v_R$ satisfy $s_L, s_R < T$. Let $C[square.stroked]$ be the 1-hole monotone context above $v$ ($s_C = L' - s(v) + 1$). By De Morgan duality ($not G_k =^d G_k$, factor $2$), assume WLOG that $Phi = C[Psi_L or Psi_R]$. Setting $a = s_L log_2 u \/ N$, $b = s_R log_2 u \/ N$, $c = s_C log_2 u \/ N$:
$ a < k - epsilon / 2, quad b < k - epsilon / 2, quad a + b >= k - epsilon / 2 - o(1), quad a + b + c <= 2k - 1 - epsilon + o(1), $
which forces $c <= k - 1 - epsilon\/2 + o(1) < k - epsilon\/2$.

*Step 2 (Cuts 2 and 3).* Apply Lemma 3.3 to Cut 2 ($C[square.stroked or Psi_R]$ of weight $b + c$ vs. $Psi_L$ of weight $a$) and Cut 3 ($C[Psi_L or square.stroked]$ of weight $a + c$ vs. $Psi_R$ of weight $b$). This eliminates $b + c < k - epsilon\/4$ and $a + c < k - epsilon\/4$, leaving $b + c >= k - epsilon\/4$ and $a + c >= k - epsilon\/4$. Consequently,
$ a + b = 2(a + b + c) - (a + c) - (b + c) <= 2k - 2 - 3 / 2 epsilon + o(1). $

*Step 3 (Cut 1 and Subcase 2a via Robust Corank-Ball).* Apply the Case 1 / Subcase 2b / Subcase 2a analysis of Lemma 3.3 to Cut 1 ($C$ vs. $Psi = Psi_L or Psi_R$):
- _Case 1 ($d(G_D (C)) <= theta N$):_ count $<= 2^((c + theta + o(1)) N) << 2^(k N)$.
- _Subcase 2b ($d > theta N$, $d^((-j^*)) <= theta N$):_ Heavy/Light on $R^((-j^*))$ gives $<= 2^((max((1 + a + b + c)\/2, c) + theta + o(1)) N) << 2^(k N)$.
- _Subcase 2a ($d > theta N$, $d^((-j^*)) > theta N$):_ There exist $j^* != j^(**) in [k]$ with $rank(V^((j^*))) > (theta\/k) N$ and $rank(V^((j^(**)))) > (theta\/k) N$. By Lemma 3.1, there exist $z^*, z^(**) in [N]$ such that $Delta^* := G_D (C) inter {x_(j^*) = z^*}$ and $Delta^(**) := G_D (C) inter {x_(j^(**)) = z^(**)}$ each have size $< (k\/theta) N^(k-2)$. Set $E_L := {y in [N]^(k-1) : Psi_L (y, z^*) = 1}$ (Slice 1) and $E'_L := {y in [N]^(k-1) : Psi_L (y, z^(**)) = 1}$ (Slice 2), with $eta := 2k\/theta$. For any $T subset.eq [k]$ of size $k - 2$, define
  $ calQ_D (R_T) := {Psi_R in calP_(s_R) : forall j in T, space Psi_R "has a 1D fiber in coord" j "within Hamming dist" <= floor(D) "of" R_j "or" not R_j}; $
  double counting gives $sum_(R_T) |calQ_D (R_T)| <= |calP_(s_R)| dot (2 N^(k-1) (N + 1)^(floor(D)))^(k-2) = 2^((b + o(1)) N)$. Moreover, given $(Psi_L, Psi_R)$, for any $j_1 != j^*$, Slice 1 has a 1D fiber along $j_1$ with $<= floor(k\/theta)$ errors and Slice 2 has a 1D fiber along $j^*$ with $<= floor(k\/theta)$ errors, pinning $(R_(j^*), R_(j_1))$ in at most $(2 N^(k-1) (N + 1)^(floor(k\/theta)))^2 = 2^(o(N))$ ways.

  Split exhaustively on $K_eta (E_L)$ and $K_eta (E'_L)$:
  - _Case 2a-1 ($|K_eta (E_L)| <= 2^(theta N)$):_ $(Psi_L, z^*, b^*)$ pins $R^((-j^*))$ up to $2^(theta N)$ choices (Lemma 3.2(1)).
    - _(i) $|proj_(j^*)(K_eta (E'_L))| <= 2^(theta N)$:_ $(Psi_L, z^*, z^(**), b^*, b^(**))$ pins all $k$ functions up to $2^(2 theta N)$ choices: count $<= 2^((a + 2 theta + o(1)) N)$.
    - _(ii) $|proj_(j^*)(K_eta (E'_L))| > 2^(theta N)$:_ Lemma 3.2(2) on $E'_L$ (Slice 2, coord $j_1 = j^*$) implies $Psi_R in calQ_D (R^((-j^*, -j^(**))))$. Heavy/Light on $R^((-j^*, -j^(**)))$ ($k - 2$ functions, threshold $delta = max(0, (2 + b - a)\/2)$) gives $<= 2^((max((2 + a + b)\/2, a) + theta + o(1)) N)$.
  - _Case 2a-2 ($|K_eta (E_L)| > 2^(theta N)$, $exists j_1 != j^*$ with $|proj_(j_1)(K_eta (E_L))| > 2^((theta\/(k-1)) N)$, and $|proj_([k] without {j^*, j_1})(K_eta (E_L))| <= 2^(theta N)$):_ Lemma 3.2(2) at $j_1$ on Slice 1 implies $Psi_R in calQ_D (R^((-j^*, -j_1)))$, while $(Psi_L, z^*, b^*)$ pins $R^((-j^*, -j_1))$ up to $2^(theta N)$ choices. Heavy/Light on $R^((-j^*, -j_1))$ gives $<= 2^((max((2 + a + b)\/2, a) + theta + o(1)) N)$.
  - _Case 2a-3 ($|K_eta (E_L)| > 2^(theta N)$ and $|proj_([k] without {j^*, j_1})(K_eta (E_L))| > 2^(theta N)$):_ Some $j_2 in.not {j^*, j_1}$ satisfies $|proj_(j_2)(K_eta (E_L))| > 2^((theta\/(k-2)) N)$. Lemma 3.2(2) at $j_1$ and $j_2$ on Slice 1 shows $Psi_R$ pins all $k - 1$ functions $R^((-j^*))$ up to $2^(o(N))$ choices.
    - _(i) $|proj_([k] without {j^*, j^(**)})(K_eta (E'_L))| > 2^(theta N)$:_ Some $j_3 in.not {j^*, j^(**)}$ satisfies $|proj_(j_3)(K_eta (E'_L))| > 2^((theta\/(k-2)) N)$; Lemma 3.2(2) at $j_3$ on Slice 2 shows $Psi_R$ pins $R_(j^*)$ as well: count $<= 2^((b + o(1)) N)$.
    - _(ii) $|proj_([k] without {j^*, j^(**)})(K_eta (E'_L))| <= 2^(theta N)$:_ $(Psi_L, z^(**), b^(**))$ pins $R^((-j^*, -j^(**)))$ up to $2^(theta N)$ choices while $Psi_R in calQ_D (R^((-j^*, -j^(**))))$. Heavy/Light gives $<= 2^((max((2 + a + b)\/2, a) + theta + o(1)) N)$.

Since $a, b, c < k - epsilon\/2$ and $(2 + a + b)\/2 <= k - (3\/4) epsilon + o(1)$, union bounding over $(L', s_L, s_R)$ ($L^3 = 2^(o(N))$) yields total failure probability $<= 2^(-Omega(epsilon N))$ (and $2^(-Omega(epsilon k N))$ for growing $k$). #h(1fr) $square$

= General and random outer functions (Proof of Theorem 4)

Fix an outer function $h : {0, 1}^k -> {0, 1}$ ($k >= 3$). For $j^* in [k]$, define the *sensitivity set*
$ S_(j^*)(R_((-j^*))) := {y in [N]^(k-1) : h(R_((-j^*))(y), 0) != h(R_((-j^*))(y), 1)}. $

== Non-linear and robust non-linear corank-ball lemmas

*Lemma 4.1 (Non-Linear Corank-Ball Lemma).* _Fix a context $C$ (determining $G_D (C)$ and $F_C$), $theta in (0, k\/4]$, $j^* in [k]$, and $M_0 := (4 k log_2 (2 e k \/ theta)) \/ theta dot N^(k-2)$. Let $calR(C) := {R : h(R(x)) = F_C (x) space forall x in G_D (C)}$ and_
$ calR_"bad"^((j^*))(C) := {R in calR(C) : forall z in [N], space |{y in S_(j^*)(R_((-j^*))) : (y, z) in G_D (C)}| > M_0}. $
_Then $|proj_(j^*)(calR_"bad"^((j^*))(C))| <= 2^((theta\/k) N)$._

*Proof.* Suppose $|proj_(j^*)(calR_"bad"^((j^*))(C))| > 2^((theta\/k) N)$. By Sauer–Shelah, there is a shattered set $Z = {z_1, dots, z_r} subset.eq [N]$ with $r > theta N \/ (2 k log_2 (2 e k \/ theta))$ and witnesses $R^((p)) in calR_"bad"^((j^*))(C)$ ($p in {0, 1}^r$) with $R_(j^*)^((p))|_Z = p$. Consider the double sum
$ Sigma := sum_(p in {0, 1}^r) sum_(i=1)^r |{y in S_(j^*)(R_((-j^*))^((p))) : (y, z_i) in G_D (C)}|. $
By definition of $calR_"bad"^((j^*))(C)$, $Sigma > 2^r r M_0 > 2 dot 2^r N^(k-1)$. On the other hand, fix any $y in [N]^(k-1)$ and let $S(y) := {i in [r] : (y, z_i) in G_D (C)}$ of size $s = |S(y)|$. Whenever $y in S_(j^*)(R_((-j^*))^((p)))$, sensitivity at $y$ forces $p|_(S(y)) in {F_C (y, dot)|_(S(y)), not F_C (y, dot)|_(S(y))}$, which allows at most $min(2^r, 2 dot 2^(r - s))$ values of $p$. Since $s dot min(1, 2^(1 - s)) <= 1 < 2$ for every integer $s >= 0$, summing over all $y in [N]^(k-1)$ gives $Sigma <= 2 dot 2^r N^(k-1)$, a contradiction. #h(1fr) $square$

*Lemma 4.2 (Robust Non-Linear Corank-Ball Lemma).* _Suppose $H_(plus.o, 3)(h) = binom([k], 3)$ with witness restrictions $rho^((j^*, j_1, j_2)) in {0, 1}^([k] without {j^*, j_1, j_2})$. Fix $j^* != j_1$, $E_L subset.eq [N]^(k-1)$, $b^* in {0, 1}$, $theta in (0, k\/4]$, and set $D := (42 k^2 log_2^2 (2 e k \/ theta))\/theta^2$. Let_
$ A_(j^*, j_1)(R_((-j^*))) := union.big_(j_2 in.not {j^*, j_1}) {y^((-j^*, -j_1)) in [N]^(k-2) : R_r (y_r) = rho_r^((j^*, j_1, j_2)) space forall r in.not {j^*, j_1, j_2}}. $
_Define $calR_(L, "bad")^((j^*, j_1))(E_L, b^*)$ as the set of $R_((-j^*))$ for which there exists $Delta^* subset.eq S_(j^*)(R_((-j^*)))$ of size $<= M_0$ such that (i) $h(R_((-j^*))(y), b^*) = 1$ for all $y in (E_L inter S_(j^*)(R_((-j^*)))) without Delta^*$, and (ii) for all $z in [N]$, $|\{y^((-j^*, -j_1)) in A_(j^*, j_1)(R_((-j^*))) : (y^((-j^*, -j_1)), z) in E_L union Delta^*\}| > D N^(k-3)$. Then $|proj_(j_1)(calR_(L, "bad")^((j^*, j_1))(E_L, b^*))| <= 2^((theta\/k) N)$._

*Proof.* Suppose $> 2^((theta\/k) N)$. By Sauer–Shelah, there is a shattered set $Z = {z_1, dots, z_r}$ with $r > theta N \/ (2 k log_2 (2 e k \/ theta))$ and witnesses $(R_((-j^*))^((p)), Delta^((p) *))$ ($p in {0, 1}^r$) with $R_(j_1)^((p))|_Z = p$. Fix $y^((-j^*, -j_1)) in [N]^(k-2)$, let $S := {i in [r] : (y^((-j^*, -j_1)), z_i) in E_L}$ ($s := |S|$), and let $P_y := {p in {0, 1}^r : y^((-j^*, -j_1)) in A_(j^*, j_1)(R_((-j^*))^((p)))}$ with measure $alpha := |P_y| \/ 2^r$. For every $p in P_y$ and $i in [r]$, the witness $rho^((j^*, j_1, j_2))$ guarantees $(y^((-j^*, -j_1)), z_i) in S_(j^*)(R_((-j^*))^((p)))$ and $h(R_((-j^*))^((p))(y^((-j^*, -j_1)), z_i), b^*) = p_i plus.o b'(p)$ for a bit $b'(p)$ independent of $i$. Since $h = 1$ on $(E_L inter S_(j^*)) without Delta^((p) *)$, we have
$ |{i in S : (y^((-j^*, -j_1)), z_i) in Delta^((p) *)}| >= Y(p) := min(wt(p|_S), s - wt(p|_S)). $
For uniform $p in {0, 1}^r$, Hoeffding's inequality gives $PP[Y(p) < s\/4] <= 2 e^(-s\/8)$. Hence
$ (1) / (2^r) sum_(p in P_y) Y(p) >= (s) / 4 (alpha - 2 e^(-s\/8)) >= (1) / 4 alpha s - 1.5, $
using $max_(s >= 0) (s\/2) e^(-s\/8) = 4\/e < 1.5$. Summing over all $y^((-j^*, -j_1)) in [N]^(k-2)$ and using $(1\/2^r) sum_p |Delta^((p) *)| <= M_0$ yields
$ (1) / (2^r) sum_(p in {0, 1}^r) sum_(i=1)^r |{y^((-j^*, -j_1)) in A_(j^*, j_1)(R_((-j^*))^((p))) : (y^((-j^*, -j_1)), z_i) in E_L}| <= 4 M_0 + 6 N^(k-2). $
Adding $(1\/2^r) sum_p |Delta^((p) *)| <= M_0$ gives an upper bound of $5 M_0 + 6 N^(k-2)$ on the average count of $(E_L union Delta^((p) *))$ over $A_(j^*, j_1)$, contradicting the lower bound $> r dot D N^(k-3) > 5.25 M_0 > 5 M_0 + 6 N^(k-2)$. #h(1fr) $square$

== Proof of Theorem 4

*Part 1 (Complete 3-XOR hypergraph & random outer $h$).* For a uniform random $h : {0, 1}^k -> {0, 1}$, each fixed triple ${i, j, ell}$ has $2^(k-3)$ disjoint subcubes of size $8$, and each subcube matches $z_i plus.o z_j plus.o z_ell$ or its negation with probability $2 \/ 2^8 = 1\/128$; union bounding over all $binom(k, 3)$ triples gives $PP[H_(plus.o, 3)(h) = binom([k], 3)] >= 1 - binom(k, 3)(127\/128)^(2^(k-3)) = 1 - 2^(-Omega(2^k))$.

Now fix $h$ with $H_(plus.o, 3)(h) = binom([k], 3)$ and restrict to balanced tuples satisfying $|R_r^(-1)(b)| >= N\/3$ for all $r in [k]$ and $b in {0, 1}$ (failure probability $<= 2 k dot 2^(-Omega(N)) = 2^(-Omega(2^u))$; for fixed $k$, $2^(-Omega(epsilon 2^u))$). Set $theta := (3^k k^3 u^2 \/ N)^(1\/3) = o(1)$, so $3^(k-3) D u = O((3^k u^5)^(1\/3) N^(2\/3)) = o(N)$. Replacing Lemma 3.1 by Lemma 4.1 in the 2-piece bound (Cuts 2 & 3, and Cut 1 Case 1 / Subcase 2b) and replacing Lemma 3.2 by Lemma 4.2 in Subcase 2a (partitioning $[k] without {j^*} = B_1 union.sq G_1$ and $[k] without {j^(**)} = B_2 union.sq G_2$ according to whether $R_((-j^*)) in calR_(L, "bad")^((j^*, j_1))(E_L, b^*)$, where every $j_1 in G_1$ yields $Psi_R in calQ_(3^(k-3) D)(R^((-j^*, -j_1)))$ by averaging over the witness set $Y_(rho^((j^*, j_1, j_2)))$ of size $>= (N\/3)^(k-3)$) reproduces Cases 2a-1, 2a-2, and 2a-3 identically to Section 3.3, yielding $(2k - 1 - epsilon) 2^u \/ log_2 u$ (fixed $k$, w.p. $1 - 2^(-Omega(epsilon 2^u))$) and $(1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$ (growing $k$ with $3^k k^3 u^2 = o(2^u)$, w.p. $1 - 2^(-Omega(2^u))$).

*Part 2 (Arbitrary outer $h$ & 3-uniform Hypergraph-XOR).*
1. For any non-empty $J_"good" subset.eq [k]$, either $N_(G_plus.o (h))(J_"good") = [k]$ or $|N_(G_plus.o (h))(J_"good") without J_"good"| >= kappa(G_plus.o (h))$. Applying Lemma 4.1 with a $1\/3$–$2\/3$ separator yields $L_DM (h(R_1, dots, R_k)) > (min((3\/2)k, k + kappa(G_plus.o (h))) - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$.
2. Let $w_i := L_i log_2 u \/ 2^u$ be the normalized leaf weight of block $i$ in a formula for $h(R_1, dots, R_k)$. Restricting $k - 1$ inputs gives $w_i >= 1 - o(1)$, and restricting $k - 2$ inputs on any edge ${i, j} in E(G_plus.o (h))$ and invoking Theorem 6 ($k = 2$, union bounding over $<= binom(k, 2)$ pairs for fixed $k$, w.p. $1 - o(1)$) gives $w_i + w_j >= 3 + 4 times 10^(-25) - o(1)$. Summing against an optimal fractional matching $y$ of $G_plus.o (h)$ yields $sum_i w_i >= k + (1 + 4 times 10^(-25)) nu^*(G_plus.o (h)) - o(1)$ (in particular, $((3\/2) + 2 times 10^(-25)) k dot 2^u \/ log_2 u$ for $upright("EXACT")_t$, $1 <= t <= k - 1$, and $upright("MOD")_m$, $k >= m + 1$).
3. For 3-uniform complete Hypergraph-XOR $F_(K_d^((3)))(e, x, y, z) = R_(a(e))(x) plus.o R_(b(e))(y) plus.o R_(c(e))(z)$, slicing at $x = z^*$ leaves a 2D bipartite slice $[N]^2$, so Lemma 3.2 and the 3-piece split of Section 3.3 give $L_DM (F_(K_d^((3)))) > (2d - 1 - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$. #h(1fr) $square$

= Noisy $G_m$ bounds, full $+1$ jump for $k >= 5$, and disjoint-block lifts (Proof of Theorem 5)

Say a De Morgan formula $Phi_m$ *$eta$-approximates* $G_m$ if $|Delta_"err"| := |{x in [N]^m : Phi_m (x) != G_m (x)}| <= eta N^(m-1)$.

== Noisy $G_m$ lower bound at $2m - 1 - epsilon$

*Lemma 5.1 (Noisy $G_m$ Lower Bound for $m >= 3$).* _For every fixed $m >= 3$, every $epsilon in (0, 1)$, and $eta = (m + 1) N^(1\/10)$, for all sufficiently large $u$, with probability at least $1 - 2^(-(epsilon\/5) N)$, no De Morgan formula of leaf-size $<= (2m - 1 - epsilon) N \/ log_2 u$ $eta$-approximates $G_m$ or $not G_m$._

*Proof.* Run the 3-piece proof of Theorem 3 (Section 3.3) with two nested applications of Lemma 3.2 (General Robust Corank-Ball):
- _Level 1_ on $G_D (C) subset.eq [N]^m$ with $theta_m = N^(-1\/10)$ and error budget $lambda = eta = (m + 1) N^(1\/10)$: whenever $|K_(2 eta)(G_D (C))| > 2^(theta_m N)$, Lemma 3.2(2) produces a slice $x_(j^*) = z^*$ with total error (both $G_D (C)$ and $Delta_"err"$) at most $D_m N^(m-2)$, where $D_m = D(m, theta_m, eta) = O(m^2 u N^(0.2))$. In Subcase 2b, majority vote over slices recovers $R_(j^*)$ with at most $4 eta = o(N\/u)$ errors.
- _Level 2_ on $E_L subset.eq [N]^(m-1)$ with $theta'_m = N^(-1\/10)$ and error budget $lambda' = D_m$: Lemma 3.2(2) produces a second slice with error at most $D'_m N^(m-3)$, where $D'_m = D(m - 1, theta'_m, D_m) = O(m^3 u^2 N^(0.3)) = o(N\/u)$.
Every branch of the 3-piece split has counting slack at least $(epsilon\/4) N - o(N)$, so for all sufficiently large $u$ the failure probability is at most $2^(-(epsilon\/5) N)$ (at $epsilon = 0.01$, $<= 2^(-0.002 N)$). #h(1fr) $square$

== Proof of Theorem 5, Part 1 (Full $+1$ jump for fixed $k >= 5$)

Fix $k >= 5$, $epsilon in (0, 1)$, and $eta_k := N^(1\/40)$. Set $theta_1 = theta_2 := N^(-1\/40)$, $T := floor((2k - 3 - epsilon\/4) N \/ log_2 u)$, and $T_2 := floor((2k - 5 - epsilon\/4) N \/ log_2 u)$. Restrict to the simultaneous good event $calE_"noisy"^((k-1)) inter calE_"noisy"^((k-2))$ that:
- no $(k - 1)$-subset of coordinates admits a De Morgan formula of leaf-size $<= T$ that $k N^(1\/10)$-approximates $G_(k-1)$ or $not G_(k-1)$, and
- no $(k - 2)$-subset of coordinates admits a De Morgan formula of leaf-size $<= T_2$ that $(k - 1) N^(1\/10)$-approximates $G_(k-2)$ or $not G_(k-2)$.

Because $k - 2 >= 3$, Lemma 5.1 applied at $epsilon' = epsilon\/4$ across all $k + binom(k, 2)$ subsets gives $PP[not (calE_"noisy"^((k-1)) inter calE_"noisy"^((k-2)))] <= (k + binom(k, 2)) 2^(-(epsilon\/20) N)$.

Suppose $Phi$ of leaf-size $L' <= (2k - epsilon) N \/ log_2 u$ $eta_k$-approximates $G_k$ or $not G_k$.
1. _Case $L' < T$:_ Averaging $|Delta_"err"| <= eta_k N^(k-1)$ over $x_k in [N]$ gives $z in [N]$ such that $Phi(dot, z)$ $eta_k$-approximates $G_(k-1)$ or $not G_(k-1)$; since $eta_k = N^(1\/40) <= k N^(1\/10)$, this contradicts $calE_"noisy"^((k-1))$.
2. _Step 1 (3-piece split at $T$):_ Walk down to a node $v$ with $s(v) >= T$ and children $s_L, s_R < T$; WLOG $Phi = C[Psi_L or Psi_R]$ with normalized weights satisfying $a, b < 2k - 3 - epsilon\/4$, $a + b >= 2k - 3 - epsilon\/4 - o(1)$, and $a + b + c <= 2k - epsilon + o(1)$, forcing $c <= 3 - (3\/4) epsilon + o(1) < 4 <= k - 1$.
3. _Step 2 (Cuts 2 and 3):_ For Cut 2 ($tilde(C) = C[square.stroked or Psi_R]$ vs. $Psi_L$), if $|K_(2 eta_k)(G_D (tilde(C)))| > 2^(theta_1 N)$ (Case 2), Lemma 3.2(2) gives a slice $x_(j^*) = z^*$ on which $Psi_L (dot, z^*)$ (of leaf-size $s_L < T$) $D_1$-approximates $G_(k-1)$ or $not G_(k-1)$, where $D_1 = D(k, theta_1, eta_k) = O(k u N^(1\/20)) << k N^(1\/10)$, contradicting $calE_"noisy"^((k-1))$. Hence Case 1 holds: fixing $tilde(C)$ pins $R$ to $<= 2^(theta_1 N)$ choices (Lemma 3.2(1)), which eliminates $b + c < k - epsilon\/4$ (slack $(epsilon\/4) N - o(N)$). Symmetrically, Cut 3 eliminates $a + c < k - epsilon\/4$. Together these force $a, b <= k - (3\/4) epsilon + o(1)$.
4. _Step 3 (Cut 1):_
   - _Case 1 ($|K_(2 eta_k)(G_D (C))| <= 2^(theta_1 N)$):_ exponent $c + theta_1 + o(1) < k - 2 + o(1)$.
   - _Subcase 2b ($|proj_([k] without {j^*})(K_(2 eta_k)(G_D (C)))| <= 2^(theta_1 N)$):_ guessing $R_(j^*)$ gives exponent $c + 1 + theta_1 + o(1) <= 4 - (3\/4) epsilon + o(1) <= k - 1 - (3\/4) epsilon + o(1)$.
   - _Subcase 2a:_ Level-1 Lemma 3.2(2) yields slices $z^*, z^(**)$ with error budgets $<= D_1 N^(k-2)$, and Level-2 Lemma 3.2(2) on $E_L, E'_L$ has slice error $D_2 = D(k - 1, theta_2, D_1) = O(k^2 u^2 N^(3\/40)) << (k - 1) N^(1\/10)$.
     - If $|K_(2 D_1)(E_L)| > 2^(theta_2 N)$, some $j_1 != j^*$ gives a slice $Psi_R (dot, z^*, z_(i^*))$ $D_2$-approximating $G_(k-2)$ or $not G_(k-2)$. Because $(2k - 5 - epsilon\/4) - (k - (3\/4) epsilon) = (k - 5) + epsilon\/2 >= epsilon\/2 > 0$, we have $s_R < T_2$, contradicting $calE_"noisy"^((k-2))$.
     - If $|K_(2 D_1)(E_L)| <= 2^(theta_2 N)$ and $|proj_(j^*)(K_(2 D_1)(E'_L))| > 2^(theta_2 N)$, Slice 2 similarly yields $Psi_R (dot, z_(i^*), z^(**))$ of size $s_R < T_2$ $D_2$-approximating $G_(k-2)$, contradicting $calE_"noisy"^((k-2))$.
     - Otherwise (Case 2a-1(i)), $(Psi_L, j^*, j^(**), z^*, z^(**), b^*, b^(**))$ pins all $k$ functions to $<= 2^(2 theta_2 N)$ choices, giving count $<= 2^((a + 2 theta_2 + o(1)) N) <= 2^((k - (3\/4) epsilon + o(1)) N)$.

Union bounding over $4 L^3 = 2^(o(N))$ choices of $(L', s_L, s_R)$ and sign yields total failure probability $<= 2^(-(epsilon\/25) N)$. #h(1fr) $square$

== Disjoint-block partition lift (Proof of Theorem 5, Part 2)

The following general lifting lemma upgrades any fixed-$k_0$ lower bound with exponentially small failure probability to all growing $k -> infinity$, keeping $log_2 u$ in the denominator and imposing *no upper bound on $k$*.

*Lemma 5.2 (Disjoint-Block Partition Lift).* _Suppose for a fixed $k_0 >= 2$ and constant $c_0 > 0$, there exists $alpha_0 > 0$ such that for all sufficiently large $u$, $PP[L_DM (G_(k_0)) <= c_0 k_0 dot 2^u \/ log_2 u] <= 2^(-alpha_0 2^u)$. Then for every $epsilon > 0$ and every fixed $delta' in (0, 1)$, there exist $k_1 (epsilon, k_0)$ and $u_1 (epsilon, k_0, delta')$ such that for all $k >= k_1$ and $u >= u_1$ (with no upper bound on $k$):_
1. _$PP_R [L_DM (G_k (R)) > (c_0 - epsilon) k dot 2^u \/ log_2 u] >= 1 - 2^(-Omega_(epsilon, k_0)(k 2^u))$, and_
2. _for a uniform random outer $h : {0, 1}^k -> {0, 1}$ independent of $R$, $PP_(h, R) [L_DM (h(R)) > (c_0 - epsilon) k dot 2^u \/ log_2 u] >= 1 - 2^(-Omega_(epsilon, k_0, delta')(k 2^u)) - 2^(-Omega_(k_0)(2^((1 - delta') k)))$._

*Proof.* Partition $[k]$ into $m := floor(k \/ k_0)$ pairwise disjoint blocks $B_1, dots, B_m$ of size $k_0$ (leaving $< k_0$ unused coordinates).
1. _For $G_k$:_ Any De Morgan formula $Phi$ computing $G_k$ has total leaf-size $L >= sum_(t=1)^m L_t$, where $L_t$ is the number of leaves from block $B_t$. Fixing all variables outside $B_t$ to $0$ restricts $Phi$ to a formula of leaf-size $<= L_t$ computing $G_(k_0)(R_(B_t))$ or its negation. Since $R_(B_1), dots, R_(B_m)$ are mutually independent, setting $eta := epsilon \/ (3 c_0)$, the probability that more than $eta m$ blocks fail $L_DM (G_(k_0)(R_(B_t))) > c_0 k_0 2^u \/ log_2 u$ is at most
   $ binom(m, ceil(eta m)) 2^(-alpha_0 ceil(eta m) 2^u) <= 2^m dot 2^(-alpha_0 eta m 2^u) = 2^(-Omega_(epsilon, k_0)(k 2^u)) $
   for $2^u >= 2 \/ (alpha_0 eta)$. On the complementary event, $L > (1 - eta) m dot c_0 k_0 2^u \/ log_2 u >= (c_0 - epsilon) k dot 2^u \/ log_2 u$ for $k >= 3 c_0 k_0 \/ epsilon$.
2. _For uniform random outer $h$:_ Let $S_"const" := {j in [k] : R_j "is constant"}$. Each $R_j$ is constant independently with probability $2^(1 - N)$. Set $delta'' := min(delta', epsilon \/ (4 c_0 k_0))$. The probability that $|S_"const"| > delta'' k$ is at most $binom(k, ceil(delta'' k)) 2^((1 - N) ceil(delta'' k)) = 2^(-Omega(delta'' k N))$. Condition on $R$ with $|S_"const"| <= delta'' k$; at least $(1 - delta'' k_0) m$ blocks $B_t$ are disjoint from $S_"const"$. For each such block $B_t$, there are $2^(k - k_0 - |S_"const"|) >= 2^((1 - delta') k - k_0)$ assignments $rho in {0, 1}^([k] without (B_t union S_"const"))$ to the non-constant exterior variables (extending the forced values on $S_"const"$). For independent uniform $h$, each $rho$ independently makes $h|_rho$ equal to $plus.o.big_(j in B_t) z_j$ or its negation with probability $2^(1 - 2^(k_0))$. Hence some compatible $rho^((t))$ exists for every such block simultaneously with probability at least $1 - m exp(-2^((1 - delta') k - k_0 + 1 - 2^(k_0))) = 1 - 2^(-Omega_(k_0)(2^((1 - delta') k)))$. Since every $R_j$ ($j in.not B_t union S_"const"$) takes both values $0$ and $1$, substituting inputs $x^((j))$ realizing $rho^((t))$ restricts any formula $Phi$ for $h(R)$ to a formula of leaf-size $<= L_t$ computing $G_(k_0)(R_(B_t))$ or its negation. Combining with the block-independence bound of Part 1 yields $L > (1 - delta'' k_0 - eta) m dot c_0 k_0 2^u \/ log_2 u >= (c_0 - epsilon) k dot 2^u \/ log_2 u$. #h(1fr) $square$

Applying Lemma 5.2 with $k_0 = 5$ and $c_0 = 2 - epsilon\/2$ (from Theorem 5, Part 1) immediately proves Theorem 5, Part 2.

= Breaking the $2k$ ceiling at moderate $k$ via pure union bound (Proof of Theorem 2)

We now prove Theorem 2 using zero entropy and zero pigeonholing: only a pure union bound combined with Lemma 2.2 (Correlation Tail), Lemma 5.1 (Noisy $G_m$), and the Rank-Density Lemma below.

== One-sided dense $G_k$ lower bound

*Lemma 6.1 (Exact 3-Piece Decomposition).* _Let $Psi$ be a De Morgan formula of leaf-size $L >= 6$ with negations pushed to leaves. Then there exist subformulas $D[0], C[0], P_1, P_2, P_3$ such that pointwise_
$ Psi = D[0] or (C[0] and P_3) or (P_1 and P_2 and P_3), $
_with $L(D[0]) <= (2\/3) L$, $L(P_1), L(P_2) <= (4\/9) L$, $L(P_3) <= (1\/2) L$, $L(P_1) + L(P_2) <= (2\/3) L$, and_
$ max(L(C[0]) + L(P_3), space L(P_1) + L(P_3), space L(P_2) + L(P_3)) <= (5\/6) L. $

*Proof.* By the binary-tree 1-separator theorem, pick a subformula $A$ with $(1\/3) L <= L(A) <= (2\/3) L$, so $Psi = D[A] = D[0] or (D[1] and A)$ with $L(D[0]), L(D[1]) <= L - L(A) <= (2\/3) L$. Let $B$ be the larger (in leaf-size) of $D[1]$ and $A$, and $P_3$ be the smaller. Then $L(B) >= L(A) >= (1\/3) L >= 2$, $L(P_3) <= L(B) <= (2\/3) L$, and $L(B) + L(P_3) <= L$ (hence $L(P_3) <= (1\/2) L$). Apply the 1-separator theorem to $B$: $B = C[B_0] = C[0] or (C[1] and B_0)$ with $L(B_0) in [(1\/3) L(B), (2\/3) L(B)]$ and $L(C[0]), L(C[1]) <= L(B) - L(B_0) <= (2\/3) L(B)$. Setting $P_1 := C[1]$ and $P_2 := B_0$ gives $Psi = D[0] or (C[0] and P_3) or (P_1 and P_2 and P_3)$, $L(P_1), L(P_2) <= (2\/3) L(B) <= (4\/9) L$, and $L(P_1) + L(P_2) <= L(B) <= (2\/3) L$. Finally, putting $u' = L(B) <= (2\/3) L$ and $v' = L(P_3) <= min(u', L - u')$, each of $L(C[0]) + L(P_3), L(P_1) + L(P_3), L(P_2) + L(P_3)$ is at most $(2\/3) u' + min(u', L - u') <= (5\/6) L$ (maximized at $u' = L\/2$). #h(1fr) $square$

*Lemma 6.2 (3-Line Conjunction Identity).* _For any Boolean functions $P_1, P_2, P_3, G_k : [N]^k -> {0, 1}$ with $PP_x [P_1 and P_2 and P_3 = 1, space G_k = 0] <= Delta_0$, setting $chi_S (x) := product_(i in S) (-1)^(P_i (x))$ ($S subset.eq [3]$), we have_
$ mu(P_1 and P_2 and P_3) <= 1 / 8 + 1 / 8 sum_(S subset.neq [3]) |EE_x [chi_S (x) (-1)^(G_k (x))]| + 2 Delta_0. $

*Proof.* Pointwise, $bold(1)_(P_1 and P_2 and P_3 = 1) = product_(i=1)^3 (1 - (-1)^(P_i))\/2 = (1\/8) sum_(S subset.eq [3]) (-1)^(|S|) chi_S$. Multiplying by $-(-1)^(G_k)$ and averaging over $x in [N]^k$ yields
$ mu(P_1 and P_2 and P_3) - 2 PP[P_1 and P_2 and P_3 = 1, space G_k = 0] = -1 / 8 sum_(S subset.eq [3]) (-1)^(|S|) EE_x [chi_S (x) (-1)^(G_k (x))]. $
The LHS is at least $mu(P_1 and P_2 and P_3) - 2 Delta_0$, while the $S = [3]$ term on the RHS has magnitude at most $1\/8$. #h(1fr) $square$

*Proposition 6.3 (One-Sided Dense $G_k$ Lower Bound).* _Fix $k >= 36$ and $delta in (0, delta_max (k))$, where $delta_max (k) = 0.2 - o_k (1)$ (Table 2). For all sufficiently large $u$, w.p. $1 - 2^(-Omega_k (N))$ over $R$, no De Morgan formula $Psi$ of leaf-size $<= (1 + delta) k dot N \/ log_2 u$ satisfies both $PP_x [Psi(x) = 1 "and" G_k (x) = 0] <= Delta_0$ (with $Delta_0 = (delta + o(1))^k$) and $mu(Psi) >= 1\/4 - epsilon_0 \/ 2$. (The purely elementary version using Lemma 2.2's elementary branch holds for all $k >= 50$ with grid refinement, and all $k >= 56$ with four fixed size caps alone.)_

*Proof.* Include constant formulas $0, 1$ (leaf-size $0$) in the union bound; the number of De Morgan formulas (or pairs) of total leaf-size $<= b N \/ log_2 u$ is $<= 2^((b + o_u (1)) N)$. Apply Lemma 2.2 with $b' = b + eta$ across the four size caps $(4\/9) a, (1\/2) a, (2\/3) a, (5\/6) a$ (where $a = (1 + delta) k$; or over an $M times M$ top-right rounding grid of $(L(B)\/L, L(B_0)\/L(B)) in [1\/3, 2\/3]^2$ with $O(1\/M)$ slack absorbed into $eta$) and $S = emptyset$ (bias $<= theta$). All bounds hold simultaneously w.p. $1 - 2^(-Omega_k (N))$ (event $calE_"dense"$). On $calE_"dense"$, for $D[0]$ and $C[0] and P_3$ we have $mu - 2 Delta_0 <= |EE[g (-1)^(G_k)]| < sqrt(mu tau) => mu < tau + 4 Delta_0$. Summing $D[0]$, $C[0] and P_3$, and Lemma 6.2 gives
$ mu(Psi) <= tau_(2\/3) + tau_(5\/6) + 1 / 8 + 1 / 8 (theta + 2 sqrt(tau_(4\/9)) + sqrt(tau_(1\/2)) + sqrt(tau_(2\/3)) + 2 sqrt(tau_(5\/6))) + 10 Delta_0. $
Whenever $(5\/6)(1 + delta) < 1$ and $delta < delta_max (k)$, this RHS is strictly $< 1\/4 - epsilon_0 \/ 2$ (Table 2). #h(1fr) $square$

#block(breakable: false)[
#align(center)[
#set text(size: 8.6pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4pt,
  [*$k$*], [$36$], [$40$], [$50$], [$56$], [$100$], [$200$], [$500$ / $1000$],
  [*$delta_max (k)$ (Bonami–Beckner, grid)*], [$0.0032$], [$0.018$], [$0.046$], [$0.058$], [$0.110$], [$0.148$], [$0.175$ / $0.186$],
  [*$2 + delta_max (k)$*], [$2.0032$], [$2.018$], [$2.046$], [$2.058$], [$2.110$], [$2.148$], [$2.175$ / $2.186$],
)
#v(0.15em)
#text(size: 8.4pt)[*Table 2:* Explicit thresholds $delta_max (k) -> 0.2$ in Proposition 6.3 and Theorem 2 (purely elementary thresholds begin at $k >= 50$ grid / $k >= 56$ four-cap).]
]
]

== Rank-density lemma and pure union bound assembly

*Lemma 6.4 (Rank-Density Lemma).* _For any $E subset.eq [N]^k$ of density $mu = |E| \/ N^k$, $rank_(F2)(E) >= k mu^(1\/k) N - k$._

*Proof.* Let $K(E) := ker(A_E) subset.eq F2^(k N)$, $K_j := {w in K(E) : w_1 = dots = w_(j-1) = 0}$, and $p_j := dim(proj_j (K_j))$. By the rank-nullity theorem on the filtration $K_1 supset.eq dots supset.eq K_k$, $sum_(j=1)^k p_j = dim K(E) = k N - rank_(F2)(E)$. For any fixed $(x^((j+1)), dots, x^((k)))$, every $w_j in proj_j (K_j)$ is constant on the valid fiber $S_j subset.eq [N]$ of $x^((j))$ (since for $x^((j)), tilde(x)^((j)) in S_j$, there exist $x^((1)), dots, x^((j-1))$ with both points in $E$, and $w_1 = dots = w_(j-1) = 0$ forces $w_j (x^((j))) = w_j (tilde(x)^((j)))$). The space of vectors in $F2^N$ constant on $S_j$ has dimension $N - |S_j| + 1$, so $p_j <= N - |S_j| + 1$, i.e., $|S_j| <= N - p_j + 1$. Inducting over $j = k, dots, 1$ and applying AM-GM gives
$ |E| <= product_(j=1)^k (N - p_j + 1) <= ((k N - sum_(j=1)^k p_j + k) / k)^k = ((rank_(F2)(E) + k) / k)^k. $
#h(1fr) $square$

*Proof of Theorem 2.*
_Part 1 (Fixed $k >= 36$)._ Fix $delta in (0, delta_max (k))$ and sufficiently small $epsilon > 0$. Set $theta_1 = theta_2 := N^(-1\/40)$, $T := floor((2k - 3 - epsilon) N \/ log_2 u)$, and $T_2 := floor((2k - 5 - epsilon) N \/ log_2 u)$. Restrict to the intersection of four good events (all symmetric under $G_k <-> not G_k$, failing with total probability $2^(-Omega_k (N))$):
1. $calE_"bal"$: $|mu(G_k) - 1\/2| <= epsilon\/4$.
2. $calE_"noisy"^((k-1))$ and $calE_"noisy"^((k-2))$ (Lemma 5.1, error budgets $k N^(1\/10)$ and $(k - 1) N^(1\/10)$).
3. $calE_"rank"$: no 1-hole context $C$ of normalized size $c$ consistent with $G_k$ or $not G_k$ on $G_D (C)$ has $rank_(F2)(G_D (C)) > (c + epsilon) N$ (probability $<= sum_(s_C) 2^((c + o(1)) N) dot 2^(-(c + epsilon) N) = 2^(-Omega(N))$).
4. $calE_"dense"$ (Proposition 6.3 for both $G_k$ and $not G_k$, at size cap $(1 + delta) k + epsilon$ and $Delta_0 = (delta + 4 epsilon)^k$).

Suppose $L_DM (G_k) <= (2 + delta) k N \/ log_2 u$.
- _Step 1:_ $L' < T$ contradicts $calE_"noisy"^((k-1))$. Splitting at $T$ gives WLOG $Phi = C[Psi_L or Psi_R]$ with $a, b < 2k - 3 - epsilon$, $a + b >= 2k - 3 - epsilon - o(1)$, $a + b + c <= (2 + delta) k + o(1)$, forcing $c <= delta k + 3 + epsilon + o(1) < k - 1$.
- _Step 2 (Cuts 2 and 3):_ Case 2 contradicts $calE_"noisy"^((k-1))$ (since $D_1 = O(k u N^(1\/20)) << k N^(1\/10)$); Case 1 eliminates $a + c < k - epsilon$ and $b + c < k - epsilon$, forcing $a, b <= (1 + delta) k + epsilon < 2k - 5 - epsilon = T_2 log_2 u \/ N$.
- _Step 3 (Cut 1):_ Case 1 ($c < k$), Subcase 2b ($c + 1 < k$), and all asymmetric Subcase 2a branches (contradicting $calE_"noisy"^((k-2))$ since $D_2 = O(k^2 u^2 N^(3\/40)) << (k - 1) N^(1\/10)$ and $a, b < T_2$) fail w.p. $2^(-Omega(N))$.
- _Symmetric Case 2a-1(i):_ Both $(Psi_L, dots)$ and $(Psi_R, dots)$ pin all $k$ functions to $<= 2^(2 theta_2 N)$ choices. Direct counting eliminates $a < k - epsilon$ or $b < k - epsilon$ w.p. $2^(-Omega(N))$, forcing $a, b >= k - epsilon$ and hence $c <= delta k + 2 epsilon$.
- _Final contradiction:_ By $calE_"rank"$ and Lemma 6.4, $mu(G_D (C)) <= ((delta k + 3 epsilon + k\/N)\/k)^k <= (delta + 4 epsilon)^k = Delta_0$. Since $Psi_L or Psi_R = G_k$ (or $not G_k$) outside $G_D (C)$ and $|mu(G_k) - 1\/2| <= epsilon\/4$, WLOG $mu(Psi_L) >= 1\/4 - epsilon\/8 - Delta_0 \/ 2$ with one-sided error $<= Delta_0$ and normalized size $a <= (1 + delta) k + epsilon$, contradicting $calE_"dense"$.

_Part 2 (Growing $k -> infinity$)._ Choose $k_0 = k_0 (epsilon) >= 36$ with $delta_max (k_0) > 0.2 - epsilon\/2$ and apply Lemma 5.2 (Disjoint-Block Partition Lift) to Part 1. #h(1fr) $square$

= Fixed-$k$ strict improvements past $2k - 1$ for $k = 2, 3, 4$ (Proof of Theorem 6)

For $k = 2$, the companion entropy proof \[5\] establishes $L_DM (R_1 (x) plus.o R_2 (y)) >= (3 + 4 times 10^(-25)) 2^u \/ log_2 u$ with probability $1 - o(1)$ via a universal 3-piece tree dichotomy (Case A nested, Case B branched) and prefix-conditioned mutual information bounds (Lemmas 1–5 of \[5\]). We lift this strictly past $2k - 1$ for $k = 3$ (w.p. $1 - o(1)$) and for all fixed $k >= 4$ (with exponentially small failure probability $2^(-10^(-12) 2^u)$).

== Noisy $G_2$ past $3$ and pigeonholed balanced-triple contradiction

*Lemma 7.1 (Noisy $G_2$ Past $3$).* _Let $theta := (27 u^2 \/ N)^(1\/3)$ and $eta := 3\/theta = o(N^(1\/2))$. With probability $1 - o(1)$ over uniform $(R_1, R_2)$, no De Morgan formula of leaf-size $<= (3 + 4 times 10^(-25)) N \/ log_2 u$ $eta$-approximates $R_1 plus.o R_2$ or $not (R_1 plus.o R_2)$._

*Proof.* Set $X_"err" := {x : deg_(Delta_"err")(x) >= N^(2\/3)}$ and $Y_"err" := {y : deg_(Delta_"err")(y) >= N^(2\/3)}$. By Markov's inequality, $|X_"err"|, |Y_"err"| <= 3 N^(1\/3) \/ theta = O(N^(2\/3) u^(-2\/3)) = o(N)$. Leaving the heavy sets $H_0, H_1$ defined from $G_D (C)$ unchanged, on $H_1 (X) without X_"err"$ we recover $R_1|_(H_1 (X))$ from $C_1$ via greedy cover with step threshold $tau_"step" = N^(-1\/6)$ (cost $O(N^(1\/6) u) = o(N)$ bits, error $<= N^(1\/6) dot N^(2\/3) + |X_"err"| = O(N^(5\/6)) = o(N)$). On $X' without X_"err"$, every vertex has $< delta N + N^(2\/3) = (1 + o(1)) delta N$ total errors, so every threshold in \[5\] holds verbatim, yielding $3 + 4 times 10^(-25)$. #h(1fr) $square$

*Lemma 7.2 (Pigeonholed Balanced-Triple Case-B Contradiction).* _Let $calG_2 subset.eq {0, 1}^(2 N)$ satisfy $|calG_2| >= 2^((2 - c_0) N - O(log N))$, and suppose every $(R_1, R_2) in calG_2$ is balanced ($|X_1|, |Y_1| in [0.499 N, 0.501 N]$) and admits $(C_"top", A, B)$ with $C_"top"[A or B] = R_1 plus.o R_2$ (or its negation) lying in a single quantized $(a_0, b_0, "subcase")$ bucket of Case B of \[5\]. Let $alpha_0 = H(C_"top")\/N$, $alpha_1 = H(A)\/N$, $alpha_2 = H(B)\/N$ under $(R_1, R_2) tilde unif(calG_2)$. Suppose $alpha_0, alpha_1, alpha_2 <= 1 + zeta$ where either:_
- _(Regime 1, $k = 3$): $c_0 = 0$ and $zeta = 4 times 10^(-25)$ ($gamma := 10^(-24) >= 2 zeta$), or_
- _(Regime 2, $k >= 4$): $c_0 = 10^(-12)$ and $zeta = 4 times 10^(-10)$ ($gamma := 10^(-9) >= 2 zeta + c_0$)._

_Then no such $calG_2$ exists for sufficiently large $u$._

*Proof.* Run Case B of \[5\]. WLOG $H(R_1 | C_"top") >= H(R_2 | C_"top")$, so $H(R_1 | C_"top") >= (1 - alpha_0 \/ 2 - c_0 \/ 2 - o(1)) N >= 0.499 N$, giving $min(p_0, p_1) >= 0.10$. Subcases B1a ($3.02 - c_0$ or $alpha_1 + alpha_2 >= 2.6607 - c_0$), B1b ($alpha_2 >= 1.2050 - c_0$ or $alpha_0 + alpha_2 > 2.24 - c_0$), B2a ($alpha_1 + alpha_2 >= 2.5154 - c_0$), and B2b Branch 1 ($alpha_0 + alpha_1 + alpha_2 > 3.04 - c_0$) all immediately contradict $alpha_0, alpha_1, alpha_2 <= 1 + zeta$.

In B2b Branch 2, both $(C_"top", A)$ and $(C_"top", B)$ determine $(R_1, R_2)$ up to $tilde(o)(N)$, so $I(C_"top"; A), I(C_"top"; B) <= (2 zeta + c_0) N + tilde(o)(N) <= gamma N$. By the prefix-conditioning overlap-MI bound (Lemma 3, Bound 1 of \[5\]):
- In Regime 1 ($gamma = 10^(-24), c_0 = 0, delta_0 = 10^(-12)$): $u_Y <= 0.086 => b_0 <= 0.172$.
- In Regime 2 ($gamma = 10^(-9), c_0 = 10^(-12), delta_0 = 10^(-5)$): $EE[I(R_2 (y); W | y)] <= (delta_0 log_2 3 + c_0)\/(1 - delta_0) + o(1) <= 1.6 times 10^(-5) => EE[d_R] <= 0.0024$, and $EE[I(U_y; V_y | Z)] <= 10^(-4) => EE[TV] <= 0.0059$, giving $u_Y < 0.11 => b_0 <= 0.22$.

Symmetrically from $Y'$ ($|Y'| >= 0.78 N$), $a_0 <= 0.22$. Thus $(A, B)$ determines $(R_1, R_2)$ up to $tilde(o)(N)$ ($H(A, B) >= (2 - c_0) N - tilde(o)(N)$), and the slices $V_A = A(dot, y_A) plus.o R_2 (y_A)$, $V_B = B(dot, y_B) plus.o R_2 (y_B)$ agree with $R_1$ on $X'$ (size $>= (1 - a_0) N$) up to $2 epsilon^2 N$ errors, so $dist(V_A, V_B) <= (a_0 + 4 epsilon^2) N$. Under $Q = P_(V_A) times P_(V_B)$, any $(v_A, v_B)$ within distance $(a_0 + 4 epsilon^2) N$ generated by $R_1$ forces $dist(v_A, R_1) <= (2 a_0 + 6 epsilon^2) N <= 0.441 N$. Since $PP[R_1 = r_1] <= 2^(-(1 - c_0) N + O(log N))$, Jensen's inequality on KL-divergence gives
$ I(A; B) >= (1 - h(0.441) - c_0) N - tilde(o)(N) >= (0.010 - c_0) N - tilde(o)(N), $
so $H(A) + H(B) >= (2.010 - 2 c_0) N - tilde(o)(N) > (2 + 2 zeta) N$, a contradiction. #h(1fr) $square$

== Proof of Theorem 6

Set parameters:
- _$k = 3$:_ $Delta = 10^(-26)$, $delta_0 = 10^(-26)$, $c_0 = 0$, $theta = (27 u^2 \/ N)^(1\/3)$, $T = floor((3 + 3 times 10^(-25)) N \/ log_2 u)$, $beta_"bad" = 10^(-27)$.
- _$k >= 4$:_ $Delta = 10^(-11)$, $delta_0 = 10^(-11)$, $c_0 = 10^(-12)$, $theta = N^(-1\/10)$, $T = floor((2k - 3 - 0.01) N \/ log_2 u)$, $beta_"bad" = 10^(-11) \/ k$.

Restrict to $calE_"noisy"$ where no $R^((-j^*))$ admits a size-$<= T$ formula $(k\/theta)$-approximating $G_(k-1)(R^((-j^*)))$ or its negation (Lemma 7.1 gives $PP[not calE_"noisy"] = o(1)$ for $k = 3$; Lemma 5.1 at $epsilon = 0.01$ gives $<= k dot 2^(-0.002 N) << 2^(-10^(-12) N)$ for $k >= 4$).

1. _Step 1 (3-piece split at $T$):_ Walk down to $v$ with $s(v) >= T$ and $s_L, s_R < T$; WLOG $Phi = C[Psi_L or Psi_R]$ with $a, b < T log_2 u \/ N$, $a + b >= T log_2 u \/ N - o(1)$, $a + b + c <= 2k - 1 + Delta + o(1)$, forcing $c <= 2 - 2.9 times 10^(-25)$ ($k = 3$) or $c <= 2.01 + Delta < k - 1$ ($k >= 4$).
2. _Step 2 (Cuts 2 and 3):_ Case 2 of Cut 2 or Cut 3 is impossible on $calE_"noisy"$, so Case 1 holds pointwise. Counting eliminates $b + c < k - delta_0$ and $a + c < k - delta_0$ (since $delta_0 > c_0$), forcing $a, b <= k - 1 + Delta + delta_0$.
3. _Step 3 (Cut 1 and pre-restriction sub-bucket pigeonholing):_ Case 1 ($c < k - 1$), Subcase 2b ($c + 1 < k - 2 c_0$), and Subcases 2a-1(i), 2a-3(i) ($a, b < k - 0.99$) all have count $<< 2^((k - c_0) N)$. In the remaining cases (2a-1(ii), 2a-2, 2a-3(ii)), there are $O(N^3)$ choices of $(L', s_L, s_R)$, $binom(k, 2) = O(1)$ choices of $T = [k] without {j_1, j_2}$, and $3$ subcases, so pigeonholing yields a bucket $calG^*$ of size $|calG^*| >= 2^((k - c_0) N - O(log N))$ on which $H(R_T | Psi_L) <= theta N + o(N)$, $H(R_T | Psi_R) <= o(N)$, and $H(R | Psi_L, Psi_R) <= o(N)$, forcing $H(Psi_L) + H(Psi_R) >= (2k - 2 - 2 c_0 - theta - o(1)) N$ and $c <= 1 + Delta + 2 c_0 + theta + o(1)$.
   - Call $r_T$ *good* if $|calG^*_(r_T)| >= beta_"bad" 2^(-(k-2) N) |calG^*| >= 2^((2 - c_0) N - O(log N))$ ($PP[R_T "bad"] < beta_"bad"$). On every good $r_T$, $H(Psi_L | R_T = r_T), H(Psi_R | R_T = r_T) >= (1 - Delta - 3 c_0 - 2 theta - o(1)) N$. Averaging non-negative excesses yields a good fiber $r_T^*$ with $H(Psi_L | R_T = r_T^*), H(Psi_R | R_T = r_T^*) <= (1 + zeta_1) N$ ($zeta_1 <= 10^(-25)$ for $k = 3$; $zeta_1 <= 10^(-10)$ for $k >= 4$).
   - Partition $calG^*_(r_T^*)$ into $M = O(1)$ sub-buckets according to the $(a_0, b_0, "subcase")$ bucket of the restricted triple $(C_"top", A, B)$ (fixing $(x_r)_(r in T) = 0$) and balancedness $|X_1|, |Y_1| in [0.499 N, 0.501 N]$. Drop the unbalanced part (size $<= 2^((2 - 2.88 times 10^(-6)) N) << |calG^*_(r_T^*)|$) and any sub-bucket of relative weight $< beta_"bad" \/ M$. On every surviving sub-bucket $i$, $|calG^*_(r_T^*, i)| >= 2^((2 - c_0) N - O(log N))$, so $H(Psi_L | r_T^*, I = i), H(Psi_R | r_T^*, I = i) >= (1 - Delta - 3 c_0 - 2 theta - o(1)) N$ while $H(Psi_L | r_T^*, I) <= H(Psi_L | r_T^*)$. Averaging non-negative excesses yields a single surviving sub-bucket $i^*$ with $H(C | i^*), H(Psi_L | i^*), H(Psi_R | i^*) <= (1 + zeta) N$ ($zeta < 4 times 10^(-25)$ for $k = 3$; $zeta < 4 times 10^(-10)$ for $k >= 4$).
   - Applying data processing $(C, Psi_L, Psi_R) |-> (C_"top", A, B)$ on $calG_2 := calG^*_(r_T^*, i^*)$ gives $alpha_0, alpha_1, alpha_2 <= 1 + zeta$, contradicting Lemma 7.2. #h(1fr) $square$

= Provenance and Lean 4.36 formalization

The core algebraic, combinatorial, and analytical building blocks of this manuscript are accompanied by a partial machine-checked formalization in Lean 4.36 (`FormulaComposition`, compiling under `lake build` with zero `sorry` and standard Lean/Mathlib axioms only). Table 3 summarizes the formalized components and delineates the exact boundary between machine-checked lemmas and paper proofs.

#block(breakable: false)[
#align(center)[
#set text(size: 8.5pt)
#set par(justify: false)
#table(
  columns: (2.15in, 4.35in),
  align: (left, left),
  stroke: 0.4pt,
  inset: 4pt,
  [*Manuscript component*], [*Formalized Lean 4.36 scope (`FormulaComposition`)*],
  [Lemma 2.1 (Read-once cluster decomposition)], [Cluster-count bound $M < 10 L \/ (s + 1)$, LCA-closure cardinality $|B| <= 2|A|$, greedy path-chopping bound, and monotone 1-input representation $T_i (x; z) = a_i (x) or (b_i (x) and z)$.],
  [Lemma 2.2 (Elementary correlation tail)], [Cauchy–Schwarz reduction $epsilon^2 \/ norm(g)_2^2 <= EE_(R, R' in A) [product t_j]$ and concavity/Jensen step on $psi(u) = h((1 - e^u)\/2)$.],
  [Lemma 3.2 (Robust Corank-Ball Lemma)], [Bessel and Cauchy–Schwarz inequality chain $sum_(i in S) (M - langle chi_i, chi rangle)\/2 >= (s - sqrt(s)) M \/ 2 >= (s - 1) M \/ 4$ and averaging bound.],
  [Lemma 6.1 (Exact 3-piece decomposition)], [Exact four size caps $L(D[0]) <= (2\/3) L$, $L(P_1), L(P_2) <= (4\/9) L$, $L(P_3) <= (1\/2) L$, $L(P_1) + L(P_2) <= (2\/3) L$, and $max(L(C[0]), L(P_1), L(P_2)) + L(P_3) <= (5\/6) L$.],
  [Lemma 6.2 (3-line conjunction identity)], [Exact Fourier expansion $bold(1)_(P_1 and P_2 and P_3 = 1) = (1\/8) sum_(S subset.eq [3]) (-1)^(|S|) chi_S$ and one-sided density bound $mu(P_1 and P_2 and P_3) <= 1\/8 + (1\/8) sum_(S subset.neq [3]) |EE[chi_S (-1)^(G_k)]| + 2 Delta_0$.],
  [Lemma 6.4 (Rank-Density Lemma)], [Filtration $K_j = {w in K(E) : w_1 = dots = w_(j-1) = 0}$, fiber bound $|S_j| <= N - p_j + 1$, and AM-GM inequality $|E| <= ((rank_(F2)(E) + k)\/k)^k$.],
)
#v(0.15em)
#text(size: 8.4pt)[*Table 3:* Partial Lean 4.36 formalization scope in `FormulaComposition`.]
]
]

_Exact scope of formalization (partial)._ The Lean modules verify the discrete, algebraic, and analytic core identities listed in Table 3. The external quantum query / approximate-degree input (Reichardt \[3\] and Beals–Buhrman–Cleve–Mosca–de Wolf \[4\]), Sauer–Shelah VC-dimension extraction, Bonami–Beckner hypercontractivity, asymptotic formula-counting union bounds, disjoint-block Chernoff tail assembly, and the companion $k = 2$ entropy analysis \[5\] remain paper proofs.

= References

#set text(size: 9.0pt)
#set par(leading: 0.42em)

\[1\] O. B. Lupanov. _On the synthesis of contact networks._ Dokl. Akad. Nauk SSSR 119(1), 1958, pp. 23–26; and _On a method of circuit synthesis._ Izv. VUZ Radiofizika 1(1), 1958, pp. 120–140. \
\[2\] V. M. Khrapchenko. _A method of determining lower bounds for the complexity of $Pi$-schemes._ Mat. Zametki 10(1), 1971, pp. 83–92. \
\[3\] B. W. Reichardt. _Reflections for quantum query algorithms._ Proceedings of the 22nd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA), 2011, pp. 560–569. \
\[4\] R. Beals, H. Buhrman, R. Cleve, M. Mosca and R. de Wolf. _Quantum lower bounds by polynomials._ Journal of the ACM 48(4), 2001, pp. 778–797. \
\[5\] D. Berlin. _Breaking the $3 times$ Shannon Counting Barrier for $R_1 (x) plus.o R_2 (y)$._ Companion technical note (`SuperCounting-Past3-R1XORR2`), December 2026. \
\[6\] A. Bonami. _Étude des coefficients de Fourier des fonctions de $L^p (G)$._ Ann. Inst. Fourier 20(2), 1970, pp. 335–402; W. Beckner. _Inequalities in Fourier analysis._ Annals of Mathematics 102(1), 1975, pp. 159–182. \
\[7\] N. Sauer. _On the density of families of sets._ J. Combinatorial Theory, Series A 13(1), 1972, pp. 145–147; S. Shelah. _A combinatorial problem; stability and order for models and theories in infinitary languages._ Pacific J. Math. 41(1), 1972, pp. 247–261.
