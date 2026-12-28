#let author = "Daniel Berlin"
#let title = "Tight Classical and Quantum t-Round Query Complexity of Local Search on Expanders and General Graphs"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.64in), numbering: "1")
#set text(size: 9.6pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.50em)
#show math.equation.where(block: true): set block(above: 0.62em, below: 0.62em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.2pt)
#show heading.where(level: 2): set text(size: 10.6pt)
#show heading.where(level: 3): set text(size: 10.0pt)

#let calA = $cal(A)$
#let calG = $cal(G)$
#let EE = $bb(E)$
#let RR = $bb(R)$
#let ZZ = $bb(Z)$
#let Ind = $bb(1)$
#let dist = $op("dist")$
#let diam = $op("diam")$
#let tr = $op("tr")$
#let mod = $op("mod")$
#let ket(x) = $|#x chevron.r$
#let bra(x) = $chevron.l #x|$
#let qed = [~#h(1fr)$square.filled$]

#align(center)[
  #text(size: 13.4pt, weight: "bold", hyphenate: false)[
    Tight Classical and Quantum $t$-Round Query Complexity of \
    Local Search on Expanders and General Graphs
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/local-search-rounds")[github.com/dberlin/random-agent-research/local-search-rounds]]
]

#v(0.45em)

*Abstract.* Given a known connected $n$-vertex graph $G = (V, E)$ and black-box oracle access to a function $f : V -> RR$, the local search problem asks for a *local minimum*—a vertex $v in V$ satisfying $f(v) <= f(u)$ for all $(u, v) in E$. Recently, Brânzei, Panageas, and Paparas (`arXiv:2601.13266`, Jan. 2026) initiated the study of local search in $t$ rounds of parallel queries on general graphs, proving a randomized $t$-round lower bound of $Omega(t n^(1\/t) - t)$ and analyzing a warm-start parallel steepest descent upper bound. On constant-degree expanders, however, $Omega(t n^(1\/t) - t)$ leaves a polynomial gap relative to the upper bound for every constant $t >= 2$, and no $t$-round quantum query bounds on general graphs were known.

We establish general mixing-time lower bounds and matching upper bounds for both classical and quantum $t$-round local search. For any irreducible Markov chain $P$ supported on $E union {(v, v) : v in V}$ with stationary distribution $pi$, $pi_max := max_v pi(v)$, and $ell_infinity$-mixing time $tau_infinity (epsilon)$, we prove that every $t$-round randomized algorithm with worst-case query budget $Q$ finding a local minimum with probability $p$ requires $Q >= (p - (1 + epsilon) pi_max) \/ ((1 + epsilon) pi_max (t tau_infinity (epsilon) + 1))$ (Theorem 1), while every $t$-round parallel quantum algorithm requires $Q >= max(0, p - (1 + epsilon) pi_max)^2 \/ (4(1 + epsilon) pi_max ((t(t+1)\/2) tau_infinity (epsilon) + t))$ (Theorem 2). For any $d$-regular graph with lazy spectral gap $gamma > 0$, these yield $R_t (G) = Omega(gamma n \/ (t log n))$ and $Q_t (G) = Omega(gamma n \/ (t^2 log n))$. On the upper-bound side (Theorem 3), we give a sharp degree-aware analysis of the warm-start parallel steepest descent algorithm of `2601.13266` for $2 <= t <= c sqrt((n ln(1\/delta)) \/ Delta)$ and design a new *deterministic geometric-schedule multi-stage parallel Grover* warm-start algorithm followed by parallel steepest descent achieving $O((n ln(1\/delta)) \/ (t^2 log_(Delta - 1)(n \/ t^3)))$ total quantum queries. Together, these determine the exact $t$-round query complexity on constant-degree expanders up to constants—$R_t (G) = Theta(n \/ (t log n))$ for $2 <= t <= n^(1\/2 - epsilon)$ and $Q_t (G) = Theta(n \/ (t^2 log n))$ for $2 <= t <= n^(1\/3 - epsilon)$ (Corollary 4)—closing the polynomial gap in `2601.13266` and establishing an exact quadratic-in-$t$ quantum round speedup. We also obtain near-tight bounds on the Boolean hypercube $Q_m$ (up to $(log log n)^2$) and a coherent black-box subgraph monotonicity reduction (Proposition 5).

= Introduction and main results

Local search on a graph $G = (V, E)$ is a foundational model of optimization, equilibrium computation, and query complexity \[8, 9\]. Given a known connected graph $G = (V, E)$ on $n = |V|$ vertices and oracle access to a real-valued objective function $f : V -> RR$, the goal is to output a *local minimum*: a vertex $v in V$ such that $f(v) <= f(u)$ for every neighbor $u$ of $v$ in $G$.

While the *unbounded-round* (fully adaptive) query complexity of local search has been extensively studied—via Aldous's random-walk lower bound \[8\], Aaronson's quantum relational adversary lower bound \[9\], and recent spectral and congestion bounds by Brânzei and Recker \[2, 3\]—modern parallel and distributed optimization architectures motivate understanding the *round-query tradeoff*: how many total queries are needed when queries must be organized into at most $t$ adaptive rounds of parallel batches?

Brânzei and Li \[4\] first studied $t$-round local search on $d$-dimensional grids ${1, dots, m}^d$. Very recently, Brânzei, Panageas, and Paparas \[1\] (`arXiv:2601.13266`, Jan. 2026) initiated the study of $t$-round local search on *general graphs*. They proved:
1. a deterministic $t$-round upper bound of $O(t n^(1\/t) (s Delta)^(1 - 1\/t))$ in terms of the separation number $s$ and maximum degree $Delta$;
2. a randomized $t$-round upper bound via *Warm-Start Parallel Steepest Descent* for bounded-degree graphs with high separation number; and
3. a randomized $t$-round lower bound of $Omega(t n^(1\/t) - t)$ for every connected $n$-vertex graph.

On high-expansion bounded-degree graphs such as $d$-regular expanders (where $Delta = d = O(1)$ and $s = Theta(n)$), the lower bound $Omega(t n^(1\/t) - t)$ is polynomially far from tight for every constant $t >= 2$ (for example, $Omega(n^(1\/10))$ versus $tilde(Theta)(n)$ at $t = 10$). Furthermore, the $t$-round *quantum* query complexity of local search on general graphs and expanders remained completely open.

In this paper, we resolve both questions. We prove general $ell_infinity$-mixing-time lower bounds for classical and quantum $t$-round local search on arbitrary connected graphs, pair them with matching degree-aware classical and quantum $t$-round algorithms, and thereby obtain tight characterizations on expanders and near-tight bounds on hypercubes.

== Main theorems

For a connected $n$-vertex graph $G = (V, E)$, let $P$ be any irreducible Markov chain on $V$ supported on $E union {(v, v) : v in V}$ (neither reversibility nor laziness is required) with stationary distribution $pi$, $pi_max := max_(v in V) pi(v)$, and $pi_min := min_(v in V) pi(v)$. For $epsilon > 0$, define its *$ell_infinity$-mixing time* by
$ tau_infinity (epsilon) := min { r >= 1 : max_(u, v in V) (P^r (u, v)) / (pi(v)) <= 1 + epsilon }, $
with the convention $min emptyset := +infinity$. Let $R_t (G)$ (respectively, $Q_t (G)$) denote the minimum worst-case total number of classical (respectively, quantum) queries needed by a $t$-round parallel randomized (respectively, quantum) algorithm to find a local minimum on $G$ with probability at least $2\/3$ on every input $f : V -> RR$.

*Theorem 1 (Classical $t$-Round Mixing-Time Lower Bound).*
_Let $G = (V, E)$ be a connected $n$-vertex graph, let $P$ be any irreducible Markov chain on $V$ supported on $E union {(v, v) : v in V}$ with stationary distribution $pi$, and let $epsilon > 0$ and $t >= 1$. Every $t$-round randomized algorithm making at most $Q$ worst-case total queries that finds a local minimum of $f : V -> RR$ with probability at least $p in (0, 1]$ satisfies_
$ Q >= (p - (1 + epsilon) pi_max) / ((1 + epsilon) pi_max (t tau_infinity (epsilon) + 1)). $
_(If instead the algorithm has expected total queries $overline(Q)$ over its randomness and the hard distribution, Markov's inequality yields $overline(Q) >= max(0, p - (1 + epsilon) pi_max)^2 \/ (4(1 + epsilon) pi_max (t tau_infinity (epsilon) + 1))$.) In particular, taking $epsilon = 1$ and $p = 2\/3$ (whenever $pi_max <= 1\/6$), $R_t (G) = Omega(1 \/ (pi_max dot t dot tau_infinity (1)))$. For any $d$-regular graph $G$ whose lazy simple random walk has spectral gap $gamma = 1 - lambda_2 > 0$,_
$ R_t (G) = Omega((gamma n) / (t log n)). $

*Theorem 2 (Quantum $t$-Round Mixing-Time Lower Bound).*
_Under the same hypotheses as Theorem 1, every $t$-round parallel quantum algorithm making $Q = sum_(j=1)^t q_j$ total quantum queries that finds a local minimum of $f : V -> RR$ with probability at least $p in (0, 1]$ satisfies_
$ Q >= (max(0, space p - (1 + epsilon) pi_max)^2) / (4 (1 + epsilon) pi_max ((t(t + 1)) / 2 tau_infinity (epsilon) + t)). $
_In particular, for any $d$-regular graph $G$ whose lazy simple random walk has spectral gap $gamma > 0$,_
$ Q_t (G) = Omega((gamma n) / (t^2 log n)). $

Comparing Theorems 1 and 2 reveals an intriguing structural difference: classically, the denominator scales linearly in $t$, whereas quantumly it scales quadratically in $t^2$. Our next theorem shows that this quadratic-in-$t$ quantum advantage is *genuinely achievable* on bounded-degree graphs!

*Theorem 3 (Matching Classical and Quantum $t$-Round Upper Bounds).*
_Let $G = (V, E)$ be any connected $n$-vertex graph with maximum degree $Delta >= 3$, and let $delta in (0, 1\/2)$. There exist absolute constants $c_1, c_2 > 0$ such that:_
1. _(Classical — Warm-Start Parallel Steepest Descent, introduced in \[1\]): For every integer $t$ satisfying $2 <= t <= c_1 sqrt((n ln(1\/delta)) \/ Delta)$ (specifically $c_1 = 1\/6$), Warm-Start Parallel Steepest Descent finds a local minimum of $f$ in $t$ rounds with probability at least $1 - delta$ using_
   $ Q = O((n ln(1\/delta)) / (t log_(Delta - 1)(n \/ t^2))) $
   _worst-case total classical queries._
2. _(Quantum — Multi-Stage Parallel BBHT98 + Steepest Descent): For every integer $t$ satisfying_
   $ 2 <= t <= c_2 ( (n ln(1\/delta)) / (Delta (ln(1\/delta) + log log n) max(1, space log_(Delta - 1)(log log n))) )^(1\/3) $
   _(which for constant $delta$ holds for all $2 <= t <= c' (n \/ (Delta log n))^(1\/3)$, covering $2 <= t <= n^(1\/3 - epsilon)$ both for constant $Delta$ and for the hypercube $Q_m$ where $Delta = log_2 n$), a deterministic geometric-schedule multi-stage parallel Grover warm-start followed by parallel steepest descent finds a local minimum of $f$ in $t$ rounds with probability at least $1 - delta$ using_
   $ Q = O((n ln(1\/delta)) / (t^2 log_(Delta - 1)(n \/ t^3))) $
   _worst-case total quantum queries._

Combining Theorems 1–3 yields an exact characterization on constant-degree expanders and a near-tight characterization on the Boolean hypercube.

*Corollary 4 (Tight Characterization on Expanders and Hypercubes).*
1. _(Constant-degree expanders): For any $d$-regular expander $G$ with $d = O(1)$ and lazy spectral gap $gamma = Omega(1)$, and any fixed $epsilon > 0$,_
   $ R_t (G) = Theta(n / (t log n)) quad (2 <= t <= n^(1\/2 - epsilon)), wide Q_t (G) = Theta(n / (t^2 log n)) quad (2 <= t <= n^(1\/3 - epsilon)). $
   _(Note that at $t = 1$, every connected graph already satisfies $R_1 (G) = Theta(n)$ by \[1\], so the $1\/log n$ speedup begins at $t = 2$.) This closes the polynomial gap of \[1\] up to a constant factor for all $2 <= t <= n^(1\/2 - epsilon)$ and establishes an exact quadratic-in-$t$ quantum round speedup._
2. _(Boolean hypercube $Q_m$): For $Q_m$ ($n = 2^m$, $Delta = m = log_2 n$, $tau_infinity (1) = Theta(log n log log n)$) and any fixed $epsilon > 0$,_
   $ Omega(n / (t log n log log n)) <= R_t (Q_m) <= O((n log log n) / (t log n)) quad (2 <= t <= n^(1\/2 - epsilon)), $
   $ Omega(n / (t^2 log n log log n)) <= Q_t (Q_m) <= O((n log log n) / (t^2 log n)) quad (2 <= t <= n^(1\/3 - epsilon)), $
   _matching up to a $(log log n)^2$ factor in both models (the lower bounds hold for all $t >= 1$)._

Finally, to extend our mixing-time lower bounds to non-expanding graphs containing expanding subgraphs (for instance, bounded-degree graphs of arbitrary target separation number $s$), we establish a coherent black-box subgraph monotonicity reduction.

*Proposition 5 (Black-Box Subgraph Monotonicity).*
_For every connected induced subgraph $H$ of a connected graph $G$ and every $t >= 1$,_
$ R_t (G) >= R_t (H) quad "and" quad Q_t (G) >= Q_t (H). $
_Consequently, for any target separation number $s in [3, Theta(n)]$, embedding an $s$-vertex $3$-regular expander as an induced subgraph inside an $n$-vertex bounded-degree graph of separation number $Theta(s)$ yields $R_t (G) = Omega(s \/ (t log s))$ and $Q_t (G) = Omega(s \/ (t^2 log s))$._

== Comparison with prior work

Table 1 summarizes how our bounds compare with prior results on local search in rounds and unbounded-round local search on general graphs and expanders.

#block(breakable: false)[
#align(center)[
#set text(size: 8.0pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto),
  inset: 4.5pt,
  align: (left, left, left, left),
  stroke: 0.45pt + luma(160),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Reference*], [*Model & Graphs*], [*Lower Bound*], [*Upper Bound*],
  [Brânzei–Li \[4\] (`2101.00061`)], [Classical $t$-round, grids ${1, dots, m}^d$], [Grid-specific $t$-round LB], [Grid-specific $t$-round UB],
  [Brânzei–Recker \[2\] (`2403.06248`)], [Classical unbounded-round, general], [$Omega(sqrt(n) \/ (t_"mix" exp(3 sigma)))$], [$O(sqrt(n))$ on expanders],
  [Brânzei–Recker \[3\] (`2412.13345`)], [Quantum unbounded-round, expanders], [$Omega(n^(1\/4) \/ sqrt(log n))$], [$O(n^(1\/3))$ on expanders],
  [Brânzei–Panageas–Paparas \[1\] (`2601.13266`)], [Classical $t$-round, general graphs], [$Omega(t n^(1\/t) - t)$], [Det. $O(t n^(1\/t)(s Delta)^(1 - 1\/t))$; Warm-Start PSD],
  [*This work (Classical)*], [Classical $t$-round, general & expanders], [$Omega(1 \/ (pi_max t tau_infinity (1)))$; $Omega(n \/ (t log n))$ on exp.], [$O((n ln(1\/delta)) \/ (t log_(Delta - 1)(n \/ t^2)))$ ($Theta$-tight on exp.)],
  [*This work (Quantum)*], [Quantum $t$-round, general & expanders], [$Omega(1 \/ (pi_max t^2 tau_infinity (1)))$; $Omega(n \/ (t^2 log n))$ on exp.], [$O((n ln(1\/delta)) \/ (t^2 log_(Delta - 1)(n \/ t^3)))$ ($Theta$-tight on exp.)],
)
]
#v(0.2em)
#align(center)[#text(size: 8.2pt)[*Table 1:* Comparison of classical and quantum local search bounds across prior literature and this work.]]
]

== Technical overview

*Lower bounds via prefix-truncated mixing walks.* To fool a $t$-round algorithm on an arbitrary connected graph $G$, we fix a root $w_0 in V$, set $r := tau_infinity (epsilon)$ and $L := (t + 1) r$, and sample a trajectory $W = (v_0, v_1, dots, v_L)$ of the Markov chain $P$ from $v_0 = w_0$. We define $f_W (u) := L - max{i : v_i = u}$ on the walk and $L + 1 + dist_G (u, w_0)$ off the walk. Even when $W$ self-intersects or takes self-loops, $v_L$ is the *unique* local minimum of $f_W$ (Lemma A).

The key engine is a sequence of *prefix-truncated oracles* $tilde(f)_1, dots, tilde(f)_t$, where $tilde(f)_j$ is computed solely from the prefix $W_(< j r) = (v_0, dots, v_(j r - 1))$ (yet uses the same constant $L$). Because $tilde(f)_j$ agrees with $f_W$ everywhere outside the suffix $S_j := {v_(j r), dots, v_L}$ (Lemma B), a simulated algorithm answering round $j$ with $tilde(f)_j$ only depends on $W_(< (j-1)r)$ when choosing its round-$j$ queries. Since every vertex in $S_j$ occurs at least $r = tau_infinity (epsilon)$ steps *after* $W_(< (j-1)r)$, $ell_infinity$-mixing (Lemma C) bounds the probability that any fixed query hits $S_j$ by $(L - j r + 1)(1 + epsilon) pi_max$.
- *Classically (Theorem 1):* A union bound over the $Q$ queries and $t$ rounds gives error probability $O(pi_max Q t r)$, forcing $Q = Omega(1 \/ (pi_max t r))$.
- *Quantumly (Theorem 2):* A unitary hybrid telescoping argument bounds the final state distance $|| ket(Psi_t^"real") - ket(Psi_t^"sim") ||_2$ by the sum over $j = 1, dots, t$ of the per-round $ell_2$ oracle-difference norms. Applying Jensen's inequality per round yields $2 sqrt((1 + epsilon) pi_max) sum_(j=1)^t sqrt(q_j ((t + 1 - j) r + 1))$, and Cauchy–Schwarz introduces the exact triangular factor $sum_(j=1)^t ((t + 1 - j) r + 1) = (t(t + 1)\/2) r + t$, giving $Q = Omega(1 \/ (pi_max t^2 r))$.

*Quantum upper bound via deterministic geometric-schedule BBHT98.* Why can a $t$-round quantum algorithm beat the classical $Omega(n \/ (t log n))$ barrier by an entire factor of $t$? In classical Warm-Start Parallel Steepest Descent, Round 1 samples $q_1$ uniform vertices to reach rank $O(n \/ q_1)$, and Rounds $2, dots, t$ each query a ball of radius $r = Theta(log_(Delta - 1) q)$ to descend $r$ steps per round, so the total descent is $Theta(t log_(Delta - 1) q)$ and balancing $n \/ q approx t log_(Delta - 1) q$ gives $Q = t q = Theta(n \/ (t log n))$. Quantumly, instead of spending 1 round on classical sampling, we spend $floor(t \/ 2)$ rounds on a *deterministic geometric-schedule multi-stage parallel BBHT98* search \[5\] with per-round budget $q$ and Grover iteration caps $s_i = ceil(rho^i)$ up to $s_m = floor(t \/ 20)$, using decreasing stage failure probabilities $delta_(m-k) = delta \/ (4(k + 1)^2)$. This amplifies the initial warm-start rank down to $O((n ln(1\/delta)) \/ (q t^2))$—a $t^2$-fold improvement over $O(n \/ q)$! Balancing against the $ceil(t \/ 2)$ classical steepest-descent rounds in Phase 2 gives $q log_(Delta - 1) q = Theta((n ln(1\/delta)) \/ t^3)$, and hence $Q = t q = O((n ln(1\/delta)) \/ (t^2 log_(Delta - 1)(n \/ t^3)))$.

*Coherent black-box subgraph monotonicity.* A naive extension $f(u) = max_(v in H) f_H (v) + dist_G (u, V(H))$ for $u in.not V(H)$ fails as a black-box reduction because $max_(v in H) f_H (v)$ is unknown without querying all of $H$. Composing $f_H$ pointwise with the fixed strictly increasing bijection $phi(x) := 1\/2 + (1\/pi) arctan(x) in (0, 1)$ and setting $f(u) := 1 + dist_G (u, V(H))$ outside $H$ eliminates the unknown maximum entirely, requires 1 query to $f_H$ inside $H$ and 0 outside, and implements coherently in quantum superposition (Proposition 5).

= Models, preliminaries, and structural walk lemmas

== Classical and quantum $t$-round query models

Let $G = (V, E)$ be a known connected graph on $n$ vertices with $V = [n] = {1, dots, n}$, and let $f : V -> RR$ be an unknown function accessed via an oracle. A vertex $v in V$ is a *local minimum* of $f$ on $G$ if $f(v) <= f(u)$ for every neighbor $u in N_G (v)$.

- *Classical $t$-round randomized model:* An algorithm $calA$ has access to a private random string $R$ and proceeds in $t$ rounds. In round $j in {1, dots, t}$, based on $R$ and all previous query-answer pairs from rounds $1, dots, j - 1$, $calA$ submits a batch $Q_j subset.eq V$ of vertices and simultaneously receives ${f(u) : u in Q_j}$. After round $t$, $calA$ outputs a vertex $v^* in V$. The *worst-case total query complexity* is the maximum of $sum_(j=1)^t |Q_j|$ over all inputs $f$ and random strings $R$. We denote by $R_t (G)$ the minimum worst-case total number of queries of a $t$-round randomized algorithm that outputs a local minimum with probability at least $2\/3$ on every $f : V -> RR$.
- *Quantum $t$-round parallel model:* Following the standard parallel quantum query model \[7\], a $t$-round quantum algorithm $calA$ with round budgets $q_1, dots, q_t >= 0$ (and total queries $Q = sum_(j=1)^t q_j$) operates on a Hilbert space $cal(H) = cal(H)_"work" times.o (cal(H)_V times.o cal(H)_"ans")^(times.o q_"max")$. In round $j$, the algorithm applies an arbitrary input-independent unitary $U_j$ followed by the $q_j$-fold parallel oracle $O_f^(times.o q_j) times.o I$, where a single oracle call acts on basis states by
  $ O_f ket(u) ket(y) = ket(u) ket(y + f(u) mod M) $
  (for integer-valued $f$ with range in ${0, dots, M - 1}$, or standard reversible bit-encoding for real-valued $f$). After round $t$, the algorithm applies a final unitary $U_(t+1)$ and measures a designated vertex register to output $v^* in V$. We denote by $Q_t (G)$ the minimum total query count $Q = sum_(j=1)^t q_j$ of a $t$-round quantum algorithm finding a local minimum with probability at least $2\/3$ on every $f : V -> RR$. Note that evaluating a Boolean predicate $Ind[f(u) < theta]$ in a Grover reflection requires *two* oracle rounds per Grover iteration (one to compute $f(u)$ into an ancilla and flip the phase if $f(u) < theta$, and a second to uncompute $f(u)$); our quantum upper bound in Theorem 3(2) accounts for both oracle rounds explicitly.

== Hard walk distribution and structural lemmas

Fix an irreducible Markov chain $P$ on $V$ supported on $E union {(v, v) : v in V}$ with stationary distribution $pi$. Fix an arbitrary starting vertex $w_0 in V$, a parameter $epsilon > 0$ such that $r := tau_infinity (epsilon) < infinity$, and set $L := (t + 1) r$. Sample a trajectory $W = (v_0, v_1, dots, v_L)$ of $P$ starting at $v_0 = w_0$, and define $f_W : V -> {0, 1, dots, L + 1 + diam(G)}$ by
$ f_W (u) := cases(L - max { i in {0, dots, L} : v_i = u } & "if" u in {v_0, dots, v_L}, L + 1 + dist_G (u, w_0) & "otherwise.") $
For each round $j in {1, dots, t\}$, let $W_(< j r) := (v_0, dots, v_(j r - 1))$ denote the prefix of $W$ strictly before step $j r$, and define the *prefix-truncated function* $tilde(f)_j : V -> ZZ_(>= 0)$ using *only* $W_(< j r)$ (with the same constant $L$):
$ tilde(f)_j (u) := cases(L - max { i in {0, dots, j r - 1} : v_i = u } & "if" u in {v_0, dots, j r - 1}, L + 1 + dist_G (u, w_0) & "otherwise.") $
Also define the *suffix vertex set* $S_j := {v_(j r), v_(j r + 1), dots, v_L}$ for each $j in {1, dots, t\}$.

*Lemma A (Unique Local Minimum).*
_For every valid trajectory $W = (v_0, dots, v_L)$ of $P$ (even if $W$ self-intersects or takes self-loops), $v_L$ is the unique local minimum of $f_W$ on $G$._

*Proof.*
We show that no vertex $u != v_L$ can be a local minimum of $f_W$:
1. *Case 1 ($u in.not {v_0, dots, v_L}$):* Since $w_0 = v_0 in {v_0, dots, v_L}$, we have $u != w_0$ and hence $dist_G (u, w_0) >= 1$. Because $G$ is connected, $u$ has a neighbor $u' in N_G (u)$ with $dist_G (u', w_0) = dist_G (u, w_0) - 1$. If $u' in.not {v_0, dots, v_L}$, then $f_W (u') = f_W (u) - 1 < f_W (u)$; if $u' in {v_0, dots, v_L}$, then $f_W (u') <= L < L + 1 < f_W (u)$. In either subcase, $u$ has a strictly smaller neighbor and is not a local minimum.
2. *Case 2 ($u in {v_0, dots, v_L} without {v_L}$):* Let $i := max{k in {0, dots, L} : v_k = u}$. Because $u != v_L$, we have $i < L$. By maximality of $i$, $v_(i+1) != u = v_i$. Since $P$ is supported on $E union {(v, v) : v in V}$ and $W$ is a valid trajectory of $P$, the step from $v_i$ to $v_(i+1) != v_i$ must traverse an edge, so $(u, v_(i+1)) in E$. Furthermore, $max{k <= L : v_k = v_(i+1)} >= i + 1 > i$, which gives $f_W (v_(i+1)) <= L - (i + 1) < L - i = f_W (u)$. Thus $u$ is not a local minimum.

Since $V$ is finite, $f_W$ attains a global (hence local) minimum on $V$; by Cases 1 and 2, this minimum must be $v_L$, and no other local minimum exists. #qed

*Lemma B (Prefix-Truncation Equivalence).*
_For every $j in {1, dots, t\}$, the functions $f_W$ and $tilde(f)_j$ agree everywhere outside $S_j$:_
$ { u in V : f_W (u) != tilde(f)_j (u) } subset.eq S_j. $

*Proof.*
Take any $u in V without S_j$. Because $u in.not {v_(j r), dots, v_L}$, we have $u in {v_0, dots, v_L}$ if and only if $u in {v_0, dots, v_(j r - 1)}$. Whenever $u$ belongs to this set, every index $i in {0, dots, L}$ with $v_i = u$ must satisfy $i <= j r - 1$, so $max{i in {0, dots, L} : v_i = u} = max{i in {0, dots, j r - 1} : v_i = u}$. Thus $f_W (u) = tilde(f)_j (u)$ in both branches of the definition. #qed

*Lemma C ($ell_infinity$-Mixing Monotonicity and Spectral Bound).*
1. _For every integer $k >= r = tau_infinity (epsilon)$ and every $u, v in V$,_
   $ P^k (u, v) <= (1 + epsilon) pi(v) <= (1 + epsilon) pi_max. $
2. _If $P$ is a lazy reversible Markov chain on $V$ (i.e., $pi(u) P(u, v) = pi(v) P(v, u)$ and $P(u, u) >= 1\/2$ for all $u, v in V$) with spectral gap $gamma := 1 - lambda_2 (P) > 0$, then for every $epsilon > 0$,_
   $ tau_infinity (epsilon) <= max(1, space ceil((ln(1 \/ (epsilon pi_min))) / gamma)). $
   _In particular, for the lazy simple random walk on a $d$-regular $n$-vertex graph ($pi_min = 1\/n$) at $epsilon = 1$, $tau_infinity (1) <= max(1, ceil((ln n) \/ gamma))$._

*Proof.*
1. By the Chapman–Kolmogorov equation and the definition of $r = tau_infinity (epsilon)$,
   $ P^k (u, v) = sum_(x in V) P^(k - r)(u, x) P^r (x, v) <= sum_(x in V) P^(k - r)(u, x) (1 + epsilon) pi(v) = (1 + epsilon) pi(v) <= (1 + epsilon) pi_max. $
2. Let $D_pi := "diag"(pi)$ and consider the symmetrized transition matrix $S := D_pi^(1\/2) P D_pi^(-1\/2)$. Because $P$ is reversible and lazy, $S$ is real symmetric positive semidefinite with eigenvalues $1 = lambda_1 > lambda_2 >= dots >= lambda_n >= 0$ and orthonormal eigenvectors $phi_1, phi_2, dots, phi_n$ with $phi_1 (u) = sqrt(pi(u))$ \[10\]. By the spectral decomposition $P^k (u, v) = sqrt(pi(v) \/ pi(u)) sum_(i=1)^n lambda_i^k phi_i (u) phi_i (v)$, we have
   $ | (P^k (u, v)) / (pi(v)) - 1 | = | 1 / sqrt(pi(u) pi(v)) sum_(i=2)^n lambda_i^k phi_i (u) phi_i (v) | <= (lambda_2^k) / sqrt(pi(u) pi(v)) (sum_(i=2)^n phi_i (u)^2)^(1\/2) (sum_(i=2)^n phi_i (v)^2)^(1\/2). $
   Since $sum_(i=1)^n phi_i (u)^2 = 1$, each square root is at most $1$, and hence
   $ | (P^k (u, v)) / (pi(v)) - 1 | <= ((1 - gamma)^k) / (pi_min) <= (e^(-gamma k)) / (pi_min). $
   Setting $k := max(1, ceil(ln(1 \/ (epsilon pi_min)) \/ gamma))$ ensures $k >= 1$ and $e^(-gamma k) \/ pi_min <= epsilon$ (noting that if $epsilon pi_min >= 1$, then $k = 1$ already satisfies $e^(-gamma) \/ pi_min < 1 \/ pi_min <= epsilon$). Thus $max_(u, v) P^k (u, v) \/ pi(v) <= 1 + epsilon$, so $tau_infinity (epsilon) <= k$. #qed

= Classical $t$-round mixing-time lower bound (Proof of Theorem 1)

*Proof of Theorem 1.*
If $tau_infinity (epsilon) = +infinity$ or $p <= (1 + epsilon) pi_max$, the inequality is trivial, so assume $r := tau_infinity (epsilon) < infinity$ and $p > (1 + epsilon) pi_max$. Let $W = (v_0, dots, v_L)$ with $L = (t + 1) r$ be sampled from $P$ starting at $v_0 = w_0$, and let $f_W$ be the associated hard function from Section 2.2. By Lemma A, $v_L$ is the unique local minimum of $f_W$.

By Yao's minimax principle \[11\], since the randomized algorithm makes at most $Q$ worst-case total queries on every input and random string and succeeds with probability at least $p$ on every input, there exists a *deterministic* $t$-round algorithm $calA$ making at most $Q$ total queries *on every transcript* such that $Pr_W [calA(f_W) = v_L] >= p$.

We couple two executions of $calA$ on the same random walk $W$:
- *Real execution:* In each round $j in {1, dots, t\}$, $calA$'s query batch $Q_j^"real"$ is answered by the true oracle $f_W$.
- *Simulated execution:* In each round $j in {1, dots, t\}$, $calA$'s query batch $Q_j^"sim"$ is answered by the prefix-truncated oracle $tilde(f)_j$.

Because $calA$ is deterministic and $tilde(f)_k$ is a deterministic function of $W_(< k r)$ for every $k$, induction on $j = 1, dots, t$ shows that:
- $Q_1^"sim"$ is completely fixed (independent of $W$),
- for every $j in {2, dots, t\}$, $Q_j^"sim"$ is a deterministic function of $W_(< (j - 1) r)$, and
- the simulated output vertex $v_"sim"^*$ is a deterministic function of $W_(< t r)$.

For each $j in {1, dots, t\}$, define the bad event $B_j := { Q_j^"sim" inter S_j != emptyset }$, and let $calG := inter.big_(j=1)^t not B_j$.
1. *Coupling on $calG$:* On the event $calG$, for every round $j in {1, dots, t\}$ and every vertex $u in Q_j^"sim"$, we have $u in.not S_j$, so Lemma B implies $f_W (u) = tilde(f)_j (u)$. By induction on $j$, the real and simulated transcripts are identical ($Q_j^"real" = Q_j^"sim"$ and all oracle answers coincide), so $calA(f_W) = v_"sim"^*$.
2. *Bounding the simulated success probability:* Condition on the entire prefix $W_(< t r) = (v_0, dots, v_(t r - 1))$. Then $v_"sim"^*$ is completely fixed, while the remaining walk length to $v_L$ is $L - (t r - 1) = (t + 1) r - t r + 1 = r + 1 > r$. By the Markov property and Lemma C(1),
   $ Pr[v_"sim"^* = v_L mid(|) W_(< t r)] = P^(r + 1)(v_(t r - 1), v_"sim"^*) <= (1 + epsilon) pi_max. $
   Taking expectations over $W_(< t r)$ gives $Pr[v_"sim"^* = v_L] <= (1 + epsilon) pi_max$.
3. *Bounding each bad event $B_j$:* Fix $j in {1, dots, t\}$ and condition on $W_(< (j - 1) r)$ (for $j = 1$, no vertices beyond the deterministic root $v_0 = w_0$ are conditioned on). Then $Q_j^"sim"$ is fixed. For every time index $i in {j r, j r + 1, dots, L\}$, the elapsed time since the last revealed vertex ($v_0$ when $j = 1$, giving $i - 0 >= r$; or $v_((j-1)r - 1)$ when $j >= 2$, giving $i - ((j - 1) r - 1) >= r + 1 > r$) is at least $r$. By the Markov property, Lemma C(1), and a union bound over all $u in Q_j^"sim"$ and $i in {j r, dots, L}$,
   $ Pr[B_j mid(|) W_(< (j - 1) r)] <= sum_(u in Q_j^"sim") sum_(i = j r)^L Pr[v_i = u mid(|) W_(< (j - 1) r)] <= |Q_j^"sim"| dot (L - j r + 1) dot (1 + epsilon) pi_max. $
   Since $L - j r + 1 = (t + 1 - j) r + 1 <= t r + 1$ for every $j >= 1$, taking expectations over $W_(< (j - 1) r)$ gives
   $ Pr[B_j] <= (1 + epsilon) pi_max (t r + 1) EE[|Q_j^"sim"|]. $

Combining Steps 1–3 by a union bound over $v_"sim"^* = v_L$ and $B_1, dots, B_t$:
$ p <= Pr[calA(f_W) = v_L] <= Pr[v_"sim"^* = v_L] + sum_(j=1)^t Pr[B_j] <= (1 + epsilon) pi_max + (1 + epsilon) pi_max (t r + 1) EE[ sum_(j=1)^t |Q_j^"sim"| ]. $
Because $calA$ has worst-case query budget $Q$, the inequality $sum_(j=1)^t |Q_j^"sim"| <= Q$ holds *pointwise on every simulated transcript*, and hence $EE[sum_(j=1)^t |Q_j^"sim"|] <= Q$. Substituting this into the inequality above and rearranging yields
$ Q >= (p - (1 + epsilon) pi_max) / ((1 + epsilon) pi_max (t r + 1)). $

*Remark 1 (Expected total queries).* Suppose instead that a $t$-round randomized algorithm has *expected* total queries $overline(Q)$ and succeeds with probability at least $p > (1 + epsilon) pi_max$. Set $eta := p - (1 + epsilon) pi_max > 0$, and form a truncated $t$-round algorithm that aborts immediately whenever submitting the next round's batch would cause cumulative queries to exceed $Q_max := 2 overline(Q) \/ eta$. By Markov's inequality, the probability of aborting is at most $overline(Q) \/ Q_max = eta \/ 2$, so the truncated algorithm makes at most $floor(Q_max) <= 2 overline(Q) \/ eta$ worst-case queries and still succeeds with probability at least $p - eta \/ 2 = (1 + epsilon) pi_max + eta \/ 2$. Applying Theorem 1 to the truncated algorithm yields
$ (2 overline(Q)) / eta >= (eta \/ 2) / ((1 + epsilon) pi_max (t tau_infinity (epsilon) + 1)) ==> overline(Q) >= (max(0, space p - (1 + epsilon) pi_max)^2) / (4 (1 + epsilon) pi_max (t tau_infinity (epsilon) + 1)). $

Finally, for any $d$-regular graph $G$ with lazy spectral gap $gamma > 0$, setting $epsilon = 1$ and $p = 2\/3$ (with $pi_max = 1\/n <= 1\/6$ for $n >= 6$; smaller $n$ are handled by the $Omega(dot)$ constant) and applying Lemma C(2) ($tau_infinity (1) <= max(1, ceil((ln n) \/ gamma))$) yields $R_t (G) = Omega((gamma n) \/ (t log n))$. #qed

= Quantum $t$-round mixing-time lower bound (Proof of Theorem 2)

*Proof of Theorem 2.*
If $tau_infinity (epsilon) = +infinity$ or $p <= (1 + epsilon) pi_max$, the right-hand side is $0$ and the bound holds trivially. Assume therefore that $r := tau_infinity (epsilon) < infinity$ and $p > (1 + epsilon) pi_max$. Let $W = (v_0, dots, v_L)$ ($L = (t + 1) r$), $f_W$, and $tilde(f)_1, dots, tilde(f)_t$ be as in Section 2.2, and let $M := L + 2 + diam(G)$ so that all values of $f_W$ and $tilde(f)_j$ lie in ${0, dots, M - 1}$.

Consider any $t$-round parallel quantum algorithm $calA$ with round budgets $q_1, dots, q_t$ ($Q = sum_(j=1)^t q_j$), input-independent unitaries $U_1, dots, U_(t+1)$, and parallel oracles $O_f^(times.o q_j)$ acting on the $q_j$ query-answer register pairs (tensored with the identity on workspace registers, which we suppress from notation for readability). For a given trajectory $W$, define the *real* and *simulated* quantum states recursively by:
- $ket(Psi_0^"real") = ket(Psi_0^"sim") = ket(0)$,
- for $j = 1, dots, t$:
  $ ket(Phi_j^"real") := U_j ket(Psi_(j-1)^"real"), wide ket(Psi_j^"real") := O_(f_W)^(times.o q_j) ket(Phi_j^"real"), $
  $ ket(Phi_j^"sim") := U_j ket(Psi_(j-1)^"sim"), wide ket(Psi_j^"sim") := O_(tilde(f)_j)^(times.o q_j) ket(Phi_j^"sim"). $

By induction on $j$, $ket(Phi_j^"sim")$ depends *only* on the prefix $W_(< (j - 1) r)$ (with $ket(Phi_1^"sim") = U_1 ket(0)$ completely independent of $W$), and $ket(Psi_t^"sim")$ depends *only* on $W_(< t r)$.

*Step 1: Unitary hybrid telescoping.*
For each $j in {1, dots, t\}$, using the triangle inequality and unitary invariance of the $ell_2$ norm under $O_(f_W)^(times.o q_j) U_j$:
$ || ket(Psi_j^"real") - ket(Psi_j^"sim") ||_2 &= || O_(f_W)^(times.o q_j) U_j (ket(Psi_(j-1)^"real") - ket(Psi_(j-1)^"sim")) + (O_(f_W)^(times.o q_j) - O_(tilde(f)_j)^(times.o q_j)) ket(Phi_j^"sim") ||_2 \
  &<= || ket(Psi_(j-1)^"real") - ket(Psi_(j-1)^"sim") ||_2 + || (O_(f_W)^(times.o q_j) - O_(tilde(f)_j)^(times.o q_j)) ket(Phi_j^"sim") ||_2. $
Summing over $j = 1, dots, t$ (with $ket(Psi_0^"real") = ket(Psi_0^"sim")$) gives the hybrid bound
$ || ket(Psi_t^"real") - ket(Psi_t^"sim") ||_2 <= sum_(j=1)^t || (O_(f_W)^(times.o q_j) - O_(tilde(f)_j)^(times.o q_j)) ket(Phi_j^"sim") ||_2. $

*Step 2: Per-round $ell_2$ oracle-difference bound.*
Fix $j in {1, dots, t\}$ and condition on $W_(< (j - 1) r)$. Then $ket(Phi_j^"sim")$ is completely fixed. Decompose $ket(Phi_j^"sim")$ in the computational basis of the $q_j$ query vertex registers:
$ ket(Phi_j^"sim") = sum_(arrow(u) in V^(q_j)) ket(arrow(u)) times.o ket(psi_(arrow(u))), wide sum_(arrow(u) in V^(q_j)) || ket(psi_(arrow(u))) ||_2^2 = 1, $
where $arrow(u) = (u_1, dots, u_(q_j))$ and $ket(psi_(arrow(u)))$ is an unnormalized state on the answer and workspace registers. Because $O_(f_W)^(times.o q_j)$ and $O_(tilde(f)_j)^(times.o q_j)$ act diagonally on the query vertex registers $ket(arrow(u))$, distinct terms $arrow(u) != arrow(u)'$ remain mutually orthogonal after applying $O_(f_W)^(times.o q_j) - O_(tilde(f)_j)^(times.o q_j)$. Moreover:
- If ${u_1, dots, u_(q_j)} inter S_j = emptyset$, then Lemma B gives $f_W (u_k) = tilde(f)_j (u_k)$ for all $k in [q_j]$, so $(O_(f_W)^(times.o q_j) - O_(tilde(f)_j)^(times.o q_j)) (ket(arrow(u)) times.o ket(psi_(arrow(u)))) = 0$.
- Otherwise, since $O_(f_W)^(times.o q_j)$ and $O_(tilde(f)_j)^(times.o q_j)$ are both unitary, $|| (O_(f_W)^(times.o q_j) - O_(tilde(f)_j)^(times.o q_j)) (ket(arrow(u)) times.o ket(psi_(arrow(u)))) ||_2 <= 2 || ket(psi_(arrow(u))) ||_2$.

Summing squared norms over all $arrow(u) in V^(q_j)$ yields
$ || (O_(f_W)^(times.o q_j) - O_(tilde(f)_j)^(times.o q_j)) ket(Phi_j^"sim") ||_2^2 <= 4 sum_(arrow(u) : {u_1, dots, u_(q_j)} inter S_j != emptyset) || ket(psi_(arrow(u))) ||_2^2 <= 4 sum_(k=1)^(q_j) sum_(u in V) Ind[u in S_j] sum_(arrow(u) : u_k = u) || ket(psi_(arrow(u))) ||_2^2. $
Take the conditional expectation over $(v_((j-1)r), dots, v_L)$ given $W_(< (j-1)r)$. Exactly as in Theorem 1, every $i in {j r, dots, L}$ is at least $r$ steps after the last revealed vertex in $W_(< (j-1)r)$, so Lemma C(1) and a union bound over $i in {j r, dots, L}$ give
$ Pr[u in S_j mid(|) W_(< (j - 1) r)] <= (L - j r + 1)(1 + epsilon) pi_max $
for every fixed $u in V$. Substituting this uniform bound and using the normalization identity $sum_(u in V) sum_(arrow(u) : u_k = u) || ket(psi_(arrow(u))) ||_2^2 = sum_(arrow(u)) || ket(psi_(arrow(u))) ||_2^2 = 1$ for each $k in [q_j]$, we obtain
$ EE[ || (O_(f_W)^(times.o q_j) - O_(tilde(f)_j)^(times.o q_j)) ket(Phi_j^"sim") ||_2^2 mid(|) W_(< (j - 1) r) ] <= 4 q_j (L - j r + 1) (1 + epsilon) pi_max. $
Taking the unconditional expectation over $W_(< (j - 1) r)$ and applying Jensen's inequality ($EE[sqrt(X)] <= sqrt(EE[X])$) gives
$ EE_W[ || (O_(f_W)^(times.o q_j) - O_(tilde(f)_j)^(times.o q_j)) ket(Phi_j^"sim") ||_2 ] <= 2 sqrt(q_j ((t + 1 - j) r + 1) (1 + epsilon) pi_max). $

*Step 3: Trace-distance measurement bound and Cauchy–Schwarz.*
Let $Pi_v$ be the measurement projector corresponding to outputting vertex $v in V$ after applying $U_(t+1)$. For any pure unit states $ket(alpha), ket(beta)$ and any orthogonal projector $Pi$, the trace-distance inequality gives
$ | || Pi ket(alpha) ||_2^2 - || Pi ket(beta) ||_2^2 | <= D_tr (ket(alpha) bra(alpha), ket(beta) bra(beta)) = sqrt(1 - |chevron.l alpha | beta chevron.r|^2) <= || ket(alpha) - ket(beta) ||_2. $
Applying this with $ket(alpha) = U_(t+1) ket(Psi_t^"real")$, $ket(beta) = U_(t+1) ket(Psi_t^"sim")$, and $Pi = Pi_(v_L)$ (and using unitary invariance of $|| dot ||_2$ under $U_(t+1)$):
$ Pr[calA(f_W) = v_L mid(|) W] <= || Pi_(v_L) U_(t+1) ket(Psi_t^"sim") ||_2^2 + || ket(Psi_t^"real") - ket(Psi_t^"sim") ||_2. $
Now take the expectation over $W$. For the first term, condition on $W_(< t r)$, which completely fixes the probability distribution $mu(v) := || Pi_v U_(t+1) ket(Psi_t^"sim") ||_2^2$ ($sum_(v in V) mu(v) = 1$). Since $L - (t r - 1) = r + 1 > r$, Lemma C(1) gives
$ EE[ mu(v_L) mid(|) W_(< t r) ] = sum_(v in V) mu(v) P^(r + 1)(v_(t r - 1), v) <= sum_(v in V) mu(v) (1 + epsilon) pi_max = (1 + epsilon) pi_max. $
Combining with Steps 1 and 2, we obtain
$ p - (1 + epsilon) pi_max <= 2 sqrt((1 + epsilon) pi_max) sum_(j=1)^t sqrt(q_j ((t + 1 - j) r + 1)). $
By the Cauchy–Schwarz inequality and the exact triangular sum $sum_(j=1)^t ((t + 1 - j) r + 1) = (t(t + 1)\/2) r + t$:
$ sum_(j=1)^t sqrt(q_j ((t + 1 - j) r + 1)) <= sqrt((sum_(j=1)^t q_j) (sum_(j=1)^t ((t + 1 - j) r + 1))) = sqrt(Q ((t(t + 1)) / 2 r + t)). $
Since $p - (1 + epsilon) pi_max > 0$, squaring both sides and solving for $Q$ yields
$ Q >= ((p - (1 + epsilon) pi_max)^2) / (4 (1 + epsilon) pi_max ((t(t + 1)) / 2 r + t)). $
For any $d$-regular graph $G$ with lazy spectral gap $gamma > 0$, setting $epsilon = 1$, $p = 2\/3$, and applying Lemma C(2) gives $Q_t (G) = Omega((gamma n) \/ (t^2 log n))$. #qed

= Matching classical and quantum $t$-round upper bounds (Proof of Theorem 3)

Throughout this section, let $G = (V, E)$ be a connected $n$-vertex graph with maximum degree $Delta >= 3$. To avoid tie-handling subtleties, we break ties deterministically by vertex ID—comparing pairs $(f(u), u)$ lexicographically—so that the induced total order on $V$ is strict; any local minimum under this strict order is a local minimum of $f$. For any vertex $v in V$, define its *rank* as $"rank"(v) := |{u in V : (f(u), u) < (f(v), v)}| in {0, 1, dots, n - 1}$, so that $"rank"(v) = 0$ is the unique global minimum.

For any $v in V$ and integer $r >= 1$, let $B_G (v, r) := {u in V : dist_G (v, u) <= r}$ be the closed ball of radius $r$ around $v$. Because $G$ has maximum degree $Delta >= 3$,
$ |B_G (v, r)| <= 1 + Delta sum_(k=0)^(r - 1) (Delta - 1)^k = 1 + Delta ((Delta - 1)^r - 1) / (Delta - 2) <= 3 (Delta - 1)^r, $
where the last inequality is verified directly for $Delta = 3$ ($1 + 3(2^r - 1) = 3 dot 2^r - 2 <= 3 dot 2^r$) and for $Delta >= 4$ ($Delta \/ (Delta - 2) <= 2$, so $1 + 2((Delta - 1)^r - 1) <= 2(Delta - 1)^r <= 3(Delta - 1)^r$).

== Proof of Theorem 3(1): Classical Warm-Start Parallel Steepest Descent

We analyze the Warm-Start Parallel Steepest Descent algorithm introduced by Brânzei, Panageas, and Paparas \[1\], making the degree dependence $Delta$ explicit.

*Algorithm.* Given $delta in (0, 1\/2)$ and $2 <= t <= (1\/6) sqrt((n ln(1\/delta)) \/ Delta)$, set
$ X := (n ln(1\/delta)) / (3 (t - 1)^2), wide r := floor(log_(Delta - 1) (X / (log_(Delta - 1) X))), wide q_1 := ceil((n ln(1\/delta)) / ((t - 1) r)). $
- *Round 1 (Warm Start):* Sample $q_1$ vertices i.i.d. uniformly from $V$, query all of them in parallel, and let $v_1$ be the sampled vertex minimizing $(f(u), u)$.
- *Rounds $j = 2, dots, t$ (Parallel Steepest Descent):* Query all vertices in the closed ball $B_G (v_(j-1), r)$ in parallel. Starting from $u <- v_(j-1)$, repeatedly move to the neighbor $w in N_G (u) inter B_G (v_(j-1), r)$ minimizing $(f(w), w)$ as long as $(f(w), w) < (f(u), u)$, until reaching a vertex $v_j in B_G (v_(j-1), r)$ with no strictly smaller neighbor inside $B_G (v_(j-1), r)$. If $dist_G (v_(j-1), v_j) < r$, then *every* neighbor of $v_j$ in $G$ lies inside $B_G (v_(j-1), r)$, so $v_j$ is a certified local minimum of $f$; output $v_j$ and terminate. Otherwise, $dist_G (v_(j-1), v_j) = r$; proceed to round $j + 1$ from $v_j$.

*Well-definedness of $r >= 1$.* Since $t <= (1\/6) sqrt((n ln(1\/delta)) \/ Delta)$ and $t >= 2$, we have
$ X = (n ln(1\/delta)) / (3 (t - 1)^2) >= (n ln(1\/delta)) / (3 t^2) >= (36 Delta) / 3 = 12 Delta >= 12 (Delta - 1). $
Let $y := log_(Delta - 1) X >= 1 + log_(Delta - 1) 12$. For $Delta = 3$, $y >= 1 + log_2 12 > 4.58$, and $2^(y - 1) >= y$ holds for all $y >= 3$; for $Delta >= 4$, $(Delta - 1)^(y - 1) >= 12 > 1 + log_3 12 >= y$ at the lower endpoint, and $(Delta - 1)^(y - 1) \/ y$ is increasing in $y >= 2$. Thus $X \/ log_(Delta - 1) X = (Delta - 1)^y \/ y >= Delta - 1$, guaranteeing $r >= 1$.

*Correctness.* If $(t - 1) r >= n$, then $"rank"(v_1) < n <= (t - 1) r$ deterministically. Otherwise, the probability that none of the $q_1$ uniform samples falls in the bottom $(t - 1) r$ vertices is
$ (1 - ((t - 1) r) / n)^(q_1) <= exp(- ((t - 1) r) / n q_1) <= exp(- ln(1\/delta)) = delta. $
Condition on the event $"rank"(v_1) < (t - 1) r$. In each descent round $j in {2, dots, t}$, if the algorithm does not terminate with a certified local minimum inside $B_G (v_(j-1), r)$, then the steepest-descent path moves from $v_(j-1)$ to $v_j$ at distance $r$, visiting at least $r$ distinct vertices strictly smaller than $v_(j-1)$ and therefore reducing the rank by at least $r$: $"rank"(v_j) <= "rank"(v_(j-1)) - r$. Since $"rank"(v_1) < (t - 1) r$ and ranks are nonnegative, the algorithm cannot complete $t - 1$ non-terminating descent rounds; it must find a certified local minimum within the $t - 1$ descent rounds. Thus the success probability is at least $1 - delta$.

*Query complexity.* The worst-case total number of queries is at most
$ Q <= q_1 + (t - 1) dot 3 (Delta - 1)^r <= 1 + (n ln(1\/delta)) / ((t - 1) r) + 3 (t - 1) (X / (log_(Delta - 1) X)) = 1 + (n ln(1\/delta)) / ((t - 1) r) + (n ln(1\/delta)) / ((t - 1) log_(Delta - 1) X). $
To lower-bound $r$, observe that for every base $b = Delta - 1 >= 2$ and every $y > 0$, $ln y <= y \/ e$ implies $log_b y = (ln y) \/ (ln b) <= y \/ (e ln 2) < 0.531 y$, so $y - log_b y > 0.469 y$. Because $r = floor(y - log_b y) >= 1$, we have $2 r >= r + 1 > y - log_b y > 0.469 y$, hence $r > 0.234 log_(Delta - 1) X$. Finally, since $delta < 1\/2$ implies $ln(1\/delta) > ln 2$, we have $X >= ((ln 2) \/ 3)(n \/ t^2)$, so $log_(Delta - 1)(n \/ t^2) <= log_(Delta - 1) X + log_2 (3 \/ ln 2) <= (1 + log_2 (3 \/ ln 2)) log_(Delta - 1) X < 3.12 log_(Delta - 1) X$ (using $log_(Delta - 1) X >= 1$). Therefore $r = Omega(log_(Delta - 1)(n \/ t^2))$ and $log_(Delta - 1) X = Omega(log_(Delta - 1)(n \/ t^2))$, giving
$ Q = O((n ln(1\/delta)) / (t log_(Delta - 1)(n \/ t^2))). qed $

== Proof of Theorem 3(2): Quantum Multi-Stage Parallel BBHT98 + Steepest Descent

We now prove the quantum upper bound. We rely on the standard randomized Grover search lemma of Boyer, Brassard, Høyer, and Tapp \[5\] (BBHT98):

*Fact 1 (BBHT98 Randomized Grover Search with Symmetry \[5\]).*
_There exists an absolute constant $c_1 > 0$ (e.g., $c_1 = 1\/10$) such that for any Boolean predicate $M : V -> {0, 1}$ with $R := |M^(-1)(1)| in {1, dots, n}$ marked elements and any integer $s >= 1$, choosing $k in {0, 1, dots, s}$ uniformly at random and running $k$ Grover iterations on the uniform superposition over $V$ (using $2 k <= 2 s$ parallel oracle rounds: compute $f(u)$, compare, phase-flip, and uncompute $f(u)$) outputs a vertex $v in V$ that is marked with probability_
$ p(R, s) >= c_1 min(1, space (s^2 R) / n). $
_Moreover, because the Grover diffusion and phase-flip operators are invariant under all permutations of $M^(-1)(1)$, conditioned on $v in M^(-1)(1)$ the output vertex $v$ is uniformly distributed over $M^(-1)(1)$._

*Proof of Theorem 3(2).*
Fix the constant threshold $t_0 := 200$.
- *Small-round regime ($2 <= t < t_0$):* Simply execute the classical algorithm of Theorem 3(1) (viewing each classical query as a quantum query). Since $2 <= t < t_0 = O(1)$ and $t <= c_2 (n ln(1\/delta) \/ Delta)^(1\/3) <= (1\/6) sqrt((n ln(1\/delta)) \/ Delta)$ for sufficiently small $c_2 > 0$, Theorem 3(1) succeeds with probability at least $1 - delta$ using
  $ Q = O((n ln(1\/delta)) / (t log_(Delta - 1)(n \/ t^2))) = O((n ln(1\/delta)) / (t^2 log_(Delta - 1)(n \/ t^3))) $
  total queries (since $t = O(1)$ and $log_(Delta - 1)(n \/ t^2) >= log_(Delta - 1)(n \/ t^3)$).

- *Main regime ($t >= t_0 = 200$):* Assume without loss of generality that the claimed query bound is $< n$ (otherwise querying all $n$ vertices classically in 1 round finds the global minimum deterministically). Let $c_1 > 0$ be the constant from Fact 1, set $C_0 := 32 \/ c_1$, and choose a sufficiently large absolute constant $C_q > 0$ (specified below). Define the per-round query budget
  $ q := ceil(C_q (n ln(1\/delta)) / (t^3 log_(Delta - 1)(n \/ t^3))). $
  *Verifying lower bounds on $q$:* Set $u := n \/ t^3$ and $M_n := max(1, log_(Delta - 1)(log log n))$. By the upper bound on $t$ in Theorem 3(2),
  $ u >= u_min := (Delta (ln(1\/delta) + log log n) M_n) / (c_2^3 ln(1\/delta)). $
  For $c_2 <= 1\/2$, we have $u >= u_min >= Delta \/ c_2^3 >= 24 > e$. Since $u |-> u \/ log_(Delta - 1) u$ is increasing for $u >= e$, we have $u \/ log_(Delta - 1) u >= u_min \/ log_(Delta - 1) u_min$. Checking the two regimes:
  - If $ln(1\/delta) >= log log n$, then $u_min in [(Delta M_n) \/ c_2^3, (2 Delta M_n) \/ c_2^3]$, so $log_(Delta - 1) u_min = O(M_n)$ and $(u_min ln(1\/delta)) \/ log_(Delta - 1) u_min = Omega((Delta \/ c_2^3) (ln(1\/delta) + log log n))$.
  - If $ln(1\/delta) < log log n$, then (using $ln(1\/delta) > ln 2$) $u_min <= (2 Delta (log log n) M_n) \/ (c_2^3 ln 2)$, so $log_(Delta - 1) u_min <= log_(Delta - 1)(2 Delta \/ (c_2^3 ln 2)) + log_(Delta - 1)(log log n) + log_(Delta - 1) M_n = O(M_n)$, which again yields $(u_min ln(1\/delta)) \/ log_(Delta - 1) u_min = Omega((Delta \/ c_2^3) (ln(1\/delta) + log log n))$.

  Thus, choosing $c_2 > 0$ sufficiently small ensures simultaneously that:
  1. $q >= 3(Delta - 1)$, so $r := floor(log_(Delta - 1)(q \/ 3)) >= 1$; and
  2. $q >= (64 \/ c_1) (ln(4\/delta) + 2 ln(ceil(log_2 t) + 2))$, so the geometric base
     $ rho := sqrt((c_1 q) / (16 (ln(4\/delta) + 2 ln(ceil(log_2 t) + 2)))) $
     satisfies $rho >= 2$.

*Phase 1 (Deterministic Geometric-Schedule Multi-Stage Parallel BBHT98, $<= floor(t \/ 2)$ rounds):*
Define the *deterministic* schedule of Grover iteration caps $s_0, s_1, dots, s_m$ by $s_0 := 1$, $s_i := ceil(rho^i)$ for $i = 1, dots, m - 1$, and $s_m := floor(t \/ 20)$, where $m >= 1$ is the unique integer such that $ceil(rho^(m - 1)) < floor(t \/ 20) <= ceil(rho^m)$. Since $t >= 200$, $s_m >= 10$; since $rho >= 2$, $m <= ceil(log_2 (t \/ 20)) + 1 <= ceil(log_2 t) + 1$, and $s_i <= 2 rho s_(i - 1)$ for every $i in {1, dots, m}$.

Execute $m + 1$ stages, maintaining a best-so-far threshold vertex $v^*_i$ with value $theta_i := (f(v^*_i), v^*_i)$ and rank $R_i := "rank"(v^*_i)$:
- *Stage 0 (1 round):* Sample $q$ vertices i.i.d. uniformly from $V$, query them classically in 1 round, and let $v^*_0$ be the minimum.
- *Stage $i$ ($i = 1, dots, m$, using $2 s_i + 1$ rounds):* Run $q$ independent copies of BBHT98 (Fact 1) in parallel with iteration cap $s_i$ and marked predicate $M_i (u) := Ind[(f(u), u) < theta_(i-1)]$ (this uses at most $2 s_i$ parallel oracle rounds, padding shorter copies with identity operations). Measure the $q$ output vertices, query their $f$-values classically in 1 round, and let $v^*_i$ be the minimum among $v^*_(i-1)$ and the $q$ measured vertices (so $R_i <= R_(i-1)$ deterministically).

*Phase 1 round budget:* Because $rho >= 2$ and $s_i <= rho^i + 1$ for $i < m$, we have $sum_(i=1)^(m-1) s_i <= (rho \/ (rho - 1)) rho^(m-1) + (m - 1) <= 2 s_(m-1) + (m - 1) < 2 s_m + m$. Therefore the total number of rounds in Phase 1 is
$ 1 + sum_(i=1)^m (2 s_i + 1) = 1 + m + 2 sum_(i=1)^(m-1) s_i + 2 s_m <= 6 s_m + 3 m <= 0.3 t + 3 log_2 t + 3 <= floor(t / 2), $
where the last inequality holds for all $t >= 200$ (at $t = 200$, $60 + 3 log_2 200 + 3 approx 85.9 <= 100$, and $0.2 t - 3 log_2 t$ is strictly increasing for $t >= 22$).

*Phase 1 rank invariant:* Assign per-stage failure probabilities
$ delta_(m - k) := delta / (4 (k + 1)^2) quad (k = 0, 1, dots, m), $
so that $sum_(i=0)^m delta_i < (delta \/ 4) sum_(k=1)^infinity k^(-2) = (pi^2 \/ 24) delta < delta \/ 2$, the final stage has $delta_m = delta \/ 4$ (so $ln(1\/delta_m) = ln(4\/delta) = O(ln(1\/delta))$), and every stage satisfies $ln(1\/delta_i) = ln(4\/delta) + 2 ln(m - i + 1) <= ln(4\/delta) + 2 ln(ceil(log_2 t) + 2)$. Define the target rank thresholds
$ overline(R)_i := (C_0 n ln(1\/delta_i)) / (q s_i^2) wide (i = 0, 1, dots, m). $

We prove by induction on $i$ that $Pr[R_i <= overline(R)_i mid(|) R_(i-1) <= overline(R)_(i-1)] >= 1 - delta_i$ (with $Pr[R_0 <= overline(R)_0] >= 1 - delta_0$):
- *Base case ($i = 0$):* If $overline(R)_0 >= n$, then $R_0 < n <= overline(R)_0$ holds with probability 1. Otherwise, the probability that none of the $q$ uniform samples has rank $< overline(R)_0$ is at most $(1 - overline(R)_0 \/ n)^q <= exp(- q overline(R)_0 \/ n) = exp(- C_0 ln(1\/delta_0)) <= delta_0$.
- *Inductive step ($i >= 1$):* Condition on $R_(i-1) <= overline(R)_(i-1)$. If $R_(i-1) = 0$ or $R_(i-1) <= overline(R)_i$, then $R_i <= R_(i-1) <= overline(R)_i$ holds with probability 1. Assume $R_(i-1) > overline(R)_i > 0$. Let $H_i$ be the number of the $q$ independent BBHT98 copies in Stage $i$ that hit a marked vertex ($M_i (u) = 1$), so $mu_i := EE[H_i] = q dot p(R_(i-1), s_i) >= c_1 q min(1, s_i^2 R_(i-1) \/ n)$. We split into two cases:
  - *Case A ($mu_i < 8 ln(2\/delta_i)$):* Since $q >= (64 \/ c_1) ln(1\/delta_i)$ and $delta_i <= 1\/4$ implies $ln(2\/delta_i) <= 2 ln(1\/delta_i)$, we have $c_1 q >= 64 ln(1\/delta_i) > 8 ln(2\/delta_i) > mu_i$. This forces the minimum in Fact 1 to be achieved at the second branch, so $c_1 q s_i^2 R_(i-1) \/ n <= mu_i < 8 ln(2\/delta_i) <= 16 ln(1\/delta_i)$. Hence
    $ R_(i-1) < (16 n ln(1\/delta_i)) / (c_1 q s_i^2) < (C_0 n ln(1\/delta_i)) / (q s_i^2) = overline(R)_i, $
    giving $R_i <= R_(i-1) <= overline(R)_i$ with probability 1!
  - *Case B ($mu_i >= 8 ln(2\/delta_i)$):* By the multiplicative Chernoff bound, $Pr[H_i < mu_i \/ 2] <= exp(- mu_i \/ 8) <= delta_i \/ 2$. Conditioned on $H_i = h >= mu_i \/ 2$, by Grover symmetry (Fact 1) the $h$ hit vertices are i.i.d. uniform over the $R_(i-1)$ marked vertices. Hence the probability that none of them has rank $< overline(R)_i$ is at most
    $ (1 - (overline(R)_i) / (R_(i-1)))^h <= exp(- (mu_i overline(R)_i) / (2 R_(i-1))). $
    We lower-bound the exponent $(mu_i overline(R)_i) \/ (2 R_(i-1))$ in both branches of Fact 1:
    - *Subcase B1 ($s_i^2 R_(i-1) \/ n < 1$, so $mu_i >= c_1 q s_i^2 R_(i-1) \/ n$):* The factor $R_(i-1)$ cancels identically:
      $ (mu_i overline(R)_i) / (2 R_(i-1)) >= (c_1 q s_i^2) / (2 n) dot (C_0 n ln(1\/delta_i)) / (q s_i^2) = (c_1 C_0) / 2 ln(1\/delta_i) = 16 ln(1\/delta_i) >= ln(2\/delta_i). $
    - *Subcase B2 ($s_i^2 R_(i-1) \/ n >= 1$, so $mu_i >= c_1 q$):* Using the inductive hypothesis $R_(i-1) <= overline(R)_(i-1)$ and $s_i <= 2 rho s_(i-1)$, together with the definition of $rho$:
      $ (mu_i overline(R)_i) / (2 R_(i-1)) >= (c_1 q) / 2 dot (overline(R)_i) / (overline(R)_(i-1)) = (c_1 q) / 2 dot (ln(1\/delta_i)) / (ln(1\/delta_(i-1))) dot (s_(i-1)^2) / (s_i^2) >= (c_1 q) / (8 rho^2) dot (ln(1\/delta_i)) / (ln(1\/delta_(i-1))) \
        = 2 (ln(4\/delta) + 2 ln(ceil(log_2 t) + 2)) dot (ln(1\/delta_i)) / (ln(1\/delta_(i-1))) >= 2 ln(1\/delta_i) >= ln(2\/delta_i). $
    In both subcases, the conditional failure probability is at most $delta_i \/ 2$; by a union bound with Chernoff, $Pr[R_i > overline(R)_i mid(|) R_(i-1) <= overline(R)_(i-1)] <= delta_i$.

By a union bound over $i = 0, 1, dots, m$, Phase 1 ends with probability at least $1 - sum_(i=0)^m delta_i > 1 - delta \/ 2$ at a vertex $v^*_m$ of rank
$ R_m <= overline(R)_m = (C_0 n ln(4\/delta)) / (q s_m^2). $

*Phase 2 (Classical Parallel Steepest Descent, $ceil(t \/ 2)$ rounds):*
Starting from $v^*_m$, run $ceil(t \/ 2)$ rounds of classical parallel steepest descent, querying the closed ball $B_G (v, r)$ of radius $r = floor(log_(Delta - 1)(q \/ 3)) >= 1$ in each round (using $|B_G (v, r)| <= 3(Delta - 1)^r <= q$ queries per round). As in Theorem 3(1), if a certified local minimum is not found earlier, each round reduces the rank by at least $r$, so Phase 2 is guaranteed to find a local minimum provided $R_m < ceil(t \/ 2) r$.

Finally, check that $overline(R)_m < ceil(t \/ 2) r$ for sufficiently large $C_q$: since $s_m = floor(t \/ 20) >= t \/ 21$ (for $t >= 200$), $q = Omega((n ln(1\/delta)) \/ (t^3 log_(Delta - 1)(n \/ t^3)))$, and $q >= 3(Delta - 1)$ implies $r = Omega(log_(Delta - 1) q) = Omega(log_(Delta - 1)(n \/ t^3))$, we have
$ q dot r dot ceil(t / 2) dot s_m^2 = Omega(C_q dot (n ln(1\/delta)) / (t^3 log_(Delta - 1)(n \/ t^3)) dot log_(Delta - 1)(n \/ t^3) dot t^3) = Omega(C_q dot n ln(1\/delta)). $
Choosing $C_q$ sufficiently large guarantees $overline(R)_m = (C_0 n ln(4\/delta)) \/ (q s_m^2) < ceil(t \/ 2) r$. The algorithm uses at most $floor(t \/ 2) + ceil(t \/ 2) = t$ rounds, at most $q$ queries per round (hence $Q <= t q = O((n ln(1\/delta)) \/ (t^2 log_(Delta - 1)(n \/ t^3)))$ total quantum queries), and fails with probability $< delta \/ 2 < delta$. #qed

= Tight characterizations and subgraph monotonicity (Proofs of Corollary 4 and Proposition 5)

== Proof of Corollary 4 (Expanders and Hypercubes)

*Part 1 (Constant-degree expanders).*
Let $G$ be a $d$-regular $n$-vertex expander with $d = O(1)$ ($d >= 3$) and lazy spectral gap $gamma = Omega(1)$.
- *Lower bounds:* Theorems 1 and 2 immediately give $R_t (G) = Omega(n \/ (t log n))$ and $Q_t (G) = Omega(n \/ (t^2 log n))$ for all $t >= 1$.
- *Upper bounds:* Fix any $epsilon > 0$ and set $delta = 1\/3$.
  - For $2 <= t <= n^(1\/2 - epsilon)$, we have $n \/ t^2 >= n^(2 epsilon)$ and $t = o(sqrt(n \/ d))$, so Theorem 3(1) applies and gives $log_(d - 1)(n \/ t^2) >= 2 epsilon log_(d - 1) n = Omega_epsilon (log n)$, hence $R_t (G) = O(n \/ (t log n))$.
  - For $2 <= t <= n^(1\/3 - epsilon)$, we have $n \/ t^3 >= n^(3 epsilon)$ and $t = o((n \/ (d log n))^(1\/3))$, so Theorem 3(2) applies and gives $log_(d - 1)(n \/ t^3) >= 3 epsilon log_(d - 1) n = Omega_epsilon (log n)$, hence $Q_t (G) = O(n \/ (t^2 log n))$.
- *Necessity of $t >= 2$:* At $t = 1$, a 1-round algorithm must choose all queries non-adaptively; Brânzei–Panageas–Paparas \[1\] show $R_1 (G) = Omega(n)$ on every connected $n$-vertex graph, so $R_1 (G) = Theta(n) != Theta(n \/ log n)$.

*Part 2 (Boolean hypercube $Q_m$).*
For $Q_m$ ($n = 2^m$, $Delta = m = log_2 n$), the lazy simple random walk is a product of $m$ independent 2-state lazy walks (each flipping a coordinate with probability $1 \/ (2 m)$ per step). By standard Fourier / coupon-collector analysis \[10\], the $ell_infinity$-mixing time satisfies $tau_infinity (1) = Theta(m log m) = Theta(log n log log n)$, while $pi_max = 1\/n$.
- *Lower bounds (all $t >= 1$):* Theorems 1 and 2 yield
  $ R_t (Q_m) = Omega(n / (t log n log log n)), wide Q_t (Q_m) = Omega(n / (t^2 log n log log n)). $
- *Upper bounds:* Fix $epsilon > 0$ and $delta = 1\/3$. Since $Delta = log_2 n$, we have $log_(Delta - 1)(n^(Omega(1))) = Theta((log n) \/ (log log n))$.
  - For $2 <= t <= n^(1\/2 - epsilon)$, $t = o(sqrt(n \/ Delta))$, so Theorem 3(1) gives $R_t (Q_m) = O((n log log n) \/ (t log n))$.
  - For $2 <= t <= n^(1\/3 - epsilon)$, $t = o((n \/ (Delta log n))^(1\/3))$, so Theorem 3(2) gives $Q_t (Q_m) = O((n log log n) \/ (t^2 log n))$. #qed

== Proof of Proposition 5 (Black-Box Subgraph Monotonicity)

*Proof of Proposition 5.*
Let $H = (V(H), E(H))$ be a connected induced subgraph of a connected graph $G = (V(G), E(G))$. Fix the strictly increasing bijection $phi : RR -> (0, 1)$ defined by
$ phi(x) := 1 / 2 + 1 / pi arctan(x). $
Given black-box oracle access to any $f_H : V(H) -> RR$, define the extended function $f : V(G) -> (0, +infinity)$ by
$ f(u) := cases(phi(f_H (u)) & "if" u in V(H), 1 + dist_G (u, V(H)) & "if" u in V(G) without V(H).) $

We verify two properties:
1. *Exact preservation of local minima:*
   - For every $u in V(G) without V(H)$, we have $dist_G (u, V(H)) >= 1$ and $f(u) >= 2$. Since $G$ is connected, $u$ has a neighbor $u'$ with $dist_G (u', V(H)) = dist_G (u, V(H)) - 1$. If $u' in.not V(H)$, then $f(u') = f(u) - 1 < f(u)$; if $u' in V(H)$, then $f(u') = phi(f_H (u')) < 1 < 2 <= f(u)$. Hence no vertex outside $V(H)$ is a local minimum of $f$ on $G$.
   - For every $v in V(H)$, every neighbor $u in N_G (v) without V(H)$ has $f(u) = 2 > 1 > phi(f_H (v)) = f(v)$. Since $H$ is an *induced* subgraph of $G$, $N_G (v) inter V(H) = N_H (v)$. Because $phi$ is strictly increasing, $f(v) <= f(w) <=> f_H (v) <= f_H (w)$ for all $w in N_H (v)$. Thus $v in V(H)$ is a local minimum of $f$ on $G$ if and only if $v$ is a local minimum of $f_H$ on $H$.
2. *Zero-overhead coherent simulation:* Crucially, the definition of $f(u)$ for $u in.not V(H)$ depends *only* on the known graph $G$ and subgraph $H$—it does *not* depend on $f_H$ or on any unknown upper bound $max_(v in V(H)) f_H (v)$. Thus any classical query to $f(u)$ requires $1$ query to $f_H$ if $u in V(H)$ and $0$ queries if $u in.not V(H)$. Likewise, in the quantum model, a controlled oracle call $O_f$ can be implemented coherently in superposition using a single call to $O_(f_H)$ (controlled on the known membership indicator $Ind[u in V(H)]$, applying $phi$ reversibly on the answer register inside $V(H)$ and adding the precomputed constant $1 + dist_G (u, V(H))$ outside $V(H)$).

Consequently, any $t$-round classical (resp. quantum) algorithm solving local search on $G$ with $Q$ queries immediately yields a $t$-round classical (resp. quantum) algorithm solving local search on $H$ with at most $Q$ queries, proving $R_t (G) >= R_t (H)$ and $Q_t (G) >= Q_t (H)$. For any target separation number $s in [3, Theta(n)]$, embedding an $s$-vertex $3$-regular expander $H$ inside an $n$-vertex bounded-degree graph $G$ of separation number $Theta(s)$ (e.g., attaching a path of length $n - s$ to one vertex of $H$) yields $R_t (G) >= R_t (H) = Omega(s \/ (t log s))$ and $Q_t (G) >= Q_t (H) = Omega(s \/ (t^2 log s))$. #qed

= Computational verification and open problems

== Computational verification

The accompanying self-contained Python script `verify_local_search_rounds.py` independently verifies all structural lemmas, exact quantum hybrid inequalities, upper-bound schedules, and the coherent black-box monotonicity reduction across five test suites:

1. *Lemmas A and B (Unique Local Minimum & Prefix-Truncation Equivalence):* Verified exact uniqueness of $v_L$ and exact equality $f_W (u) = tilde(f)_j (u)$ for all $u in.not S_j$ across 400 lazy self-intersecting random walks (100 per graph) on the Petersen graph ($n = 10$), hypercube $Q_4$ ($n = 16$), a random $3$-regular graph ($n = 30$), and a non-regular graph ($n = 20$).
2. *Lemma C ($ell_infinity$-Mixing Monotonicity & Spectral Bound):* Verified exact monotonicity of $max_(u, v) P^k (u, v) \/ pi(v)$ and the spectral upper bound $tau_infinity (epsilon) <= max(1, ceil(ln(1 \/ (epsilon pi_min)) \/ gamma))$ (including the $epsilon pi_min > 1$ edge case) across 5 graphs: Petersen(10) ($gamma = 0.3333$, $tau_infinity (1) = 4 <= 7$), $Q_4$(16) ($gamma = 0.2500$, $6 <= 12$), Rand3Reg(50) ($gamma = 0.0498$, $33 <= 79$), Rand4Reg(60) ($gamma = 0.0928$, $22 <= 45$), and NonRegular(20) ($gamma = 0.1678$, $9 <= 21$).
3. *Theorem 2 (Exact Quantum State-Vector Verification):* Simulated an explicit $t = 2, q_1 = q_2 = 1$ quantum algorithm with Haar-random unitaries on $Q_3$ ($n = 8, r = 3, M = 14, D = 112$) across 400 walks; verified exact hybrid telescoping and trace-distance bounds on every single walk, with empirical $EE[|| ket(Psi_2^"real") - ket(Psi_2^"sim") ||_2] = 1.0570 <= 4.6904$ (theoretical upper bound) and $Pr_"sim" (v_L) = 0.1252 <= 2 pi_max = 0.2500$.
4. *Theorem 3 (Classical Warm-Start PSD & Quantum Phase 1 Geometric Schedule):* On Rand3Reg($n = 300, t = 4, delta = 0.05$), Warm-Start Parallel Steepest Descent with $r = 3, q_1 = 100, B_max (3) = 22$ ($Q = 166 < 300$) achieved $99\/100$ success on hard walk instances. Independently, across 36 configurations of $(t, delta, rho)$ with $t in {200, 500, 2000, 10000}$, $delta in {0.1, 0.01, 10^(-4)}$, and $rho in {2.0, 3.5, 10.0}$, verified the exact Phase 1 round budget $1 + sum_(i=1)^m (2 s_i + 1) <= floor(t \/ 2)$, union bound $sum_(i=0)^m delta_i < delta \/ 2$, schedule ratio $s_i <= 2 rho s_(i-1)$, and Subcase B2 Chernoff/symmetry exponent $>= ln(2 \/ delta_i)$.
5. *Proposition 5 (Coherent Black-Box Subgraph Monotonicity):* Verified exact equality of local minima sets across 50 random functions (mixing huge integer and floating-point values) on Petersen(10) embedded as an induced subgraph inside a 25-vertex graph using $phi(x) = 1\/2 + (1\/pi) arctan(x) in (0, 1)$ and $f(u) = 1 + dist_G (u, V(H))$ outside $H$.

== Open problems

1. *High-round regime on expanders ($t > n^(1\/2)$ classical, $t > n^(1\/3)$ quantum):* Our tight bounds hold up to $t <= n^(1\/2 - epsilon)$ classically (approaching Aldous's $Omega(sqrt(n))$ unbounded-round barrier) and up to $t <= n^(1\/3 - epsilon)$ quantumly (approaching the $O(n^(1\/3))$ unbounded-round upper bound \[3, 9\]). Determining whether $Q_t (G)$ transitions to $Theta(n^(1\/3))$ or $Theta(n^(1\/4))$ when $t = omega(n^(1\/3))$ on constant-degree expanders remains a major open problem (directly connected to the unbounded-round gap in \[3\]).
2. *Closing the $(log log n)^2$ gap on the Boolean hypercube $Q_m$:* On $Q_m$, Corollary 4(2) is tight up to $(log log n)^2$. Can the upper or lower bound be sharpened to eliminate the $log log n$ factors?
3. *Deterministic $t$-round local search on expanders:* Theorem 1 and Corollary 4 resolve *randomized* $t$-round local search on expanders. What is the exact *deterministic* $t$-round query complexity on $d$-regular expanders, where the upper bound of \[1\] scales as $O(t n^(1\/t) (n d)^(1 - 1\/t)) = O(t n)$?

#v(0.6em)
#heading(level: 1, numbering: none)[References]
#set par(hanging-indent: 1.5em, first-line-indent: 0em)
#set text(size: 8.8pt)

\[1\] S. Brânzei, I. Panageas, and D. Paparas. _The Query Complexity of Local Search in Rounds on General Graphs._ Preprint, arXiv:2601.13266, Jan. 2026.

\[2\] S. Brânzei and D. Recker. _Spectral Lower Bounds for Local Search._ Preprint, arXiv:2403.06248, Mar. 2024.

\[3\] S. Brânzei and D. Recker. _A Note on Quantum Lower Bounds for Local Search via Congestion and Expansion._ Preprint, arXiv:2412.13345, Dec. 2024.

\[4\] S. Brânzei and J. Li. _The Query Complexity of Local Search and Brouwer in Rounds._ In Proceedings of the 35th Annual Conference on Learning Theory (COLT), PMLR 178:5128–5145, 2022 (arXiv:2101.00061).

\[5\] M. Boyer, G. Brassard, P. Høyer, and A. Tapp. _Tight bounds on quantum searching._ Fortschritte der Physik, 46(4–5):493–505, 1998.

\[6\] C. Dürr and P. Høyer. _A quantum algorithm for finding the minimum._ Preprint, arXiv:quant-ph/9607014, 1996.

\[7\] C. Zalka. _Grover's quantum searching algorithm is optimal._ Physical Review A, 60(4):2746–2751, 1999.

\[8\] D. Aldous. _Minimization algorithms and random walk on the $d$-cube._ The Annals of Probability, 11(2):403–413, 1983.

\[9\] S. Aaronson. _Lower bounds for local search by quantum arguments._ SIAM Journal on Computing, 35(4):804–824, 2006.

\[10\] D. A. Levin, Y. Peres, and E. L. Wilmer. _Markov Chains and Mixing Times._ 2nd edition, American Mathematical Society, 2017.

\[11\] A. C.-C. Yao. _Probabilistic computations: Toward a unified measure of complexity._ In Proceedings of the 18th Annual IEEE Symposium on Foundations of Computer Science (FOCS), pp. 222–227, 1977.
