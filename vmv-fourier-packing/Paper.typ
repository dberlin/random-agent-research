#let author = "Daniel Berlin"
#let title = "Log-Free Adaptive Query-with-Sketch Lower Bounds for Vector-Matrix-Vector via Fourier Packing"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.78in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let FF = $bb(F)$
#let RR = $bb(R)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let calQ = $cal(Q)$
#let calC = $cal(C)$
#let calV = $cal(V)$
#let QwS = $upright("QwS")$
#let VMV = $upright("VMV")$
#let wt = $op("wt")$
#let Vol = $op("Vol")$
#let rank = $op("rank")$
#let span = $op("span")$
#let unif = $op("Unif")$
#let poly = $op("poly")$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Log-Free Adaptive Query-with-Sketch Lower Bounds for \
    Vector-Matrix-Vector via Fourier Packing
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/vmv-fourier-packing")[github.com/dberlin/random-agent-research/vmv-fourier-packing]]
]

#v(0.45em)

*Abstract.* We prove unconditional, log-free lower bounds for $1$-bit Vector-Matrix-Vector multiplication over $FF_2$ ($VMV_m$: preprocess $M in FF_2^(m times m)$ and answer queries $(u, v) |-> u^top M v in FF_2$) in the *Query-with-Sketch* model $QwS(r, t)$ of Garg–He–Li–Papakonstantinou–Yang (`arXiv:2609.18024`), where an arbitrary (possibly non-linear) #box[$r$-bit] sketch of $M$ is read for free and the query algorithm makes at most $t$ adaptive bit-probes to $M$. Chakraborty–Kamma–Larsen (STOC 2018, Theorem 1.3) previously established adaptive arbitrary-sketch lower bounds $r dot t = Omega(m^3 \/ log m)$ for $m <= r <= m^2 \/ 4$ and $t = Omega(m^2 \/ log m)$ for $r < m$ (extending to $1\/64$ average error) for $FF_2$ $1$-bit $VMV_m$, while Ramamoorthy–Rashtchian (ITCS 2020) studied systematic linear rigidity bounds alongside a separate general high-error result.
Using a self-contained Fourier-packing argument on $FF_2^(m times m)$, we establish three main results with zero $log m$ losses and explicit finite-$m$ constants:
(1) *General Fourier-packing lower bound (Theorem 1) & explicit low-rank code (Lemma 2):* any $QwS(r, t)$ data structure with deterministic sketch and worst-case advantage $gamma in (0, 1\/2]$ over a linear query set $calQ subset.eq FF_2^N$ satisfies $r >= log_2 |calC| - 2 k log_2(1\/(2 gamma))$ for every code $calC subset.eq calQ^((k))$ of minimum Hamming distance $d_H (calC) > 2 k t$.
(2) *Sharp finite-$m$ deterministic-sketch bounds for $VMV_m$ (Theorem 3):* for all $m >= 8$, any zero-error adaptive $QwS(r, t)$ structure satisfies $r >= (1\/13) m^2$ for $0 <= t <= m\/25$, $r dot t >= (1\/450) m^3$ for $m\/25 < t <= m^2 \/ 100$, and $t > m^2 \/ 100$ whenever $r < floor(m\/2)$; with worst-case advantage $gamma >= 2^(-m\/8 - 1)$, the constants become $1\/32$, $7\/7200$, and $r < (7\/36) m$, respectively.
(3) *Fully randomized uniform average-case bound at exponentially small advantage (Theorem 4):* via a weighted $k$-th-moment Fourier-packing argument over $k$ i.i.d. random queries, for all $m >= 32$ and $0 <= t <= m^2 \/ 100$, any fully randomized $QwS(r, t)$ data structure (with randomized sketch and adaptive queries, even with shared randomness) achieving uniform average-case correlation $EE_(M, u, v, R)[T_(u, v, S(M, R))(M, R) (-1)^(u^top M v)] >= 2 gamma$ with $gamma >= 2^(-m\/8 - 1)$ satisfies $r >= 0.048 m dot min(m\/64, m^2 \/ (200 t))$ (interpreting $m^2 \/ (200 t) = +infinity$ at $t = 0$), i.e., $r = Omega(min(m^2, m^3 \/ t))$ across the full non-trivial range between the trivial endpoints $(r = m^2, t = 0)$ and $(r = 0, t = m^2)$.
Immediate corollaries give identical log-free bounds for *bipartite subset-pair edge parity* ($|E(S_u, S_v)| mod 2$) and systematic $w$-bit cell-probe data structures ($t = w dot t_"cell"$).

= Introduction, model, and main results

== The Query-with-Sketch model and $VMV_m$

We study static systematic data structures in the *Query-with-Sketch* model $QwS(r, t)$, formalized by Garg–He–Li–Papakonstantinou–Yang \[3\] as the strongest general framework for systematic data structures.

*Definition 1.1 ($QwS(r, t)$ Model).* Let $N >= 1$ and let $calQ subset.eq FF_2^N$ be a set of linear queries over $FF_2$. A $QwS(r, t)$ data structure for $(FF_2^N, calQ)$ consists of:
- a (possibly randomized) *sketch* $S : FF_2^N times {0, 1}^* -> {0, 1}^r$ mapping the input $x in FF_2^N$ (and randomness $R$) to an $r$-bit string $s = S(x, R)$, which may be an arbitrary non-linear function of $x$;
- for each query $q in calQ$ and sketch value $s in {0, 1}^r$, a (possibly randomized) adaptive decision tree $T_(q, s) (dot, R) : FF_2^N -> {-1, +1}$ of depth at most $t$ (making at most $t$ adaptive bit-probes to $x$) whose output represents $(-1)^(chevron.l q, x chevron.r)$.

The model is *deterministic-sketch* if $S(x)$ does not depend on $R$ (while $T_(q, s)$ may still be randomized), and *fully randomized* if both $S$ and $T_(q, s)$ may depend on randomness $R$ (possibly shared). Note that any systematic $w$-bit cell-probe data structure with $r$ bits of redundancy and $t_"cell"$ adaptive cell probes is simulated by a $QwS(r, w dot t_"cell")$ data structure.

Our primary target problem is *$1$-bit Vector-Matrix-Vector multiplication over $FF_2$* ($VMV_m$): the input is a matrix $M in FF_2^(m times m)$ ($N = m^2$ bits), and the query set is the set of rank-$<= 1$ matrices
$ calQ = {u v^top : u, v in FF_2^m} subset.eq FF_2^(m times m), $
so that $chevron.l u v^top, M chevron.r = u^top M v in FF_2$. Two trivial endpoints exist: storing the entire matrix in the sketch ($r = m^2, t = 0$), and reading the entire matrix at query time ($r = 0, t = m^2$). Throughout this paper we focus on the non-trivial regime $0 <= t <= m^2 \/ 100$.

Equivalently, viewing $M in FF_2^(m times m)$ as the biadjacency matrix of a bipartite graph $G = (L union.sq R, E)$ with $|L| = |R| = m$, each query $(u, v) in FF_2^m times FF_2^m$ specifies subsets $S_u subset.eq L$ and $S_v subset.eq R$, and $u^top M v = |E(S_u, S_v)| mod 2$ computes the *bipartite subset-pair edge parity*.

== Accurate positioning relative to prior art

It is important to calibrate our results accurately against the existing literature on systematic data structures for matrix-vector problems:
- *Chakraborty–Kamma–Larsen (STOC 2018 \[1\]).* Theorem 1.3 of \[1\] *already* proves adaptive arbitrary-sketch lower bounds for $FF_2$ $1$-bit $VMV_m$: specifically, $r dot t = Omega(m^3 \/ log m)$ for $m <= r <= m^2 \/ 4$ and $t = Omega(m^2 \/ log m)$ for $r < m$ (noting an extension to $1\/64$ average error). By contrast, their $Omega(m^2)$ reduction from Matrix-Vector to $VMV$ and their matching upper bound (Theorem 1.1 of \[1\]) apply to the *Boolean semiring* (OR-AND), not to $FF_2$.
- *Ramamoorthy–Rashtchian (ITCS 2020 \[2\]).* They establish an equivalence between systematic *linear* data structures and matrix rigidity, distinguishing systematic linear rigidity bounds from a separate general high-error lower bound for $1$-bit $VMV_m$.
- *Matrix rigidity.* Our lower bounds do *not* imply new matrix rigidity bounds: in the rigidity framework of \[2\], the linear operator must have $poly(m^2)$ rows (queries), whereas the $VMV_m$ query set $calQ$ has exponential size $|calQ| = (2^m - 1)^2 + 1 = Theta(2^(2 m)) >> poly(m^2)$.

*Contributions of this paper.* Relative to \[1, 2, 3\], our contributions are:
1. *Removing the $log m$ factor* in the adaptive arbitrary-sketch $FF_2$ $1$-bit $VMV_m$ lower bound across the full trade-off $r = Omega(min(m^2, m^3 \/ t))$ for $0 <= t <= m^2 \/ 100$, with zero logarithmic losses and explicit finite-$m$ constants.
2. *Exponentially small advantage in the fully randomized uniform average-case setting:* Theorem 4 handles advantage as small as $gamma >= 2^(-m\/8 - 1)$ over uniformly random independent $(M, u, v)$ with fully randomized sketch and adaptive queries, incurring zero amplification or $log m$ losses via a weighted $k$-th-moment Fourier-packing argument.
3. *Simplicity and explicit finite-$m$ constants:* a self-contained, elementary Fourier-packing proof in the $QwS(r, t)$ model \[3\] yielding explicit constants for all $m >= 8$ (deterministic sketch) and $m >= 32$ (fully randomized uniform average-case).

== Summary of main results

Table 1 summarizes the theorems and corollaries proved in this manuscript.

#block(breakable: false)[
#align(center)[
#set text(size: 8.2pt)
#set par(justify: false)
#table(
  columns: (0.85in, 2.05in, 2.35in, 1.25in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.6pt,
  [*Result*], [*Model & error regime*], [*Lower bound & explicit parameter range*], [*Core method*],
  [Theorem 1], [General $(FF_2^N, calQ)$, det. sketch, worst-case adv. $gamma in (0, 1\/2]$], [$r >= log_2 |calC| - 2 k log_2(1\/(2 gamma))$ for any $calC subset.eq calQ^((k))$ with $d_H (calC) > 2 k t$], [Disjoint Hamming-ball Parseval packing],
  [Theorem 3(1)], [$VMV_m$ ($m >= 8$), zero-error adaptive $QwS(r, t)$], [$r >= (1\/13) m^2$ ($0 <= t <= m\/25$); $r dot t >= (1\/450) m^3$ ($m\/25 < t <= m^2\/100$); $r < floor(m\/2) => t > m^2\/100$], [Theorem 1 + Lemma 2 low-rank code],
  [Theorem 3(2)], [$VMV_m$ ($m >= 8$), det. sketch, worst-case adv. $gamma >= 2^(-m\/8 - 1)$], [$r >= (1\/32) m^2$ ($0 <= t <= m\/25$); $r dot t >= (7\/7200) m^3$ ($m\/25 < t <= m^2\/100$); $r < (7\/36) m => t > m^2\/100$], [Theorem 1 + Lemma 2 low-rank code],
  [Theorem 4], [$VMV_m$ ($m >= 32$), *fully randomized*, uniform avg-case adv. $gamma >= 2^(-m\/8 - 1)$], [$r >= 0.048 m dot min(m\/64, m^2\/(200 t))$ for $0 <= t <= m^2\/100$ ($t = 0 => r >= 0.00075 m^2$; $r < 0.048 m => t > m^2\/100$)], [Weighted $k$-th-moment Fourier packing],
  [Corollary 5], [Systematic $w$-bit cell-probe & bipartite subset-pair edge parity], [Theorems 3–4 verbatim with $t = w dot t_"cell"$; $r = Omega(min(m^2, m^3\/(w t_"cell")))$ for $0 <= t_"cell" <= m^2\/(100 w)$], [Bit-probe simulation & biadjacency view],
)
#v(0.15em)
#text(size: 8.2pt)[*Table 1:* Summary of main results ($t = 0, r = m^2$ and $r = 0, t = m^2$ are trivial endpoints).]
]
]

*Fourier notation.* All Fourier transforms are over $FF_2^N$ (with $N = m^2$ for $VMV_m$): for $h : FF_2^N -> RR$ and $beta in FF_2^N$,
$ hat(h)(beta) := EE_(x tilde unif(FF_2^N)) [h(x) (-1)^(chevron.l beta, x chevron.r)], quad sum_(beta in FF_2^N) hat(h)(beta)^2 = EE_(x tilde unif(FF_2^N)) [h(x)^2]. $
For $alpha in FF_2^N$, let $|alpha| = wt(alpha)$ denote its Hamming weight, and for $A, B in FF_2^N$, let $d_H (A, B) := wt(A plus.o B)$ denote their Hamming distance. For $k >= 1$, write $calQ^((k)) := {q_1 plus.o dots plus.o q_k : q_1, dots, q_k in calQ}$. The binary entropy function is $h_2 (delta) := -delta log_2 delta - (1 - delta) log_2 (1 - delta)$ for $delta in (0, 1)$, and for $q >= 2$, $h_q (delta) := delta log_q (q - 1) + h_2 (delta) \/ log_2 q$.

= General Fourier-packing lower bound and low-rank code

== General Fourier-packing lower bound

*Theorem 1 (Fourier-Packing Lower Bound for $QwS(r, t)$).* _Let $calQ subset.eq FF_2^N$, $k >= 1$, $t >= 0$, and let $calC subset.eq calQ^((k))$ be any code with minimum Hamming distance $d_H (calC) > 2 k t$. If a $QwS(r, t)$ data structure with deterministic sketch $S : FF_2^N -> {0, 1}^r$ and (possibly randomized) adaptive queries $T_(q, s)$ satisfies_
$ PP_(R_"query") [T_(q, S(x)) (x) = (-1)^(chevron.l q, x chevron.r)] >= 1 / 2 + gamma $
_for all $x in FF_2^N$ and all $q in calQ$ (with $gamma in (0, 1\/2]$), then_
$ r >= log_2 |calC| - 2 k log_2 (1 / (2 gamma)). $

*Proof.* Pick $s^* in {0, 1}^r$ maximizing the fiber size $|A|$, where $A := S^(-1)(s^*) subset.eq FF_2^N$. Let $g := bold(1)_A$ and $mu := |A| \/ 2^N = EE_x [g(x)] >= 2^(-r)$. By Parseval's identity, $sum_(beta in FF_2^N) hat(g)(beta)^2 = EE_x [g(x)^2] = mu$.

For each $q in calQ$, define $f_q (x) := EE_(R_"query") [T_(q, s^*) (x)] in [-1, 1]$. Because $T_(q, s^*)$ is a distribution over adaptive decision trees of depth at most $t$, $f_q$ is a convex combination of real multilinear polynomials of degree at most $t$ on $FF_2^N$, so $deg(f_q) <= t$. By hypothesis, for every $x in A$,
$ f_q (x) (-1)^(chevron.l q, x chevron.r) = 2 PP_(R_"query") [T_(q, s^*) (x) = (-1)^(chevron.l q, x chevron.r)] - 1 >= 2 gamma > 0. $
Now fix any codeword $Q = q_1 plus.o dots plus.o q_k in calC$ and define $f_Q (x) := product_(j=1)^k f_(q_j) (x)$. Then:
1. $f_Q (x) in [-1, 1]$ for all $x in FF_2^N$, so $sum_alpha hat(f)_Q (alpha)^2 = EE_x [f_Q (x)^2] <= 1$;
2. $deg(f_Q) <= sum_(j=1)^k deg(f_(q_j)) <= k t$, so $hat(f)_Q (alpha) = 0$ whenever $|alpha| > k t$;
3. for every $x in A$, since each factor is strictly positive and at least $2 gamma$,
   $ f_Q (x) (-1)^(chevron.l Q, x chevron.r) = product_(j=1)^k (f_(q_j)(x) (-1)^(chevron.l q_j, x chevron.r)) >= (2 gamma)^k. $

Taking the expectation over $x tilde unif(FF_2^N)$ and expanding $f_Q (x) = sum_(|alpha| <= k t) hat(f)_Q (alpha) (-1)^(chevron.l alpha, x chevron.r)$ gives
$ (2 gamma)^k mu <= EE_x [g(x) f_Q (x) (-1)^(chevron.l Q, x chevron.r)] = sum_(|alpha| <= k t) hat(f)_Q (alpha) hat(g)(Q plus.o alpha). $
By Cauchy–Schwarz and $sum_(|alpha| <= k t) hat(f)_Q (alpha)^2 <= 1$,
$ (2 gamma)^(2 k) mu^2 <= sum_(|alpha| <= k t) hat(g)(Q plus.o alpha)^2. $
Because $d_H (calC) > 2 k t$, the Hamming balls $B(Q, k t) := {Q plus.o alpha : |alpha| <= k t}$ for $Q in calC$ are pairwise disjoint. Summing over all $Q in calC$ yields
$ |calC| (2 gamma)^(2 k) mu^2 <= sum_(Q in calC) sum_(|alpha| <= k t) hat(g)(Q plus.o alpha)^2 <= sum_(beta in FF_2^N) hat(g)(beta)^2 = mu. $
Dividing by $mu > 0$ gives $2^(-r) <= mu <= |calC|^(-1) (2 gamma)^(-2 k)$, i.e., $r >= log_2 |calC| - 2 k log_2(1\/(2 gamma))$. #h(1fr) $square$

== Explicit finite-$m$ low-rank code in $FF_2^(m times m)$

For $VMV_m$, we have $calQ = {u v^top : u, v in FF_2^m}$ and therefore $calQ^((k)) = {Q in FF_2^(m times m) : rank_(FF_2)(Q) <= k}$.

*Lemma 2 (Low-Rank Code with Quadratic Minimum Distance).* _For every integer $m >= 4$ and every integer $1 <= k <= floor(m\/4)$, there exists a linear subspace $calC subset.eq FF_2^(m times m)$ such that:_
1. _every $Q in calC$ satisfies $rank_(FF_2)(Q) <= k$;_
2. _$|calC| = 2^(k floor(m\/2))$;_
3. _$d_H (calC) >= (floor(m\/5) + 1)(floor(m\/10) + 1) > m^2 \/ 50$._

*Proof.* We use the exact finite-$m$ Chernoff volume bound: for any integer $q >= 2$, $delta in (0, 1 - 1\/q]$, and $rho = floor(delta m)$, setting $theta := delta \/ ((1 - delta)(q - 1)) in (0, 1]$ yields
$ Vol_q (m, rho) := sum_(j=0)^rho binom(m, j) (q - 1)^j <= theta^(-rho) (1 + theta(q - 1))^m <= theta^(-delta m) (1 + theta(q - 1))^m = q^(m h_q (delta)). $
For a uniformly random $G in FF_q^(m times K)$ and any fixed $x in FF_q^K without {0}$, $G x$ is uniform on $FF_q^m$, so $PP[wt_q (G x) <= rho] = Vol_q (m, rho) \/ q^m$. By a union bound over $x in FF_q^K without {0}$, a linear map $G$ of full column rank $K$ with minimum distance $>= rho + 1$ exists whenever $(q^K - 1) Vol_q (m, rho) < q^m$, which is implied by $K\/m + h_q (delta) <= 1$.

1. *Left factor $U in FF_2^(m times k)$:* Take $q = 2$, $delta_1 = 1\/5$, and $K = k <= floor(m\/4)$. Since $h_2 (1\/5) = 0.7219 dots < 3\/4$, we have $k\/m + h_2 (1\/5) < 1\/4 + 3\/4 = 1$. Hence there exists $U in FF_2^(m times k)$ of rank $k$ with $wt_2 (U c) >= floor(m\/5) + 1$ for all $c in FF_2^k without {0}$.
2. *Right factor $calV subset.eq (FF_(2^k))^m tilde.equiv FF_2^(k times m)$:* Take $q = 2^k >= 2$, $delta_2 = 1\/10$, and $K = floor(m\/2)$. For $k = 1$, $h_2 (1\/10) = 0.4689 dots < 1\/2$; for $k >= 2$, $h_(2^k) (1\/10) < 0.1 + h_2 (1\/10)\/2 < 0.335 < 1\/2$. Thus $K\/m + h_q (1\/10) < 1\/2 + 1\/2 = 1$, so there exists a linear code $calV subset.eq (FF_(2^k))^m$ of size $|calV| = (2^k)^(floor(m\/2)) = 2^(k floor(m\/2))$ in which every $V in calV without {0}$ has at least $floor(m\/10) + 1$ nonzero columns in $FF_2^k$.
3. *Product code $calC := {U V : V in calV} subset.eq FF_2^(m times m)$:* Every $Q = U V in calC$ has $rank_(FF_2)(Q) <= k$. Because $U$ is injective, $|calC| = |calV| = 2^(k floor(m\/2))$. Since $calC$ is linear, any distinct $U V_1, U V_2 in calC$ satisfy $V_1 - V_2 in calV without {0}$, which has at least $floor(m\/10) + 1$ nonzero columns, each mapped by $U$ to a column of Hamming weight at least $floor(m\/5) + 1$. Thus $d_H (calC) >= (floor(m\/5) + 1)(floor(m\/10) + 1) > m^2 \/ 50$. #h(1fr) $square$

= Sharp finite-$m$ deterministic-sketch bounds for $VMV_m$

Combining Theorem 1 and Lemma 2 gives explicit, log-free lower bounds for all $m >= 8$ with sharp constants.

*Theorem 3 (Deterministic-Sketch $QwS(r, t)$ Lower Bounds for $VMV_m$).* _Let $m >= 8$, and consider $VMV_m$ over $FF_2$._
1. *(Zero-Error Adaptive $QwS(r, t)$):* _Any zero-error $QwS(r, t)$ data structure for $VMV_m$ satisfies:_
   - _if $0 <= t <= m\/25$, then $r >= (1\/13) m^2$;_
   - _if $m\/25 < t <= m^2 \/ 100$, then $r dot t >= (1\/450) m^3$;_
   - _in particular, if $r < floor(m\/2)$, then $t > m^2 \/ 100$._
2. *(Exponentially High-Error Adaptive $QwS(r, t)$):* _Any $QwS(r, t)$ data structure with deterministic sketch $S$ and randomized adaptive query achieving worst-case advantage $gamma >= 2^(-m\/8 - 1)$ over random guessing satisfies:_
   - _if $0 <= t <= m\/25$, then $r >= (1\/32) m^2$;_
   - _if $m\/25 < t <= m^2 \/ 100$, then $r dot t >= (7\/7200) m^3$;_
   - _in particular, if $r < (7\/36) m$, then $t > m^2 \/ 100$._

*Proof.* For any $0 <= t <= m^2 \/ 100$, set $k := min(floor(m\/4), floor(m^2 \/ (100 t))) >= 1$ (interpreting $floor(m^2 \/ (100 t)) = +infinity$ at $t = 0$, so $k = floor(m\/4)$). By Lemma 2, there exists $calC subset.eq calQ^((k))$ with $|calC| = 2^(k floor(m\/2))$ and $d_H (calC) > m^2 \/ 50 >= 2 k t$. Theorem 1 yields
$ r >= k (floor(m / 2) - 2 log_2 (1 / (2 gamma))). $
In Part 1 ($gamma = 1\/2$), $2 log_2(1\/(2 gamma)) = 0$; in Part 2 ($gamma >= 2^(-m\/8 - 1)$), $2 log_2(1\/(2 gamma)) <= m\/4$.
- *Case A ($0 <= t <= m\/25$):* Here $m^2 \/ (100 t) >= m\/4$, so $k = floor(m\/4)$. For all $m >= 8$, direct verification for $8 <= m <= 11$ and $floor(m\/4) >= (m - 3)\/4$, $floor(m\/2) >= (m - 1)\/2$ for $m >= 12$ give $floor(m\/4) floor(m\/2) >= m^2 \/ 13$ (Part 1) and $floor(m\/4)(floor(m\/2) - m\/4) >= m^2 \/ 32$ (Part 2).
- *Case B ($m\/25 < t <= m^2 \/ 100$):* Here $k = floor(m^2 \/ (100 t)) >= m^2 \/ (200 t)$ (since $floor(x) >= x\/2$ for all $x >= 1$). For all $m >= 8$, we have $floor(m\/2) >= (4\/9) m$ and $floor(m\/2) - m\/4 >= (7\/36) m$ (attained at $m = 9$). Multiplying by $k >= m^2 \/ (200 t)$ gives $r dot t >= (4\/1800) m^3 = (1\/450) m^3$ (Part 1) and $r dot t >= (7\/7200) m^3$ (Part 2).
- *Low-redundancy endpoint:* If $t <= m^2 \/ 100$, then $k >= 1$, forcing $r >= floor(m\/2)$ (Part 1) and $r >= floor(m\/2) - m\/4 >= (7\/36) m$ (Part 2); contrapositively, smaller $r$ forces $t > m^2 \/ 100$. #h(1fr) $square$

= Fully randomized uniform average-case lower bound

We now remove both the deterministic-sketch restriction and the worst-case requirement simultaneously, handling exponentially small average-case advantage $gamma >= 2^(-m\/8 - 1)$ over uniformly random independent $(M, u, v)$ with zero $log m$ or amplification losses.

*Theorem 4 (Fully Randomized Uniform Average-Case $QwS(r, t)$ Bound for $VMV_m$).* _Let $m >= 32$ and $0 <= t <= m^2 \/ 100$. Suppose a fully randomized $QwS(r, t)$ data structure (with possibly randomized sketch $S(M, R)$ and randomized adaptive query trees $T_(u, v, s)(M, R) in {-1, +1}$, even with shared randomness $R$) achieves uniform average-case correlation_
$ EE_(M, u, v, R) [T_(u, v, S(M, R)) (M, R) (-1)^(u^top M v)] >= 2 gamma $
_for independent $M tilde unif(FF_2^(m times m))$ and $u, v tilde unif(FF_2^m)$, where $gamma >= 2^(-m\/8 - 1)$. Then_
$ r >= 0.048 m dot min(m / 64, m^2 / (200 t)) $
_(interpreting $m^2 \/ (200 t) = +infinity$ at $t = 0$). Explicitly:_
- _if $0 <= t <= (8\/25) m$, then $r >= (0.048 \/ 64) m^2 = 0.00075 m^2$;_
- _if $(8\/25) m < t <= m^2 \/ 100$, then $r dot t >= (0.048 \/ 200) m^3 = 0.00024 m^3$;_
- _in particular, if $r < 0.048 m$, then $t > m^2 \/ 100$._

*Proof.* We proceed in four self-contained steps.

*Step 1 (Fixing coins and choosing a power-of-two moment $k$).* By averaging over $R$, fix a realization of the randomness so that $S : FF_2^(m times m) -> {0, 1}^r$ and $T_(u, v, s) : FF_2^(m times m) -> {-1, +1}$ (each a depth-$<= t$ adaptive decision tree) are deterministic and satisfy
$ EE_(M, u, v) [T_(u, v, S(M)) (M) (-1)^(u^top M v)] >= 2 gamma. $
For each $M in FF_2^(m times m)$, define the per-matrix average correlation
$ c(M) := EE_(u, v) [T_(u, v, S(M)) (M) (-1)^(u^top M v)] in [-1, 1], $
so $EE_M [c(M)] >= 2 gamma > 0$.

Set $K_"max" := min(m\/32, m^2 \/ (100 t))$ (with $m^2 \/ (100 t) = +infinity$ when $t = 0$). Because $m >= 32$ and $t <= m^2 \/ 100$, we have $K_"max" >= 1$. Let $k$ be the largest power of $2$ satisfying $k <= K_"max"$. Then:
- $k in {1, 2, 4, dots}$, so either $k = 1$ or $k$ is an even integer;
- $k > K_"max" \/ 2 = min(m\/64, m^2 \/ (200 t))$, $k <= m\/32$, and $k t <= m^2 \/ 100$.

If $k = 1$, then $EE_M [c(M)^k] = EE_M [c(M)] >= 2 gamma = (2 gamma)^k$. If $k >= 2$, then $k$ is even, so $z |-> z^k$ is convex on $RR$, and Jensen's inequality gives $EE_M [c(M)^k] >= (EE_M [c(M)])^k >= (2 gamma)^k$. Thus $EE_M [c(M)^k] >= (2 gamma)^k$ in all cases.

*Step 2 (Weighted $k$-th-moment Fourier packing).* Draw $k$ i.i.d. uniform queries $(u_1, v_1), dots, (u_k, v_k) tilde unif(FF_2^m times FF_2^m)$, and form the random matrices $U = [u_1 mid(|) dots mid(|) u_k] in FF_2^(m times k)$ and $V = [v_1 mid(|) dots mid(|) v_k] in FF_2^(m times k)$, so that
$ Q := sum_(j=1)^k u_j v_j^top = U V^top in FF_2^(m times m). $
For each sketch value $s in {0, 1}^r$, let $g_s := bold(1)_(S^(-1)(s))$ and $mu_s := EE_M [g_s (M)]$ (so $sum_s mu_s = 1$), and define $f_(U, V, s)(M) := product_(j=1)^k T_(u_j, v_j, s)(M) in {-1, +1}$. Since each $T_(u_j, v_j, s)$ has degree at most $t$, we have $deg(f_(U, V, s)) <= k t$ and $sum_alpha hat(f)_(U, V, s)(alpha)^2 = EE_M [f_(U, V, s)(M)^2] = 1$. Expanding $c(M)^k$ over the $k$ i.i.d. queries and partitioning $M$ by $s = S(M)$ gives
$ (2 gamma)^k <= EE_M [c(M)^k] = EE_(U, V) [sum_(s in {0, 1}^r) EE_M [g_s (M) f_(U, V, s)(M) (-1)^(chevron.l U V^top, M chevron.r)]]. $
For each fixed $(U, V, s)$, Plancherel's identity and Cauchy–Schwarz (using $hat(f)_(U, V, s)(alpha) = 0$ for $|alpha| > k t$) yield
$ EE_M [g_s (M) f_(U, V, s)(M) (-1)^(chevron.l U V^top, M chevron.r)] = sum_(|alpha| <= k t) hat(f)_(U, V, s)(alpha) hat(g)_s (U V^top plus.o alpha) <= sqrt(sum_(|alpha| <= k t) hat(g)_s (U V^top plus.o alpha)^2). $
Applying Cauchy–Schwarz over all $2^r$ values of $s$ and the expectation over $(U, V)$:
$ (2 gamma)^(2 k) <= (sum_(s in {0, 1}^r) EE_(U, V) [sqrt(sum_(|alpha| <= k t) hat(g)_s (U V^top plus.o alpha)^2)])^2 <= 2^r sum_(s in {0, 1}^r) EE_(U, V) [sum_(|alpha| <= k t) hat(g)_s (U V^top plus.o alpha)^2]. $
Interchanging expectation over $(U, V)$ with the sum over $A := U V^top plus.o alpha in FF_2^(m times m)$ and using Parseval ($sum_s sum_A hat(g)_s (A)^2 = sum_s mu_s = 1$), we obtain
$ (2 gamma)^(2 k) <= 2^r sum_(s in {0, 1}^r) sum_(A in FF_2^(m times m)) hat(g)_s (A)^2 PP_(U, V) [d_H (U V^top, A) <= k t] <= 2^r sup_(A in FF_2^(m times m)) PP_(U, V) [d_H (U V^top, A) <= k t]. $

*Step 3 (Anti-concentration of $U V^top$ around an arbitrary matrix $A$).* Fix any $A in FF_2^(m times m)$ with columns $a_1, dots, a_m in FF_2^m$. The columns of $U V^top$ are $U w_1, dots, U w_m$, where $w_1, dots, w_m in FF_2^k$ are the rows of $V$ (i.i.d. uniform on $FF_2^k$, independent of $U$).

Whenever $d_H (U V^top, A) <= k t <= m^2 \/ 100$, strictly fewer than $(m^2 \/ 100) \/ (0.08 m) = m\/8$ columns $i in [m]$ can satisfy $d_H (U w_i, a_i) > 0.08 m$; in particular, at least $ceil(7 m \/ 8) >= 0.875 m$ columns satisfy $d_H (U w_i, a_i) <= 0.08 m$.

Define the set of low-weight preimages in $FF_2^k$ under $U$ and the dimension of its span:
$ G(U) := {z in FF_2^k : wt(U z) <= 0.16 m}, quad j(U) := dim span(G(U)) in {0, 1, dots, k}. $
We bound the distribution of $j(U)$ and the conditional ball probability given $U$ separately:
1. *Tail bound on $j(U)$:* If $j(U) >= a$ ($0 <= a <= k$), then $G(U)$ contains $a$ linearly independent vectors $z_1, dots, z_a in FF_2^k$ with $wt(U z_ell) <= 0.16 m$ for all $ell in [a]$. For any fixed linearly independent tuple $(z_1, dots, z_a)$, the vectors $U z_1, dots, U z_a in FF_2^m$ are i.i.d. uniform on $FF_2^m$, so the probability that all $a$ have weight $<= 0.16 m$ is at most $(Vol_2 (m, floor(0.16 m)) \/ 2^m)^a <= 2^(-(1 - h_2 (0.16)) m a)$. There are at most $(2^k)^a = 2^(k a)$ tuples $(z_1, dots, z_a)$. Since $k <= m\/32 = 0.03125 m$ and $h_2 (0.16) = 0.634309 dots < 0.63435$, we have $1 - h_2 (0.16) - k\/m >= 1 - 0.63435 - 0.03125 = 0.3344$, whence
   $ PP_U [j(U) = a] <= PP_U [j(U) >= a] <= 2^(k a - (1 - h_2 (0.16)) m a) <= 2^(-0.3344 m a). $
2. *Conditional bound given $U$ with $j(U) = j$:* Fix $U$ with $j(U) = j$ and any column $i in [m]$, and let $W_i := {w in FF_2^k : d_H (U w, a_i) <= 0.08 m}$. If $W_i != emptyset$, pick $w^* in W_i$; then for every $w in W_i$, the triangle inequality gives
   $ wt(U(w plus.o w^*)) = d_H (U w, U w^*) <= d_H (U w, a_i) + d_H (U w^*, a_i) <= 0.16 m, $
   so $w plus.o w^* in G(U) subset.eq span(G(U))$. Thus $W_i subset.eq w^* + span(G(U))$, giving $|W_i| <= 2^j$ and $PP_(w_i) [d_H (U w_i, a_i) <= 0.08 m] <= 2^(j - k)$ (which also holds trivially when $W_i = emptyset$). By independence of $w_1, dots, w_m$, for any fixed subset $I subset.eq [m]$ of size $|I| = ceil(7 m \/ 8) >= 0.875 m$, the probability that $d_H (U w_i, a_i) <= 0.08 m$ for all $i in I$ is at most $2^(-0.875 m (k - j))$. Summing over all $binom(m, floor(m\/8)) <= Vol_2 (m, floor(m\/8)) <= 2^(h_2 (1\/8) m) <= 2^(0.5436 m)$ choices of $I$ (as $h_2 (1\/8) = 0.543564 dots < 0.5436$) yields
   $ PP_V [d_H (U V^top, A) <= k t mid(|) U] <= min(1, 2^(0.5436 m - 0.875 m (k - j))). $

Combining (1) and (2) over $j = 0, 1, dots, k$:
$ PP_(U, V) [d_H (U V^top, A) <= k t] <= sum_(j=0)^k 2^(-0.3344 m j) min(1, 2^(0.5436 m - 0.875 m (k - j))). $
For $j = k$, the term is $2^(-0.3344 m k) <= 2^(-0.33 m k)$. For every $0 <= j <= k - 1$, we have $k - j >= 1$ and hence $0.5436 - 0.875(k - j) <= -(0.875 - 0.5436)(k - j) = -0.3314(k - j)$, so the $j$-th term is at most $2^(-0.3344 m j - 0.3314 m (k - j)) <= 2^(-0.3314 m k) < 2^(-0.33 m k)$. Therefore,
$ sup_(A in FF_2^(m times m)) PP_(U, V) [d_H (U V^top, A) <= k t] <= (k + 1) dot 2^(-0.33 m k). $

*Step 4 (Concluding the bound on $r$).* Substituting Step 3 and $2 gamma >= 2^(-m\/8)$ (so $(2 gamma)^(2 k) >= 2^(-0.25 m k)$) into Step 2 gives
$ 2^(-0.25 m k) <= 2^r (k + 1) dot 2^(-0.33 m k) ==> r >= 0.08 m k - log_2 (k + 1). $
Since $(log_2 (k + 1)) \/ k <= 1$ for every integer $k >= 1$ and $0.032 m >= 0.032 dot 32 = 1.024 > 1$ for all $m >= 32$, we have $log_2 (k + 1) <= 0.032 m k$ and therefore
$ r >= (0.08 - 0.032) m k = 0.048 m k. $
In particular, since $k >= 1$, we immediately have $r >= 0.048 m$ whenever $t <= m^2 \/ 100$ (so $r < 0.048 m => t > m^2 \/ 100$), and substituting $k > min(m\/64, m^2 \/ (200 t))$ yields $r >= 0.048 m dot min(m\/64, m^2 \/ (200 t))$. #h(1fr) $square$

= Corollaries: systematic cell-probe and bipartite edge parity

*Corollary 5 (Systematic $w$-Bit Cell-Probe and Bipartite Subset-Pair Edge Parity).*
1. *(Systematic $w$-bit cell-probe):* _Since any systematic $w$-bit cell-probe data structure with $r$ bits of redundancy and $t_"cell"$ adaptive cell probes is simulated by a $QwS(r, w dot t_"cell")$ data structure, Theorems 3 and 4 hold verbatim upon substituting $t = w dot t_"cell"$. In particular, for all $m >= 32$ and $0 <= t_"cell" <= m^2 \/ (100 w)$, any fully randomized systematic $w$-bit cell-probe data structure for $VMV_m$ achieving uniform average-case advantage $gamma >= 2^(-m\/8 - 1)$ satisfies_
   $ r >= 0.048 m dot min(m / 64, m^2 / (200 w t_"cell")), $
   _with sharper deterministic-sketch constants ($1\/13$, $1\/450$ for zero-error; $1\/32$, $7\/7200$ for worst-case advantage $gamma >= 2^(-m\/8 - 1)$) for all $m >= 8$._
2. *(Bipartite subset-pair edge parity):* _Identifying $M in FF_2^(m times m)$ with the biadjacency matrix of a bipartite graph on $L union.sq R$ ($|L| = |R| = m$), each query $(u, v) in FF_2^m times FF_2^m$ computes the bipartite subset-pair edge parity $|E(S_u, S_v)| mod 2 = u^top M v$. Consequently, Theorems 3 and 4 and Part 1 above hold verbatim for systematic bipartite subset-pair edge parity queries._

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] D. Chakraborty, L. Kamma, and K. G. Larsen. _Tight cell probe bounds for succinct Boolean matrix-vector multiplication._ Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC), 2018, pp. 1297–1306 (`arXiv:1711.04467`). \
\[2\] S. Ramamoorthy and C. Rashtchian. _Equivalence of systematic linear data structures and matrix rigidity._ Proceedings of the 11th Innovations in Theoretical Computer Science Conference (ITCS), 2020, pp. 35:1–35:20 (`arXiv:1910.11921`). \
\[3\] S. Garg, S. He, Y. Li, P. A. Papakonstantinou, and X. Yang. _Systematic Data Structure Lower Bounds via the Query-with-Sketch Model._ `arXiv:2609.18024`, 2026.
