#let author = "Daniel Berlin"
#let title = "Tight and Near-Tight Deterministic Streaming Lower Bounds for Approximate Maximum Clique and Maximum Independent Set"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.85in, y: 0.68in), numbering: "1")
#set text(size: 9.8pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.49em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let FF = $bb(F)$
#let calP = $cal(P)$
#let calF = $cal(F)$
#let calC = $cal(C)$
#let calA = $cal(A)$
#let bfA = $bold(A)$
#let OPT = $op("OPT")$
#let delv = $mono("delete")$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Tight and Near-Tight Deterministic Streaming Lower Bounds for \
    Approximate Maximum Clique and Maximum Independent Set
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/streaming-clique-is")[github.com/dberlin/random-agent-research/streaming-clique-is]]
]

#v(0.45em)

*Abstract.* We establish unconditional, elementary two-party one-way communication and one-pass deterministic streaming space lower bounds for $beta$-approximating Maximum Clique and Maximum Independent Set (Max IS) on $n$-vertex graphs, sharpening the recent $Omega(n^2 \/ (beta log n))$ lower bound of Diddapur (`arXiv:2609.18635`, September 2026; valid for $beta <= sqrt(n) \/ (36 log n)$) toward the folklore deterministic $O(n^2 \/ beta)$ upper bound. We separate three computational tasks—deterministic *search*, deterministic *approximate value estimation* (one-sided and two-sided), and deterministic *promise gap-decision*—across three distinct streaming models, each admitting the same folklore $O(n^2 \/ beta)$ upper bound.
(1) *Strict simple-graph insertion-only streaming (Theorem 1):* When Alice and Bob receive disjoint edge sets ($E_A inter E_B = emptyset$, zero duplicate edges, zero deletions), combining an affine-line packing over $FF_q^2$ with a blow-up of a Ramsey graph yields a deterministic space lower bound of $Omega(n^2 \/ (beta log(2 beta)))$ for both Max Clique and Max IS—for search ($> n^2 \/ (576 beta log_2(32 beta))$), promise gap-decision, and one-sided $beta$-estimation ($> n^2 \/ (985 beta log_2(32 beta))$ via an elementary polynomial-method intersecting-family bound)—whenever $n >= 32 k^2$ with $k = ceil(8 beta log_2(32 beta))$. This leaves only a $log(2 beta)$ gap to the folklore upper bound: for constant $beta >= 1$ it is *tight* $Omega(n^2)$, and for all $beta = n^(o(1))$ it improves Diddapur's space bound by $Theta(log n \/ log(2 beta)) = omega(1)$ while matching the $Theta(sqrt(n) \/ log n)$ $beta$-range up to a constant.
(2) *Exact tight $Omega(n^2 \/ beta)$ bounds in edge-union and vertex-deletion models (Theorem 2):* Removing the Ramsey blow-up yields exact tight $Omega(n^2 \/ beta)$ deterministic lower bounds (search $> n^2 \/ (128 beta)$, gap-decision and one-sided $beta$-estimation $> n^2 \/ (219 beta)$) for all real $1 <= beta < floor(sqrt(n) \/ (4 sqrt(2)))$ (in particular, all $1 <= beta <= sqrt(n) \/ (4 sqrt(2)) - 1$) in the insertion-only *edge-union* streaming model ($G = (V, E_A union E_B)$, duplicate edges permitted) for Max IS, and in the *vertex-deletion dynamic* streaming model ($G = G_A [S]$, where each $delv(v)$ removes $v$ and all incident edges) for both Max Clique and Max IS—eliminating the $log n$ factor in *both* space and $beta$-range. All bounds are strictly deterministic; randomized algorithms beat them at $tilde(Theta)(n^2 \/ beta^2)$ (Halldórsson–Sun–Szegedy–Wang, ICALP 2012).

= Introduction, models, and main results

Finding or approximating the maximum clique size $omega(G)$ and maximum independent set size $alpha(G)$ of an $n$-vertex graph $G = (V, E)$ in a single streaming pass is a canonical benchmark in graph streaming and communication complexity. For *randomized* one-pass edge-arrival streaming algorithms, Halldórsson, Sun, Szegedy, and Wang \[2\] resolved the space complexity of $beta$-approximation up to polylogarithmic factors at $tilde(Theta)(n^2 \/ beta^2)$ bits (see also Cormode, Dark, and Konrad \[3\] for vertex-arrival streams).

For *deterministic* algorithms, however, randomness cannot be simulated at low cost. The folklore deterministic upper bound uses $O(n^2 \/ beta)$ bits for all real $1 <= beta <= n$: partition the vertex set $V$ deterministically into $floor(beta)$ parts of size at most $ceil(n \/ floor(beta))$, store the induced subgraph on each part during the stream, and at the end of the stream solve Maximum Clique or Maximum Independent Set exactly inside each stored part and return the largest solution. Because an optimal solution of size $OPT$ must have intersection at least $OPT \/ floor(beta) >= OPT \/ beta$ with some part, this folklore algorithm achieves a true $beta$-approximation in $O(n^2 \/ beta)$ bits—and crucially, it works in *all three* streaming models studied in this paper (in insertion-only simple-graph streams, in insertion-only edge-union streams by ignoring duplicate edges, and in vertex-deletion dynamic streams by removing deleted vertices and their incident edges within each stored induced subgraph).

Recently, Diddapur \[1\] made substantial progress toward closing the $tilde(Theta)(beta)$ deterministic-vs.-randomized separation by proving that in the deterministic one-pass edge-arrival streaming model, any $beta$-approximation algorithm for Maximum Clique or Maximum Independent Set requires $Omega(n^2 \/ (beta log n))$ bits of space whenever $beta <= sqrt(n) \/ (36 log n)$. This left two natural questions: (i) can the $log n$ loss in space be reduced or eliminated in the strictest simple-graph insertion-only model? and (ii) in natural streaming models that still admit the $O(n^2 \/ beta)$ folklore upper bound, can the exact tight $Omega(n^2 \/ beta)$ space bound and full $Theta(sqrt(n))$ $beta$-range be achieved with zero logarithmic loss?

== Explicit separation of tasks and streaming models

To state our lower bounds with complete precision, we keep three computational tasks and three streaming models explicitly distinct throughout the paper. Let $OPT(G)$ denote $omega(G)$ for Maximum Clique or $alpha(G)$ for Maximum Independent Set, and let $beta >= 1$ be a real approximation parameter (while $n, k, d, q, t$ denote positive integers).

*Three computational tasks:*
- *(a) Deterministic search:* Output a valid clique (resp. independent set) $W subset.eq V$ of size $|W| >= OPT(G) \/ beta$.
- *(b) Deterministic approximate value estimation:* Output a numerical estimate $hat(v)$ of $OPT(G)$. A *one-sided* $beta$-approximate estimator satisfies $OPT(G) \/ beta <= hat(v) <= OPT(G)$; a *two-sided* $beta$-approximate estimator satisfies $OPT(G) \/ beta <= hat(v) <= beta dot OPT(G)$.
- *(c) Deterministic promise gap-decision:* Given a promise that either $OPT(G) >= tau_("yes")$ or $OPT(G) <= tau_("no")$ (with $tau_("yes") > beta dot tau_("no")$), correctly distinguish the two cases.

Notice that any deterministic one-sided $beta$-approximate value estimator immediately solves promise gap-decision whenever $tau_("yes") \/ beta > tau_("no")$ (since $hat(v) >= tau_("yes") \/ beta > tau_("no")$ in the YES case and $hat(v) <= tau_("no")$ in the NO case). Similarly, any two-sided $sqrt(beta)$-approximate estimator (satisfying $OPT \/ sqrt(beta) <= hat(v) <= sqrt(beta) dot OPT$) distinguishes $tau_("yes")$ from $tau_("no")$ whenever $tau_("yes") \/ sqrt(beta) > sqrt(beta) dot tau_("no")$, i.e., $tau_("yes") > beta dot tau_("no")$, and thus obeys the *exact same* lower bound; a two-sided $beta$-approximate estimator corresponds to replacing $beta$ by $beta^2$ in our theorems.

*Three one-pass streaming models (and their two-party one-way communication counterparts):*
- *Model 1 (Strict simple-graph insertion-only edge-arrival):* Alice receives $E_A subset.eq binom(V, 2)$, Bob receives $E_B subset.eq binom(V, 2)$ with *$E_A inter E_B = emptyset$* (zero duplicate edges, zero deletions), Alice sends an $s$-bit message $M(E_A) in {0, 1}^s$ to Bob, and Bob solves the problem on $G = (V, E_A union.sq E_B)$.
- *Model 2 (Insertion-only edge-union):* Alice receives $E_A subset.eq binom(V, 2)$, Bob receives $E_B subset.eq binom(V, 2)$ (*duplicate edges permitted*, i.e., $E_A inter E_B$ may be nonempty), and Bob solves the problem on $G = (V, E_A union E_B)$.
- *Model 3 (Vertex-deletion dynamic streaming):* Alice inserts the edges of $G_A = (V, E_A)$; Bob then receives a subset $S subset.eq V$ and issues $delv(v)$ for every $v in V without S$, where each $delv(v)$ removes vertex $v$ and *all edges incident to $v$* without Bob knowing $E_A$, leaving the induced subgraph $G = G_A [S]$. We emphasize that Model 3 is strictly distinct from *strict edge-deletion turnstile streaming*, where deletions may only remove edges that were previously inserted (which Bob cannot simulate without knowing $E_A$).

In all three models, any $s$-bit deterministic one-pass streaming algorithm yields an $s$-bit deterministic one-way communication protocol (Alice runs the streaming algorithm on her portion of the stream and sends its memory state to Bob, who feeds his portion of the stream).

== Summary of main results

Table 1 summarizes our deterministic lower bounds alongside prior deterministic and randomized results.

#block(breakable: false)[
#align(center)[
#set text(size: 8.2pt)
#set par(justify: false)
#table(
  columns: (1.58in, 1.38in, 1.48in, 1.96in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Result & model*], [*Problem & task*], [*Space bound (bits)*], [*Parameter range & notes*],
  [Folklore deterministic UB \ (Models 1, 2, and 3)], [Max Clique & Max IS \ (search & estimation)], [$O(n^2 \/ beta)$], [All real $1 <= beta <= n$; partition $V$ into $floor(beta)$ parts of size $<= ceil(n \/ floor(beta))$],
  [Halldórsson et al. \[2\] \ (randomized, Model 1)], [Max Clique & Max IS \ (randomized)], [$tilde(Theta)(n^2 \/ beta^2)$], [Randomized UB & LB; beats deterministic bounds by $tilde(Theta)(beta)$],
  [Diddapur \[1\] \ (deterministic, edge-arrival)], [Max Clique & Max IS \ (deterministic)], [$Omega(n^2 \/ (beta log n))$], [$beta <= sqrt(n) \/ (36 log n)$],
  [*Theorem 1* (deterministic, *Model 1: strict simple-graph, $E_A inter E_B = emptyset$*)], [Max Clique & Max IS \ (search, gap-decision, 1-sided $beta$-est.)], [$Omega(n^2 \/ (beta log(2 beta)))$ \ (search $> n^2 \/ (576 beta log_2(32 beta))$; \ gap $> n^2 \/ (985 beta log_2(32 beta))$)], [$n >= 32 k^2$, $k = ceil(8 beta log_2(32 beta))$ \ ($beta = O(sqrt(n) \/ log n)$); tight $Omega(n^2)$ for $beta = O(1)$; beats \[1\] by $Theta(log n \/ log(2 beta))$ for $beta = n^(o(1))$],
  [*Theorem 2* (deterministic, *Model 2: edge-union* for Max IS; *Model 3: vertex-deletion* for Max Clique & Max IS)], [Max IS (Models 2, 3) \ Max Clique (Model 3) \ (search, gap-decision, 1-sided $beta$-est.)], [*Tight $Omega(n^2 \/ beta)$* \ (search $> n^2 \/ (128 beta)$; \ gap $> n^2 \/ (219 beta)$)], [$1 <= beta < floor(sqrt(n) \/ (4 sqrt(2)))$ \ (all $1 <= beta <= sqrt(n) \/ (4 sqrt(2)) - 1$); eliminates $log n$ in *both* space and $beta$-range],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Deterministic and randomized one-pass streaming space complexity for $beta$-approximate Max Clique and Max IS.]
]
]

*Theorem 1 (Strict Simple-Graph Insertion-Only Max Clique and Max IS).* _Let $beta >= 1$ be a real number, let $k := ceil(8 beta log_2(32 beta))$ and $d := ceil(2 log_2(4 k))$ be integers (so $k > 2 beta d$), and let $n >= 32 k^2$ be an integer. Consider any deterministic two-party one-way communication protocol (and hence any deterministic one-pass streaming algorithm in Model 1: strict simple-graph insertion-only edge-arrival with $E_A inter E_B = emptyset$, zero duplicate edges, and zero deletions) on $n$-vertex graphs $G = (V, E_A union.sq E_B)$._
1. _(Search)_ _If Bob outputs a valid clique of $G$ of size at least $omega(G) \/ beta$ (or a valid independent set of $G$ of size at least $alpha(G) \/ beta$), then_
   $ s > n^2 / (64 k) >= n^2 / (576 beta log_2(32 beta)) = Omega(n^2 / (beta log(2 beta))). $
2. _(Gap-Decision and Value Estimation)_ _If Bob solves the promise gap-decision problem distinguishing $omega(G) >= k$ from $omega(G) <= 2 d$ (or $alpha(G) >= k$ from $alpha(G) <= 2 d$)—which is implied by any deterministic one-sided $beta$-approximate size estimator ($OPT \/ beta <= hat(v) <= OPT$) or two-sided $sqrt(beta)$-approximate size estimator ($OPT \/ sqrt(beta) <= hat(v) <= sqrt(beta) dot OPT$)—then_
   $ s > (log_2(3\/2)) / 64 dot n^2 / k > n^2 / (985 beta log_2(32 beta)) = Omega(n^2 / (beta log(2 beta))). $
_Consequently, any two-sided $beta$-approximate size estimator in Model 1 requires $Omega(n^2 \/ (beta^2 log(2 beta)))$ bits (replacing $beta$ by $beta^2$)._

In Model 1, Theorem 1 narrows the gap to the folklore $O(n^2 \/ beta)$ upper bound to a factor of $log(2 beta)$: for every constant $beta >= 1$ it is tight $Omega(n^2)$, and for every $beta = n^(o(1))$ it improves Diddapur's space bound \[1\] by $Theta(log n \/ log(2 beta)) = omega(1)$ while matching Diddapur's $Theta(sqrt(n) \/ log n)$ $beta$-range up to a constant factor.

*Theorem 2 (Exact Tight $Omega(n^2 \/ beta)$ in Edge-Union and Vertex-Deletion Models).* _Let $beta >= 1$ be a real number, let $k := floor(beta) + 1$ be an integer (so $k > beta$ and $k <= 2 beta$), and let $n >= 32 k^2$ be an integer (equivalently, $1 <= beta < floor(sqrt(n) \/ (4 sqrt(2)))$; in particular, this holds for all real $1 <= beta <= sqrt(n) \/ (4 sqrt(2)) - 1$). Consider any deterministic two-party one-way communication protocol (and hence any deterministic one-pass streaming algorithm) in either:_
- _*Model 2 (Insertion-only edge-union, duplicate edges permitted):* $G = (V, E_A union E_B)$ for Maximum Independent Set; or_
- _*Model 3 (Vertex-deletion dynamic streaming):* $G = G_A [S]$ (where Bob issues $delv(v)$ for $v in V without S$) for both Maximum Clique and Maximum Independent Set._

_Then:_
1. _(Search)_ _Any deterministic protocol outputting a valid independent set of size at least $alpha(G) \/ beta$ in Model 2 or Model 3, or a valid clique of size at least $omega(G) \/ beta$ in Model 3, requires_
   $ s > n^2 / (64 k) >= n^2 / (128 beta) = Omega(n^2 / beta) "bits." $
2. _(Gap-Decision and Value Estimation)_ _Any deterministic protocol distinguishing $alpha(G) >= k$ from $alpha(G) = 1$ in Model 2 or Model 3, or $omega(G) >= k$ from $omega(G) = 1$ in Model 3—which is implied by any deterministic one-sided $beta$-approximate size estimator or two-sided $sqrt(beta)$-approximate size estimator—requires_
   $ s > (log_2(3\/2)) / 64 dot n^2 / k > n^2 / (219 beta) = Omega(n^2 / beta) "bits." $
_Consequently, any two-sided $beta$-approximate size estimator in Model 2 (Max IS) or Model 3 (Max Clique or Max IS) requires $Omega(n^2 \/ beta^2)$ bits (replacing $beta$ by $beta^2$)._

Theorem 2 achieves the exact tight $Omega(n^2 \/ beta)$ space bound matching the folklore upper bound up to constants in Model 2 (Max IS) and Model 3 (Max Clique and Max IS), eliminating the $log n$ factor of \[1\] in *both* space and $beta$-range (extending the range from $Theta(sqrt(n) \/ log n)$ to $Theta(sqrt(n))$).

= Combinatorial and analytic preliminaries

Our proofs rely on four elementary, self-contained lemmas: an affine-line packing over a prime field (Lemma 1), a Ramsey graph blow-up that cleanly partitions Alice's and Bob's edge universes (Lemma 2), a parameter calibration inequality (Lemma 3), and two exact binomial bounds (Lemma 4).

*Lemma 1 (Affine-Line Packing).* _For any integers $k >= 2$ and $n >= 32 k^2$, there exists a prime $q$ satisfying $4 k < q <= floor(n \/ (4 k))$ and $q > n \/ (8 k)$, and a family $calP = {I_1, dots, I_t}$ of $t = q^2 > n^2 \/ (64 k^2)$ subsets of $[n]$ such that:_
1. _$|I_j| = 4 k$ for every $j in [t]$,_
2. _$|I_a inter I_b| <= 1$ for every $1 <= a < b <= t$, and_
3. _Every $I_j$ is a transversal of a fixed partition $V_0 = C_0 union.sq C_1 union.sq dots.c union.sq C_(4 k - 1) subset.eq [n]$ into $4 k$ columns of size $q$ (i.e., $|I_j inter C_x| = 1$ for every $x in {0, dots, 4 k - 1}$)._

_Proof._ Set $x := floor(n \/ (4 k)) >= 8 k >= 16$ and $m := floor(x \/ 2) >= 4 k >= 8$. By Bertrand's postulate, there exists a prime $q$ with $m < q < 2 m <= x$. Then $q >= m + 1 > 4 k$ and $4 k q <= 4 k x <= n$. Moreover, whether $x$ is even ($m = x \/ 2$) or odd ($m = (x - 1) \/ 2$), we have
$ q >= m + 1 >= (x + 1) / 2 > n / (8 k) $
since $x + 1 > n \/ (4 k)$; hence $t := q^2 > n^2 \/ (64 k^2)$.

Embed $V_0 := {0, dots, 4 k - 1} times FF_q$ into $[n]$ with columns $C_x := {x} times FF_q$, and set $V_("dummy") := [n] without V_0$. For each pair $(a, b) in FF_q^2$, define the affine line
$ I_(a, b) := {(x, (a x + b) mod q) : x in {0, 1, dots, 4 k - 1}}. $
Since $4 k < q$, every $I_(a, b)$ has size $4 k$ and meets each column $C_x$ in exactly one vertex. For distinct $(a, b) != (a', b')$: if $a = a'$, then $I_(a, b) inter I_(a', b') = emptyset$; if $a != a'$, then $a x + b equiv a' x + b' (mod q)$ has a unique solution $x in FF_q$, so $|I_(a, b) inter I_(a', b')| <= 1$. In particular, since $4 k >= 8 >= 2$, all $q^2$ lines are distinct. #h(1fr) $square$

*Lemma 2 (Ramsey Graph and Blow-Up).* _For every integer $k >= 2$, setting $d := ceil(2 log_2(4 k))$, there exists a graph $R_0$ on ${0, 1, dots, 4 k - 1}$ with $omega(R_0) <= d$ and $alpha(R_0) <= d$. Moreover, let $R$ be the blow-up of $R_0$ on $V = V_0 union.sq V_("dummy")$ (where $V_0 = {0, dots, 4 k - 1} times FF_q$) with edge set_
$ E(R) := {{(x, y), (x', y')} subset.eq V_0 : x != x' "and" {x, x'} in E(R_0)} $
_(so $R$ has no edges inside any column $C_x$ and no edges incident to $V_("dummy")$). Let $overline(R) := (V, binom(V, 2) without E(R))$. Then:_
1. _$omega(R) = omega(R_0) <= d$ and $alpha(overline(R)) = omega(R) <= d$._
2. _For every line $I_j in calP$, the induced subgraph $R[I_j]$ is isomorphic to $R_0$, so $omega(R[I_j]) <= d$, $alpha(R[I_j]) <= d$, and $omega(overline(R)[I_j]) = alpha(R[I_j]) <= d$._

_Proof._ For $R_0 tilde G(4 k, 1\/2)$, the expected total number of $(d + 1)$-cliques and $(d + 1)$-independent sets is
$ 2 binom(4 k, d + 1) 2^(-binom(d + 1, 2)) <= 2 / ((d + 1)!) ((4 k) / 2^(d\/2))^(d + 1) <= 2 / ((d + 1)!) <= 2 / (7!) < 1, $
because $2^(d\/2) >= 4 k$ and $d >= ceil(2 log_2 8) = 6$. Thus such a graph $R_0$ exists. For the blow-up $R$, vertices of $V_("dummy")$ are isolated in $R$, so *any clique of size $>= 2$ in $R$ avoids $V_("dummy")$* and meets each column $C_x$ in at most one vertex; its projection onto ${0, dots, 4 k - 1}$ is therefore a clique of $R_0$ of the same size. Since $omega(R_0) >= 1$, this yields $omega(R) = omega(R_0) <= d$, and taking complements gives $alpha(overline(R)) = omega(R) <= d$. Property (2) follows because each transversal $I_j$ contains exactly one vertex from each column $C_x$, making the projection $(x, y) |-> x$ a graph isomorphism $R[I_j] tilde.equiv R_0$. #h(1fr) $square$

*Lemma 3 (Parameter Calibration).* _For every real $beta >= 1$, let $k := ceil(8 beta log_2(32 beta))$ and $d := ceil(2 log_2(4 k))$. Then $k > 2 beta d$ and $k <= 9 beta log_2(32 beta)$._

_Proof._ Set $x := 32 beta >= 32$ and $u := log_2 x >= 5$. Then $k = ceil((x\/4) u) >= 40$, so $4 k <= x u + 4 < 2 x u$, which gives
$ d = ceil(2 log_2(4 k)) < 1 + 2 log_2(2 x u) = 3 + 2 u + 2 log_2 u. $
Define $g(u) := 2 u - 2 log_2 u - 3$ on $[5, infinity)$. At $u = 5$, $g(5) = 7 - 2 log_2 5 > 7 - 4.65 > 0$, and for all $u >= 5$, $g'(u) = 2 - 2 \/ (u ln 2) > 2 - 2 \/ (5 dot 0.69) > 0$. Hence $g(u) > 0$ on $[5, infinity)$, so $3 + 2 u + 2 log_2 u < 4 u$, yielding $d < 4 u = 4 log_2(32 beta)$ and $2 beta d < 8 beta log_2(32 beta) <= k$. Finally, $k < 8 beta log_2(32 beta) + 1 <= 9 beta log_2(32 beta)$ since $8 beta log_2(32 beta) >= 40$. #h(1fr) $square$

*Lemma 4 (Elementary Binomial and Intersecting-Family Bounds).*
1. _For every integer $k >= 1$:_
   $ binom(3 k - 1, k - 1) / binom(4 k, 2 k) = product_(j=0)^k (2 k - j) / (4 k - j) < 2^(-(k + 1)). $
2. _For every integer $k >= 1$ and every family $calA subset.eq binom([4 k], 2 k)$ satisfying $|A inter A'| >= k + 1$ for all $A, A' in calA$, we have $|calA| <= binom(4 k, k - 1)$ and_
   $ (|calA|) / binom(4 k, 2 k) <= binom(4 k, k - 1) / binom(4 k, 2 k) < (2 / 3)^(k + 1). $

_Proof._ For (1), direct factorial cancellation gives $binom(3 k - 1, k - 1) \/ binom(4 k, 2 k) = ((3 k - 1)! (2 k)!) \/ ((k - 1)! (4 k)!) = product_(j=0)^k (2 k - j) \/ (4 k - j)$. Each factor satisfies $(2 k - j) \/ (4 k - j) <= 1\/2$, with strict inequality for $j >= 1$, giving $< 2^(-(k + 1))$.

For (2), associate to each $A in calA$ its indicator vector $bold(1)_A in {0, 1}^(4 k)$ and the real polynomial of degree $k - 1$
$ P_A (x) := product_(i = k + 1)^(2 k - 1) (sum_(a in A) x_a - i). $
Then $P_A (bold(1)_A) = (k - 1)! != 0$, while for every $A' in calA$ with $A' != A$ we have $k + 1 <= |A inter A'| <= 2 k - 1$ and hence $P_A (bold(1)_(A')) = 0$. Consequently, the functions ${P_A : A in calA}$ are linearly independent on the slice $Omega := {x in {0, 1}^(4 k) : sum_(a=1)^(4 k) x_a = 2 k}$. Replacing $x_a^2$ by $x_a$ represents each $P_A$ on $Omega$ as a multilinear polynomial of degree at most $k - 1$; moreover, on $Omega$ every multilinear monomial $x_T$ with $|T| < k - 1$ satisfies
$ x_T = 1 / binom(2 k - |T|, k - 1 - |T|) sum_(U supset.eq T, \, |U| = k - 1) x_U, $
because for every $x in Omega$ with $x_T = 1$ exactly $binom(2 k - |T|, k - 1 - |T|)$ subsets $U supset.eq T$ of size $k - 1$ lie inside the $2 k$-element support of $x$. Thus the space of functions spanned by ${P_A : A in calA}$ on $Omega$ is contained in the span of ${x_U : |U| = k - 1}$, yielding $|calA| <= binom(4 k, k - 1)$ directly. Finally,
$ binom(4 k, k - 1) / binom(4 k, 2 k) = ((2 k)! (2 k)!) / ((k - 1)! (3 k + 1)!) = product_(j=0)^k (2 k - j) / (3 k + 1 - j) < (2 / 3)^(k + 1), $
since $3 (2 k - j) = 6 k - 3 j < 6 k + 2 - 2 j = 2 (3 k + 1 - j)$ for all $j >= 0$. #h(1fr) $square$

= Proof of Theorem 1 (strict simple-graph insertion-only model)

Let $calP = {I_1, dots, I_t}$ ($t = q^2 > n^2 \/ (64 k^2)$) be the affine-line packing from Lemma 1, and let $R$ be the blow-up Ramsey graph from Lemma 2. Partition the edge universe $binom(V, 2)$ into $P_A := E(R)$ and $P_B := E(overline(R)) = binom(V, 2) without E(R)$, so $P_A inter P_B = emptyset$.

Let $calF := product_(j=1)^t binom(I_j, 2 k)$ be the family of all tuples $bfA = (A_1, dots, A_t)$ with $A_j subset.eq I_j$ and $|A_j| = 2 k$, so $|calF| = binom(4 k, 2 k)^t$. Because $|I_a inter I_b| <= 1$ for $a != b$, the $t$ edge sets $binom(I_1, 2), dots, binom(I_t, 2)$ are *pairwise disjoint*.

== Case A: Maximum Clique in Model 1

For each $bfA in calF$, define Alice's edge set $E_A (bfA) subset.eq P_A$ by
$ E_A (bfA) := union.sq.big_(j=1)^t (binom(A_j, 2) inter E(R)). $
For any $j in [t]$ and any $S subset.eq I_j$ with $|S| >= k$, define Bob's edge set $E_B (S) subset.eq P_B$ by
$ E_B (S) := binom(S, 2) inter E(overline(R)). $
Clearly $E_A (bfA) inter E_B (S) subset.eq P_A inter P_B = emptyset$ for *every* $bfA in calF$ and *every* $S$, so $G(bfA, S) := (V, E_A (bfA) union.sq E_B (S))$ is a valid Model 1 instance with zero duplicate edges and zero deletions.

Fix any message $M in {0, 1}^s$ sent by Alice and let $calC_M := {bfA in calF : M(E_A (bfA)) = M}$ be its equivalence class (assuming $calC_M != emptyset$).

*Part (1): Deterministic search.* For each $j in [t]$, define the common edge set and its vertex support
$ H_j := inter.big_(bfA in calC_M) (binom(A_j, 2) inter E(R)), quad U_j := union.big_(e in H_j) e subset.eq I_j. $
For every $bfA in calC_M$, every edge $e in H_j$ lies in $binom(A_j, 2)$, hence $U_j subset.eq A_j$.

_Claim 1._ $|U_j| >= k + 1$ for every $j in [t]$.

_Proof of Claim 1._ Suppose for contradiction that $|U_j| <= k$. Pick any $bfA^* in calC_M$ and set $S := A^*_j without U_j$, so $|S| >= 2 k - k = k$. In $G(bfA^*, S)$, every pair in $binom(S, 2) inter E(R)$ lies in $E_A (bfA^*)$ and every pair in $binom(S, 2) inter E(overline(R))$ lies in $E_B (S)$, so $S$ is a clique of size $|S| >= k$. Thus $omega(G(bfA^*, S)) >= k$, and Bob (given $M$ and $E_B (S)$) must output a valid clique $C subset.eq V$ of size $|C| >= k \/ beta > 2 d$ (by Lemma 3).

Because $E_B (S)$ has no edges incident to $V without S$, the subset $C without S$ is a clique in $E_A (bfA^*) subset.eq E(R)$, so $|C without S| <= omega(R) <= d$ by Lemma 2(1). Therefore $|C inter S| = |C| - |C without S| > 2 d - d = d$, i.e., $|C inter S| >= d + 1$ (since both sides are integers). As $C inter S subset.eq S subset.eq I_j$ and $omega(overline(R)[I_j]) <= d$ by Lemma 2(2), $C inter S$ cannot be a clique in $E_B (S) subset.eq E(overline(R)[I_j])$ alone; hence there exists an edge $e in binom(C inter S, 2) inter E(R)$.

Because the protocol is deterministic and $M(E_A (bfA')) = M$ for every $bfA' in calC_M$, Bob outputs the exact same vertex set $C$ on $G(bfA', S)$, so $C$ must be a valid clique in $G(bfA', S)$ for every $bfA' in calC_M$. Since $e in E(R)$ is absent from $E_B (S) subset.eq E(overline(R))$, we must have $e in E_A (bfA')$ for every $bfA' in calC_M$. By pairwise disjointness of $binom(I_1, 2), dots, binom(I_t, 2)$ and $e subset.eq I_j$, this forces $e in binom(A'_j, 2) inter E(R)$ for every $bfA' in calC_M$, i.e., $e in H_j$. Thus both endpoints of $e$ lie in $U_j inter S = emptyset$, a contradiction. #h(1fr) $square$

Let $calA_j := {A_j : bfA in calC_M} subset.eq binom(I_j, 2 k)$ be the $j$-th projection of $calC_M$. By Claim 1, every $A_j in calA_j$ contains the fixed set $U_j$ of size $r := |U_j| >= k + 1$, so $|calA_j| <= binom(4 k - r, 2 k - r) <= binom(3 k - 1, k - 1)$. By Lemma 4(1),
$ (|calC_M|) / (|calF|) <= product_(j=1)^t (|calA_j|) / binom(4 k, 2 k) <= (binom(3 k - 1, k - 1) / binom(4 k, 2 k))^t < 2^(-t (k + 1)). $
Since $calF = union.big_(M in {0, 1}^s) calC_M$, the pigeonhole principle gives $2^s > 2^(t (k + 1))$, whence (using Lemmas 1 and 3)
$ s > t (k + 1) > n^2 / (64 k^2) dot k = n^2 / (64 k) >= n^2 / (576 beta log_2(32 beta)). $

*Part (2): Promise gap-decision and value estimation.* Fix $j in [t]$ and again let $calA_j := {A_j : bfA in calC_M} subset.eq binom(I_j, 2 k)$.

_Claim 2._ For all $A, A' in calA_j$, $|A inter A'| >= k + 1$.

_Proof of Claim 2._ Suppose for contradiction that there exist $bfA, bfA' in calC_M$ with $|A_j inter A'_j| <= k$. Then $|A_j without A'_j| = 2 k - |A_j inter A'_j| >= k$; choose any $S subset.eq A_j without A'_j$ of size $k$.
- On $G(bfA, S)$: as above, $S subset.eq A_j$ is a clique of size $k$, so $omega(G(bfA, S)) >= k$.
- On $G(bfA', S)$: for any pair ${u, v} subset.eq S subset.eq I_j$, we have ${u, v} subset.eq.not A'_j$ (since $S inter A'_j = emptyset$) and ${u, v} subset.eq.not I_(j')$ for all $j' != j$ (since $|I_j inter I_(j')| <= 1$). Hence $E_A (bfA')$ contains *no* edges inside $S$. For any clique $C$ of $G(bfA', S)$, $C without S$ is a clique in $E_A (bfA') subset.eq E(R)$ (so $|C without S| <= d$) and $C inter S$ is a clique in $E_B (S) subset.eq E(overline(R)[I_j])$ (so $|C inter S| <= d$). Thus $omega(G(bfA', S)) <= 2 d$.

Since $M(E_A (bfA)) = M(E_A (bfA'))$, Bob produces the same output on $G(bfA, S)$ and $G(bfA', S)$, contradicting the gap-decision guarantee (as $k > 2 beta d >= 2 d$). #h(1fr) $square$

Applying Lemma 4(2) directly to each $calA_j$ gives $(|calC_M|) \/ (|calF|) < (2\/3)^(t (k + 1)) < (2\/3)^(t k)$. By the pigeonhole principle,
$ s > t (k + 1) log_2(3\/2) > (log_2(3\/2)) / 64 dot n^2 / k >= (log_2(3\/2)) / (576 beta log_2(32 beta)) dot n^2 > n^2 / (985 beta log_2(32 beta)), $
since $576 \/ log_2(3\/2) = 984.6785dots < 985$.

== Case B: Maximum Independent Set in Model 1

Retain the exact same packing $calP$, blow-up $R$, partition $P_A = E(R)$, $P_B = E(overline(R))$, and tuple family $calF$. Define Alice's input $E_A (bfA) subset.eq P_A$ and Bob's input $E_B (S) subset.eq P_B$ (for $S subset.eq I_j$, $|S| >= k$) by
$ E_A (bfA) := E(R) without union.sq.big_(j=1)^t (binom(A_j, 2) inter E(R)), quad E_B (S) := E(overline(R)) without binom(S, 2). $
Again $E_A (bfA) inter E_B (S) subset.eq P_A inter P_B = emptyset$ unconditionally, so $G(bfA, S) := (V, E_A (bfA) union.sq E_B (S))$ is a valid Model 1 instance. Observe two structural properties:
1. Whenever $S subset.eq A_j$, neither $E_A (bfA)$ nor $E_B (S)$ contains any edge inside $S$, so $S$ is an independent set of size $|S| >= k$ in $G(bfA, S)$.
2. For *any* independent set $I$ of $G(bfA, S)$, since $E_B (S)$ contains every edge of $overline(R)$ with at least one endpoint in $V without S$, the subset $I without S$ is an independent set in $overline(R)$, hence a clique in $R$, so $|I without S| <= omega(R) <= d$ by Lemma 2(1).

*Part (1): Deterministic search.* Define $H_j$ and $U_j$ identically to Case A. If $|U_j| <= k$, pick $bfA^* in calC_M$ and $S := A^*_j without U_j$ ($|S| >= k$). Bob must output an independent set $I$ of size $|I| >= k \/ beta > 2 d$, so $|I inter S| >= d + 1 > alpha(R[I_j])$ by Lemma 2(2). Thus $I inter S$ contains an edge $e in binom(S, 2) inter E(R)$. Since Bob outputs the same $I$ on $G(bfA', S)$ for every $bfA' in calC_M$, $I$ is an independent set in $G(bfA', S)$, forcing $e in.not E_A (bfA')$. By definition of $E_A (bfA')$ and pairwise disjointness of $binom(I_1, 2), dots, binom(I_t, 2)$, we get $e in binom(A'_j, 2) inter E(R)$ for every $bfA' in calC_M$, i.e., $e in H_j$, contradicting $U_j inter S = emptyset$. Thus $|U_j| >= k + 1$, and Lemma 4(1) yields $s > n^2 \/ (64 k) >= n^2 \/ (576 beta log_2(32 beta))$.

*Part (2): Promise gap-decision and value estimation.* If $|A_j inter A'_j| <= k$ for $bfA, bfA' in calC_M$, choose $S subset.eq A_j without A'_j$ of size $k$. Then $alpha(G(bfA, S)) >= k$, whereas $E_A (bfA')$ contains *all* edges of $E(R) inter binom(S, 2)$. For any independent set $I$ of $G(bfA', S)$, $|I without S| <= d$ and $I inter S$ is an independent set in $R[I_j]$, so $|I inter S| <= alpha(R[I_j]) <= d$, giving $alpha(G(bfA', S)) <= 2 d$. This contradicts indistinguishability, forcing $|A_j inter A'_j| >= k + 1$ for all $A_j, A'_j in calA_j$. Lemma 4(2) yields $s > t (k + 1) log_2(3\/2) > (log_2(3\/2) \/ 64) dot n^2 \/ k > n^2 \/ (985 beta log_2(32 beta))$. #h(1fr) $square$

= Proof of Theorem 2 (exact tight $Omega(n^2 \/ beta)$ in Models 2 and 3)

Set $k := floor(beta) + 1$, so $k$ is an integer satisfying $k >= 2$, $k > beta$, and $k <= 2 beta$. The hypothesis $n >= 32 k^2$ is equivalent to $floor(beta) + 1 <= floor(sqrt(n) \/ (4 sqrt(2)))$, i.e., $1 <= beta < floor(sqrt(n) \/ (4 sqrt(2)))$ (and in particular holds for all $1 <= beta <= sqrt(n) \/ (4 sqrt(2)) - 1$). Note that the boundary condition $beta < floor(sqrt(n) \/ (4 sqrt(2)))$ is sharp: for example, at $n = 100$ and $beta = 1.5$, one has $beta < sqrt(100) \/ (4 sqrt(2)) approx 1.768$ yet $k = 2$ yields $32 k^2 = 128 > 100$.

Apply Lemma 1 with this integer $k$ to obtain the packing $calP = {I_1, dots, I_t}$ with $t = q^2 > n^2 \/ (64 k^2)$ and pairwise edge-disjoint cliques $binom(I_1, 2), dots, binom(I_t, 2)$. No Ramsey graph is required (effectively $d = 1$). Let $calF := product_(j=1)^t binom(I_j, 2 k)$.

- *Max IS in Model 2 (edge-union, duplicate edges permitted):* For each $bfA in calF$, set $E_A (bfA) := binom(V, 2) without union.sq.big_(j=1)^t binom(A_j, 2)$, and for any $S subset.eq I_j$ with $|S| >= k$, set $E_B (S) := binom(V, 2) without binom(S, 2)$. In $G(bfA, S) := (V, E_A (bfA) union E_B (S))$, every vertex in $V without S$ is universal (adjacent to all other vertices in $V$), so every independent set of size $>= 2$ is contained in $S$, and $alpha(G(bfA, S)) = max(1, alpha(G_A (bfA)[S]))$.
- *Max Clique and Max IS in Model 3 (vertex-deletion dynamic streaming):* For Max Clique, set $E_A (bfA) := union.sq.big_(j=1)^t binom(A_j, 2)$; for Max IS, take Alice's complement $E_A (bfA) := binom(V, 2) without union.sq.big_(j=1)^t binom(A_j, 2)$. Given $S subset.eq I_j$ with $|S| >= k$, Bob issues $delv(v)$ for every $v in V without S$, leaving $G(bfA, S) := G_A (bfA)[S]$ (where the Max IS instance is the exact complement of the Max Clique instance on the retained vertex set $S$).

Fix any message $M in {0, 1}^s$ with nonempty equivalence class $calC_M := {bfA in calF : M(E_A (bfA)) = M}$.

*Part (1): Deterministic search.* For each $j in [t]$, define $H_j := inter.big_(bfA in calC_M) binom(A_j, 2)$ and $U_j := union.big_(e in H_j) e subset.eq I_j$. Suppose for contradiction that $|U_j| <= k$. Pick any $bfA^* in calC_M$ and set $S := A^*_j without U_j$, so $|S| >= k > beta$. In both models, $OPT(G(bfA^*, S)) = |S| > beta$, so Bob must output a valid solution $W$ of size $|W| >= ceil(|S| \/ beta) >= 2$. Since $|W| >= 2$, we necessarily have $W subset.eq S$ (in Model 2, vertices in $V without S$ are universal; in Model 3, vertices in $V without S$ have been deleted). Pick any pair $e in binom(W, 2)$. Because Bob outputs the same $W$ on $G(bfA', S)$ for every $bfA' in calC_M$ and $binom(I_1, 2), dots, binom(I_t, 2)$ are pairwise disjoint, $e$ must lie in $binom(A'_j, 2)$ for every $bfA' in calC_M$, so $e in H_j$, contradicting $U_j inter S = emptyset$. Hence $|U_j| >= k + 1$ for every $j in [t]$. By Lemma 4(1) and the pigeonhole principle,
$ s > t (k + 1) > n^2 / (64 k) >= n^2 / (128 beta). $

*Part (2): Promise gap-decision and value estimation.* Suppose for contradiction that $|A_j inter A'_j| <= k$ for some $bfA, bfA' in calC_M$, and choose $S subset.eq A_j without A'_j$ of size $k$. Then $OPT(G(bfA, S)) = k > beta$, whereas by pairwise disjointness of $binom(I_1, 2), dots, binom(I_t, 2)$ and $S inter A'_j = emptyset$, no edge of $binom(S, 2)$ belongs to $union.sq.big_(j'=1)^t binom(A'_(j'), 2)$, giving $OPT(G(bfA', S)) = 1$. This contradicts indistinguishability, so $|A_j inter A'_j| >= k + 1$ for all $A_j, A'_j in calA_j$. Lemma 4(2) yields
$ s > t (k + 1) log_2(3\/2) > (log_2(3\/2)) / 64 dot n^2 / k >= (log_2(3\/2)) / (128 beta) dot n^2 > n^2 / (219 beta), $
since $128 \/ log_2(3\/2) = 218.8174dots < 219$. #h(1fr) $square$

= Computational sanity checks

The accompanying script `verify_streaming_clique.py` runs numerical sanity checks across finite sample ranges for our lemmas and illustrates the Model 1 blow-up gadget on a small graph:
- *Lemma 1 (Affine-line packing):* Checked $4 k < q <= floor(n \/ (4 k))$ and $q^2 > n^2 \/ (64 k^2)$ on $348$ sample boundary and interior pairs $(k, n)$ with $k in [2, 59]$ and $n >= 32 k^2$.
- *Lemma 2 (Ramsey existence bound):* Checked the exact integer inequality $2 binom(4 k, d + 1) < 2^(binom(d + 1, 2))$ for $k in [2, 500]$.
- *Lemma 3 (Parameter calibration):* Checked $k > 2 beta d$ and $k <= 9 beta log_2(32 beta)$ across $719$ sample values of $beta in [1, 10^6]$.
- *Lemma 4 (Binomial bounds):* Checked exact rational inequalities for $k in [1, 200]$.
- *Small $n = 159$ gadget illustration:* Constructed $k = 3$, $4 k = 12$, $q = 13$, $3$ dummy vertices, $t = 169$ pairwise $1$-intersecting lines, an explicit $12$-vertex Ramsey graph $R_0$ with $omega(R_0) = alpha(R_0) = 4$, and its $159$-vertex blow-up $R$. (Note that $n = 159 < 32 k^2 = 288$ and $k = 3 < 2 d = 8$, so this is a small-scale structural gadget illustration rather than a Theorem 1 parameter instance.) Exact Bron–Kerbosch clique search confirmed $|E_A inter E_B| = 0$ on all tested instances, $omega(R) = 4$, $S$ is a $3$-clique (resp. $3$-independent set) in $G(bfA^*, S)$, and $omega(G(bfA', S)) <= 8$, $alpha(G(bfA', S)) <= 8$.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] A. Diddapur. _Deterministic Streaming Lower Bounds for Approximate Maximum Clique and Maximum Independent Set._ Preprint, September 2026 (`arXiv:2609.18635`). \
\[2\] M. M. Halldórsson, X. Sun, M. Szegedy, and C. Wang. _Streaming and Communication Complexity of Clique Approximation._ Proceedings of the 39th International Colloquium on Automata, Languages, and Programming (ICALP), 2012, Part I, LNCS 7391, pp. 449–460. \
\[3\] G. Cormode, J. Dark, and C. Konrad. _Independent Sets in Vertex-Arrival Streams._ Proceedings of the 46th International Colloquium on Automata, Languages, and Programming (ICALP), 2019, LIPIcs 132, pp. 45:1–45:14.
