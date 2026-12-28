#let author = "Daniel Berlin"
#let title = "Near-3/2-Power Separation and Partial-Function Dichotomy for Query Complexity under Indefinite Causal Order"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.80in, y: 0.56in), numbering: "1")
#set text(size: 9.2pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.48em)
#show math.equation.where(block: true): set block(above: 0.48em, below: 0.48em)
#set heading(numbering: "1.")
#show heading: set block(sticky: true)
#show heading: set text(hyphenate: false)
#show heading.where(level: 1): set text(size: 12.0pt)
#show heading.where(level: 2): set text(size: 10.5pt)
#show heading.where(level: 3): set text(size: 9.8pt)

#let DGen = $D^("Gen")$
#let DGenProm = $D^("Gen")_("prom")$
#let calC = $cal(C)$
#let calD = $cal(D)$
#let calI = $cal(I)$
#let calT = $cal(T)$
#let calA = $cal(A)$
#let fix = $op("fix")$
#let free = $op("free")$
#let lab = $op("lab")$
#let leftc = $op("left")$
#let rightc = $op("right")$
#let depth = $op("depth")$
#let Im = $op("Im")$
#let qed = [~#h(1fr)$square.filled$]

#align(center)[
  #text(size: 13.4pt, weight: "bold", hyphenate: false)[
    Near-$3\/2$-Power Separation and Partial-Function Dichotomy for \
    Query Complexity under Indefinite Causal Order
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/indefinite-causal-order-query")[github.com/dberlin/random-agent-research/indefinite-causal-order-query]]
]

#v(0.45em)

*Abstract.* Abbott, Mhalla, and Pocreau (`arXiv:2506.05187`, 2025) introduced the generalised deterministic query complexity $DGen(f)$ of a Boolean function $f$, defined as the minimum number of oracle slots of a logically consistent classical-deterministic process function computing $f$ without definite causal order. They proved the quadratic ceiling $C(f) <= DGen(f) <= D(f) <= C(f)^2$ for total Boolean functions, achieved a separation $D(f) = Omega(DGen(f)^(log_3 4))$ ($log_3 4 approx 1.26186$) via recursive composition of the 3-slot Lugano process, and left open two questions: (1) whether the $log_3 4$ separation for total functions can be improved toward quadratic, and (2) whether super-polynomial speedups exist for partial Boolean functions.

We resolve both questions. First, we establish a general structural theorem (*Nested Subcube-Packing Process Theorem*, Theorem 1): any collection $calC$ of pairwise disjoint subcubes of $\{0, 1\}^T$, equipped with arbitrary valid $|free(C)|$-slot classical-deterministic processes on fresh variable sets, defines a valid $T$-slot classical-deterministic process function with zero self-dependence. Second, combining Theorem 1 with an explicit Göös–Pitassi–Watson-style binary-tree disjoint subcube packing on an $m times m$ pointer grid and a caterpillar-tree adversary, we construct an explicit family of total Boolean functions $\{F_T}_(T >= 2^16)$ satisfying $DGen(F_T) <= T$ and $D(F_T) >= frac(1, 120 sqrt(3)) dot T^(3\/2) \/ (log_2 T)^(3\/2)$ (Theorem 2), improving the separation exponent from $log_3 4 approx 1.26186$ to $3\/2 - o(1)$ and closing over $32\%$ of the exponent gap to the quadratic ceiling. We also prove that $3\/2$ is the exact optimal exponent achievable by nested subcube packings: every such construction satisfies $D(F) <= frac(2, 3) T^(3\/2) + T$ (Proposition 2.1). Third, we establish a sharp dichotomy for partial Boolean functions $f : calD -> \{0, 1\}$ (Theorem 3): under the standard globally consistent process model of `arXiv:2506.05187`, _no_ super-quadratic speedup is possible — $D(f) <= (DGen(f))^2$ for every partial $f$ — whereas relaxing logical consistency to hold only on the promise domain ($DGenProm$) yields an exponential separation: an explicit partial function $g_T$ on $n = T dot 2^(T - 1)$ variables satisfies $DGenProm(g_T) <= T$ (with zero self-dependence) and $D(g_T) >= 2^(T - 1)$, matching the universal upper bound $D(f) <= T dot 2^(T - 1)$ up to a factor of $T$. All constructions, adversary invariants, and recurrences are independently verified in an accompanying Python suite.

= Introduction and main results

In standard classical query complexity, an algorithm queries an input $x in \{0, 1\}^n$ sequentially via an oracle $O_x : [n] -> \{0, 1\}$ ($O_x (i) = x_i$), with each query index determined causally by the outcomes of earlier queries; the minimum worst-case number of queries required to compute $f$ is the deterministic decision-tree complexity $D(f)$. Building on the process-function formalism of Baumeler, Feix, and Wolf \[2\] (notably the 3-slot causally nonseparable Lugano process \[2, 3\]), Abbott, Mhalla, and Pocreau \[1\] (`arXiv:2506.05187`, 2025) defined the _generalised deterministic query complexity_ $DGen(f)$: the minimum number of oracle slots $T$ of a logically consistent classical-deterministic process function computing $f$ on $T$ copies of $O_x$.

For total Boolean functions $f : \{0, 1\}^n -> \{0, 1\}$, Abbott, Mhalla, and Pocreau \[1, Proposition 7\] proved that certificate complexity $C(f)$ bounds $DGen(f)$ from below, giving the chain
$ C(f) <= DGen(f) <= D(f) <= C(f)^2 <= (DGen(f))^2, $
where $D(f) <= C(f)^2$ is the classical theorem of Blum–Impagliazzo \[4\], Hartmanis–Hemachandra \[5\], and Tardos \[6\]. In the reverse direction, by recursively composing a 6-variable Boolean function derived from the 3-slot Lugano process (which has $DGen = 3$ and $D = 4$), they constructed a total family $\{f_(6c)^((l))\}$ with $DGen(f_(6c)^((l))) <= 3^l$ and $D(f_(6c)^((l))) = 4^l$, yielding \[1, Theorem 11\]
$ D(f_(6c)^((l))) = Omega(DGen(f_(6c)^((l)))^(log_3 4)) approx Omega(DGen(f_(6c)^((l)))^(1.26186)). $
They explicitly posed two open problems:
1. _Total functions (\[1, Section 6\]):_ Whether the $log_3 4$ separation between $D(f)$ and $DGen(f)$ is tight, or can be improved toward the quadratic ceiling $D(f) <= (DGen(f))^2$.
2. _Partial functions (\[1, Section 8\]):_ Whether indefinite causal order can yield super-polynomial speedups for partial Boolean functions $f : calD -> \{0, 1\}$ ($calD subset.eq \{0, 1\}^n$), analogous to the exponential quantum query speedups of Deutsch–Jozsa and Simon.

== Summary of main results

We answer both questions through three main theorems and a matching structural barrier.

*Theorem 1 (Nested Subcube-Packing Process Theorem).* _Let $calC$ be any collection of pairwise disjoint subcubes of $\{0, 1\}^T$, let $h : \{0, 1\}^T -> \{0, 1\}$ be any Boolean function, and for each $C in calC$ let $w^((C))$ be a valid $|free(C)|$-slot classical-deterministic process function computing a total Boolean function $f_C : \{0, 1\}^(calI_C) -> \{0, 1\}$ on a fresh variable set $calI_C$. Then the nested map $w_calC$ (defined formally in Section 3) is a valid $T$-slot classical-deterministic process function (with zero self-dependence) computing the total function $F(x, (y^((C)))_(C in calC))$ equal to $f_C (y^((C)))$ if $x in C$ ($C in calC$) and $h(x)$ if $x in.not union.big_(C in calC) C$. In particular, $DGen(F) <= T$._

The 3-slot Lugano process of \[1, 2\] is the special case of Theorem 1 in which $calC$ consists of three pairwise disjoint edges (1-subcubes) in $\{0, 1\}^3$ with trivial 1-slot inner queries. Viewing $w_calC$ through disjoint subcubes immediately unlocks high-dimensional pointer-function packings in the spirit of Göös, Pitassi, and Watson \[7\].

*Theorem 2 (Near-$3\/2$-Power Separation for Total Boolean Functions).* _For every integer $T >= 2^16$, there exists an explicit total Boolean function $F_T$ satisfying_
$ DGen(F_T) <= T wide "and" wide D(F_T) >= 1 / (120 sqrt(3)) dot T^(3\/2) / (log_2 T)^(3\/2). $
_Consequently, there is an explicit family $\{F_T\}$ of total Boolean functions with $D(F_T) -> infinity$ such that $DGen(F_T) = O(D(F_T)^(2\/3) log D(F_T))$._

Theorem 2 raises the separation exponent from $log_3 4 approx 1.26186$ to $3\/2 - o(1)$, closing over $32\%$ of the gap to the quadratic ceiling $2$. Moreover, this exponent is optimal within the entire nested subcube-packing framework:

*Proposition 2.1 (Optimality of $3\/2$ for Nested Subcube Packings).* _For any collection $calC$ of pairwise disjoint subcubes of $\{0, 1\}^T$ with maximum codimension $k = max_(C in calC) |fix(C)|$, deciding which $C in calC$ (if any) contains $x in \{0, 1\}^T$ has deterministic query complexity $q(calC) <= min(k^2, T)$. Consequently, any total function $F$ built by nesting disjoint subcube packings via Theorem 1 (with any choice of codimensions at each level) satisfies $D(F) <= frac(2, 3) T^(3\/2) + T$._

Finally, we resolve the partial-function question with a sharp dichotomy between global logical consistency and promise-only consistency:

*Theorem 3 (Dichotomy for Partial Boolean Functions).* _Let $f : calD -> \{0, 1\}$ ($calD subset.eq \{0, 1\}^n$) be a partial Boolean function._
1. _(Globally Consistent Processes — Standard Model of \[1\]): For every partial Boolean function $f$,_
   $ D(f) <= (DGen(f))^2. $
2. _(Promise-Consistent Processes): Let $DGenProm(f)$ be the minimum $T$ of a $T$-slot map $w : \{0, 1\}^T -> [n]^T times \{0, 1\}$ that has a unique fixed point $o_x$ with $w_F (o_x) = f(x)$ on every promise input $x in calD$ (without requiring consistency outside $calD$). Then $D(f) <= T dot 2^T$ for $T = DGenProm(f)$ (and $D(f) <= T dot 2^(T - 1)$ when no $w_k$ depends on $o_k$). Conversely, for every integer $T >= 2$, there exists an explicit partial Boolean function $g_T : calD_T -> \{0, 1\}$ on $n = T dot 2^(T - 1)$ variables satisfying $DGenProm(g_T) <= T$ (realized with zero self-dependence) and $D(g_T) >= 2^(T - 1)$._

Table 1 summarizes the state of deterministic query-complexity separations under indefinite causal order.

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto),
  inset: 3.6pt,
  align: (left, left, left, left),
  stroke: 0.45pt + luma(160),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Regime*], [*Previous Best (\[1\])*], [*This Paper*], [*Upper Bound*],
  [Total Boolean functions], [$D = Omega((DGen)^(1.26186))$], [$D = Omega((DGen)^(3\/2) \/ (log DGen)^(3\/2))$ (Thm. 2)], [$D <= (DGen)^2$ (\[1, Prop. 7\])],
  [Nested subcube packings], [---], [$D = Omega(T^(3\/2) \/ (log T)^(3\/2))$ (Thm. 2)], [$D <= frac(2, 3) T^(3\/2) + T$ (Prop. 2.1)],
  [Partial, global consistency], [Open (\[1, Sec. 8\])], [$D(f) <= (DGen(f))^2$ (Thm. 3(1))], [Tight up to poly.],
  [Partial, promise consistency], [Open (\[1, Sec. 8\])], [$D(g_T) >= 2^(T - 1)$ for $DGenProm(g_T) <= T$ (Thm. 3(2))], [$D <= T dot 2^(T - 1)$ (no self-dep.)],
)
]
#v(0.2em)
#align(center)[#text(size: 8.2pt)[*Table 1:* Summary of separations and upper bounds for classical-deterministic query complexity under indefinite causal order.]]
]

= Preliminaries and the process-function model

Let $calI = \{1, dots, n\}$ be a finite set of variable indices, and for $x in \{0, 1\}^n$ let $O_x : calI -> \{0, 1\}$ denote the query oracle $O_x (i) = x_i$. Following Proposition 2 and Definition 4 of Abbott, Mhalla, and Pocreau \[1\], a function
$ w = (w_1, dots, w_T, w_F) : \{0, 1\}^T -> calI^T times \{0, 1\} $
is a valid _$T$-slot classical-deterministic process function_ if and only if, for every tuple of $T$ arbitrary operations $arrow(mu) = (mu_1, dots, mu_T) in (\{0, 1\}^calI)^T$, there exists a unique index tuple $arrow(i) = (i_1, dots, i_T) in calI^T$ such that
$ forall k in [T], wide w_k (mu_1 (i_1), dots, mu_T (i_T)) = i_k. $
In particular, any valid process function automatically has _zero self-dependence_: for each $k in [T]$, $w_k (o)$ does not depend on $o_k$ (otherwise some choice of $mu_k$ would violate existence or uniqueness of the fixed point).

It is often cleaner to work with fixed points in the output space $\{0, 1\}^T$ rather than the input space $calI^T$.

*Lemma 0 (Output-Space Fixed-Point Equivalence).* _Fix $w = (w_1, dots, w_T) : \{0, 1\}^T -> calI^T$ and $arrow(mu) = (mu_1, dots, mu_T) in (\{0, 1\}^calI)^T$. Writing $arrow(mu)(arrow(i)) := (mu_1 (i_1), dots, mu_T (i_T))$, the maps $arrow(i) |-> arrow(mu)(arrow(i))$ and $o |-> w(o)$ are mutually inverse bijections between $\{arrow(i) in calI^T : w(arrow(mu)(arrow(i))) = arrow(i)\}$ and $\{o in \{0, 1\}^T : arrow(mu)(w(o)) = o\}$._

_Proof._ If $w(arrow(mu)(arrow(i))) = arrow(i)$, setting $o := arrow(mu)(arrow(i))$ gives $arrow(mu)(w(o)) = arrow(mu)(w(arrow(mu)(arrow(i)))) = arrow(mu)(arrow(i)) = o$ and $w(o) = arrow(i)$. Conversely, if $arrow(mu)(w(o)) = o$, setting $arrow(i) := w(o)$ gives $w(arrow(mu)(arrow(i))) = w(arrow(mu)(w(o))) = w(o) = arrow(i)$ and $arrow(mu)(arrow(i)) = o$. #qed

For a valid $T$-slot process $w$ and an input $x in \{0, 1\}^n$, let $o_x in \{0, 1\}^T$ be the unique fixed point of $arrow(O)_x compose w$, where $arrow(O)_x = (O_x, dots, O_x)$. The output of the process on $x$ is $w * arrow(O)_x := w_F (o_x) in \{0, 1\}$. A valid $T$-slot process $w$ _computes_ $f : calD -> \{0, 1\}$ ($calD subset.eq \{0, 1\}^n$) if $w * arrow(O)_x = f(x)$ for every $x in calD$, and $DGen(f)$ is the minimum $T$ for which such a process exists.

= Nested subcube-packing process theorem

A _subcube_ $C subset.eq \{0, 1\}^T$ is a nonempty set of the form $C = \{o in \{0, 1\}^T : forall k in fix(C), space o_k = alpha_k\}$ for some subset $fix(C) subset.eq [T]$ (the _fixed coordinates_ of $C$) and assignment $alpha in \{0, 1\}^(fix(C))$. Its _free coordinates_ are $free(C) := [T] without fix(C)$, its _codimension_ is $|fix(C)|$, and its _dimension_ is $|free(C)|$.

Let $calC = \{C_1, dots, C_r\}$ be any collection of pairwise disjoint subcubes of $\{0, 1\}^T$, and let $h : \{0, 1\}^T -> \{0, 1\}$ be any Boolean function. For each $C in calC$, let $calI_C$ be a finite index set and let
$ w^((C)) = ((w_k^((C)))_(k in free(C)), space w_F^((C))) : \{0, 1\}^(free(C)) -> calI_C^(free(C)) times \{0, 1\} $
be a valid $|free(C)|$-slot classical-deterministic process function computing a total Boolean function $f_C : \{0, 1\}^(calI_C) -> \{0, 1\}$ (if $free(C) = emptyset$, then $w_F^((C)) in \{0, 1\}$ is a constant). Let $X = \{x_1, dots, x_T\}$ and form the disjoint union of variable sets $calI := X union.sq union.sq.big_(C in calC) calI_C$. Define $w_calC = (w_1, dots, w_T, w_F) : \{0, 1\}^T -> calI^T times \{0, 1\}$ for every $o in \{0, 1\}^T$ by:
- If $o in.not union.big_(C in calC) C$: $w_k (o) := x_k$ for all $k in [T]$, and $w_F (o) := h(o)$.
- If $o in C$ for the unique $C in calC$:
  $ w_k (o) := cases(x_k & "if " k in fix(C), w_k^((C))(o|_(free(C))) & "if " k in free(C)), wide w_F (o) := w_F^((C))(o|_(free(C))). $

*Proof of Theorem 1.* By Lemma 0, fix an arbitrary tuple $arrow(mu) = (mu_1, dots, mu_T) in (\{0, 1\}^calI)^T$; we show that there is a unique $o in \{0, 1\}^T$ satisfying $mu_k (w_k (o)) = o_k$ for all $k in [T]$. Define $o^((0)) := (mu_1 (x_1), dots, mu_T (x_T)) in \{0, 1\}^T$.

_Case 1: $o^((0)) in.not union.big_(C in calC) C$._
- _Existence:_ For $o = o^((0))$, $w_k (o^((0))) = x_k$ for every $k in [T]$, so $mu_k (w_k (o^((0)))) = mu_k (x_k) = o_k^((0))$. Thus $o^((0))$ is a fixed point.
- _Uniqueness:_ Let $o in \{0, 1\}^T$ be any fixed point. If $o in.not union.big calC$, then $w_k (o) = x_k$ for all $k$, forcing $o_k = mu_k (x_k) = o_k^((0))$ for all $k$, so $o = o^((0))$. If instead $o in C$ for some $C in calC$, then for every $k in fix(C)$ we have $w_k (o) = x_k$ and hence $o_k = mu_k (x_k) = o_k^((0))$. Since membership in $C$ depends solely on coordinates in $fix(C)$, $o|_(fix(C)) = o^((0))|_(fix(C))$ implies $o^((0)) in C$, contradicting $o^((0)) in.not union.big calC$.

_Case 2: $o^((0)) in C^*$ for some (necessarily unique, by pairwise disjointness) $C^* in calC$._
Consider the restricted operations $arrow(mu)^((C^*)) := (mu_k|_(calI_(C^*)))_(k in free(C^*))$. Since $w^((C^*))$ is a valid $|free(C^*)|$-slot process function, Lemma 0 yields a unique $u^* in \{0, 1\}^(free(C^*))$ such that $mu_k (w_k^((C^*))(u^*)) = u_k^*$ for all $k in free(C^*)$.
- _Existence:_ Define $o^* in \{0, 1\}^T$ by $o_k^* := o_k^((0))$ for $k in fix(C^*)$ and $o_k^* := u_k^*$ for $k in free(C^*)$. Since $o^*|_(fix(C^*)) = o^((0))|_(fix(C^*))$ and $o^((0)) in C^*$, we have $o^* in C^*$. Therefore:
  - for $k in fix(C^*)$, $mu_k (w_k (o^*)) = mu_k (x_k) = o_k^((0)) = o_k^*$;
  - for $k in free(C^*)$, $mu_k (w_k (o^*)) = mu_k (w_k^((C^*))(u^*)) = u_k^* = o_k^*$.
  Hence $o^*$ is a fixed point.
- _Uniqueness:_ Let $o in \{0, 1\}^T$ be any fixed point. If $o in.not union.big calC$, then $o = o^((0)) in C^*$, a contradiction. Thus $o in C$ for some $C in calC$. For every $k in fix(C)$, $o_k = mu_k (x_k) = o_k^((0))$, so $o^((0)) in C$. By pairwise disjointness of $calC$, $C = C^*$. Consequently $o|_(fix(C^*)) = o^((0))|_(fix(C^*))$, and $u := o|_(free(C^*))$ satisfies $mu_k (w_k^((C^*))(u)) = u_k$ for all $k in free(C^*)$. By uniqueness of $u^*$, $u = u^*$ and hence $o = o^*$.

Thus $w_calC$ is a valid $T$-slot process function (and in particular has zero self-dependence: if $o$ and $o' = o plus.o e_k$ differ only in coordinate $k$, pairwise disjointness ensures that either both lie in the same $C$ with $k in free(C)$ — where $w_k^((C))$ is independent of $o_k$ — or neither does, giving $w_k (o) = x_k = w_k (o')$).

Finally, to see that $w_calC$ computes $F$, set $mu_k = O_((x, y))$ for all $k in [T]$, so $o^((0)) = x$. If $x in.not union.big calC$, the unique fixed point is $o = x$ and $w_F (x) = h(x) = F(x, y)$. If $x in C^*$, the unique fixed point $o^*$ has $o^*|_(free(C^*)) = u^*$ equal to the unique fixed point of $arrow(O)_(y^((C^*))) compose w^((C^*))$, so $w_F (o^*) = w_F^((C^*))(u^*) = w^((C^*)) * arrow(O)_(y^((C^*))) = f_(C^*) (y^((C^*))) = F(x, y)$. #qed

= Near-$3\/2$-power separation for total Boolean functions

== Resilience and the nested lower-bound lemma

*Definition (Resilient Subcube Packing).* A collection $calC$ of pairwise disjoint subcubes of $\{0, 1\}^T$ is _$(q, K)$-resilient_ if there exists a deterministic adversary strategy for answering queries to $x in \{0, 1\}^T$ such that after any sequence of at most $q$ queries, at least $K$ distinct subcubes $C in calC$ remain consistent with all answers given so far (i.e., each contains at least one $x in \{0, 1\}^T$ agreeing with all answered bits).

*Lemma 2.1 (Nested Subcube-Packing Lower Bound).* _Let $calC$ be a $(q, K)$-resilient collection of pairwise disjoint subcubes of $\{0, 1\}^T$ with $max_(C in calC) |fix(C)| <= k$. Let $g : \{0, 1\}^(n') -> \{0, 1\}$ be any total Boolean function with $D(g) = d$ and $DGen(g) <= T - k$. Define $F = calC diamond.small g$ on $X union.sq union.sq.big_(C in calC) Y^((C))$ (with $|X| = T$, $|Y^((C))| = n'$) by $F(x, y) := g(y^((C)))$ if $x in C$ ($C in calC$) and $F(x, y) := 0$ if $x in.not union.big calC$. Then:_
1. $DGen(F) <= T$.
2. $D(F) >= min(q + d, space K dot d)$. _In particular, if $K >= q + 1$ and $d >= 1$, then $D(F) >= q + d$._

_Proof._ (1) Every $C in calC$ has $|free(C)| = T - |fix(C)| >= T - k >= DGen(g)$, so we may place a valid $|free(C)|$-slot process for $g$ on $Y^((C))$ (padding any unused slots with fixed dummy queries) and apply Theorem 1 with $h equiv 0$.

(2) Let $calT$ be any deterministic decision tree computing $F$. Define an adversary answering queries along a root-to-leaf path of $calT$ as follows:
- Independently for each $C in calC$, run an optimal adversary $calA_C$ for $g$ on queries to $Y^((C))$ (so while fewer than $d$ queries have been made to $Y^((C))$, both $g = 0$ and $g = 1$ remain consistent with all answers to $Y^((C))$).
- On queries to $X$, while fewer than $q$ queries to $X$ have been made, answer using the $(q, K)$-resilience adversary $calA_X$.
- If the path makes a $q$-th query to $X$, then by $(q, K)$-resilience there exist at least $K$ distinct subcubes $C_1, dots, C_K in calC$ consistent with the $q$ answers to $X$. Fix one such subcube $C^*$ and one consistent assignment $x^* in C^*$, and answer all subsequent queries to $X$ according to $x^*$.

Follow this adversary to a leaf $ell$ of $calT$. Let $Q_x$ be the number of queries to $X$ on the path to $ell$, and let $Q_(y, C)$ be the number of queries to $Y^((C))$.
- _Case 1 ($Q_x < q$):_ At leaf $ell$, at least $K$ distinct subcubes $C_1, dots, C_K in calC$ remain consistent with all answers to $X$. For every $j in [K]$, we must have $Q_(y, C_j) >= d$: otherwise, completing $X$ to a point in $C_j$ and completing $Y^((C_j))$ in two ways giving $g(y^((C_j))) = 0$ and $g(y^((C_j))) = 1$ yields two inputs reaching $ell$ with opposite values of $F$, contradicting correctness of $calT$. Because the variable sets $Y^((C_j))$ are pairwise disjoint, the leaf depth is $Q_x + sum_C Q_(y, C) >= sum_(j=1)^K Q_(y, C_j) >= K dot d$.
- _Case 2 ($Q_x >= q$):_ At leaf $ell$, $x^* in C^*$ is consistent with all answers to $X$, so by the same argument $Q_(y, C^*) >= d$. Hence the leaf depth is $Q_x + sum_C Q_(y, C) >= q + Q_(y, C^*) >= q + d$.

Therefore $depth(calT) >= min(q + d, K dot d)$. If $K >= q + 1$ and $d >= 1$, then $K dot d >= (q + 1) d = q d + d >= q + d$. #qed

== Explicit binary-tree pointer packing $calC_m$

For any integer $m >= 4$, let $ell_m := ceil(log_2(m^2 + 1))$, and fix an injective encoding of ${bot} union ([m] times [m])$ into ${0, 1}^(ell_m)$ with $bot$ encoded as $0^(ell_m)$. Consider an $m times m$ grid of cells $(r, c) in [m] times [m]$, where each cell $(r, c)$ holds one bit $b_(r, c) in \{0, 1\}$ and two pointers $p_(r, c)^((L)), p_(r, c)^((R)) in \{0, 1\}^(ell_m)$. The total number of variables in the grid is
$ T_m := m^2 (2 ell_m + 1). $

Define the family $calC_m$ of subcubes of $\{0, 1\}^(T_m)$ as follows. Each subcube $C = C(c^*, r_0, calT) in calC_m$ is specified by a column $c^* in [m]$, a starting row $r_0 in [m]$, and a rooted ordered binary tree $calT$ on $m - 1$ nodes with root $v_"root"$, where each node $v in V(calT)$ carries a cell label $lab(v) = (r_v, c_v) in [m] times ([m] without \{c^*\})$ such that $v |-> c_v$ is a bijection from $V(calT)$ onto $[m] without \{c^*\}$. The subcube $C(c^*, r_0, calT)$ fixes exactly $2m - 1$ cells (i.e., $k_m := (2m - 1)(2 ell_m + 1)$ bits):
1. For every $r in [m] without \{r_0\}$: $b_(r, c^*) = 1$, $p_(r, c^*)^((L)) = bot$, $p_(r, c^*)^((R)) = bot$.
2. At $(r_0, c^*)$: $b_(r_0, c^*) = 1$, $p_(r_0, c^*)^((L)) = lab(v_"root")$, $p_(r_0, c^*)^((R)) = bot$.
3. For every node $v in V(calT)$ with $lab(v) = (r_v, c_v)$: $b_(r_v, c_v) = 0$, $p_(r_v, c_v)^((L)) = lab(leftc(v))$ (or $bot$ if absent), and $p_(r_v, c_v)^((R)) = lab(rightc(v))$ (or $bot$ if absent).

*Lemma 2.2 (Properties of $calC_m$).* _For every integer $m >= 4$:_
1. _Every $C in calC_m$ has codimension $k_m = (2m - 1)(2 ell_m + 1) < T_m$._
2. _The subcubes in $calC_m$ are pairwise disjoint._
3. _$calC_m$ is $(q_m, K_m)$-resilient with_
   $ q_m := floor(m^2 / 4) - 1, wide K_m := ceil((m + 1) / 2) dot ceil(m / 2)^(ceil((m + 1)\/2)) >= q_m + 1. $

_Proof._ (1) Column $c^*$ contributes $m$ cells and $V(calT)$ contributes $m - 1$ cells in columns $[m] without \{c^*\}$, all distinct, each fixing $2 ell_m + 1$ bits. Thus $k_m = (2m - 1)(2 ell_m + 1) < m^2 (2 ell_m + 1) = T_m$ for all $m >= 4$.

(2) Let $C = C(c^*, r_0, calT)$ and $C' = C(c'^*, r'_0, calT')$ be distinct subcubes in $calC_m$.
- If $c^* != c'^*$: $calT$ has a node $v$ with $c_v = c'^*$, so $C$ fixes $b_(r_v, c'^*) = 0$ while $C'$ fixes $b_(r_v, c'^*) = 1$; hence $C inter C' = emptyset$.
- If $c^* = c'^*$ and $r_0 != r'_0$: $C$ fixes $p_(r_0, c^*)^((L)) = lab(v_"root") != bot$, whereas $C'$ fixes $p_(r_0, c^*)^((L)) = bot$; hence $C inter C' = emptyset$.
- If $c^* = c'^*$ and $r_0 = r'_0$, then $calT != calT'$. If $lab(v_"root") != lab(v'_"root")$, they disagree on $p_(r_0, c^*)^((L))$. Otherwise, let $v$ be a node of minimum depth present with the same cell label $(r_v, c_v)$ in both trees whose left or right child label differs (possibly $bot$ versus non-$bot$); then $C$ and $C'$ disagree on $p_(r_v, c_v)^((L))$ or $p_(r_v, c_v)^((R))$. Thus $C inter C' = emptyset$.

(3) Define the adversary $calA_X$ on queries to $\{0, 1\}^(T_m)$: call a cell $(r, c)$ _touched_ once at least one of its $2 ell_m + 1$ bits is queried. When $(r, c)$ is touched for the first time, let $t_c$ be the number of previously touched cells in column $c$:
- If $t_c < floor(m\/2)$, commit the entire cell to $(b_(r, c), p_(r, c)^((L)), p_(r, c)^((R))) = (1, bot, bot)$.
- If $t_c >= floor(m\/2)$, commit the entire cell to $(b_(r, c), p_(r, c)^((L)), p_(r, c)^((R))) = (0, bot, bot)$.
Answer all subsequent queries to $(r, c)$ consistently with this commitment.

After any $q <= q_m = floor(m^2\/4) - 1$ queries, at most $q_m$ cells are touched. Call column $c$ _heavy_ if at least $floor(m\/2) + 1$ of its cells are touched, and _light_ otherwise. Let $H$ be the number of heavy columns and $L = m - H$ the number of light columns.
- If $H >= ceil(m\/2)$, then the total number of touched cells would be at least
  $ ceil(m / 2) (floor(m / 2) + 1) >= m^2 / 4 > q_m, $
  a contradiction (for $m = 2a$, $a(a + 1) = a^2 + a > a^2 - 1$; for $m = 2a + 1$, $(a + 1)^2 = a^2 + 2a + 1 > a^2 + a - 1$).
- Therefore $H <= ceil(m\/2) - 1 = floor((m - 1)\/2)$, and hence
  $ L = m - H >= ceil((m + 1) / 2) >= 3 quad ("for " m >= 4), wide L - 1 >= floor((m - 1) / 2) >= H. $
- Every heavy column $h$ has at least one touched cell committed to $(0, bot, bot)$; fix one such cell $(r'_h, h)$.
- Every light column $c$ has all touched cells committed to $(1, bot, bot)$, and at least $m - floor(m\/2) = ceil(m\/2)$ _untouched_ cells.

Now construct a family of consistent subcubes in $calC_m$:
- Choose any light column $c^*$ ($L$ choices) and any untouched row $r_0$ in column $c^*$ (at least $ceil(m\/2)$ choices).
- List the remaining $L - 1 >= 2$ light columns as $c_1 < dots < c_(L - 1)$ and the $H <= L - 1$ heavy columns as $h_1 < dots < h_H$.
- For each $i in [L - 1]$, independently choose any untouched row $r_i$ in column $c_i$ (at least $ceil(m\/2)$ choices each).
- Form the _caterpillar binary tree_ $calT$ with root $(r_1, c_1)$: for each $i in [L - 1]$, the left child of $(r_i, c_i)$ is $(r_(i + 1), c_(i + 1))$ (or $bot$ if $i = L - 1$), and the right child of $(r_i, c_i)$ is $(r'_(h_i), h_i)$ (if $i <= H$) or $bot$ (if $i > H$); each heavy node $(r'_(h_i), h_i)$ is a leaf (both children $bot$).

Every cell fixed by $C(c^*, r_0, calT)$ is either untouched (hence consistent with any assignment), a touched cell in the light column $c^*$ fixed to $(1, bot, bot)$, or a heavy leaf $(r'_(h_i), h_i)$ fixed to $(0, bot, bot)$ — all completely consistent with $calA_X$. Distinct choices of $(c^*, r_0, r_1, dots, r_(L - 1))$ yield distinct subcubes in $calC_m$, giving at least
$ L dot ceil(m / 2)^L >= ceil((m + 1) / 2) dot ceil(m / 2)^(ceil((m + 1)\/2)) = K_m $
consistent subcubes. Finally, $K_4 = 3 dot 2^3 = 24 >= 4 = q_4 + 1$, and for $m >= 5$ we have $K_m >= (m\/2) dot 2^(m\/2) >= m^2\/4 >= q_m + 1$. #qed

== Recursive construction and proof of Theorem 2

*Proof of Theorem 2.* Define $F_T$ recursively on the integer parameter $T >= 1$:
- _Base case ($1 <= T < T_4 = 176$):_ Let $F_T (z_1, dots, z_T) := z_1 plus.o dots plus.o z_T$, which satisfies $DGen(F_T) = D(F_T) = T >= 1$.
- _Recursive step ($T >= T_4$):_ Let $m = m(T) >= 4$ be the largest integer such that $T_m = m^2 (2 ell_m + 1) <= T$. Embed $calC_m$ into $\{0, 1\}^T$ by leaving the last $T - T_m$ coordinates free in every $C in calC_m$, so each $C in calC_m$ retains codimension $k_m = (2m - 1)(2 ell_m + 1)$ and $T - k_m >= T_m - k_m >= T_4 - k_4 = 176 - 77 = 99 >= 1$ free coordinates. Set $F_T := calC_m diamond.small F_(T - k_m)$.

By induction using Lemmas 2.1 and 2.2 (since $K_m >= q_m + 1$ and $D(F_(T - k_m)) >= 1$), we obtain
$ DGen(F_T) <= T wide "and" wide D(F_T) >= q_(m(T)) + D(F_(T - k_(m(T)))). $

Fix $T >= 2^16$ and consider the sequence $T_0 = T$, $T_(j + 1) = T_j - k_(m_j)$ with $m_j = m(T_j)$. For every index $j$ satisfying $T_j >= T\/2$:
1. Since $T_j >= T\/2 >= 2^15 = 32768 > 23552 = T_32$, we have $m_j >= 32$.
2. Since $m_j^2 <= T_(m_j) <= T_j <= T$, we have $ell_(m_j) = ceil(log_2(m_j^2 + 1)) <= log_2(T + 1) + 1 <= log_2 T + 2$, and thus $2 ell_(m_j) + 1 <= 2 log_2 T + 5 <= 3 log_2 T$ (using $log_2 T >= 16$).
3. Similarly, $(m_j + 1)^2 <= (33\/32)^2 m_j^2 < 1.1 m_j^2 <= 1.1 T$, so $2 ceil(log_2((m_j + 1)^2 + 1)) + 1 <= 2 log_2 T + 5$. By maximality of $m_j$,
   $ T / 2 <= T_j < (m_j + 1)^2 (2 ceil(log_2((m_j + 1)^2 + 1)) + 1) < 1.1 m_j^2 (2 log_2 T + 5) < 3 m_j^2 log_2 T, $
   where we used $1.1(2 log_2 T + 5) <= 1.1(2 + 5\/16) log_2 T = 2.54375 log_2 T < 3 log_2 T$. Hence $m_j^2 > T \/ (6 log_2 T)$.
4. Since $m_j >= 32$, $q_(m_j) = floor(m_j^2\/4) - 1 >= m_j^2\/4 - 2 >= m_j^2\/5 > T \/ (30 log_2 T)$.
5. Meanwhile, the slot drop per step satisfies
   $ k_(m_j) = (2 m_j - 1)(2 ell_(m_j) + 1) < 2 sqrt(m_j^2 (2 ell_(m_j) + 1)) dot sqrt(2 ell_(m_j) + 1) = 2 sqrt(T_(m_j) (2 ell_(m_j) + 1)) <= 2 sqrt(3 T log_2 T). $

Therefore, the number $s$ of steps with $T_j >= T\/2$ satisfies $s >= ceil((T\/2) \/ (2 sqrt(3 T log_2 T))) >= frac(1, 4 sqrt(3)) sqrt(T \/ log_2 T)$, and summing $q_(m_j)$ over these $s$ steps yields
$ D(F_T) >= sum_(j = 0)^(s - 1) q_(m_j) >= 1 / (4 sqrt(3)) sqrt(T / (log_2 T)) dot T / (30 log_2 T) = 1 / (120 sqrt(3)) dot T^(3\/2) / (log_2 T)^(3\/2). $
Inverting $D = D(F_T) >= c dot T^(3\/2) \/ (log_2 T)^(3\/2)$ gives $DGen(F_T) <= T = O(D(F_T)^(2\/3) log D(F_T))$. #qed

== Optimality of the $3\/2$ exponent for nested subcube packings

*Proof of Proposition 2.1.* Clearly $q(calC) <= T$ by querying all $T$ coordinates of $x$. To show $q(calC) <= k^2$, run the following elimination procedure: repeatedly select any surviving subcube $C in calC$ consistent with all answers obtained so far and query all of its unqueried coordinates in $fix(C)$ (at most $k$ queries). Either all answers match $C$ (so $x in C$, and we terminate), or $C$ is eliminated. In the latter case, every other surviving subcube $C' in calC$ is disjoint from $C$ and therefore shares at least one coordinate in $fix(C) inter fix(C')$ on which $C$ and $C'$ assign opposite values; hence the number of unqueried fixed coordinates of $C'$ strictly decreases by at least $1$. Since every subcube starts with at most $k$ unqueried fixed coordinates, after at most $k$ rounds of elimination either no subcube survives (so $x in.not union.big calC$) or a unique subcube $C'$ survives with $0$ unqueried fixed coordinates (meaning all of its fixed coordinates have already been queried and match $x$, so $x in C'$ is determined with $0$ additional queries). Thus $q(calC) <= k^2$, and therefore $q(calC) <= min(k^2, T)$.

Now let $M(T)$ denote the maximum deterministic query complexity of any total function built by nesting disjoint subcube packings via Theorem 1 on $T$ slots (with base case $M(0) = 0$). At a level with maximum codimension $k in [1, T]$, a decision tree first identifies the unique $C in calC$ containing $x$ (if any) in at most $min(k^2, T)$ queries: if $x in C$, it then evaluates the inner $(T - k)$-slot function in at most $M(T - k)$ queries; if $x in.not union.big calC$ and the fallback function $h(x)$ is non-constant, evaluating $h(x)$ requires at most $T$ total queries to $X$, which is still at most $T <= frac(2, 3) T^(3\/2) + T$. Hence
$ M(T) <= max_(1 <= k <= T) (min(k^2, T) + M(T - k)). $
We prove $M(T) <= frac(2, 3) T^(3\/2) + T$ by induction on $T >= 0$ (trivial for $T = 0$). It suffices to verify that for all integers $1 <= k <= T$,
$ min(k^2, T) <= 2 / 3 (T^(3\/2) - (T - k)^(3\/2)) + k. $
We consider two cases:
- _Case 1 ($k <= sqrt(T)$):_ Here $min(k^2, T) = k^2 <= k sqrt(T)$. Since $u |-> sqrt(u)$ is nondecreasing on $[T - k, T]$,
  $ 2 / 3 (T^(3\/2) - (T - k)^(3\/2)) = integral_(T - k)^T sqrt(u) dif u >= k sqrt(T - k). $
  Moreover, since $k <= sqrt(T)$,
  $ k (sqrt(T) - sqrt(T - k)) = k^2 / (sqrt(T) + sqrt(T - k)) <= k^2 / sqrt(T) <= k. $
  Adding the two inequalities yields $min(k^2, T) <= k sqrt(T) = k sqrt(T - k) + k(sqrt(T) - sqrt(T - k)) <= frac(2, 3)(T^(3\/2) - (T - k)^(3\/2)) + k$.
- _Case 2 ($k > sqrt(T)$):_ Here $min(k^2, T) = T$ and $T - k < T - sqrt(T) < T$, so
  $ 2 / 3 (T^(3\/2) - (T - k)^(3\/2)) = integral_(T - k)^T sqrt(u) dif u >= integral_(T - sqrt(T))^T sqrt(u) dif u >= sqrt(T) dot sqrt(T - sqrt(T)). $
  For every $T >= 1$, we have $sqrt(T(T - sqrt(T))) >= T - sqrt(T)$ (squaring both sides reduces to $T^2 - T^(3\/2) >= T^2 - 2 T^(3\/2) + T$, i.e., $T^(3\/2) >= T$, which holds for all $T >= 1$). Therefore,
  $ 2 / 3 (T^(3\/2) - (T - k)^(3\/2)) + k >= (T - sqrt(T)) + k > T = min(k^2, T). $

In both cases the step inequality holds, completing the induction and proving $M(T) <= frac(2, 3) T^(3\/2) + T$. #qed

= Sharp dichotomy for partial Boolean functions

*Proof of Theorem 3.*

*Part 1 (Globally Consistent Processes — Standard Model).* Let $T = DGen(f)$ and let $w : \{0, 1\}^T -> [n]^T times \{0, 1\}$ be a valid $T$-slot classical-deterministic process function computing $f$ on $calD subset.eq \{0, 1\}^n$. By Proposition 2 of \[1\], $w$ has a unique fixed point for _every_ operation tuple $arrow(mu) in (\{0, 1\}^([n]))^T$, and in particular for $arrow(O)_x$ for _every_ $x in \{0, 1\}^n$. Hence $F_w (x) := w * arrow(O)_x$ is a well-defined _total_ Boolean function $F_w : \{0, 1\}^n -> \{0, 1\}$ extending $f$ (i.e., $F_w|_calD = f$) with $DGen(F_w) <= T$. By Proposition 7 of \[1\], $C(F_w) <= DGen(F_w) <= T$, and by the classical certificate-to-decision-tree bound $D(F_w) <= C(F_w)^2$ \[4, 5, 6\], we obtain
$ D(f) <= D(F_w) <= C(F_w)^2 <= T^2 = (DGen(f))^2. $

*Part 2 (Promise-Consistent Processes).*
_Upper bound:_ For any promise-consistent $T$-slot process $w$, $f(x)$ depends only on the variables in $S := union.big_(o in \{0, 1\}^T) \{w_1 (o), dots, w_T (o)\}$. Clearly $|S| <= T dot 2^T$, and if each $w_k (o)$ is independent of $o_k$, then $|Im(w_k)| <= 2^(T - 1)$ and hence $|S| <= T dot 2^(T - 1)$. Querying all variables in $S$ determines $f(x)$, so $D(f) <= |S|$.

_Explicit exponential lower bound:_ Fix $T >= 2$, and index $n = T dot 2^(T - 1)$ Boolean variables by pairs $(j, u) in [T] times \{0, 1\}^(T - 1)$. Define the background string $z in \{0, 1\}^n$ by
$ z_(1, u) := 1 plus.o plus.o.big_(i = 1)^(T - 1) u_i, wide z_(j, u) := plus.o.big_(i = 1)^(T - 1) u_i quad (2 <= j <= T). $
For each $c in \{0, 1\}^T$, write $c_(-j) in \{0, 1\}^(T - 1)$ for $c$ with coordinate $j$ deleted, and define $x^((c)) in \{0, 1\}^n$ by
$ x_(j, u)^((c)) := cases(c_j & "if " u = c_(-j), z_(j, u) & "if " u != c_(-j)). $
Define the promise-consistent $T$-slot process $w$ with zero self-dependence by $w_j (o) := (j, o_(-j))$ for $j in [T]$ and $w_F (o) := o_T$.

We first verify that for every $c in \{0, 1\}^T$, $o = c$ is the _unique_ fixed point of $arrow(O)_(x^((c))) compose w$:
- _Existence:_ For every $j in [T]$, $x_(j, c_(-j))^((c)) = c_j$, so $o = c$ is a fixed point.
- _Uniqueness:_ Suppose $o in \{0, 1\}^T$ is a fixed point with $o != c$.
  - If $o$ differs from $c$ in exactly one coordinate $j^*$, then $o_(-j^*) = c_(-j^*)$, forcing $o_(j^*) = x_(j^*, c_(-j^*))^((c)) = c_(j^*)$, a contradiction.
  - If $o$ differs from $c$ in at least two coordinates, then $o_(-1) != c_(-1)$ and $o_(-2) != c_(-2)$. Hence $o_1 = z_(1, o_(-1)) = 1 plus.o plus.o.big_(i != 1) o_i$ (forcing $plus.o.big_(i = 1)^T o_i = 1$) while $o_2 = z_(2, o_(-2)) = plus.o.big_(i != 2) o_i$ (forcing $plus.o.big_(i = 1)^T o_i = 0$), a contradiction.

In particular, the map $c |-> x^((c))$ is injective (if $x^((c)) = x^((c'))$, then $arrow(O)_(x^((c))) compose w = arrow(O)_(x^((c'))) compose w$ has the same unique fixed point, forcing $c = c'$). Therefore $g_T : calD_T -> \{0, 1\}$ on $calD_T := \{x^((c)) : c in \{0, 1\}^T\}$ given by $g_T (x^((c))) := c_T$ is well-defined, and $w$ computes $g_T$ on $calD_T$ since $w_F (c) = c_T = g_T (x^((c)))$, proving $DGenProm(g_T) <= T$.

Finally, to lower-bound $D(g_T)$, consider the adversary that answers every query $(j, u) in [T] times \{0, 1\}^(T - 1)$ with the background bit $z_(j, u)$. For any $c in \{0, 1\}^T$, we have $x_(j, u)^((c)) = z_(j, u)$ unless $u = c_(-j)$ and $c_j = 1 - z_(j, u)$. Thus each query $(j, u)$ eliminates _exactly one_ string $c in \{0, 1\}^T$ — namely the unique $c$ with $c_(-j) = u$ and $c_j = 1 - z_(j, u)$ — and therefore eliminates at most one string from $\{c in \{0, 1\}^T : c_T = 0\}$ and at most one string from $\{c in \{0, 1\}^T : c_T = 1\}$ (each of size $2^(T - 1)$). After any $q < 2^(T - 1)$ queries, at least $2^(T - 1) - q >= 1$ string $c^((0))$ with $c_T^((0)) = 0$ and at least $2^(T - 1) - q >= 1$ string $c^((1))$ with $c_T^((1)) = 1$ remain consistent with all answers. Consequently, $D(g_T) >= 2^(T - 1)$. #qed

= Computational verification and concluding remarks

The accompanying standalone Python script `verify_ico_query.py` runs under `python -W error -B` with exit code $0$ and independently verifies all constructions and bounds across five suites:
1. _Suite 1 (Theorem 1):_ Exhaustively verifies zero self-dependence and unique fixed points across all $2,048$ operation tuples $arrow(mu)$ for a nested $Q_4$ packing (combining 1-subcubes, 2-subcubes, and sequential decision trees), all $256$ tuples for an adversarial $Q_4$ packing where every slot is fixed in some subcube and free in another, and all $16,384$ tuples for a 3-slot Lugano process nested inside a $Q_5$ subcube packing.
2. _Suite 2 (Lemma 2.2):_ Verifies $k_m < T_m$, the heavy/light column bounds, and $K_m >= q_m + 1$ for all $m in [4..200]$, and tests the caterpillar adversary across $m in \{4, 5, 6, 7, 8, 12, 16\}$ ($100$ trials per $m$, including half-column-plus-one, full-column, and random attacks), confirming bit-level subcube consistency and exact codimension $k_m = (2m - 1)(2 ell_m + 1)$.
3. _Suite 3 (Theorem 2):_ Simulates the exact recurrence $D_"lb"(T)$ up to $T = 10^9$ (Table 2), confirming that the explicit bound $frac(1, 120 sqrt(3)) T^(3\/2) \/ (log_2 T)^(3\/2)$ holds with $> 8 times$ headroom across the entire tested range.
4. _Suite 4 (Proposition 2.1):_ Exhaustively verifies the step inequality $min(k^2, T) <= frac(2, 3)(T^(3\/2) - (T - k)^(3\/2)) + k$ for all $1 <= k <= T <= 2000$ (minimum slack $2\/3$ at $T = 1, k = 1$), and computes the exact DP $M(500) = 7,458 <= 7,953.56 = frac(2, 3) dot 500^(3\/2) + 500$.
5. _Suite 5 (Theorem 3(2)):_ Exhaustively verifies injectivity of $c |-> x^((c))$, uniqueness of the fixed point $o = c$, and exact single-string elimination per background query for all $T in \{2, 3, 4, 5, 6\}$.

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto, auto),
  inset: 3.4pt,
  align: (right, right, right, right, right),
  stroke: 0.45pt + luma(160),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Slots $T$*], [*Recursion Steps*], [*Lower Bound $D_"lb"(T)$*], [*Coeff. $D_"lb" \/ (T^(3\/2) \/ (log_2 T)^(3\/2))$*], [*Headroom vs. $1\/(120 sqrt(3))$*],
  [$65,536$], [$56$], [$13,106$], [$0.049995$], [$10.39 times$],
  [$10^5$], [$69$], [$23,078$], [$0.049401$], [$10.27 times$],
  [$10^6$], [$197$], [$513,315$], [$0.045677$], [$9.49 times$],
  [$10^7$], [$560$], [$12,270,382$], [$0.043510$], [$9.04 times$],
  [$10^8$], [$1,623$], [$304,272,714$], [$0.041685$], [$8.66 times$],
  [$10^9$], [$4,752$], [$7,791,940,725$], [$0.040280$], [$8.37 times$],
)
]
#v(0.2em)
#align(center)[#text(size: 8.2pt)[*Table 2:* Exact simulation of the Theorem 2 recurrence $D_"lb"(T)$ up to $T = 10^9$, compared with the explicit constant $1\/(120 sqrt(3)) approx 0.004811$.]]
]

*Concluding remarks.* Closing the remaining gap between $D(F) = tilde(Omega)(DGen(F)^(3\/2))$ and the quadratic ceiling $D(F) <= (DGen(F))^2$ for total Boolean functions is an intriguing open problem. Proposition 2.1 shows that surpassing the $3\/2$ exponent requires going beyond nested disjoint subcube packings (where each level fixes $k$ coordinates of a $T$-bit control string before recursing on the remaining $T - k$ slots) to genuinely non-subcube or overlapping causal structures.

#v(0.30em)
#heading(level: 1, numbering: none)[References]
#set par(hanging-indent: 1.5em, first-line-indent: 0em, spacing: 0.38em)
#set text(size: 8.6pt)

\[1\] A. A. Abbott, M. Mhalla, and P. Pocreau. _Classical and quantum query complexity of Boolean functions under indefinite causal order._ Preprint, arXiv:2506.05187, June 2025; also in _Electronic Proceedings in Theoretical Computer Science (EPTCS)_, 2025.

\[2\] Ä. Baumeler, A. Feix, and S. Wolf. _Maximal incompatibility of locally classical behavior and global causal order in multiparty scenarios._ Physical Review A, 90(4):042106, 2014.

\[3\] Ä. Baumeler and S. Wolf. _Device-independent test of causal order and relations to fixed-points._ New Journal of Physics, 18(3):035014, 2016.

\[4\] M. Blum and R. Impagliazzo. _Generic oracles and oracle classes._ In _Proc. 28th Annual Symposium on Foundations of Computer Science (FOCS)_, pages 118–126, 1987.

\[5\] J. Hartmanis and L. A. Hemachandra. _One-way functions, robustness, and the non-isomorphism of NP-complete sets._ In _Proc. 2nd Annual Conference on Structure in Complexity Theory_, pages 160–174, 1987.

\[6\] G. Tardos. _Query complexity, or why is it difficult to separate $op("NP")^A inter op("coNP")^A$ from $op("P")^A$ by random oracles $A$?_ Combinatorica, 9(4):385–392, 1989.

\[7\] M. Göös, T. Pitassi, and T. Watson. _Deterministic communication vs. partition number._ SIAM Journal on Computing, 47(6):2435–2450, 2018.
