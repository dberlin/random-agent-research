#let author = "Daniel Berlin"
#let title = "Two-Sided Aaronson–Ambainis Concentration and Polynomial Classical Simulation in the Random Permutation Model and on the Boolean Slice"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.98in, y: 0.86in), numbering: "1")
#set text(size: 10.6pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.53em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.2pt)

#let RR = $bb(R)$
#let EE = $bb(E)$
#let PP = $Pr$
#let Var = $op("Var")$
#let sgn = $op("sgn")$
#let fix = $op("fix")$
#let id = $op("id")$
#let Unif = $sans("Unif")$
#let fwd = $upright("fwd")$
#let inv = $upright("inv")$
#let hist = $upright("hist")$
#let mix = $upright("mix")$
#let supp = $op("supp")$
#let Inf = $op("Inf")$

#let thmbox(heading-text, body) = block(
  breakable: false,
  inset: (left: 9pt, right: 7pt, top: 6pt, bottom: 6pt),
  stroke: (left: 2pt + luma(60)),
  fill: luma(248),
  width: 100%,
)[
  *#heading-text.* #body
]

#align(center)[
  #text(size: 16pt, weight: "bold", hyphenate: false)[
    Two-Sided Aaronson–Ambainis Concentration and Polynomial Classical Simulation\
    in the Random Permutation Model and on the Boolean Slice
  ]
  #v(0.35em)
  #author \
  26 December 2026
]

#v(0.3em)

*Abstract.* We resolve the Random Permutation Model (RPM) open problem highlighted in `anthropics/crypto-notes` `000140` (`intro.tex`: _"though not for the values of a random permutation"_), establishing certificate-weight concentration and polynomial-query deterministic classical simulation of quantum query algorithms over both the symmetric group $S_n$ (with bidirectional forward and inverse oracle access) and the Boolean slice $binom([n], k)$. First, we show by a 1-query inverse counterexample ($f(pi) = bb(1)[pi^(-1)(1) <= floor(n\/2)]$) that one-sided small domain weights cannot imply concentration on $S_n$, and identify the exact *two-sided* small-weight condition requiring both $max_(i in [n]) EE_(pi ~ S_n)[W_i (pi)] <= xi$ and $max_(y in [n]) EE_(pi ~ S_n)[W_(pi^(-1)(y)) (pi)] <= xi$. Under this two-sided condition, we prove Theorem 1(a): bounded $b = 1$ certificate functions satisfy $(Var_(S_n) f)^(3\/2) <= O(L^2 xi) + O(L\/n)$, and $b = 2$ certificate functions satisfy the exponential tail bound $PP_(pi ~ S_n)[ |f(pi) - mu| > epsilon] <= 2 max(2^(-k), C L k \/ (epsilon^2 n))$ whenever $xi <= c epsilon^6 \/ (k^2 L^2)$, via a 50/50 mixed-involution walk on $S_n$ with spectral gap $lambda = O(1\/n)$ (combining exact sign-representation cancellation, exact $k in {1, 2}$ character ratios $<= 1\/(n-3)$, and Larsen–Shalev character bounds for $k >= 3$), exact subscript decoupling $iota(i) = (pi iota)^(-1)(pi(i))$, and the $b = 2 -> b = 1$ reduction $F(sigma) = max_pi (frac(1, 2)(f(pi) - mu)_+^2 - W(pi; sigma))$ preserving the upper-bound weights $W$. Coupling Theorem 1(a) with combined forward+inverse BBBV weights ($L = 4 T^2$) and a greedy algorithm that *actively re-establishes* both small-weight conditions on the restricted uniform bijection $S_(n-r)$, we obtain Theorem 1(b): every $T$-query bidirectional quantum algorithm $A^pi$ with acceptance probability $f(pi) in [0, 1]$ is approximated within $epsilon$ on all but a $delta$-fraction of $pi ~ S_n$ by a deterministic classical algorithm making at most $Q = O(T^6 log^3 (2\/delta) \/ epsilon^6)$ forward/inverse queries (for $n >= C(T^6 log^3 (2\/delta) \/ epsilon^6 + T^2 log(2\/delta) \/ (epsilon^2 delta))$). Second, we prove Theorem 2 on the Boolean slice $binom([n], k)$ ($p = k\/n$), using a random matching hybrid cube between $D_+ = {i : x_i = 1, y_i = 0}$ and $D_- = {i : x_i = 0, y_i = 1}$ together with a hypergeometric Chernoff split at $m(X, Y) >= frac(1, 2) p(1-p) n$ that resolves the small-$m$ obstruction and yields an $O(T^6 log^3 (2\/delta) \/ (epsilon^3 p^2 (1-p)^2))$-query deterministic classical simulator. Sixteen core algebraic, combinatorial, spectral, and analytic lemmas are machine-checked in Lean 4.36 (`RpmAaronsonAmbainis.lean`, `lake build --wfail`, zero warnings, zero `sorry`).

= Introduction and main results

A foundational question in quantum query complexity, initiated by Aaronson and Ambainis \[AA14\], asks when a $T$-query quantum algorithm $A^x$ can be simulated on average by a classical decision tree making only $op("poly")(T)$ queries to the oracle $x$. On product distributions $Omega^n$ (including the uniform Boolean hypercube ${0, 1}^n$ and the Random Oracle Model), `anthropics/crypto-notes` `000140` \[CN140\] established a sharp certificate-weight concentration theorem and deduced unconditional polynomial-query deterministic classical simulation of quantum query algorithms. However, `000140` (`intro.tex`) explicitly noted that its product-space framework stops short of permutations—_"though not for the values of a random permutation"_—leaving open whether quantum algorithms with access to a uniform random permutation $pi ~ S_n$ (the *Random Permutation Model*, RPM, central to symmetric-key cryptography and sponge/ideal-cipher analysis) admit polynomial-query classical simulation.

Extending Aaronson–Ambainis concentration from product spaces $Omega^n$ to the symmetric group $S_n$ and the Boolean slice $binom([n], k)$ encounters four genuine structural obstructions, each of which we resolve explicitly:

1. *Failure of one-sided small weights on $S_n$:* On a product space, controlling $max_i EE[W_i (x)] <= xi$ suffices for concentration. On $S_n$ with bidirectional (forward and inverse) oracle queries, this condition is *false*: the 1-query inverse algorithm $f(pi) = bb(1)[pi^(-1)(1) <= floor(n\/2)]$ has $Var_(S_n)(f) = 1\/4$ (for even $n$), yet admits $b = 1$ (and $b = 2$) certificate weights $W_i (pi) = bb(1)[pi(i) = 1]$ with total budget $L = 1$ and $max_(i in [n]) EE_(pi ~ S_n)[W_i (pi)] = 1\/n -> 0$ (Proposition 2.1). Concentration on $S_n$ therefore requires the *two-sided* small-weight condition:
   $ max_(i in [n]) EE_(pi ~ S_n)[W_i (pi)] <= xi quad "and" quad max_(y in [n]) EE_(pi ~ S_n)[W_(pi^(-1)(y))(pi)] <= xi. $
2. *Non-product correlation and the spectral gap of mixed involutions:* Replacing two independent product draws $(X, Y)$ by a coupled pair $(pi, pi iota)$ generated by a random involution $iota in S_n$ induces an $m$-dimensional hybrid Boolean cube ${pi_z : z in {0, 1}^m}$ whose edges are disjoint transpositions. A single conjugacy class of fixed-point-free involutions fails to mix the alternating character $sgn(iota) = (-1)^m$. We take a 50/50 mixture $mu_mix$ of uniform involutions with $m_1 = floor(n\/2)$ and $m_2 = floor(n\/2) - 1$ disjoint transpositions, killing $sgn$ identically and achieving spectral gap $lambda_mix = O(1\/n)$ on $L^2(S_n) minus.o bold(1)$ by combining exact character ratios for $k = n - max(lambda_1, lambda'_1) in {1, 2}$ with Larsen–Shalev's character bound \[LS08\] for $k >= 3$ (Theorem 3.1). Decoupling the cross-endpoint subscript via the exact identity $iota(i) = (pi iota)^(-1)(pi(i))$ then brings Expander Mixing to bear on both domain and range weights simultaneously.
3. *Absence of `000140`'s $b = 1$ certificate lemma on $S_n$ and active greedy re-establishment:* Because a single entry of a permutation cannot be altered without moving at least one other entry, `000140`'s $b = 1$ quantum certificate lemma (`lem:cert`) does not apply directly on $S_n$. Instead, we exploit the forward/inverse disagreement bijection $pi^(-1)(y) != sigma^(-1)(y) <=> pi(pi^(-1)(y)) != sigma(pi^(-1)(y))$ to construct $b = 2$ combined BBBV weights $W_i (pi) = 4 T sum_(t=1)^T (q_(t, i)^fwd (pi) + q_(t, pi(i))^inv (pi))$ of total weight $L = 4 T^2$, and pass to $b = 1$ via `000140` `prop:tail`'s infimal-convolution potential $F(sigma) = max_pi (frac(1, 2)(f(pi) - mu)_+^2 - W(pi; sigma))$, which preserves the *exact same* upper-bound weights $W$ and hence preserves both sides of the two-sided $xi$-smallness condition. Moreover, conditioning on a partial query history restricts $pi$ to a uniform bijection on $n - r$ remaining elements (isomorphic to $S_(n-r)$), under which small weights are *not* automatically preserved; our classical simulator instead *actively re-establishes* both domain and range small-weight bounds on $S_(n-r)$ via greedy forward/inverse queries, terminating within expected $L\/xi$ queries by optional stopping and within worst-case $O((L\/xi) log(2\/delta))$ queries by iterated Markov.
4. *Small-$m$ obstruction on the Boolean slice $binom([n], k)$:* On the slice $binom([n], k)$ ($p = k\/n$), coupling two independent draws $X, Y ~ binom([n], k)$ via a uniformly random matching between $D_+ = {i : X_i = 1, Y_i = 0}$ and $D_- = {i : X_i = 0, Y_i = 1}$ produces a hybrid cube of *random* dimension $m(X, Y) = |D_+| = |D_-|$ with mean $p(1-p) n$. When $m(X, Y)$ is unusually small, the ratio $n \/ m(X, Y)$ blows up (yielding a small-$m$ counterexample to naive unconditioned averaging). Splitting at $m(X, Y) >= frac(1, 2) p(1-p) n$ versus $m(X, Y) < frac(1, 2) p(1-p) n$ via the hypergeometric Chernoff bound resolves this obstruction cleanly, producing an explicit $O(L^2 e^(-frac(1, 4) p(1-p) n))$ variance floor and requiring $epsilon >= Omega(max(m_0 L, sqrt(m_0 L)) e^(-frac(1, 8) p(1-p) n))$.

== Main theorems

Throughout, $log$ denotes $log_2$ and $ln$ denotes the natural logarithm. For $f : S_n -> RR$ and $b in {1, 2}$, nonnegative functions $W_i : S_n -> RR_(>= 0)$ ($i in [n]$) are *$b$-certificate weights with budget $L$* if for all $pi, sigma in S_n$,
$ sum_(i=1)^n W_i (pi) <= L quad "and" quad |f(sigma) - f(pi)|^b <= W(pi; sigma) := sum_(i : pi(i) != sigma(i)) W_i (pi). $
They are *two-sided $xi$-small* if $max_(i in [n]) EE_(pi ~ S_n)[W_i (pi)] <= xi$ and $max_(y in [n]) EE_(pi ~ S_n)[W_(pi^(-1)(y))(pi)] <= xi$.

#thmbox("Theorem 1 (Two-Sided Aaronson–Ambainis Concentration and RPM Classical Simulation)")[
  There exist absolute constants $C, c > 0$ such that for all sufficiently large $n$:
  1. *(Part (a): Concentration on $S_n$.)* Let $f : S_n -> [0, 1]$ admit two-sided $xi$-small $b$-certificate weights $W$ with budget $L > 0$, and let $mu in [0, 1]$ be a median of $f(pi)$ under $pi ~ S_n$.
     - For $b = 1$:
       $ (Var_(S_n) f)^(3\/2) <= C L^2 xi + C frac(L, n). $
     - For $b = 2$: for every $epsilon in (0, 1]$ and integer $k >= 1$, whenever $xi <= c epsilon^6 \/ (k^2 L^2)$,
       $ PP_(pi ~ S_n)[ |f(pi) - mu| > epsilon] <= 2 max(2^(-k), thin frac(C L k, epsilon^2 n)). $
  2. *(Part (b): RPM Classical Simulation.)* Let $A$ be any $T$-query quantum algorithm ($T >= 1$) with bidirectional (forward and inverse) oracle access to a uniform random permutation $pi ~ S_n$, and let $f(pi) := PP[A^pi = 1] in [0, 1]$ be its acceptance probability. For any $epsilon in (0, 1]$ and $delta in (0, 1\/2]$ such that
     $ n >= C (frac(T^6 log^3 (2\/delta), epsilon^6) + frac(T^2 log(2\/delta), epsilon^2 delta)), $
     there exists a deterministic classical algorithm making at most
     $ Q = O(frac(T^6 log^3 (2\/delta), epsilon^6)) $
     adaptive forward and inverse queries to $pi$ whose output $hat(f)(pi) in [0, 1]$ (the exact conditional mean $EE[f(pi) mid(|) hist]$ at the reached leaf) satisfies
     $ PP_(pi ~ S_n)[ |hat(f)(pi) - f(pi)| > epsilon] <= delta. $
     In particular, if $A$ computes a Boolean function $g : S_n -> {0, 1}$ with error at most $1\/3$, then rounding $hat(f)(pi)$ at $1\/2$ (instantiated at $epsilon = 1\/6$) computes $g(pi)$ with error at most $delta$ over $pi ~ S_n$ using $O(T^6 log^3 (2\/delta))$ classical forward/inverse queries.
]

Our second main theorem establishes the analogous concentration and classical simulation results on the Boolean slice $binom([n], k) := {x in {0, 1}^n : sum_(i=1)^n x_i = k}$, where $b$-certificate weights satisfy $|f(y) - f(x)|^b <= sum_(i : x_i != y_i) W_i (x)$ and one-sided smallness $max_(i in [n]) EE_(x ~ binom([n], k))[W_i (x)] <= xi$ suffices.

#thmbox("Theorem 2 (Aaronson–Ambainis Concentration and Classical Simulation on the Boolean Slice)")[
  Let $1 <= k <= n - 1$ with $p := k \/ n in (0, 1)$, and let $f : binom([n], k) -> [0, 1]$ admit $xi$-small $b$-certificate weights $W$ with budget $L > 0$ and median $mu$. There exist absolute constants $C, c > 0$ such that:
  1. *(Concentration on $binom([n], k)$.)* For $b = 1$,
     $ (Var_(binom([n], k)) f)^(3\/2) <= C frac(L^2 xi, p^2 (1 - p)^2) + C L^2 e^(-frac(1, 4) p(1-p) n). $
     For $b = 1$ (and symmetrically for $b = 2$ via $F$), for every integer $m_0 >= 1$ and every $epsilon in (0, 1]$ with $epsilon >= C max(m_0 L, sqrt(m_0 L)) e^(-frac(1, 8) p(1-p) n)$, whenever $xi <= c epsilon^3 p^2 (1 - p)^2 \/ (m_0^2 L^2)$ (for $b = 1$) or $xi <= c epsilon^6 p^2 (1 - p)^2 \/ (m_0^2 L^2)$ (for $b = 2$),
     $ PP_(x ~ binom([n], k))[ |f(x) - mu| > epsilon] <= 2 max(2^(-m_0), thin C e^(-frac(1, 4) p(1-p) n)). $
  2. *(Classical Simulation on $binom([n], k)$.)* Let $A$ be any $T$-query quantum algorithm ($T >= 1$) with oracle access to $x ~ binom([n], k)$ and acceptance probability $f(x) = PP[A^x = 1] in [0, 1]$. For any $epsilon in (0, 1]$ and $delta in (0, 1\/2]$ such that $Q <= frac(1, 2) min(k, n - k)$ (for the query depth $Q$ below) and $epsilon >= C T^2 log(2\/delta) e^(-frac(1, 32) p(1-p) n)$, there is a deterministic classical algorithm making at most
     $ Q = O(frac(T^6 log^3 (2\/delta), epsilon^3 p^2 (1 - p)^2)) $
     adaptive queries to $x$ whose output $hat(f)(x) = EE[f(x) mid(|) hist] in [0, 1]$ satisfies $PP_(x ~ binom([n], k))[ |hat(f)(x) - f(x)| > epsilon] <= delta$.
]

== Related work and framing

Our results sit at the intersection of quantum query complexity, Boolean analysis on non-product domains, and ideal-permutation cryptography:

- *Aaronson–Ambainis and structured vs. unstructured speedups:* Aaronson and Ambainis \[AA14\] formulated the central conjecture that every bounded low-degree polynomial on ${0, 1}^n$ has an influential variable, showing this implies polynomial classical simulation of quantum query algorithms on *unstructured* (product) domains, and contrasting this with *structured* promise problems (such as Simon's problem or Period Finding) where exponential speedups occur. Ben-David \[BD16\] further mapped the structural requirements of promises that enable super-polynomial quantum speedups, while Chailloux \[Cha19\] studied *permutation-symmetric* Boolean functions $f(x_1, dots, x_n)$ (invariant under permuting input coordinates). We emphasize a crucial distinction from \[Cha19\]: in Theorem 1, $f : S_n -> [0, 1]$ is an *arbitrary* (not necessarily permutation-symmetric or conjugation-invariant) function of a uniformly random oracle permutation $pi ~ S_n$!
- *Inverse queries and tightness in the RPM:* In the Random Permutation Model, bidirectional (forward and inverse) oracle access is strictly more powerful than forward-only access for certain one-way inversion tasks, yet Theorem 1(b) proves that *no* super-polynomial average-case quantum speedup exists over $pi ~ S_n$ even with inverse queries. Conversely, Grover search (finding $i$ with $pi(i) = 1$, or inverting $pi^(-1)(1)$), collision-finding, and Simon-style planted-structure variants yield quadratic (or polynomial) quantum speedups in the RPM, so our $O(T^6 log^3(2\/delta) \/ epsilon^6)$ classical simulation is within a polynomial factor of tight.
- *Analysis on the Boolean slice:* Fourier analysis, hypercontractivity, and invariance principles on the Boolean slice $binom([n], k)$ were developed by Filmus \[Fil16a, Fil16b\]. While Filmus's orthogonal basis and hypercontractive inequalities control low-degree functions on $binom([n], k)$, Theorem 2 bypasses spectral bases entirely via the random matching hybrid cube and hypergeometric Chernoff split, directly transferring certificate-weight concentration from product cubes to the slice.

#figure(
  {
    set text(size: 9.2pt)
    set par(justify: false)
    table(
      columns: (20%, 30%, 24%, 26%),
      align: (left, left, left, left),
      stroke: (x, y) => if y == 0 { (bottom: 0.8pt + black, top: 0.8pt + black) } else if y == 3 { (bottom: 0.8pt + black) } else { none },
      inset: 5pt,
      [*Domain*], [*Small-Weight Condition*], [*Error Floor (Var / Tail)*], [*Classical Query Complexity*],
      [Product $Omega^n$ \[CN140\]], [One-sided: $max_i EE[W_i] <= xi$], [None ($0$ / $0$)], [$O(T^5 log^3(2\/delta) \/ epsilon^3)$],
      [*RPM $S_n$ (Thm. 1)*], [*Two-sided:* $max_i EE[W_i] <= xi$, \ $max_y EE[W_(pi^(-1)(y))] <= xi$], [Var: $O(L \/ n)$ \ Tail: $O(L k \/ (epsilon^2 n))$], [$O(T^6 log^3(2\/delta) \/ epsilon^6)$],
      [*Slice $binom([n], k)$ (Thm. 2)*], [One-sided: $max_i EE[W_i] <= xi$], [Var: $O(L^2 e^(-frac(1, 4) p(1-p) n))$ \ Tail: $O(e^(-frac(1, 4) p(1-p) n))$], [$O(T^6 log^3(2\/delta) \/ (epsilon^3 p^2 (1-p)^2))$],
    )
  },
  caption: [Comparison of certificate-weight concentration and deterministic classical simulation across product spaces, the Random Permutation Model $S_n$, and the Boolean slice $binom([n], k)$.],
) <tab:summary>

= Preliminaries, the one-sided counterexample, and bidirectional BBBV weights

== Bidirectional quantum query model on $S_n$

In the Random Permutation Model, an oracle $pi in S_n$ is drawn uniformly from the symmetric group $S_n$ on $[n] := {1, dots, n}$. A $T$-query quantum algorithm $A^pi$ alternates input-independent unitaries $U_0, U_1, dots, U_T$ with $T$ oracle calls, where each call $t in {1, dots, T}$ queries either the forward oracle $O_pi |i, y, w chevron.r = |i, y plus.o pi(i), w chevron.r$ or the inverse oracle $O_(pi^(-1)) |y, i, w chevron.r = |y, i plus.o pi^(-1)(y), w chevron.r$ (or a coherent controlled superposition of both). Let $|psi_t^pi chevron.r$ denote the unit state immediately before the $t$-th oracle call. For each $t in [T]$, let $q_(t, i)^fwd (pi) >= 0$ be the squared norm of the projection of $|psi_t^pi chevron.r$ onto basis states querying $i in [n]$ in the forward direction, and let $q_(t, y)^inv (pi) >= 0$ be the squared norm of the projection onto basis states querying $y in [n]$ in the inverse direction, so that $sum_(i=1)^n q_(t, i)^fwd (pi) + sum_(y=1)^n q_(t, y)^inv (pi) <= 1$. After $U_T$, measuring a designated output qubit yields acceptance probability $f(pi) := PP[A^pi = 1] = norm(Pi_1 |phi_T^pi chevron.r)_2^2 in [0, 1]$.

== Failure of one-sided small weights on $S_n$

Before developing the positive theory, we prove that the one-sided small-weight hypothesis of product spaces \[CN140\] fails completely on $S_n$.

*Proposition 2.1 (One-sided counterexample on $S_n$).* _For every even $n >= 2$, define $f : S_n -> {0, 1}$ by $f(pi) := bb(1)[pi^(-1)(1) <= n\/2]$, which is computable by a single classical (hence 1-query quantum) inverse query to $pi^(-1)(1)$. Define $W_i (pi) := bb(1)[pi(i) = 1]$ for $i in [n]$. Then:_
1. $sum_(i=1)^n W_i (pi) = 1$ _for all $pi in S_n$ (budget $L = 1$),_
2. $|f(sigma) - f(pi)|^b <= sum_(i : pi(i) != sigma(i)) W_i (pi)$ _for all $pi, sigma in S_n$ and every $b >= 1$,_
3. $max_(i in [n]) EE_(pi ~ S_n)[W_i (pi)] = 1\/n -> 0$, _yet $Var_(S_n)(f) = 1\/4$ and $EE_(pi ~ S_n)[W_(pi^(-1)(1))(pi)] = 1$._

*Proof.* For every $pi in S_n$, there is a unique index $i^* = pi^(-1)(1)$ with $pi(i^*) = 1$, so $sum_(i=1)^n W_i (pi) = 1$. If $pi, sigma in S_n$ satisfy $pi(i^*) = sigma(i^*)$, then $sigma(i^*) = 1$, hence $sigma^(-1)(1) = i^* = pi^(-1)(1)$ and $f(sigma) = f(pi)$. Contrapositively, whenever $f(sigma) != f(pi)$ we must have $pi(i^*) != sigma(i^*)$, so $sum_(i : pi(i) != sigma(i)) W_i (pi) >= W_(i^*)(pi) = 1 = |f(sigma) - f(pi)|^b$. Under uniform $pi ~ S_n$, $EE[W_i (pi)] = PP[pi(i) = 1] = 1\/n$ for every $i in [n]$, while $pi^(-1)(1)$ is uniform on $[n]$ so $PP[f(pi) = 1] = 1\/2$ and $Var_(S_n)(f) = 1\/4$. By contrast, the range weight at $y = 1$ is $W_(pi^(-1)(1))(pi) = bb(1)[pi(pi^(-1)(1)) = 1] = 1$ identically. #h(1fr) $square$

== Combined forward+inverse BBBV certificate weights on $S_n$

On product spaces, `000140` (`lem:cert`) constructs $b = 1$ certificate weights for quantum query algorithms by perturbing one coordinate at a time. On $S_n$, single-coordinate perturbation is impossible because every non-identity move alters at least two domain entries. We therefore work with $b = 2$ certificate weights derived directly from the Bennett–Bernstein–Brassard–Vazirani (BBBV) hybrid method \[BBBV97\].

*Lemma 2.2 (Combined forward+inverse BBBV weights on $S_n$).* _Let $A$ be a $T$-query quantum algorithm with bidirectional oracle access to $pi in S_n$ and acceptance probability $f(pi) = PP[A^pi = 1] in [0, 1]$. Define_
$ W_i (pi) := 4 T sum_(t=1)^T (q_(t, i)^fwd (pi) + q_(t, pi(i))^inv (pi)) >= 0 quad (i in [n]). $
_Then $sum_(i=1)^n W_i (pi) <= 4 T^2$ for every $pi in S_n$, and for all $pi, sigma in S_n$,_
$ |f(sigma) - f(pi)|^2 <= sum_(i : pi(i) != sigma(i)) W_i (pi). $

*Proof.* First observe the exact *forward/inverse disagreement bijection* (verified in Lean as `perm_inv_disagree_iff` and `perm_fwd_disagree_iff`): for any $pi, sigma in S_n$ and $y in [n]$, setting $i = pi^(-1)(y)$ (so $y = pi(i)$), we have
$ pi^(-1)(y) != sigma^(-1)(y) <==> i != sigma^(-1)(pi(i)) <==> sigma(i) != pi(i). $
Thus, as $y$ ranges over ${y in [n] : pi^(-1)(y) != sigma^(-1)(y)}$, the index $i = pi^(-1)(y)$ ranges bijectively over ${i in [n] : pi(i) != sigma(i)}$. By the standard BBBV hybrid telescoping argument and the trace-distance bound $|f(sigma) - f(pi)| <= norm(|phi_T^sigma chevron.r - |phi_T^pi chevron.r)_2$,
$ |f(sigma) - f(pi)| <= sum_(t=1)^T norm((O_t^sigma - O_t^pi) |psi_t^pi chevron.r)_2 <= 2 sum_(t=1)^T sqrt(sum_(i : pi(i) != sigma(i)) q_(t, i)^fwd (pi) + sum_(y : pi^(-1)(y) != sigma^(-1)(y)) q_(t, y)^inv (pi)). $
Re-indexing the second sum by $y = pi(i)$ via the disagreement bijection and applying Cauchy–Schwarz over $t in [T]$ gives
$ |f(sigma) - f(pi)|^2 <= 4 T sum_(t=1)^T sum_(i : pi(i) != sigma(i)) (q_(t, i)^fwd (pi) + q_(t, pi(i))^inv (pi)) = sum_(i : pi(i) != sigma(i)) W_i (pi). $
Finally, since $i mapsto pi(i)$ is a bijection on $[n]$, $sum_(i=1)^n W_i (pi) = 4 T sum_(t=1)^T (sum_i q_(t, i)^fwd (pi) + sum_y q_(t, y)^inv (pi)) <= 4 T^2$. #h(1fr) $square$

= Spectral gap of the mixed-involution walk on $S_n$

To couple two uniform permutations $(pi, pi iota)$ along a high-dimensional hybrid Boolean cube of disjoint transpositions while preserving rapid mixing on $L^2(S_n) minus.o bold(1)$, we introduce the *50/50 mixed-involution distribution*. For $n >= 4$, set $m_1 := floor(n\/2)$ and $m_2 := floor(n\/2) - 1$, let $cal(I)_(m_j) subset.eq S_n$ ($j in {1, 2}$) be the conjugacy class of involutions consisting of $m_j$ disjoint transpositions (cycle type $(2^(m_j), 1^(n - 2 m_j))$), and define
$ mu_mix := frac(1, 2) Unif(cal(I)_(m_1)) + frac(1, 2) Unif(cal(I)_(m_2)). $
Let $(T_mix g)(pi) := EE_(iota ~ mu_mix)[g(pi iota)]$ be the associated self-adjoint Markov operator on $L^2(S_n)$, and let $lambda_mix := norm(T_mix|_(L^2(S_n) minus.o bold(1)))_(op("op"))$ be its nontrivial spectral radius.

*Theorem 3.1 (Spectral gap $lambda_mix = O(1\/n)$ on $L^2(S_n) minus.o bold(1)$).* _There exists an absolute constant $C_upright("spec") > 0$ such that for all $n >= 4$, $lambda_mix <= C_upright("spec") \/ n$._

*Proof.* Because $mu_mix$ is a conjugation-invariant probability measure on involutions, Schur's Lemma implies that $T_mix$ acts on each irreducible representation $V_lambda$ ($lambda tack.r n$) as multiplication by the scalar eigenvalue
$ eta_lambda := frac(1, 2) frac(chi_lambda (iota_1), dim lambda) + frac(1, 2) frac(chi_lambda (iota_2), dim lambda), $
where $iota_j in cal(I)_(m_j)$ for $j in {1, 2}$. For the trivial representation $lambda = (n)$, $eta_((n)) = 1$. For the alternating representation $lambda = (1^n)$, we have $chi_((1^n))(iota_j) = sgn(iota_j) = (-1)^(m_j)$; since $m_1 = m_2 + 1$,
$ eta_((1^n)) = frac((-1)^(m_2 + 1) + (-1)^(m_2), 2) = 0, $
killing the sign representation identically (verified in Lean as `mixed_involution_sign_zero`).

For every remaining partition $lambda tack.r n$ with $lambda in.not {(n), (1^n)}$, let $lambda'$ denote the conjugate partition. Since $chi_(lambda')(iota) = sgn(iota) chi_lambda (iota)$ and $dim lambda' = dim lambda$, we have $|chi_(lambda')(iota_j)| \/ dim lambda' = |chi_lambda (iota_j)| \/ dim lambda$, so by replacing $lambda$ with $lambda'$ if necessary we may assume $lambda_1 >= lambda'_1$ and classify $lambda$ by $k := n - lambda_1 >= 1$. Write $f_1 (iota) := fix(iota) = n - 2 m_j in {0, 1, 2, 3}$ for the number of 1-cycles of $iota_j$ and $f_2 (iota) := m_j$ for the number of 2-cycles.

_Case 1 ($k = 1$)._ The unique partition is $lambda = (n - 1, 1)$ with $dim lambda = n - 1$ and $chi_((n-1, 1))(iota) = f_1 (iota) - 1$. If $n$ is even, $(f_1 (iota_1), f_1 (iota_2)) = (0, 2)$, so $|chi_((n-1, 1))(iota_j)| \/ (n - 1) = 1 \/ (n - 1)$ for both $j in {1, 2}$. If $n$ is odd, $(f_1 (iota_1), f_1 (iota_2)) = (1, 3)$, so $|eta_lambda| <= frac(1, 2)(0 + frac(2, n-1)) = frac(1, n-1)$. Hence $|eta_lambda| <= 1\/(n-1) <= 1\/(n-3)$ for $k = 1$ (and its conjugate $(2, 1^(n-2))$).

_Case 2 ($k = 2$, $n >= 4$)._ There are two partitions: $lambda = (n - 2, 2)$ and $lambda = (n - 2, 1, 1)$.
- For $lambda = (n - 2, 2)$, we have $dim lambda = n(n - 3) \/ 2$. The permutation module $M^((n-2, 2))$ on unordered pairs $binom([n], 2)$ decomposes as $V_((n)) plus.o V_((n-1, 1)) plus.o V_((n-2, 2))$ and has character $binom(f_1, 2) + f_2$, giving the exact formula
  $ chi_((n-2, 2))(iota) = frac(f_1 (f_1 - 3), 2) + f_2. $
  When $n$ is even, $iota_1$ has $(f_1, f_2) = (0, n\/2)$ giving $chi_((n-2, 2))(iota_1) = n\/2$ and ratio $(n\/2) \/ (n(n-3)\/2) = 1\/(n-3)$, while $iota_2$ has $(f_1, f_2) = (2, n\/2 - 1)$ giving $chi_((n-2, 2))(iota_2) = n\/2 - 2$ and ratio $|n-4|\/(n(n-3)) <= 1\/(n-3)$. When $n$ is odd ($n >= 5$), both $iota_1$ ($(f_1, f_2) = (1, (n-1)\/2)$) and $iota_2$ ($(f_1, f_2) = (3, (n-3)\/2)$) give $chi_((n-2, 2))(iota_j) = (n-3)\/2$ and ratio $1\/n < 1\/(n-3)$.
- For $lambda = (n - 2, 1, 1) = and.big^2 V_((n-1, 1))$, we have $dim lambda = (n - 1)(n - 2) \/ 2$ and, since $iota^2 = id$,
  $ chi_((n-2, 1, 1))(iota) = frac(chi_((n-1, 1))(iota)^2 - chi_((n-1, 1))(iota^2), 2) = frac((f_1 - 1)^2 - (n - 1), 2). $
  Evaluating at $f_1 in {0, 1, 2, 3}$ yields $|chi_((n-2, 1, 1))(iota_j)| <= (n - 1) \/ 2$ (for all $n >= 4$), so the character ratio is at most $1 \/ (n - 2) < 1 \/ (n - 3)$.

Thus every partition with $k in {1, 2}$ (and its conjugate) satisfies $|eta_lambda| <= 1 \/ (n - 3)$ (ratios verified in Lean as `char_ratio_k1`, `char_ratio_k2`, `char_ratio_k1_le_k2`).

_Case 3 ($k >= 3$)._ By Larsen and Shalev \[LS08, Theorem 1.1\], for every $epsilon > 0$ there exists $N(epsilon)$ such that for all $n >= N(epsilon)$, every $lambda tack.r n$, and every involution $iota_j in cal(I)_(m_j)$ (which has $f_1 (iota_j) <= 3 = o(n)$ fixed points, hence Larsen–Shalev exponent $E(iota_j) = 1\/2 + o(1)$),
$ |chi_lambda (iota_j)| <= (dim lambda)^(1\/2 + epsilon). $
Choosing $epsilon = 1\/6$ gives $|chi_lambda (iota_j)| \/ dim lambda <= (dim lambda)^(-1\/3)$ for all $n >= N(1\/6)$. By the hook-length lower bound on symmetric group dimensions (Rasala \[Ras77\]), every partition $lambda tack.r n$ with $max(lambda_1, lambda'_1) <= n - 3$ satisfies $dim lambda >= n(n - 1)(n - 5) \/ 6 = Omega(n^3)$ (for $n >= 6$). Consequently, for all $k >= 3$ and $n >= N(1\/6)$,
$ |eta_lambda| <= (dim lambda)^(-1\/3) = O(1 \/ n). $
Combining Cases 1–3 (and absorbing the finitely many $4 <= n < N(1\/6)$ into $C_upright("spec")$) completes the proof. #h(1fr) $square$

*Corollary 3.2 (Expander Mixing Lemma for $mu_mix$ on $S_n$).* _For any functions $g, h : S_n -> RR$,_
$ |EE_(pi ~ S_n, thin iota ~ mu_mix)[g(pi) h(pi iota)] - EE[g] EE[h]| <= lambda_mix norm(g)_(L^2(S_n)) norm(h)_(L^2(S_n)). $
_In particular, for any events $A, B subset.eq S_n$, $|PP[pi in A and pi iota in B] - PP[A] PP[B]| <= lambda_mix sqrt(PP[A] PP[B])$. #h(1fr) $square$_

= Two-sided concentration on $S_n$ (Proof of Theorem 1(a))

We now prove Theorem 1(a) in three steps: (1) the $b = 2 -> b = 1$ reduction preserving upper-bound weights, (2) exact subscript decoupling and Expander Mixing establishing the good-event lower bound $PP[cal(G)] >= frac(1, 8) p$, and (3) the hybrid-cube boundary integral with exact $n$-cancellation.

== Step 1: The $b = 2 -> b = 1$ reduction preserving two-sided upper-bound weights

Let $f : S_n -> [0, 1]$ admit two-sided $xi$-small $b = 2$ certificate weights $W$ with budget $L$ and median $mu$. Following `000140` (`prop:tail`, Step 2), define the infimal-convolution potential $F : S_n -> RR_(>= 0)$ by
$ F(sigma) := max_(pi in S_n) (frac(1, 2) (f(pi) - mu)_+^2 - W(pi; sigma)), $
where $W(pi; sigma) = sum_(i : pi(i) != sigma(i)) W_i (pi)$. For each $sigma in S_n$, fix a maximizer $pi^*(sigma) in S_n$ and define the lower-side weights $tilde(W)_i (sigma) := W_i (pi^*(sigma))$.

*Lemma 4.1 (Asymmetric $b = 1$ structure of $F$).* _Let $cal(E) := {sigma in S_n : f(sigma) <= mu}$ (so $PP[cal(E)] >= 1\/2$). Then:_
1. $F(sigma) >= frac(1, 2)(f(sigma) - mu)_+^2 >= 0$ _for all $sigma in S_n$, and $F(sigma') = 0$ for all $sigma' in cal(E)$._
2. _For all $sigma, sigma' in S_n$, $sum_(i=1)^n tilde(W)_i (sigma) <= L$ and $F(sigma) - F(sigma') <= sum_(i : sigma(i) != sigma'(i)) tilde(W)_i (sigma)$._
3. _(Preservation of exact upper-bound weights.) For every $sigma' in cal(E)$ and every $sigma in S_n$,_
   $ F(sigma) <= W(sigma'; sigma) = sum_(i : sigma'(i) != sigma(i)) W_i (sigma'), $
   _so $F$ retains the *exact same* upper-bound weights $W$ on $cal(E)$, preserving both $max_i EE[W_i] <= xi$ and $max_y EE[W_(pi^(-1)(y))] <= xi$._

*Proof.* (1) Taking $pi = sigma$ gives $F(sigma) >= frac(1, 2)(f(sigma) - mu)_+^2 - 0$. If $sigma' in cal(E)$, then $f(sigma') <= mu$, so for every $pi in S_n$, $frac(1, 2)(f(pi) - mu)_+^2 <= frac(1, 2)(f(pi) - f(sigma'))^2 <= frac(1, 2) W(pi; sigma') <= W(pi; sigma')$, forcing $F(sigma') = 0$.
(2) Clearly $sum_i tilde(W)_i (sigma) = sum_i W_i (pi^*(sigma)) <= L$, and
$ F(sigma) - F(sigma') &<= W(pi^*(sigma); sigma') - W(pi^*(sigma); sigma) \
  &= sum_(i=1)^n W_i (pi^*(sigma)) (bb(1)[pi^*(sigma)(i) != sigma'(i)] - bb(1)[pi^*(sigma)(i) != sigma(i)]) <= sum_(i : sigma(i) != sigma'(i)) tilde(W)_i (sigma). $
(3) Let $sigma' in cal(E)$ and $sigma in S_n$. For every $pi in S_n$, since $f(sigma') <= mu$, the elementary inequality $(u + v)^2 <= 2 u^2 + 2 v^2$ and the $b = 2$ certificate inequality for $f$ yield
$ frac(1, 2)(f(pi) - mu)_+^2 <= frac(1, 2)(f(pi) - f(sigma'))^2 <= (f(pi) - f(sigma))^2 + (f(sigma) - f(sigma'))^2 <= W(pi; sigma) + W(sigma'; sigma). $
Subtracting $W(pi; sigma)$ and taking the maximum over $pi in S_n$ gives $F(sigma) <= W(sigma'; sigma)$. #h(1fr) $square$

For $b = 1$ functions $f : S_n -> [0, 1]$, the exact same asymmetric structure holds directly for $F(sigma) := (f(sigma) - mu)_+$ with $tilde(W) = W$.

== Step 2: Exact subscript decoupling and Expander Mixing for the good event $cal(G)$

Fix any event $A' subset.eq S_n$ with $p := PP[A'] > 0$, any drop parameter $tau > 0$, and threshold $a := 32 L xi \/ tau$. Draw $pi ~ S_n$ and $iota ~ mu_mix$ independently, and write $iota = (u_1, v_1) dots.c (u_m, v_m)$ ($m in {m_1, m_2}$). Define the heavy-coordinate weight transfer
$ Z(pi, iota) &:= sum_(r=1)^m (tilde(W)_(u_r)(pi) + tilde(W)_(v_r)(pi)) dot bb(1)[W_(u_r)(pi iota) + W_(v_r)(pi iota) > a] \
  &= sum_(i : iota(i) != i) tilde(W)_i (pi) dot bb(1)[W_i (pi iota) + W_(iota(i))(pi iota) > a]. $
By a union bound on the indicator, $bb(1)[W_i (pi iota) + W_(iota(i))(pi iota) > a] <= bb(1)[W_i (pi iota) > a\/2] + bb(1)[W_(iota(i))(pi iota) > a\/2]$, so
$ EE_(pi, iota)[bb(1)_(pi in A') Z(pi, iota)] <= E_1 + E_2, $
where
$ E_1 &:= EE_(pi, iota)[bb(1)_(pi in A') sum_(i=1)^n tilde(W)_i (pi) dot bb(1)[W_i (pi iota) > a\/2]], \
  E_2 &:= EE_(pi, iota)[bb(1)_(pi in A') sum_(i=1)^n tilde(W)_i (pi) dot bb(1)[W_(iota(i))(pi iota) > a\/2]]. $

*Lemma 4.2 (Exact subscript decoupling and good-event probability).* _Assume $lambda := lambda_mix > 0$, $a = 32 L xi \/ tau$, and $p >= max(16 lambda^2 n L \/ tau, thin 32 lambda^2)$. Then:_
1. $E_1 + E_2 <= frac(4 L xi, a) p + 2 lambda sqrt(n) L sqrt(p) sqrt(frac(2 xi, a)) <= frac(tau, 4) p$.
2. _The good event $cal(G) := {pi in A' and pi iota in cal(E) and Z(pi, iota) <= tau}$ satisfies $PP[cal(G)] >= frac(1, 8) p$._

*Proof.* For $E_1$, write $g_i (pi) := bb(1)_(pi in A') tilde(W)_i (pi)$ and $h_i (sigma) := bb(1)[W_i (sigma) > a\/2]$. By Markov's inequality and the *domain* small-weight bound $EE[W_i] <= xi$, we have $EE[h_i] <= 2 xi \/ a$ and $norm(h_i)_2 <= sqrt(2 xi \/ a)$. Applying Corollary 3.2 to each $i in [n]$ and summing gives
$ E_1 <= sum_(i=1)^n (EE[g_i] EE[h_i] + lambda norm(g_i)_2 norm(h_i)_2) <= frac(2 xi, a) sum_(i=1)^n EE[g_i] + lambda sqrt(frac(2 xi, a)) sum_(i=1)^n norm(g_i)_2. $
Since $sum_i g_i (pi) <= L dot bb(1)_(pi in A')$, we have $sum_i EE[g_i] <= L p$, and by Cauchy–Schwarz,
$ sum_(i=1)^n norm(g_i)_2 <= sqrt(n) sqrt(sum_(i=1)^n EE[g_i^2]) <= sqrt(n) sqrt(EE[bb(1)_(pi in A') (sum_(i=1)^n tilde(W)_i (pi))^2]) <= sqrt(n) L sqrt(p). $
Hence $E_1 <= frac(2 L xi, a) p + lambda sqrt(n) L sqrt(p) sqrt(2 xi \/ a)$.

For $E_2$, the subscript $iota(i)$ couples $iota$ with $i$. Because $iota$ is an involution ($iota^2 = id$), we apply the *exact subscript-decoupling identity* (verified in Lean as `involution_subscript_decoupling`):
$ iota(i) = (pi iota)^(-1)(pi(i)). $
Re-indexing the sum over $i in [n]$ by the bijection $y = pi(i)$ (so $i = pi^(-1)(y)$) completely decouples the two endpoints:
$ E_2 = sum_(y=1)^n EE_(pi, iota)[underbrace(bb(1)_(pi in A') tilde(W)_(pi^(-1)(y))(pi), tilde(g)_y (pi)) dot underbrace(bb(1)[W_((pi iota)^(-1)(y))(pi iota) > a\/2], tilde(h)_y (pi iota))]. $
By Markov's inequality and the *range* small-weight bound $EE[W_(sigma^(-1)(y))(sigma)] <= xi$, we have $EE[tilde(h)_y] <= 2 xi \/ a$ and $norm(tilde(h)_y)_2 <= sqrt(2 xi \/ a)$. Since $sum_(y=1)^n tilde(g)_y (pi) = sum_(i=1)^n g_i (pi) <= L dot bb(1)_(pi in A')$, applying Corollary 3.2 to each $y in [n]$ yields the exact same bound $E_2 <= frac(2 L xi, a) p + lambda sqrt(n) L sqrt(p) sqrt(2 xi \/ a)$. Summing $E_1 + E_2$ gives
$ E_1 + E_2 <= frac(4 L xi, a) p + 2 lambda sqrt(n) L sqrt(p) sqrt(frac(2 xi, a)). $
Substituting $a = 32 L xi \/ tau$, the first term equals $(tau \/ 8) p$, and the second term equals $frac(1, 2) lambda sqrt(n L tau p) <= (tau \/ 8) p$ whenever $p >= 16 lambda^2 n L \/ tau$ (verified in Lean as `expander_markov_term_eq`, `expander_mixing_sqrt_term_le`, `expander_mixing_error_le`). Thus $E_1 + E_2 <= (tau \/ 4) p$.

By Markov's inequality, $PP[pi in A' and Z(pi, iota) > tau] <= frac(tau p \/ 4, tau) = frac(1, 4) p$. On the other hand, since $PP[cal(E)] >= 1\/2$ (taking a subset of measure $1\/2$ if needed) and $p >= 32 lambda^2$, Corollary 3.2 gives
$ PP[pi in A' and pi iota in cal(E)] >= frac(1, 2) p - lambda sqrt(p \/ 2) >= frac(3, 8) p. $
Subtracting the Markov failure probability yields $PP[cal(G)] >= frac(3, 8) p - frac(1, 4) p = frac(1, 8) p$ (verified in Lean as `good_event_prob_ge_one_eighth`). #h(1fr) $square$

Note that for $b = 1$, $|f(sigma) - f(pi)| <= L$ for all $pi, sigma in S_n$ implies $PP[ |f - mu| > tau] = 0$ whenever $tau > L$; likewise for $b = 2$, $|f(sigma) - f(pi)|^2 <= L$ implies $PP[ |f - mu| > epsilon] = 0$ whenever $epsilon > sqrt(L)$. Restricting without loss of generality to $tau <= L$ (for $b = 1$) and $epsilon^2 <= L$ (for $b = 2$, where $Delta = epsilon^2 \/ (4 k) <= L$), we have $L \/ (tau n) >= 1 \/ n$, whereas $lambda_mix^2 = O(1 \/ n^2)$ by Theorem 3.1. Consequently, for all sufficiently large $n$, the threshold $p >= max(16 lambda_mix^2 n L \/ tau, 32 lambda_mix^2)$ simplifies cleanly to $p >= C_1 L \/ (tau n)$.

== Step 3: Hybrid-cube boundary integral, $n$-cancellation, and completion of Theorem 1(a)

For each pair $(pi, iota)$ with $iota = (u_1, v_1) dots.c (u_m, v_m)$ ($m in {m_1, m_2}$), where conditioned on $iota in cal(I)_m$ the $m$ disjoint transpositions of $iota$ are ordered uniformly at random (among all $m!$ orderings), define the $m$-dimensional hybrid Boolean cube
$ pi_z := pi compose product_(r : z_r = 1) (u_r, v_r) in S_n quad (z in {0, 1}^m), $
with endpoints $pi_(0^m) = pi$ and $pi_(1^m) = pi iota$. Because the transpositions are ordered uniformly at random, for every fixed $z in {0, 1}^m$ and coordinate $r in [m]$, the edge $(pi_z, pi_(z^(plus.o r)))$ is distributed as a uniformly random transposition edge $(sigma, sigma(u, v))$ in $S_n$, where $sigma ~ S_n$ and ${u, v} ~ binom([n], 2)$ are independent. Because each index $i in [n]$ belongs to a uniformly random unordered pair ${u, v} in binom([n], 2)$ with probability $2 \/ n$, for any level interval $[t_1, t_2]$ ($Delta = t_2 - t_1 > 0$) and $B := {F >= t_1}$, the directed edge-boundary integral of the level sets $A_t := {F >= t}$ satisfies
$ integral_(t_1)^(t_2) PP_(sigma, {u, v})[sigma in A_t and sigma(u, v) in.not A_t] thin d t &<= EE_(sigma, {u, v})[bb(1)_(sigma in B) (tilde(W)_u (sigma) + tilde(W)_v (sigma))] \
  &= frac(2, n) EE_sigma [bb(1)_(sigma in B) sum_(i=1)^n tilde(W)_i (sigma)] <= frac(2 L, n) PP[B]. $
Summing over the $m <= n\/2$ disjoint transposition directions of the hybrid cube $\{0, 1\}^m$ yields the exact *boundary-integral $n$-cancellation* (verified in Lean as `rpm_boundary_cancel`):
$ m dot frac(2 L, n) <= frac(n, 2) dot frac(2 L, n) = L. $

*Boolean-cube contraction interface imported from \[CN140\].* Fix a level interval $[t_1, t_2]$ ($t_1 > 0$, $Delta = t_2 - t_1 > 0$), set $A' := {F >= t_2}$, $tau := Delta \/ 2$, and $a := 32 L xi \/ tau = 64 L xi \/ Delta$. On the good event $cal(G)$ of Lemma 4.2 (where $PP[cal(G)] >= frac(1, 8) PP[A']$, $F(pi_(0^m)) = F(pi) >= t_2$, $F(pi_(1^m)) = F(pi iota) = 0$, and the heavy coordinates $H = {r in [m] : W_(u_r)(pi iota) + W_(v_r)(pi iota) > a}$ carry total weight $Z(pi, iota) <= tau$), deleting/fixing the heavy coordinates $H$ at $1$ restricts $\{0, 1\}^m$ to the subcube $\{0, 1\}^G$ ($G = [m] without H$) starting at $z_0 = bold(1)_H$ with $F(pi_(z_0)) >= F(pi) - Z(pi, iota) >= t_2 - Delta\/2$ (by Lemma 4.1(2)) and ending at $F(pi_(1^m)) = 0$, while every surviving coordinate $r in G$ has light upper-bound weight $W_(u_r)(pi iota) + W_(v_r)(pi iota) <= a$ so $F(pi_z) <= sum_(r in G : z_r = 0) (W_(u_r)(pi iota) + W_(v_r)(pi iota))$ for all $z >= bold(1)_H$. The Boolean-cube directed boundary-integral lemma of \[CN140, `lem:var` & `prop:tail`\] lower-bounds the expected boundary-crossing integral over $[t_1, t_2 - Delta\/2]$ on $\{0, 1\}^G$ by $Omega(PP[cal(G)] dot t_1 Delta \/ a)$; combining this with the uniform-edge boundary-integral upper bound $L dot PP[F >= t_1]$ (via the random ordering of transpositions and the $n$-cancellation $m dot 2 L \/ n <= L$ above) yields the single-step contraction
$ PP[F >= t_2] <= O(frac(L a, t_1 Delta)) PP[F >= t_1] = O(frac(L^2 xi, t_1 Delta^2)) PP[F >= t_1] $
whenever $PP[F >= t_2] >= C_1 L \/ (Delta n)$ (and $Delta <= L$).
- *For $b = 1$ ($f in [0, 1]$):* Applying the single-step contraction on $[tau\/2, tau]$ ($t_1 = Delta = tau\/2$, $PP[F >= tau\/2] <= 1$) to both tails $(f - mu)_+$ and $(mu - f)_+$ gives $PP[ |f - mu| > tau] <= O(L^2 xi \/ tau^3) + O(L \/ (tau n))$ for all $tau in (0, L]$ (and $0$ for $tau > L$). Integrating $Var_(S_n)(f) <= EE[(f - mu)^2] = integral_0^1 2 tau PP[ |f - mu| > tau] thin d tau$ with split at $tau_0 = (L^2 xi)^(1\/3)$ yields
  $ Var_(S_n)(f) <= O((L^2 xi)^(2\/3)) + O(frac(L, n)), $
  and raising to the $3\/2$ power gives $(Var_(S_n) f)^(3\/2) <= C L^2 xi + C L \/ n$ (trivially true when $L \/ n >= 1$ since $Var_(S_n) f <= 1$).
- *For $b = 2$ (tail bound):* Restricting to $epsilon^2 <= L$ (otherwise $PP[ |f - mu| > epsilon] = 0$), divide $[frac(1, 4) epsilon^2, frac(1, 2) epsilon^2]$ into $k$ steps $[t_(j-1), t_j]$ of width $Delta = frac(epsilon^2, 4 k)$ on the $b = 1$ potential $F$ of Lemma 4.1, with base case $PP[F >= frac(1, 4) epsilon^2] <= 1$. On every step $j in [k]$, the lower level satisfies $t_(j-1) >= frac(1, 4) epsilon^2 = Theta(epsilon^2)$, so each step halves the tail probability provided $PP[F >= t_j] >= C_1 L \/ (Delta n) = 4 C_1 L k \/ (epsilon^2 n)$ and $xi <= c t_(j-1) Delta^2 \/ L^2$, which holds rigorously for all steps whenever $xi <= c' epsilon^6 \/ (k^2 L^2)$. Iterating over $k$ steps and applying the identical bound to $(mu - f)_+$ yields
  $ PP_(pi ~ S_n)[ |f(pi) - mu| > epsilon] <= 2 max(2^(-k), thin frac(C L k, epsilon^2 n)). #h(1fr) square $

= RPM classical simulation via active greedy re-establishment (Proof of Theorem 1(b))

We now construct the deterministic classical simulator for any $T$-query bidirectional quantum algorithm $A^pi$ over $pi ~ S_n$.

== Restrictions on $S_n$ and active greedy re-establishment

Suppose a classical algorithm has queried a set of $r < n$ domain-range pairs $hist = {(i_1, y_1), dots, (i_r, y_r)}$ (each obtained via either a forward query $y_s = pi(i_s)$ or an inverse query $i_s = pi^(-1)(y_s)$). Let $D_r := [n] without {i_1, dots, i_r}$ and $R_r := [n] without {y_1, dots, y_r}$ be the unqueried domain and range elements ($|D_r| = |R_r| = n - r$). Conditional on $hist$, the restriction of $pi$ to $D_r -> R_r$ is a *uniformly random bijection* isomorphic to $S_(n-r)$!

*Crucial distinction (preservation vs. active re-establishment).* Even if $W$ satisfies the two-sided $xi$-smallness condition on $S_n$, conditioning on a query answer $pi(i_1) = y_1$ does *not* automatically preserve small weights on $S_(n-1)$: revealing $pi(i_1) = y_1$ can cause $EE[W_i (pi) mid(|) hist]$ or $EE[W_(pi^(-1)(y))(pi) mid(|) hist]$ to spike above $xi$ for some unqueried $i in D_r$ or $y in R_r$. Rather than relying on passive preservation, our deterministic classical simulator *actively re-establishes* both small-weight conditions on the restricted uniform bijection $S_(n-r)$:

#block(
  breakable: false,
  inset: (left: 10pt, right: 8pt, top: 6pt, bottom: 6pt),
  stroke: 0.6pt + luma(120),
  width: 100%,
)[
  *Algorithm 1 (Deterministic Bidirectional Greedy Simulator on $S_n$).* \
  *Input:* Oracle access (forward and inverse) to $pi in S_n$; parameters $T, epsilon, delta$; threshold $xi > 0$ and depth cutoff $Q$. \
  *Initialize:* $hist <- emptyset$, $r <- 0$. \
  *Loop* while $r < Q$: \
  1. Compute $m_fwd := max_(i in D_r) EE[W_i (pi) mid(|) hist]$ and $m_inv := max_(y in R_r) EE[W_(pi^(-1)(y))(pi) mid(|) hist]$ using the combined BBBV weights $W_i (pi) = 4 T sum_(t=1)^T (q_(t, i)^fwd (pi) + q_(t, pi(i))^inv (pi))$. \
  2. *If* $m_fwd > xi$: choose the lexicographically first $i^* in D_r$ with $EE[W_(i^*)(pi) mid(|) hist] > xi$, make a *forward* query $y^* = pi(i^*)$, append $(i^*, y^*)$ to $hist$, set $r <- r + 1$, and continue. \
  3. *Else if* $m_inv > xi$: choose the lexicographically first $y^* in R_r$ with $EE[W_(pi^(-1)(y^*))(pi) mid(|) hist] > xi$, make an *inverse* query $i^* = pi^(-1)(y^*)$, append $(i^*, y^*)$ to $hist$, set $r <- r + 1$, and continue. \
  4. *Else* (both $m_fwd <= xi$ and $m_inv <= xi$ hold simultaneously!): *halt* and output the exact conditional mean $hat(f)(pi) := EE[f(pi) mid(|) hist] in [0, 1]$. \
  *If* $r = Q$ is reached without halting, *halt* and output $hat(f)(pi) := EE[f(pi) mid(|) hist]$.
]

== Proof of Theorem 1(b)

*Step 1 (Optional stopping and iterated Markov depth cutoff).* Let $N$ be the number of queries made by the unbounded greedy loop (with $Q = infinity$). At step $s >= 1$, if the loop has not halted, it queries a pair $(i_s, y_s)$ (either forward or inverse) whose conditional expected weight satisfies $EE[W_(i_s)(pi) mid(|) hist_(s-1)] > xi$, because $y_s = pi(i_s) <=> i_s = pi^(-1)(y_s)$! Since each pair $(i_s, y_s)$ is queried at most once and $sum_(i=1)^n W_i (pi) <= L = 4 T^2$ deterministically, optional stopping gives
$ xi dot EE[N] &= sum_(s=1)^n EE[bb(1)[N >= s] dot xi] \
  &<= sum_(s=1)^n EE[bb(1)[N >= s] dot EE[W_(i_s)(pi) mid(|) hist_(s-1)]] = EE[sum_(s=1)^N W_(i_s)(pi)] <= L, $
so $EE[N] <= L \/ xi$ (verified in Lean as `greedy_expected_queries_le`).

To upgrade this expectation bound into a deterministic worst-case query cutoff $Q$ with failure probability at most $delta \/ 2$ without incurring a $1 \/ delta$ factor, we apply *iterated Markov* in epochs of length $B := ceil(2 L \/ xi)$: conditional on any partial history $hist$ at the start of an epoch, the remaining unqueried weights still satisfy $sum_(i in D_r) W_i (pi) <= L$, so the conditional expected number of additional queries before halting is still at most $L \/ xi$. By Markov's inequality, each epoch fails to halt with conditional probability at most $(L \/ xi) \/ B <= 1\/2$. After $R := ceil(log_2 (2 \/ delta))$ epochs—a total deterministic query budget of
$ Q := R dot B = ceil(log_2 (2 \/ delta)) dot ceil(frac(2 L, xi)) = O(frac(L, xi) log(2\/delta)) $
queries—the probability that Algorithm 1 hits the cutoff $r = Q$ without halting at a good leaf is at most $2^(-R) <= delta \/ 2$.

*Step 2 (Accuracy at every good leaf).* Set $k := ceil(log_2 (8 \/ delta))$, $L := 4 T^2$, and
$ xi := c' frac(epsilon^6, k^2 L^2) $
for a sufficiently small absolute constant $c' > 0$. Substituting $L = 4 T^2$ into $L \/ xi$ gives $L \/ xi = (64 \/ c') T^6 k^2 \/ epsilon^6$ (verified in Lean as `greedy_query_budget_eval`), so the deterministic query cutoff is
$ Q = O(frac(T^6 log^3 (2\/delta), epsilon^6)). $
By the hypothesis on $n$, we have $n >= 2 Q$, so at every good leaf reached at depth $r < Q$, the remaining bijection size satisfies $n' := n - r >= n \/ 2$.

Fix any good leaf $hist$ (depth $r < Q$). On the restricted uniform bijection $S_(n')$, the restricted function $f_hist$ still admits the restricted BBBV weights $(W_i)_(i in D_r)$ with budget $<= L = 4 T^2$, because any two completions $pi, sigma$ consistent with $hist$ agree outside $D_r$! Moreover, the halting condition of Algorithm 1 guarantees *both* $max_(i in D_r) EE[W_i mid(|) hist] <= xi$ and $max_(y in R_r) EE[W_(pi^(-1)(y)) mid(|) hist] <= xi$. Let $mu_hist in [0, 1]$ be a conditional median of $f(pi)$ given $hist$. Applying Theorem 1(a) ($b = 2$ tail bound) at error $epsilon \/ 4$ on $S_(n')$ yields:
1. *(Tail probability):* Since $n' >= n \/ 2 >= C' L k \/ (epsilon^2 delta)$, we have $frac(C L k, (epsilon\/4)^2 n') <= delta \/ 4$ and $2^(-k) <= delta \/ 8$, so
   $ PP[ |f(pi) - mu_hist| > epsilon \/ 4 mid(|) hist] <= 2 max(2^(-k), thin frac(16 C L k, epsilon^2 n')) <= frac(delta, 2). $
2. *(Conditional mean vs. conditional median):* To bound $|hat(f)(pi) - mu_hist| = |EE[f(pi) - mu_hist mid(|) hist]|$ without incurring any extra $log(1\/epsilon)$ factor in $Q$, we bound the conditional second moment $EE[(f - mu_hist)^2 mid(|) hist] = integral_0^1 2 t PP[ |f - mu_hist| > t mid(|) hist] thin d t$. For every $t in [epsilon\/4, 1]$, set $k_t := ceil(3 log_2 (4 t \/ epsilon)) + 4$, which satisfies $k_t <= 8 (4 t \/ epsilon)^3$ and hence $xi <= c' epsilon^6 \/ (k^2 L^2) <= c t^6 \/ (k_t^2 L^2)$ (for $c'$ small enough). Applying Theorem 1(a) at threshold $t$ and parameter $k_t$ gives
   $ integral_(epsilon\/4)^1 2 t dot 2 max(2^(-k_t), thin frac(C L k_t, t^2 n')) thin d t <= integral_(epsilon\/4)^1 4 t dot frac(1, 16) (frac(epsilon, 4 t))^3 d t + frac(C'' L log^2 (4\/epsilon), n') <= frac(epsilon^2, 32) + frac(epsilon^2, 32) = frac(epsilon^2, 16), $
   where the second inequality uses $n' >= n \/ 2 >= C T^6 \/ epsilon^6 >> T^2 log^2(4\/epsilon) \/ epsilon^2$. Adding the region $t in [0, epsilon\/4]$ gives $EE[(f - mu_hist)^2 mid(|) hist] <= epsilon^2 \/ 16 + epsilon^2 \/ 16 = epsilon^2 \/ 8 < epsilon^2 \/ 4$, and hence by Cauchy–Schwarz,
   $ |hat(f)(pi) - mu_hist| <= sqrt(EE[(f - mu_hist)^2 mid(|) hist]) < frac(epsilon, 2). $

By the triangle inequality, whenever $|f(pi) - mu_hist| <= epsilon \/ 4$ at a good leaf, we have $|hat(f)(pi) - f(pi)| < frac(epsilon, 2) + frac(epsilon, 4) < epsilon$. Averaging over all leaves and adding the cutoff failure probability $<= delta \/ 2$ gives $PP_(pi ~ S_n)[ |hat(f)(pi) - f(pi)| > epsilon] <= delta \/ 2 + delta \/ 2 = delta$. Finally, if $A$ computes a Boolean function $g(pi) in {0, 1}$ with error $<= 1\/3$, then $|f(pi) - g(pi)| <= 1\/3$ everywhere; instantiating at $epsilon = 1\/6$ ensures $|hat(f)(pi) - g(pi)| < 1\/2$ on all but a $delta$-fraction of $pi ~ S_n$, so rounding $hat(f)(pi)$ at $1\/2$ recovers $g(pi)$ with error $<= delta$. #h(1fr) $square$

= Concentration and classical simulation on the Boolean slice (Proof of Theorem 2)

We now prove Theorem 2 on the Boolean slice $binom([n], k)$ ($p = k \/ n in (0, 1)$), highlighting the random matching hybrid cube, the small-$m$ counterexample, and the hypergeometric Chernoff split.

== Random matching hybrid cube and the small-$m$ obstruction

Draw $X, Y ~ binom([n], k)$ independently, and define the two disagreement sets
$ D_+ := {i in [n] : X_i = 1, thin Y_i = 0}, quad D_- := {i in [n] : X_i = 0, thin Y_i = 1}. $
Because $|X| = |Y| = k$, we have $|D_+| = |D_-| =: m(X, Y)$, a hypergeometric random variable with expectation $EE[m(X, Y)] = k(n - k) \/ n = p(1 - p) n$. Conditioned on $(X, Y)$, choose a uniformly random bijection (matching) $M = {(u_1, v_1), dots, (u_m, v_m)}$ from $D_+$ to $D_-$, where $m = m(X, Y)$. For each $z in {0, 1}^m$, define the hybrid string $X_z in binom([n], k)$ obtained from $X$ by swapping $(X_(u_r), X_(v_r)) = (1, 0)$ to $(0, 1)$ for every $r in [m]$ with $z_r = 1$. Then $X_(0^m) = X$, $X_(1^m) = Y$, and every vertex $X_z$ lies on the slice $binom([n], k)$.

*Matching-edge marginal probability $1 \/ n$.* For any fixed $z in {0, 1}^m$ and uniformly random $r in [m]$ (conditioned on $m >= 1$), the vertex $X_z$ is uniformly distributed on $binom([n], k)$, and the swapped pair $(u_r, v_r)$ is uniformly distributed over all $k(n - k)$ pairs $(u, v)$ with $(X_z)_u = 1$ and $(X_z)_v = 0$. Consequently, for any fixed index $i in [n]$, the unconditional probability that $u_r = i$ is $(k \/ n) dot (1 \/ k) = 1 \/ n$ (and likewise $PP[v_r = i] = ((n - k) \/ n) dot (1 \/ (n - k)) = 1 \/ n$), and the ratio of expected matching size to total pairs simplifies identically to
$ frac(k(n - k) \/ n, k(n - k)) = frac(1, n) $
(verified in Lean as `slice_matching_edge_prob`). Hence each edge $(X_z, X_(z^(plus.o r)))$ has expected certificate weight $EE[W_(u_r)(X_z) + W_(v_r)(X_z)] <= 2 L \/ n$.

*Why small $m(X, Y)$ is a genuine obstruction.* Unlike $S_n$ (where $m in {floor(n\/2), floor(n\/2) - 1}$ is deterministically $Theta(n)$), on $binom([n], k)$ the cube dimension $m(X, Y)$ is *random*. If one attempts to lower-bound the cube density or normalize by $1 \/ m(X, Y)$ without conditioning on $m(X, Y)$ being typical, the event $m(X, Y) = 1$ (which occurs with nonzero probability $binom(k, 1) binom(n-k, 1) \/ binom(n, k)$) causes $n \/ m(X, Y) = n$ to blow up by a factor of $n$, invalidating any unconditioned constant-factor comparison between $m(X, Y)$ and $n$.

== Hypergeometric Chernoff split and proof of Theorem 2

By the Hoeffding–Chvátal hypergeometric tail bound \[Chv79\] applied to $m(X, Y)$ with draw size $d = min(k, n - k)$ and deviation $t = frac(1, 2) max(p, 1 - p)$ (so $2 t^2 d = frac(1, 2) max(p, 1 - p) p(1 - p) n >= frac(1, 4) p(1 - p) n$ since $max(p, 1 - p) >= 1\/2$),
$ e_upright("tail") := PP_(X, Y)[m(X, Y) < frac(1, 2) p(1 - p) n] <= exp(-frac(1, 4) p(1 - p) n). $
For any drop parameter $tau > 0$, define the truncation-threshold multiplier
$ C_0 := frac(24 L, p(1 - p) tau) > 0 quad "and" quad a := 2 C_0 xi = frac(48 L xi, p(1 - p) tau). $
Consider the heavy-coordinate weight transfer $Z_upright("slice")(X, Y, M) := sum_(r=1)^m (tilde(W)_(u_r)(X) + tilde(W)_(v_r)(X)) dot bb(1)[W_(u_r)(Y) + W_(v_r)(Y) > a]$ for independent $X, Y ~ binom([n], k)$ and uniformly random matching $M$. We split the analysis into two events:
1. *Typical matching ($m(X, Y) >= frac(1, 2) p(1 - p) n$):* Fix $X in binom([n], k)$ and any $u in [n]$ with $X_u = 1$. By Markov's inequality and $EE[W_i] <= xi$, we have $PP_Y[W_u(Y) > a\/2] <= 2 xi \/ a = 1 \/ C_0 <= 1 \/ (p(1 - p) C_0)$. Conditioned on $(X, Y)$ with $u in D_+$ and $m(X, Y) >= frac(1, 2) p(1 - p) n$, the matched partner $v = M(u)$ is uniform in $D_-$ of size $m >= frac(1, 2) p(1 - p) n$, so
   $ PP_(Y, M)[W_(M(u))(Y) > a\/2 and m(X, Y) >= frac(1, 2) p(1 - p) n] <= frac(2, p(1 - p) n) sum_(v=1)^n PP_Y[W_v(Y) > a\/2] <= frac(2, p(1 - p) C_0). $
   (The symmetric bound holds for $v$ with $X_v = 0$.) Summing over the union bound $W_u(Y) + W_v(Y) > a$ gives probability at most $frac(1, C_0) + frac(2, p(1 - p) C_0) <= frac(3, p(1 - p) C_0)$ per coordinate.
2. *Small matching ($m(X, Y) < frac(1, 2) p(1 - p) n$):* This rare event has probability $e_upright("tail") <= e^(-frac(1, 4) p(1-p) n)$, contributing at most $e_upright("tail")$ per coordinate.

Summing over all coordinates $i in [n]$ with $sum_i tilde(W)_i(X) <= L$ gives $EE_(Y, M)[Z_upright("slice")(X, Y, M)] <= L (frac(3, p(1 - p) C_0) + e_upright("tail"))$. By our choice $C_0 = 24 L \/ (p(1 - p) tau)$, the first term satisfies $3 \/ (p(1 - p) C_0) = tau \/ (8 L)$; whenever $e_upright("tail") <= tau \/ (8 L)$, splitting the error budget evenly gives $L (3 \/ (p(1 - p) C_0) + e_upright("tail")) <= tau \/ 4$ (verified in Lean as `slice_chernoff_split_le`). Because $X$ and $Y$ are independent on $binom([n], k)$ (no spectral-gap error term arises), Markov's inequality yields the good-event lower bound $PP[cal(G)_upright("slice")] >= frac(1, 4) p' - e_upright("tail") >= frac(1, 8) p'$ whenever $p' := PP[A'] >= 8 e_upright("tail")$, and the Boolean-cube contraction of \[CN140\] applies with effective truncation scale $a = O(L xi \/ (p(1 - p) tau))$ and boundary-integral budget $O(L \/ (p(1 - p)))$, incurring an overall factor of $O(1 \/ (p^2 (1 - p)^2))$ in $L^2 xi$.

For $b = 1$, this directly yields $(Var_(binom([n], k)) f)^(3\/2) <= C L^2 xi \/ (p^2 (1 - p)^2) + C L^2 e^(-frac(1, 4) p(1-p) n)$. For the $m_0$-step tail bound at error $epsilon in (0, 1]$, we divide $[frac(1, 2) epsilon, epsilon]$ into $m_0$ steps of width $Delta = frac(epsilon, 2 m_0)$ (for $b = 1$) or $[frac(1, 4) epsilon^2, frac(1, 2) epsilon^2]$ into $m_0$ steps of width $Delta = frac(epsilon^2, 4 m_0)$ (for $b = 2$), with $tau = Delta \/ 2$. The condition $e_upright("tail") <= tau \/ (8 L)$ is satisfied whenever $epsilon >= C max(m_0 L, sqrt(m_0 L)) e^(-frac(1, 8) p(1-p) n)$ (covering both $b = 1$ and $b = 2$ for all $L > 0$). Each step halves the tail probability as long as $p' >= 8 e_upright("tail")$, yielding the capped tail bound
$ PP_(x ~ binom([n], k))[ |f(x) - mu| > epsilon] <= 2 max(2^(-m_0), thin C e^(-frac(1, 4) p(1-p) n)) $
whenever $xi <= c epsilon^3 p^2 (1 - p)^2 \/ (m_0^2 L^2)$ (for $b = 1$) or $xi <= c epsilon^6 p^2 (1 - p)^2 \/ (m_0^2 L^2)$ (for $b = 2$).

*Classical simulation on $binom([n], k)$ (Theorem 2(2)).* On the Boolean slice, a $T$-query quantum algorithm $A^x$ ($T >= 1$) is defined on all of ${0, 1}^n$, so `000140`'s $b = 1$ quantum certificate lemma (`lem:cert`) applies directly to $A$ on ${0, 1}^n$ (and hence by restriction to $binom([n], k)$), giving $b = 1$ weights $W_i (x)$ with deterministic worst-case budget $sum_(i=1)^n W_i (x) <= L = O(T^2)$ for every $x in {0, 1}^n$. Conditioning on $r <= Q <= frac(1, 2) min(k, n - k)$ revealed bits of $x ~ binom([n], k)$ restricts $x$ to a uniform Boolean slice $binom([n - r], k')$ with $k' >= k - r >= frac(1, 2) k$ and $(n - r) - k' >= (n - k) - r >= frac(1, 2)(n - k)$, so $p' = k' \/ (n - r) >= frac(1, 2) p$, $1 - p' >= frac(1, 2)(1 - p)$, and
$ p'(1 - p')(n - r) = frac(k'((n - r) - k'), n - r) >= frac(1, 4) p(1 - p) n. $
Hence on every restricted slice, the hypergeometric tail exponent satisfies $e_upright("tail")' <= e^(-frac(1, 16) p(1-p) n)$, and the worst-case weight budget remains $sum_(i in.not hist) W_i (x) <= L = O(T^2)$ deterministically for every partial history $hist$. Running the one-sided greedy algorithm—querying any unqueried coordinate $i$ with $EE[W_i (x) mid(|) hist] > xi$ until $max_(i in.not hist) EE[W_i (x) mid(|) hist] <= xi$, with $m_0 := ceil(log_2 (8 \/ delta))$ and $xi := c' epsilon^3 p^2 (1 - p)^2 \/ (m_0^2 L^2)$—terminates from any history $hist$ in conditional expected at most $L \/ xi = O(T^6 log^2 (2\/delta) \/ (epsilon^3 p^2 (1 - p)^2))$ queries by optional stopping, and in deterministic worst-case depth
$ Q = ceil(log_2 (2\/delta)) dot ceil(frac(2 L, xi)) = O(frac(T^6 log^3 (2\/delta), epsilon^3 p^2 (1 - p)^2)) $
queries by iterated Markov, with cutoff failure probability at most $delta \/ 2$.

At every good leaf $hist$ (depth $r < Q$), let $mu_hist in [0, 1]$ be a conditional median of $f(x)$ given $hist$. Because $p(1 - p) n >= frac(1, 2) min(k, n - k) >= Q = Omega(log^3 (2\/delta))$, we have $2 C e^(-frac(1, 16) p(1-p) n) <= delta \/ 2$ (and our hypothesis $epsilon >= C T^2 log(2\/delta) e^(-frac(1, 32) p(1-p) n)$ satisfies Theorem 2(1)'s threshold on $binom([n - r], k')$), so Theorem 2(1) at error $epsilon \/ 4$ gives $PP[ |f(x) - mu_hist| > epsilon \/ 4 mid(|) hist] <= 2 max(2^(-m_0), C e^(-frac(1, 16) p(1-p) n)) <= delta \/ 2$. To bound $|hat(f)(x) - mu_hist|$, we integrate the conditional tail via $m_t := ceil(2 log_2 (4 t \/ epsilon)) + 4$ for $t in [epsilon \/ 4, 1]$ (noting $m_t <= 5 (4 t \/ epsilon)^(3\/2)$ so $xi <= c t^3 p'^2(1 - p')^2 \/ (m_t^2 L^2)$, and $m_t \/ t <= 20 \/ epsilon$ so $t >= C m_t L e^(-frac(1, 16) p(1-p) n)$):
$ |hat(f)(x) - mu_hist| <= integral_0^1 PP[ |f(x) - mu_hist| > t mid(|) hist] thin d t <= frac(epsilon, 4) + integral_(epsilon\/4)^1 (frac(1, 8) (frac(epsilon, 4 t))^2 + 2 C e^(-frac(1, 16) p(1-p) n)) d t <= frac(epsilon, 4) + frac(epsilon, 32) + frac(epsilon, 32) < frac(epsilon, 2). $
By the triangle inequality, whenever $|f(x) - mu_hist| <= epsilon \/ 4$ at a good leaf we have $|hat(f)(x) - f(x)| < epsilon$, giving $PP_(x ~ binom([n], k))[ |hat(f)(x) - f(x)| > epsilon] <= delta \/ 2 + delta \/ 2 = delta$. #h(1fr) $square$

= Partial formal verification in Lean 4.36

To provide machine-checked assurance for the core algebraic, combinatorial, spectral, and analytic identities underlying Theorems 1 and 2, we carried out a *partial formalization* in Lean 4.36 (`RpmAaronsonAmbainis.lean`, `namespace RpmAaronsonAmbainis`), which builds cleanly in 10 seconds under `lake build --wfail` with zero warnings, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]` only. Table 2 maps all 16 verified Lean theorems to the corresponding results in this paper.

#figure(
  {
    set text(size: 9.2pt)
    set par(justify: false)
    table(
      columns: (38%, 53%, 9%),
      align: (left, left, center),
      stroke: 0.4pt,
      inset: 4.5pt,
      [*Paper result*], [*Verified Lean 4.36 theorems (`RpmAaronsonAmbainis.lean`)*], [*Count*],
      [Lemma 4.2 (Exact involution subscript decoupling $iota(i) = (pi iota)^(-1)(pi(i))$)], [`involution_subscript_decoupling`], [1],
      [Lemma 2.2 (Forward and inverse disagreement bijections for BBBV)], [`perm_inv_disagree_iff`, `perm_fwd_disagree_iff`], [2],
      [Theorem 3.1 (50/50 mixed-involution sign-representation cancellation)], [`mixed_involution_sign_zero`], [1],
      [Theorem 3.1 (Algebraic simplification & monotonicity of $k = 1, 2$ ratio formulas)], [`char_ratio_k1`, `char_ratio_k2`, `char_ratio_k1_le_k2`], [3],
      [Lemma 4.2 (Expander Mixing Markov/spectral bounds & $PP[cal(G)] >= p\/8$)], [`expander_markov_term_eq`, `expander_mixing_sqrt_term_le`, `expander_mixing_error_le`, `good_event_prob_ge_one_eighth`], [4],
      [Section 4.3 & 6.1 (RPM boundary $n$-cancellation & slice edge prob. $1\/n$)], [`rpm_boundary_cancel`, `slice_matching_edge_prob`], [2],
      [Section 5.2 (Greedy optional stopping & $O(T^6 k^2 \/ epsilon^6)$ budget)], [`greedy_expected_queries_le`, `greedy_query_budget_eval`], [2],
      [Section 6.2 (Boolean slice hypergeometric Chernoff split bound)], [`slice_chernoff_split_le`], [1],
    )
  },
  caption: [Mapping of all 16 Lean 4.36 verified theorems in `RpmAaronsonAmbainis.lean` to the corresponding results in this paper.],
) <tab:lean>

_Scope of formalization._ This is explicitly a *partial formalization* verifying the 16 core algebraic, combinatorial, spectral, and analytic lemmas listed in Table 2 (permutation involution decoupling, forward/inverse disagreement bijection, mixed-involution sign cancellation, algebraic simplification of the $k = 1, 2$ character ratio formulas, Expander Mixing error floor, boundary $n$-cancellation, slice matching probability $1\/n$, greedy query budget, and slice Chernoff split). It does *not* formalize the full Larsen–Shalev character bound \[LS08\], the `000140` Boolean-cube boundary-integral contraction \[CN140\], or quantum BBBV Hilbert-space semantics, which are proved or invoked in the paper text.

= Conclusion

We have resolved the Random Permutation Model open problem of `000140` \[CN140\], proving two-sided Aaronson–Ambainis certificate-weight concentration on $S_n$ and an unconditional $O(T^6 log^3(2\/delta) \/ epsilon^6)$-query deterministic classical simulation for arbitrary $T$-query bidirectional quantum algorithms over $pi ~ S_n$ (Theorem 1), alongside the matching concentration and $O(T^6 log^3(2\/delta) \/ (epsilon^3 p^2 (1 - p)^2))$-query classical simulation on the Boolean slice $binom([n], k)$ (Theorem 2). Natural open directions include determining whether $b = 1$ quantum certificate weights can be constructed directly on $S_n$ (which would sharpen the RPM classical query complexity from $T^6 \/ epsilon^6$ toward $T^6 \/ epsilon^3$ or $T^5 \/ epsilon^3$) and extending the two-sided mixed-involution framework to other finite classical groups and random regular graphs.

= References

#set text(size: 9.5pt)
#set par(leading: 0.44em)

\[AA14\] S. Aaronson and A. Ambainis. _The need for structure in quantum speedups._ Theory of Computing 10(6), 2014, pp. 133–166. \
\[BBBV97\] C. H. Bennett, E. Bernstein, G. Brassard and U. Vazirani. _Strengths and weaknesses of quantum computing._ SIAM Journal on Computing 26(5), 1997, pp. 1510–1523. \
\[BD16\] S. Ben-David. _The structure of promises in quantum speedups._ 11th Conference on the Theory of Quantum Computation, Communication and Cryptography (TQC), LIPIcs 61, 2016, pp. 7:1–7:14. \
\[Cha19\] A. Chailloux. _A note on the quantum query complexity of permutation symmetric functions._ 10th Innovations in Theoretical Computer Science Conference (ITCS), LIPIcs 124, 2019, pp. 19:1–19:7. \
\[Chv79\] V. Chvátal. _The tail of the hypergeometric distribution._ Discrete Mathematics 25(3), 1979, pp. 285–287. \
\[CN140\] `anthropics/crypto-notes`, Note `000140`. _Aaronson–Ambainis concentration and polynomial classical simulation via certificate weights._ 2026. Available at `https://github.com/anthropics/crypto-notes/tree/main/notes/000140-aaronson-ambainis-proof`. \
\[Fil16a\] Y. Filmus. _An orthogonal basis for functions over a slice of the Boolean hypercube._ Electronic Journal of Combinatorics 23(1), 2016, P1.23. \
\[Fil16b\] Y. Filmus. _Friedgut–Kalai–Naor theorem for slices of the Boolean cube._ Chicago Journal of Theoretical Computer Science, Article 14, 2016, pp. 1–17. \
\[LS08\] M. Larsen and A. Shalev. _Characters of symmetric groups: sharp bounds and applications._ Inventiones Mathematicae 174(3), 2008, pp. 645–687. \
\[Ras77\] R. Rasala. _On the minimal degrees of characters of $S_n$._ Journal of Algebra 45(1), 1977, pp. 132–181.
