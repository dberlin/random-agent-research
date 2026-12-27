#let author = "Daniel Berlin"
#let title = "Tight Omega(n log n) Quantum Edge-Query Lower Bound for Column-Permuted Half Graphs and Permutation Parity"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let RR = $bb(R)$
#let CC = $bb(C)$
#let calA = $cal(A)$
#let calB = $cal(B)$
#let calC = $cal(C)$
#let calH = $cal(H)$
#let calI = $cal(I)$
#let calY = $cal(Y)$
#let sfD = $sans("D")$
#let sfR = $sans("R")$
#let sfQ = $sans("Q")$
#let sgn = $op("sgn")$
#let opnorm(x) = $norm(#x)_(upright("op"))$
#let ind = $bold(1)$
#let ket(x) = $lr(|#x chevron.r)$
#let ket2(x, y) = $lr(|#x, #y chevron.r)$
#let bra(x) = $lr(chevron.l #x|)$
#let braket(x, y) = $lr(chevron.l #x | #y chevron.r)$
#let braketop(x, A, y) = $lr(chevron.l #x | #A | #y chevron.r)$
#let trp(a, b) = $(#a #h(0.22em) #b)$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Tight $Omega(n log n)$ Quantum Edge-Query Lower Bound for \
    Column-Permuted Half Graphs and Permutation Parity
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/half-graph-quantum-query")[github.com/dberlin/random-agent-research/half-graph-quantum-query]]
]

#v(0.45em)

*Abstract.* A *column-permuted half graph* of size $n$ is a bipartite graph whose adjacency matrix $M_tau in {0, 1}^(n times n)$ has entries $(M_tau)_(i, j) = ind[i >= tau(j)]$ for an unknown permutation $tau in S_n$. Mande, Sanyal, and Zamaraev (`arXiv:2507.03151`, 2025; revised Sept. 2026) proved that learning general half graphs $calH_n$ requires $sfQ(calH_n) = Theta(n log n)$ quantum edge queries, whereas for column-permuted half graphs $calC_n$ they established $sfD(calC_n) = sfR(calC_n) = Theta(n log n)$ and $sfQ(calC_n) = O(n log n)$ but only $sfQ(calC_n) = Omega(n)$, explicitly conjecturing $sfQ(calC_n) = Theta(n log n)$. We resolve this conjecture affirmatively by proving an explicit, unconditional lower bound $T >= ((1 - 2 sqrt(epsilon(1 - epsilon))) / (2 pi))(n H_(n-1) - (n - 1))$ on the number of quantum edge queries needed to compute any transposition-sensitive function $f : S_n -> calY$ with worst-case error $epsilon in [0, 1\/2)$. In particular, learning $tau in S_n$ and even deciding the *1-bit permutation parity* $sgn(tau) in {+1, -1}$ both require $Theta(n log n)$ quantum edge queries. The proof constructs a transposition-weighted adversary matrix $W_(tau, sigma) = 1 \/ abs(tau(a) - tau(b))$ for $sigma = tau compose trp(a, b)$, whose row sums equal $R_n = n H_(n-1) - (n - 1)$ and whose Hadamard query-difference products satisfy $opnorm(W compose D_(i, j)) < pi$ via Schur's test and strict convexity of $(a + b)^(-1) b^(-1\/2)$. By coherent column symmetrization, the exact same sharp bound holds for uniform average-case error $overline(epsilon) in [0, 1\/2)$ under a fixed worst-case query cap $T$ for any right-$S_n$-equivariant task (including learning and parity), alongside a general bound for arbitrary transposition-sensitive functions when $overline(epsilon) < 1\/4$. Finally, combining Theorem 1 with a block-diagonal ordered-search adversary yields the tight bound $Theta(n log m)$ for learning rectangular $m times n$ ($m >= n >= 2$) column-injection half graphs $calI_(n, m)$.

= Introduction, notation, and main results

Let $[n] := {1, dots, n}$ and let $S_n$ denote the symmetric group on $[n]$. For each permutation $tau in S_n$, the associated *column-permuted half graph* has bipartite adjacency matrix $M_tau in {0, 1}^(n times n)$ defined by
$ (M_tau)_(i, j) := ind[i >= tau(j)] quad (i, j in [n]), $
obtained by permuting the columns of the standard $n times n$ lower-triangular matrix $L_n$ ($L_(i, j) = ind[i >= j]$). Equivalently, querying an entry $(M_tau)_(i, j)$ answers the *threshold comparison* "is $tau(j) <= i$?" for a hidden permutation $tau in S_n$. We denote the family of $n times n$ column-permuted half graphs by $calC_n := {M_tau : tau in S_n}$, and the larger family of *general half graphs* (allowing independent row and column permutations, $(M_(pi, tau))_(i, j) = ind[pi(i) >= tau(j)]$) by $calH_n$.

We work in the standard quantum query model (see \[2, 3, 4, 5\] for background on quantum adversary lower bounds). A quantum query algorithm $calA$ with oracle access to $M_tau$ acts on a finite-dimensional Hilbert space $calH_Q times.o calH_A times.o calH_W$, where $calH_Q = op("span"){ket2(i, j) : i, j in [n]}$ is the query index register, $calH_A = op("span"){ket(0), ket(1)}$ is the answer qubit, and $calH_W$ is an arbitrary finite-dimensional workspace. A single query applies the bit-flip oracle unitary
$ O_tau ket2(i, j) ket(b) ket(w) = ket2(i, j) ket(b xor (M_tau)_(i, j)) ket(w). $
A $T$-query algorithm applies a sequence of input-independent unitaries $U_0, U_1, dots, U_T$ interleaved with $T$ invocations of $O_tau$, producing the final state $ket(psi_T^tau) = U_T O_tau U_(T-1) dots O_tau U_0 ket(0)$, followed by a POVM measurement ${E_y}_(y in calY)$ ($E_y >= 0$, $sum_(y in calY) E_y = I$). By the principle of deferred measurement, any algorithm making intermediate measurements with a fixed worst-case query cap $T$ can be simulated by a unitary $T$-query algorithm with the exact same output distribution. Let $H_k := sum_(d=1)^k 1\/d$ denote the $k$-th harmonic number (with $H_0 := 0$), and define
$ R_n := n H_(n-1) - (n - 1). $
Since $1\/x$ is strictly decreasing on $(0, infinity)$, $H_(n-1) > integral_1^n (d x)\/x = ln n$ for every $n >= 2$, so $R_n > n ln n - n + 1$.

== Prior art and technical contrast

Mande, Sanyal, and Zamaraev \[1\] initiated a systematic study of learning hidden matchings and half graphs via edge queries in the deterministic ($sfD$), randomized ($sfR$), and bounded-error quantum ($sfQ$) query models:
- *General half graphs $calH_n$:* In \[1, Lemma 4.6 and Table 1\], Mande, Sanyal, and Zamaraev already established the tight quantum complexity $sfQ(calH_n) = Theta(n log n)$, combining a quicksort-style $O(n log n)$ quantum algorithm with an $Omega(n log n)$ lower bound obtained by restricting to identical row and column permutations ($pi = tau$), which embeds comparison-based sorting into $calH_n$ and invokes Theorem 2 of Høyer, Neerbek, and Shi \[2\].
- *Column-permuted half graphs $calC_n$:* In \[1, Theorem 1.2\], they proved tight classical bounds $sfD(calC_n) = sfR(calC_n) = Theta(n log n)$ and a quantum upper bound $sfQ(calC_n) = O(n log n)$ (simply by running binary search independently on each column), but only an $Omega(n)$ quantum lower bound (via an unweighted Ambainis adversary \[3\] swapping columns of adjacent Hamming weights). In both Section 1.1.2 and Section 5 of \[1\] (still open in the September 2026 `v2` revision), they noted that they were unable to adapt the comparison-sorting proof of \[2, Theorem 2\] to threshold comparisons and explicitly conjectured $sfQ(calC_n) = Theta(n log n)$.

*Why existing adversaries do not directly apply.* First, Høyer, Neerbek, and Shi \[2, Theorem 2\] proved their $Omega(n log n)$ comparison-sorting lower bound using cyclic-shift pairs $sigma = tau^((k, d))$. Under threshold queries $(M_tau)_(i, j) = ind[i >= tau(j)]$, a cyclic shift of length $d$ alters $d + 1$ columns simultaneously, causing the per-query difference norm to blow up; moreover, even-length cyclic shifts are even permutations, so that adversary cannot lower-bound 1-bit permutation parity $sgn(tau)$. Second, contrast $calC_n$ with $n$ *independent* ordered searches, where each column threshold $tau(j) in [n]$ is chosen independently without the bijection constraint (i.e., $tau in [n]^n$). For $n$ independent ordered searches, an $Omega(n log n)$ quantum query lower bound follows directly from direct-sum / adversary composition of the ordered-search adversary of Høyer, Neerbek, and Shi \[2, Theorem 1\], which places weight $1 \/ abs(u - v)$ on pairs differing in a single coordinate. The mathematical content of our result is that the $Omega(n log n)$ lower bound *survives the global bijection promise $tau in S_n$* (which couples all $n$ columns and forbids single-column perturbations) and holds even for the *1-bit parity decision problem $sgn(tau)$* (where information-theoretic / Holevo arguments yield only $Omega(1)$), by transporting the $1 \/ abs(u - v)$ ordered-search weight onto transpositions $sigma = tau compose trp(a, b)$.

== Main results

Table 1 summarizes our bounds alongside the prior state of the art from \[1\].

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (1.80in, 1.48in, 1.72in, 1.50in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.6pt,
  [*Problem*], [*Prior quantum bound*], [*Our quantum bound*], [*Reference*],
  [General half graphs $calH_n$], [$Theta(n log n)$ \[1, Lem. 4.6\]], [$Theta(n log n)$ (stronger proof)], [Cor. 1 (via $calC_n subset calH_n$)],
  [Column-permuted half graphs $calC_n$], [$Omega(n)$ vs. $O(n log n)$ \[1, Thm. 1.2\]], [$Theta(n log n)$ (explicit const.)], [Thm. 1 & Cor. 1],
  [1-bit parity $sgn(tau)$ on $calC_n$], [— (open)], [$Theta(n log n)$ (explicit const.)], [Thm. 1 & Cor. 1],
  [Uniform avg.-case error on $calC_n$], [—], [Sharp $Omega(n log n)$, $overline(epsilon) < 1\/2$], [Thm. 1(2a) (fixed cap $T$)],
  [Rectangular $m times n$ injections $calI_(n, m)$], [—], [$Theta(n log m)$ for all $m >= n >= 2$], [Cor. 2],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Quantum edge-query complexity bounds for learning half graphs and deciding permutation parity.]
]
]

We call a function $f : S_n -> calY$ *transposition-sensitive* if $f(tau) != f(tau compose trp(a, b))$ for every $tau in S_n$ and every transposition $trp(a, b)$ ($1 <= a < b <= n$). Both the full learning problem $f(tau) = tau$ and the 1-bit parity problem $f(tau) = sgn(tau) in {+1, -1}$ are transposition-sensitive. We further call $f : S_n -> calY$ *right-$S_n$-equivariant* if there is a right group action $(y, rho) |-> y dot.c rho$ of $S_n$ on $calY$ such that $f(tau compose rho) = f(tau) dot.c rho$ for all $tau, rho in S_n$ (so $y |-> y dot.c rho^(-1)$ inverts the action). Both $f(tau) = tau$ (with $y dot.c rho = y compose rho$) and $f(tau) = sgn(tau)$ (with $y dot.c rho = sgn(rho) y$) are right-$S_n$-equivariant.

*Theorem 1 (Tight Quantum Query Lower Bound for $calC_n$ and Permutation Parity).* _Let $n >= 1$ be an integer, and let $f : S_n -> calY$ be any transposition-sensitive function. Let $calA$ be any quantum algorithm with a fixed worst-case query cap $T$ to the edge oracle $O_tau$, and set $epsilon_tau := Pr[calA^(O_tau) != f(tau)]$ for each $tau in S_n$ and $overline(epsilon) := (1\/n!) sum_(tau in S_n) epsilon_tau$._
1. _*(Worst-case error):* If $max_(tau in S_n) epsilon_tau <= epsilon$ for some $epsilon in [0, 1\/2)$, then_
   $ T >= (1 - 2 sqrt(epsilon(1 - epsilon))) / (2 pi) (n H_(n-1) - (n - 1)). $
   _For $n >= 2$, this implies $T > ((1 - 2 sqrt(epsilon(1 - epsilon))) / (2 pi))(n ln n - n + 1)$._
2. _*(Uniform average-case error under fixed query cap $T$):*_
   - _(a) If $f$ is right-$S_n$-equivariant (including learning $f(tau) = tau$ and parity $f(tau) = sgn(tau)$) and $overline(epsilon) in [0, 1\/2)$, then_
     $ T >= (1 - 2 sqrt(overline(epsilon)(1 - overline(epsilon)))) / (2 pi) (n H_(n-1) - (n - 1)). $
   - _(b) For arbitrary transposition-sensitive $f$ (not necessarily equivariant) and $overline(epsilon) in [0, 1\/4)$,_
     $ T >= (1 - 2 sqrt(overline(epsilon))) / (2 pi) (n H_(n-1) - (n - 1)). $

*Remark 1.1 (Fixed query cap vs. expected queries).* Part 2 of Theorem 1 bounds algorithms that make at most a *fixed worst-case number $T$ of queries* on every input while achieving uniform-average error $overline(epsilon)$; it is not a bound on expected query complexity when the query count itself may vary with $tau$.

*Corollary 1 (Resolution of the Conjecture of Mande, Sanyal, and Zamaraev \[1\]).* _For every fixed $epsilon in [0, 1\/2)$:_
- _The $epsilon$-error quantum edge-query complexity of learning an $n times n$ column-permuted half graph is $sfQ_epsilon (calC_n) = Theta(n log n)$, resolving the open conjecture of \[1, §§1.1.2 and 5\]. Explicitly, for $epsilon = 1\/3$ we have $sfQ_(1\/3)(calC_n) >= ((3 - 2 sqrt(2)) / (6 pi))(n ln n - n + 1)$, and for exact algorithms ($epsilon = 0$) we have $sfQ_0 (calC_n) >= (1\/(2 pi))(n ln n - n + 1)$._
- _The $epsilon$-error quantum edge-query complexity of deciding the 1-bit parity $sgn(tau)$ from edge queries to $M_tau in calC_n$ is $Theta(n log n)$._
- _Because $calC_n subset calH_n$ (the special case $pi = op("id")$), this also gives a strictly stronger proof of $sfQ_epsilon (calH_n) = Omega(n log n)$ (previously proved in \[1, Lemma 4.6\] via comparison sorting), holding already on $calC_n$ and for 1-bit parity._

*Corollary 2 (Rectangular $m times n$ Column-Injection Half Graphs).* _For all integers $m >= n >= 2$, let $calI_(n, m)$ denote the set of all injections $tau : [n] arrow.r.hook [m]$, with edge oracle $(M_tau)_(i, j) = ind[i >= tau(j)]$ for $(i, j) in [m] times [n]$. For every fixed $epsilon in [0, 1\/2)$, the $epsilon$-error quantum edge-query complexity of learning $tau in calI_(n, m)$ is $Theta(n log m)$._

= Proof of Theorem 1

For $n = 1$, $R_1 = 0$ and all inequalities hold trivially. Assume henceforth that $n >= 2$.

== Step 1: The transposition-weighted adversary matrix $W$

Define the $n! times n!$ real matrix $W$ indexed by $S_n times S_n$ by
$ W_(tau, sigma) := cases(1 / abs(tau(a) - tau(b)) & "if" sigma = tau compose trp(a, b) "for some" 1 <= a < b <= n, 0 & "otherwise.") $
Since $sigma = tau compose trp(a, b) <==> tau = sigma compose trp(a, b)$ and $abs(tau(a) - tau(b)) = abs(sigma(b) - sigma(a))$, $W$ is symmetric, nonnegative, and has zero diagonal. Moreover, $W$ is bipartite with respect to $sgn(tau)$, because every transposition flips permutation parity.

For any fixed $tau in S_n$, as ${a, b}$ ranges over all $binom(n, 2)$ unordered pairs in $[n]$, the image ${tau(a), tau(b)}$ ranges bijectively over all $binom(n, 2)$ unordered pairs ${u, v} subset [n]$. Therefore every row of $W$ has the exact same sum:
$ sum_(sigma in S_n) W_(tau, sigma) = sum_(1 <= u < v <= n) 1 / (v - u) = sum_(d=1)^(n-1) (n - d) / d = n H_(n-1) - (n - 1) = R_n. $

== Step 2: Potential function and boundary values

Let $ket(psi_t^tau)$ denote the unit state vector of $calA^(O_tau)$ after $t$ queries ($0 <= t <= T$), with $ket(psi_0^tau) = ket(psi_0)$ independent of $tau$. Define the adversary potential
$ Phi_t := sum_(tau, sigma in S_n) W_(tau, sigma) braket(psi_t^tau, psi_t^sigma). $
Because $W_(tau, sigma) = W_(sigma, tau) in RR$ and $braket(psi_t^sigma, psi_t^tau) = overline(braket(psi_t^tau, psi_t^sigma))$, $Phi_t$ is real for all $t$. At $t = 0$, $braket(psi_0^tau, psi_0^sigma) = 1$ for all $tau, sigma$, so
$ Phi_0 = sum_(tau in S_n) sum_(sigma in S_n) W_(tau, sigma) = n! dot R_n. $

At $t = T$, let $p_y^tau := braketop(psi_T^tau, E_y, psi_T^tau)$ be the probability that $calA^(O_tau)$ outputs $y in calY$. Then $p_(f(tau))^tau = 1 - epsilon_tau$. For any pair $(tau, sigma)$ with $W_(tau, sigma) > 0$, we have $sigma = tau compose trp(a, b)$ for a transposition, so transposition-sensitivity gives $f(tau) != f(sigma)$ and hence $p_(f(tau))^sigma <= 1 - p_(f(sigma))^sigma = epsilon_sigma$. Since $E_y >= 0$ and $sum_(y in calY) E_y = I$, two applications of Cauchy–Schwarz yield
$ abs(braket(psi_T^tau, psi_T^sigma)) &= abs(sum_(y in calY) braketop(psi_T^tau, E_y, psi_T^sigma)) <= sum_(y in calY) sqrt(p_y^tau p_y^sigma) \
&= sqrt(p_(f(tau))^tau p_(f(tau))^sigma) + sum_(y != f(tau)) sqrt(p_y^tau p_y^sigma) \
&<= sqrt(p_(f(tau))^tau p_(f(tau))^sigma) + sqrt((1 - p_(f(tau))^tau)(1 - p_(f(tau))^sigma)). $

- *Worst-case error ($epsilon in [0, 1\/2)$):* Set $p := p_(f(tau))^tau in [1 - epsilon, 1]$ and $q := p_(f(tau))^sigma in [0, epsilon]$. On the domain $0 <= q <= epsilon < 1\/2 < 1 - epsilon <= p <= 1$, the function $g(p, q) := sqrt(p q) + sqrt((1 - p)(1 - q))$ satisfies
  $ (partial g) / (partial p) = 1/2 (sqrt(q / p) - sqrt((1 - q) / (1 - p))) <= 0, quad (partial g) / (partial q) = 1/2 (sqrt(p / q) - sqrt((1 - p) / (1 - q))) >= 0 $
  (since $q <= p <==> q\/p <= (1 - q)\/(1 - p)$). Thus $g(p, q) <= g(1 - epsilon, epsilon) = 2 sqrt(epsilon(1 - epsilon))$, whence
  $ abs(Phi_T) <= 2 sqrt(epsilon(1 - epsilon)) dot Phi_0. $
- *General non-equivariant average-case error ($overline(epsilon) in [0, 1\/4)$):* For any $epsilon_tau, epsilon_sigma in [0, 1]$, using $p_(f(tau))^tau <= 1$, $p_(f(tau))^sigma <= epsilon_sigma$, $1 - p_(f(tau))^tau = epsilon_tau$, and $1 - p_(f(tau))^sigma <= 1$ gives the unconditional inequality $abs(braket(psi_T^tau, psi_T^sigma)) <= sqrt(epsilon_sigma) + sqrt(epsilon_tau)$. Summing against $W_(tau, sigma) >= 0$ and using symmetry, $R_n$-regularity, and Cauchy–Schwarz yields
  $ abs(Phi_T) <= sum_(tau, sigma in S_n) W_(tau, sigma) (sqrt(epsilon_tau) + sqrt(epsilon_sigma)) = 2 R_n sum_(tau in S_n) sqrt(epsilon_tau) <= 2 R_n sqrt(n!) sqrt(sum_(tau in S_n) epsilon_tau) = 2 sqrt(overline(epsilon)) dot Phi_0. $

== Step 3: Spectral bound on Hadamard query-difference matrices

For each $(i, j) in [n]^2$, let $D_(i, j) in {0, 1}^(S_n times S_n)$ be the indicator matrix with $(D_(i, j))_(tau, sigma) = 1$ iff $(M_tau)_(i, j) != (M_sigma)_(i, j)$, and let $W compose D_(i, j)$ denote the entrywise (Hadamard) product.

*Lemma 1.* _For every $(i, j) in [n]^2$, $opnorm(W compose D_(i, j)) < pi$._

*Proof.* If $i = n$, then $(M_tau)_(n, j) = ind[n >= tau(j)] = 1$ for every $tau in S_n$, so $D_(n, j) = 0$ and $opnorm(W compose D_(n, j)) = 0 < pi$.

Now fix $i in {1, dots, n - 1}$ and $j in [n]$. Note that $W compose D_(i, j)$ is symmetric and nonnegative. Define the strictly positive weight vector $w in RR_(>0)^(S_n)$ by
$ w(tau) := 1 / sqrt(abs(i + 1\/2 - tau(j))). $
Fix any $tau in S_n$ and write $u := tau(j) in [n]$. A permutation $sigma in S_n$ satisfies $(W compose D_(i, j))_(tau, sigma) > 0$ if and only if $sigma = tau compose trp(a, b)$ for some $a < b$ *and* $ind[i >= tau(j)] != ind[i >= sigma(j)]$. The second condition forces $sigma(j) != tau(j)$, hence $j in {a, b}$, so $sigma = tau compose trp(j, k)$ for a unique $k in [n] without {j}$. Setting $v := tau(k) = sigma(j)$, the map $k |-> v$ is a bijection between ${k in [n] without {j} : ind[i >= u] != ind[i >= tau(k)]}$ and ${i + 1, dots, n}$ (if $u <= i$) or ${1, dots, i}$ (if $u > i$). In both cases, $(W compose D_(i, j))_(tau, sigma) = 1 \/ abs(v - u)$.

Set $a := abs(i + 1\/2 - u) >= 1\/2$. If $u <= i$, then $v - u = a + (v - i - 1\/2)$ as $m := v - i - 1$ runs over $0, 1, dots, n - i - 1$. If $u > i$, then $u - v = a + (i + 1\/2 - v)$ as $m := i - v$ runs over $0, 1, dots, i - 1$. Letting $M in {n - i, i}$ in the respective cases,
$ 1 / w(tau) sum_(sigma in S_n) (W compose D_(i, j))_(tau, sigma) w(sigma) = sqrt(a) sum_(m=0)^(M-1) 1 / ((a + m + 1\/2) sqrt(m + 1\/2)). $
Define $h(b) := (a + b)^(-1) b^(-1\/2)$ on $(0, infinity)$. Differentiating twice gives
$ h''(b) = 2 (a + b)^(-3) b^(-1\/2) + (a + b)^(-2) b^(-3\/2) + 3/4 (a + b)^(-1) b^(-5\/2) > 0 quad (b > 0), $
so $h$ is strictly convex on $(0, infinity)$. Moreover, $0 < h(b) <= a^(-1) b^(-1\/2)$, so $h$ is integrable on $(0, 1]$. For every integer $m >= 0$, the supporting tangent line to $h$ at the midpoint $m + 1\/2$ satisfies $h(b) >= h(m + 1\/2) + h'(m + 1\/2)(b - m - 1\/2)$ for all $b in (m, m + 1]$; integrating over $(m, m + 1]$ eliminates the linear term and yields
$ h(m + 1\/2) <= integral_m^(m+1) h(b) thin d b. $
Summing over $m = 0, dots, M - 1$ and substituting $b = a t^2$ ($d b = 2 a t thin d t$) gives
$ sqrt(a) sum_(m=0)^(M-1) h(m + 1\/2) <= sqrt(a) integral_0^M (d b) / ((a + b) sqrt(b)) < sqrt(a) integral_0^infinity (d b) / ((a + b) sqrt(b)) = 2 integral_0^infinity (d t) / (1 + t^2) = pi. $
Thus $sum_(sigma in S_n) (W compose D_(i, j))_(tau, sigma) w(sigma) < pi dot w(tau)$ for every $tau in S_n$. By Schur's test for symmetric nonnegative matrices, $opnorm(W compose D_(i, j)) < pi$. #h(1fr) $square$

== Step 4: Single-query progress and telescoping

Decompose $ket(psi_t^tau)$ in the Hadamard basis ${ket(+), ket(-)}$ of the answer qubit $calH_A$:
$ ket(psi_t^tau) = sum_(i, j = 1)^n ket2(i, j) times.o (ket(+) ket(alpha_(t, i, j)^tau) + ket(-) ket(beta_(t, i, j)^tau)), $
where $sum_(i, j = 1)^n (norm(alpha_(t, i, j)^tau)^2 + norm(beta_(t, i, j)^tau)^2) = norm(psi_t^tau)^2 = 1$. On this basis, the oracle acts by
$ O_tau ket2(i, j) ket(+) = ket2(i, j) ket(+), quad O_tau ket2(i, j) ket(-) = (-1)^((M_tau)_(i, j)) ket2(i, j) ket(-). $
Since the subsequent input-independent unitary $U_(t+1)$ preserves inner products and $1 - (-1)^((M_tau)_(i, j) xor (M_sigma)_(i, j)) = 2 (D_(i, j))_(tau, sigma)$, we obtain
$ braket(psi_t^tau, psi_t^sigma) - braket(psi_(t+1)^tau, psi_(t+1)^sigma) = 2 sum_(i, j = 1)^n (D_(i, j))_(tau, sigma) braket(beta_(t, i, j)^tau, beta_(t, i, j)^sigma). $
For each $(i, j) in [n]^2$, let $v^((i, j)) in RR_(>= 0)^(S_n)$ be the vector with entries $v_tau^((i, j)) := norm(beta_(t, i, j)^tau)$. Applying Cauchy–Schwarz and Lemma 1 gives, for every $t in {0, dots, T - 1}$,
$ abs(Phi_t - Phi_(t+1)) &<= 2 sum_(i, j = 1)^n sum_(tau, sigma in S_n) (W compose D_(i, j))_(tau, sigma) norm(beta_(t, i, j)^tau) norm(beta_(t, i, j)^sigma) \
&= 2 sum_(i, j = 1)^n (v^((i, j)))^T (W compose D_(i, j)) v^((i, j)) \
&<= 2 sum_(i, j = 1)^n opnorm(W compose D_(i, j)) norm(v^((i, j)))_2^2 \
&<= 2 pi sum_(tau in S_n) sum_(i, j = 1)^n norm(beta_(t, i, j)^tau)^2 <= 2 pi dot n!. $
Telescoping over $t = 0, dots, T - 1$ gives
$ Phi_0 - abs(Phi_T) <= abs(Phi_0 - Phi_T) <= sum_(t=0)^(T-1) abs(Phi_t - Phi_(t+1)) <= 2 pi dot n! dot T. $
Substituting $Phi_0 = n! R_n$ and the worst-case bound $abs(Phi_T) <= 2 sqrt(epsilon(1 - epsilon)) Phi_0$ (resp. the general average-case bound $abs(Phi_T) <= 2 sqrt(overline(epsilon)) Phi_0$) from Step 2 and dividing by $2 pi dot n!$ proves Part 1 and Part 2(b) of Theorem 1.

== Step 5: Sharp average-case bound via coherent column symmetrization

To prove Part 2(a), suppose $f : S_n -> calY$ is right-$S_n$-equivariant ($f(tau compose rho) = f(tau) dot.c rho$ for all $tau, rho in S_n$), and let $calA$ be any quantum algorithm with a fixed worst-case query cap $T$ and uniform-average error $overline(epsilon) = (1\/n!) sum_(tau in S_n) Pr[calA^(O_tau) != f(tau)] in [0, 1\/2)$. Construct a symmetrized $T$-query quantum algorithm $calA_("sym")$ as follows:
1. Draw a permutation $rho in S_n$ uniformly at random (equivalently, prepare the uniform superposition $(n!)^(-1\/2) sum_(rho in S_n) ket(rho)$ in a control register, which uses zero queries).
2. Simulate $calA$ on oracle $O_(tau compose rho)$: at each of the $T$ queries, coherently remap the column index via the unitary $ket2(i, j) ket(rho) |-> ket2(i, rho(j)) ket(rho)$, invoke $O_tau$ (which XORs $(M_tau)_(i, rho(j)) = ind[i >= tau(rho(j))] = (M_(tau compose rho))_(i, j)$ into the answer qubit), and uncompute the remapping $ket2(i, rho(j)) ket(rho) |-> ket2(i, j) ket(rho)$.
3. Let $hat(y) in calY$ be the measurement outcome of $calA$, and output $hat(y) dot.c rho^(-1)$ (specifically, $hat(y) compose rho^(-1)$ for learning $f(tau) = tau$, or $sgn(rho) hat(y)$ for parity $f(tau) = sgn(tau)$).

For every fixed $tau in S_n$, as $rho$ ranges uniformly over $S_n$, the product $tau compose rho$ ranges uniformly over $S_n$, and the error event satisfies $hat(y) dot.c rho^(-1) != f(tau) <==> hat(y) != f(tau) dot.c rho = f(tau compose rho)$. Therefore $calA_("sym")$ makes the *exact same fixed number $T$ of queries* and achieves *exact worst-case error*
$ Pr[calA_("sym")^(O_tau) != f(tau)] = 1 / n! sum_(rho in S_n) Pr[calA^(O_(tau compose rho)) != f(tau compose rho)] = overline(epsilon) quad (forall tau in S_n). $
Applying Part 1 to $calA_("sym")$ with $epsilon = overline(epsilon) in [0, 1\/2)$ yields Part 2(a) and completes the proof. #h(1fr) $square$

= Proof of Corollary 2 (rectangular $m times n$ half graphs)

*Upper bound.* For any $m >= n >= 2$ and any injection $tau in calI_(n, m)$, running classical binary search independently on each of the $n$ columns determines $tau(j) in [m]$ in $ceil(log_2 m)$ edge queries per column, giving an exact deterministic (hence quantum) algorithm using $n ceil(log_2 m) = O(n log m)$ queries.

*Lower bound.* Fix $epsilon in [0, 1\/2)$ and let $calA$ be any $T$-query quantum algorithm learning $tau in calI_(n, m)$ with worst-case error at most $epsilon$. We establish two lower bounds and combine them:

1. *Permutation embedding ($Omega(n log n)$ for all $m >= n >= 2$):* Restricting $tau$ to bijections $[n] -> [n] subset.eq [m]$ embeds $calC_n arrow.r.hook calI_(n, m)$. For every such $tau$, rows $i > n$ satisfy $(M_tau)_(i, j) = ind[i >= tau(j)] = 1$ identically (independent of $tau$), so $calA$ can be simulated with oracle access to $calC_n$ using the same $T$ queries (replacing queries with $i > n$ by an unconditional bit-flip on the answer qubit). By Theorem 1(1),
   $ T >= (1 - 2 sqrt(epsilon(1 - epsilon))) / (2 pi) (n H_(n-1) - (n - 1)) = Omega(n log n). $

2. *Block-diagonal ordered-search adversary ($Omega(n log(m\/n))$ for $m >= 2 n$):* Assume now that $m >= 2 n$, and set $L := floor(m\/n) >= 2$. Partition ${1, dots, n L} subset.eq [m]$ into $n$ disjoint contiguous blocks $B_r := {(r - 1) L + 1, dots, r L}$ ($r in [n]$), and restrict to the product family $calB := B_1 times dots times B_n subset.eq calI_(n, m)$ of size $abs(calB) = L^n$ (every $tau in calB$ is automatically injective because the blocks $B_r$ are pairwise disjoint). Define the symmetric nonnegative weight matrix $tilde(W)$ indexed by $calB times calB$ by
   $ tilde(W)_(tau, sigma) := cases(1 / abs(tau(r) - sigma(r)) & "if" tau "and" sigma "differ in exactly one coordinate" r in [n], 0 & "otherwise.") $
   Note that unlike the permutation matrix $W$ of Theorem 1, the row sums of $tilde(W)$ are *not* constant: writing $tau(r) = (r - 1) L + u_r$ with $u_r in [L]$, row $tau$ has sum $sum_(r=1)^n (H_(u_r - 1) + H_(L - u_r))$, which depends on $tau$. However, for worst-case error $epsilon in [0, 1\/2)$, the potential argument requires only the total initial weight $tilde(Phi)_0 := sum_(tau, sigma in calB) tilde(W)_(tau, sigma)$ (equivalently, $opnorm(tilde(W)) >= tilde(Phi)_0 \/ L^n$). Summing over all $n$ coordinates, all $L^(n-1)$ choices of the remaining coordinates, and all ordered pairs $u != v$ in $[L]$ yields
   $ tilde(Phi)_0 = n L^(n-1) dot 2 sum_(1 <= u < v <= L) 1 / (v - u) = 2 n L^n (H_(L-1) - 1 + 1 / L), $
   so the average row sum is $tilde(Phi)_0 \/ L^n = 2 n (H_(L-1) - 1 + 1\/L)$ (which is strictly positive for all $L >= 2$, equaling $n$ at $L = 2$ and exceeding $2 n (ln L - 1 + 1\/L)$ for all $L >= 2$).

   Now fix any query $(i, j) in [m] times [n]$. If $i < (j - 1) L + 1$ or $i >= j L$, then $(M_tau)_(i, j)$ is constant on $calB$ (identically $0$ or identically $1$), so $D_(i, j) = 0$. If $(j - 1) L + 1 <= i < j L$, then $tilde(W) compose D_(i, j)$ connects only pairs $(tau, sigma)$ that agree on all coordinates $r != j$ and have $tau(j), sigma(j) in B_j$ on opposite sides of $i + 1\/2$. Hence $tilde(W) compose D_(i, j)$ is block-diagonal with $L^(n-1)$ identical $L times L$ blocks, each equal to the bipartite Cauchy cut matrix on $B_j$. Applying the exact same Schur's test vector $w(tau) = abs(i + 1\/2 - tau(j))^(-1\/2)$ and midpoint convexity argument from Lemma 1 shows $opnorm(tilde(W) compose D_(i, j)) < pi$ for every $(i, j) in [m] times [n]$. By Step 4, each query changes $tilde(Phi)_t$ by at most $2 pi L^n$, while worst-case error $epsilon in [0, 1\/2)$ gives $abs(tilde(Phi)_T) <= 2 sqrt(epsilon(1 - epsilon)) tilde(Phi)_0$. Telescoping yields
   $ T >= (1 - 2 sqrt(epsilon(1 - epsilon))) / pi dot n (H_(L-1) - 1 + 1 / L) = Omega(n log(m / n)). $

3. *Combining both regimes:* For $n <= m < 2 n$, bound (1) alone gives $T = Omega(n log n) = Omega(n log m)$. For $m >= 2 n$, taking the maximum of bound (1) ($Omega(n log n)$) and bound (2) ($Omega(n log(m\/n))$) gives
   $ T = max(Omega(n log n), Omega(n log(m / n))) = Omega(n log m), $
   since $log m = log n + log(m\/n) <= 2 max(log n, log(m\/n))$. Thus $sfQ_epsilon (calI_(n, m)) = Theta(n log m)$ for all $m >= n >= 2$. #h(1fr) $square$

= Numerical verification

The standalone Python script `verify_half_graph.py` in the repository independently verifies every quantitative claim of the proof:
- *Exact adversary matrix $W$ ($n = 2, 3, 4, 5, 6$, up to $n! = 720$):* Verified symmetry, bipartiteness with respect to $sgn(tau)$, exact constant row sums $R_n = n H_(n-1) - (n - 1)$ (and $opnorm(W) = R_n$ to $10^(-10)$), and $max_(i, j) opnorm(W compose D_(i, j)) <= max_(i, j, tau) ((W compose D_(i, j)) w)_tau \/ w_tau < pi$:
  - $n = 2$: $R_2 = 1.0000$, $max opnorm(W compose D_(i, j)) = 1.000000$, max Schur ratio $= 1.000000 < pi$;
  - $n = 3$: $R_3 = 2.5000$, $max opnorm(W compose D_(i, j)) = 1.118034$, max Schur ratio $= 1.288675 < pi$;
  - $n = 4$: $R_4 = 4.3333$, $max opnorm(W compose D_(i, j)) = 1.267592$, max Schur ratio $= 1.437746 < pi$;
  - $n = 5$: $R_5 = 6.4167$, $max opnorm(W compose D_(i, j)) = 1.332965$, max Schur ratio $= 1.532237 < pi$;
  - $n = 6$: $R_6 = 8.7000$, $max opnorm(W compose D_(i, j)) = 1.408319$, max Schur ratio $= 1.598904 < pi$.
- *Midpoint convexity sum and harmonic bound:* Verified $sqrt(a) sum_(m=0)^(10^5 - 1) ((a + m + 1\/2) sqrt(m + 1\/2))^(-1) < pi$ across $a in {0.5, 1.5, dots, 199.5}$ (maximum $3.017843 < 3.141593$ at $a = 96.5$), and $R_n > n ln n - n + 1$ for all $n in {2, dots, 1000}$.
- *Full unitary bit-flip oracle simulation ($n = 2, 3, 4$):* Simulated $5$-query quantum circuits with Haar-random unitaries and exact bit-flip oracles $O_tau$ on $calH_Q times.o calH_A times.o calH_W$; verified $abs(Phi_t - Phi_(t+1)) <= 2 pi dot n!$ at every step ($1.3587 <= 12.5664$ for $n = 2$; $4.4673 <= 37.6991$ for $n = 3$; $15.0696 <= 150.7964$ for $n = 4$).
- *Rectangular block adversary $tilde(W)$:* Verified exact total weight $tilde(Phi)_0 = 2 n L^n (H_(L-1) - 1 + 1\/L)$, non-constant row sums, and $max_(i, j) opnorm(tilde(W) compose D_(i, j)) < pi$ for $(n, L) = (2, 4)$ ($tilde(Phi)_0 = 69.3333$, row sums in $[3.6667, 5.0000]$, max norm $= 1.267592 < pi$) and $(n, L) = (3, 3)$ ($tilde(Phi)_0 = 135.0000$, row sums in $[4.5000, 6.0000]$, max norm $= 1.118034 < pi$).

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] N. S. Mande, S. Sanyal, and V. Zamaraev. _Complexity of learning matchings and half graphs via edge queries._ Preprint, `arXiv:2507.03151v1` (July 3, 2025) and `arXiv:2507.03151v2` (September 11, 2026). \
\[2\] P. Høyer, J. Neerbek, and Y. Shi. _Quantum complexities of ordered searching, sorting, and element distinctness._ Algorithmica 34(4), 2002, pp. 429–448 (`arXiv:quant-ph/0102078`; preliminary version in ICALP 2001). \
\[3\] A. Ambainis. _Quantum lower bounds by quantum arguments._ Journal of Computer and System Sciences 64(4), 2002, pp. 750–767. \
\[4\] H. Barnum, M. Saks, and M. Szegedy. _Quantum query complexity and semi-definite programming._ Proceedings of the 18th IEEE Annual Conference on Computational Complexity (CCC), 2003, pp. 179–193. \
\[5\] P. Høyer, T. Lee, and R. Špalek. _Negative weights make adversaries stronger._ Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC), 2007, pp. 526–535.
