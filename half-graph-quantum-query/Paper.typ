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
#let EE = $bb(E)$
#let calA = $cal(A)$
#let calC = $cal(C)$
#let calH = $cal(H)$
#let calI = $cal(I)$
#let calY = $cal(Y)$
#let sfD = $sans("D")$
#let sfR = $sans("R")$
#let sfQ = $sans("Q")$
#let sgn = $op("sgn")$
#let Im = $op("Im")$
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

*Abstract.* A *column-permuted half graph* of size $n$ is a bipartite graph whose adjacency matrix $M_tau in {0, 1}^(n times n)$ has entries $(M_tau)_(i, j) = ind[i >= tau(j)]$ for an unknown permutation $tau in S_n$. Mande, Sanyal, and Zamaraev (`arXiv:2507.03151`, 2025; revised Sept. 2026) proved that learning general half graphs $calH_n$ requires $sfQ(calH_n) = Theta(n log n)$ quantum edge queries, whereas for column-permuted half graphs $calC_n$ they established $sfD(calC_n) = sfR(calC_n) = Theta(n log n)$ and $sfQ(calC_n) = O(n log n)$ but only $sfQ(calC_n) = Omega(n)$, explicitly conjecturing $sfQ(calC_n) = Theta(n log n)$. We resolve this conjecture affirmatively by proving an explicit, unconditional lower bound $T >= ((1 - 2 sqrt(overline(epsilon)(1 - overline(epsilon)))) / (2 pi))(n H_(n-1) - (n - 1))$ for *every* transposition-sensitive function $f : S_n -> calY$ and *every* uniform average-case error $overline(epsilon) in [0, 1\/2)$ (and hence worst-case error $epsilon in [0, 1\/2)$), with no equivariance assumption required. In particular, learning $tau in S_n$ and even deciding the *1-bit permutation parity* $sgn(tau) in {+1, -1}$ both require $Theta(n log n)$ quantum edge queries. The proof constructs a transposition-weighted adversary matrix $W_(tau, sigma) = 1 \/ abs(tau(a) - tau(b))$ for $sigma = tau compose trp(a, b)$ with constant row sum $R_n = n H_(n-1) - (n - 1)$ and Hadamard query-difference norms $opnorm(W compose D_(i, j)) < pi$ via Schur's test and strict convexity of $(a + b)^(-1) b^(-1\/2)$, combined with a direct Cauchy–Schwarz bound under the normalized edge distribution $mu$. Furthermore, by truncating and purifying halted branches into the oracle-invariant $ket(+)$ subspace, the exact same lower bound holds for the *uniform mean expected query count* $(1\/n!) sum_(tau in S_n) EE_tau [Q]$ of any quantum query algorithm with classical stopping. Finally, a single unified left-swap adversary on all injections $calI_(n, m)$ ($2 <= n <= m$) yields a closed-form $Theta(n log m)$ lower bound for rectangular $m times n$ column-injection half graphs—recovering $R_n$ identically at $m = n$ and growing as $~ 2 n ln m$ for $m >> n$—under both fixed query caps and classical stopping, while a circular-weight regular variant extends the bound to *uniform average-case error* on $calI_(n, m)$ with explicit bound $((1 - 2 sqrt(overline(epsilon)(1 - overline(epsilon))))\/(4 pi)) n H_(m-1)$.

= Introduction, notation, and main results

Let $[n] := {1, dots, n}$ and let $S_n$ denote the symmetric group on $[n]$. For each permutation $tau in S_n$, the associated *column-permuted half graph* has bipartite adjacency matrix $M_tau in {0, 1}^(n times n)$ defined by
$ (M_tau)_(i, j) := ind[i >= tau(j)] quad (i, j in [n]), $
obtained by permuting the columns of the standard $n times n$ lower-triangular matrix $L_n$ ($L_(i, j) = ind[i >= j]$). Equivalently, querying an entry $(M_tau)_(i, j)$ answers the *threshold comparison* "is $tau(j) <= i$?" for a hidden permutation $tau in S_n$. We denote the family of $n times n$ column-permuted half graphs by $calC_n := {M_tau : tau in S_n}$, and the larger family of *general half graphs* (allowing independent row and column permutations, $(M_(pi, tau))_(i, j) = ind[pi(i) >= tau(j)]$) by $calH_n$. More generally, for integers $2 <= n <= m$, we let $calI_(n, m)$ denote the set of all injections $tau : [n] arrow.r.hook [m]$, with $m times n$ bipartite adjacency matrix $(M_tau)_(i, j) := ind[i >= tau(j)]$ for $(i, j) in [m] times [n]$.

We work in the standard quantum query model (see \[2, 3, 4, 5\] for background on quantum adversary lower bounds). A quantum query algorithm $calA$ with oracle access to $M_tau$ acts on a finite-dimensional Hilbert space $calH_Q times.o calH_A times.o calH_W$, where $calH_Q = op("span"){ket2(i, j)}$ is the query index register, $calH_A = op("span"){ket(0), ket(1)}$ is the answer qubit, and $calH_W$ is an arbitrary finite-dimensional workspace. A single query applies the bit-flip oracle unitary
$ O_tau ket2(i, j) ket(b) ket(w) = ket2(i, j) ket(b xor (M_tau)_(i, j)) ket(w). $
We consider both standard *fixed-query-cap* algorithms (applying $T$ invocations of $O_tau$ interleaved with input-independent unitaries $U_0, dots, U_T$, followed by a POVM measurement ${E_y}_(y in calY)$) and *quantum query algorithms with classical stopping*: in each round $t = 0, 1, 2, dots$, before query $t + 1$, the algorithm may apply an input-independent quantum operation and classical measurement (including classical random coins) to decide whether to halt and output $y in calY$, or to continue and invoke $O_tau$. We denote by $Q$ the resulting classical stopping time (the random number of queries made before halting, measurable from the classical record, as distinct from coherent query-number conventions), and by $EE_tau [Q]$ its expectation on input $tau$.

Let $H_k := sum_(d=1)^k 1\/d$ denote the $k$-th harmonic number (with $H_0 := 0$), and define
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
#set text(size: 8.2pt)
#set par(justify: false)
#table(
  columns: (1.82in, 1.44in, 1.78in, 1.46in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Problem*], [*Prior quantum bound*], [*Our quantum bound*], [*Reference*],
  [General half graphs $calH_n$], [$Theta(n log n)$ \[1, Lem. 4.6\]], [$Theta(n log n)$ (stronger proof)], [Cor. 1 (via $calC_n subset calH_n$)],
  [Column-permuted half graphs $calC_n$], [$Omega(n)$ vs. $O(n log n)$ \[1, Thm. 1.2\]], [$Theta(n log n)$ (explicit const.)], [Thm. 1 & Cor. 1],
  [1-bit parity $sgn(tau)$ on $calC_n$], [— (open)], [$Theta(n log n)$ (explicit const.)], [Thm. 1 & Cor. 1],
  [Avg. error & classical stopping on $calC_n$], [—], [Sharp $Omega(n log n)$, $overline(epsilon) < 1\/2$], [Thm. 1(2)–(3) (all $f$)],
  [Rectangular $m times n$ injections $calI_(n, m)$], [—], [Unified $Theta(n log m)$, $2 <= n <= m$], [Thm. 2 (worst & avg. err.)],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Quantum edge-query complexity bounds for learning half graphs and deciding permutation parity.]
]
]

We call a function $f : S_n -> calY$ *transposition-sensitive* if $f(tau) != f(tau compose trp(a, b))$ for every $tau in S_n$ and every transposition $trp(a, b)$ ($1 <= a < b <= n$). Both the full learning problem $f(tau) = tau$ and the 1-bit parity problem $f(tau) = sgn(tau) in {+1, -1}$ are transposition-sensitive.

*Theorem 1 (Tight Quantum Query Lower Bound for $calC_n$ and Permutation Parity).* _Let $n >= 1$ be an integer, and let $f : S_n -> calY$ be any transposition-sensitive function. For any quantum query algorithm $calA$ with oracle access to $O_tau$, let $epsilon_tau := Pr[calA^(O_tau) != f(tau)]$ for each $tau in S_n$ and $overline(epsilon) := (1\/n!) sum_(tau in S_n) epsilon_tau$._
1. _*(Worst-case error, fixed query cap):* If $calA$ makes at most $T$ queries and $max_(tau in S_n) epsilon_tau <= epsilon$ for some $epsilon in [0, 1\/2)$, then_
   $ T >= (1 - 2 sqrt(epsilon(1 - epsilon))) / (2 pi) (n H_(n-1) - (n - 1)). $
2. _*(Uniform average-case error, fixed query cap):* If $calA$ makes at most $T$ queries and $overline(epsilon) in [0, 1\/2)$, then (with no equivariance assumption on $f$)_
   $ T >= (1 - 2 sqrt(overline(epsilon)(1 - overline(epsilon)))) / (2 pi) (n H_(n-1) - (n - 1)). $
3. _*(Expected queries under classical stopping):* If $calA$ is a quantum query algorithm with classical stopping (stopping time $Q$) achieving uniform average-case error $overline(epsilon) in [0, 1\/2)$, then its uniform mean number of queries satisfies_
   $ 1 / n! sum_(tau in S_n) EE_tau [Q] >= (1 - 2 sqrt(overline(epsilon)(1 - overline(epsilon)))) / (2 pi) (n H_(n-1) - (n - 1)). $
_For $n >= 2$, $n H_(n-1) - (n - 1) > n ln n - n + 1$ in all three parts._

*Corollary 1 (Resolution of the Conjecture of Mande, Sanyal, and Zamaraev \[1\]).* _For every fixed $epsilon in [0, 1\/2)$:_
- _The $epsilon$-error quantum edge-query complexity of learning an $n times n$ column-permuted half graph is $sfQ_epsilon (calC_n) = Theta(n log n)$, resolving the open conjecture of \[1, §§1.1.2 and 5\]. Explicitly, for $epsilon = 1\/3$ we have $sfQ_(1\/3)(calC_n) >= ((3 - 2 sqrt(2)) / (6 pi))(n ln n - n + 1)$, and for exact algorithms ($epsilon = 0$) we have $sfQ_0 (calC_n) >= (1\/(2 pi))(n ln n - n + 1)$._
- _The $epsilon$-error quantum edge-query complexity of deciding the 1-bit parity $sgn(tau)$ from edge queries to $M_tau in calC_n$ is $Theta(n log n)$._
- _Because $calC_n subset calH_n$ (the special case $pi = op("id")$), this also gives a strictly stronger proof of $sfQ_epsilon (calH_n) = Omega(n log n)$ (previously proved in \[1, Lemma 4.6\] via comparison sorting), holding already on $calC_n$ and for 1-bit parity._

For rectangular $m times n$ half graphs, a single left-swap adversary over all injections $calI_(n, m)$ yields a unified, case-free lower bound that smoothly interpolates from $m = n$ to $m >> n$.

*Theorem 2 (Unified Bound for Rectangular $m times n$ Column-Injection Half Graphs).* _For all integers $2 <= n <= m$, let $calI_(n, m)$ be the set of all injections $tau : [n] arrow.r.hook [m]$ with edge oracle $(M_tau)_(i, j) = ind[i >= tau(j)]$ for $(i, j) in [m] times [n]$, and define_
$ R_(n, m) := (1 - ((m - n)(m - n - 1)) / (m(m - 1))) (m H_(m-1) - (m - 1)). $
_Then $R_(n, n) = R_n$ identically, $R_(n, m) >= n (H_(m-1) - 1 + 1\/m) = Omega(n log m)$ for all $2 <= n <= m$, and $R_(n, m) = (2 - o(1)) n ln m$ as $m\/n -> infinity$. Moreover, for any $epsilon in [0, 1\/2)$:_
1. _Every fixed-query-cap quantum algorithm learning $tau in calI_(n, m)$ (or computing any function $f : calI_(n, m) -> calY$ sensitive to codomain transpositions $tau |-> trp(u, v) compose tau$ with ${u, v} inter Im(tau) != emptyset$) with worst-case error at most $epsilon$ requires_
   $ T >= (1 - 2 sqrt(epsilon(1 - epsilon))) / (2 pi) R_(n, m) = Omega(n log m), $
   _matching the $n ceil(log_2 m) = O(n log m)$ classical binary-search upper bound, so $sfQ_epsilon (calI_(n, m)) = Theta(n log m)$._
2. _Every quantum query algorithm with classical stopping (stopping time $Q$) achieving worst-case error at most $epsilon$ on $calI_(n, m)$ satisfies_
   $ 1 / abs(calI_(n, m)) sum_(tau in calI_(n, m)) EE_tau [Q] >= (1 - 2 sqrt(epsilon(1 - epsilon))) / (2 pi) R_(n, m). $
3. _*(Uniform average-case error on $calI_(n, m)$ via regular circular weights):* Every quantum query algorithm (with fixed query cap $T$, or with classical stopping time $Q$) achieving uniform average-case error $overline(epsilon) := (1\/abs(calI_(n, m))) sum_(tau in calI_(n, m)) Pr[calA^(O_tau) != f(tau)] in [0, 1\/2)$ on any left-swap-sensitive $f : calI_(n, m) -> calY$ satisfies_
   $ overline(T) >= (1 - 2 sqrt(overline(epsilon)(1 - overline(epsilon)))) / (4 pi) n H_(m-1), $
   _where $overline(T) = T$ under a fixed query cap and $overline(T) = (1\/abs(calI_(n, m))) sum_(tau in calI_(n, m)) EE_tau [Q]$ under classical stopping._

= Proof of Theorem 1

For $n = 1$, $R_1 = 0$ and all three inequalities hold trivially. Assume henceforth that $n >= 2$.

== Step 1: The transposition-weighted adversary matrix $W$

Define the $n! times n!$ real matrix $W$ indexed by $S_n times S_n$ by
$ W_(tau, sigma) := cases(1 / abs(tau(a) - tau(b)) & "if" sigma = tau compose trp(a, b) "for some" 1 <= a < b <= n, 0 & "otherwise.") $
Since $sigma = tau compose trp(a, b) <==> tau = sigma compose trp(a, b)$ and $abs(tau(a) - tau(b)) = abs(sigma(b) - sigma(a))$, $W$ is symmetric, nonnegative, and has zero diagonal. Moreover, $W$ is bipartite with respect to $sgn(tau)$, because every transposition flips permutation parity.

For any fixed $tau in S_n$, as ${a, b}$ ranges over all $binom(n, 2)$ unordered pairs in $[n]$, the image ${tau(a), tau(b)}$ ranges bijectively over all $binom(n, 2)$ unordered pairs ${u, v} subset [n]$. Therefore every row of $W$ has the exact same sum:
$ sum_(sigma in S_n) W_(tau, sigma) = sum_(1 <= u < v <= n) 1 / (v - u) = sum_(d=1)^(n-1) (n - d) / d = n H_(n-1) - (n - 1) = R_n. $

== Step 2: Potential function and sharp average-error boundary bound

Let $ket(psi_t^tau)$ denote the unit state vector of a unitary $T$-query algorithm $calA^(O_tau)$ after $t$ queries ($0 <= t <= T$), with $ket(psi_0^tau) = ket(psi_0)$ independent of $tau$. Define the adversary potential
$ Phi_t := sum_(tau, sigma in S_n) W_(tau, sigma) braket(psi_t^tau, psi_t^sigma). $
Because $W_(tau, sigma) = W_(sigma, tau) in RR$ and $braket(psi_t^sigma, psi_t^tau) = overline(braket(psi_t^tau, psi_t^sigma))$, $Phi_t$ is real for all $t$. At $t = 0$, $braket(psi_0^tau, psi_0^sigma) = 1$ for all $tau, sigma$, so
$ Phi_0 = sum_(tau in S_n) sum_(sigma in S_n) W_(tau, sigma) = n! dot R_n > 0. $

At $t = T$, let $p_y^tau := braketop(psi_T^tau, E_y, psi_T^tau)$ be the probability that $calA^(O_tau)$ outputs $y in calY$, so $p_(f(tau))^tau = 1 - epsilon_tau$. Normalize $W$ to a probability distribution $mu$ on ordered pairs $(tau, sigma) in S_n times S_n$:
$ mu(tau, sigma) := W_(tau, sigma) / (n! dot R_n) = W_(tau, sigma) / Phi_0. $
Because $W$ is symmetric with constant row sum $R_n$, *both* marginals $tau$ and $sigma$ of $mu$ are uniform on $S_n$. For every pair $(tau, sigma)$ in the support of $mu$, we have $sigma = tau compose trp(a, b)$ for a transposition, so transposition-sensitivity gives $f(tau) != f(sigma)$. Setting $p := p_(f(tau))^tau = 1 - epsilon_tau$ and $q := p_(f(tau))^sigma <= 1 - p_(f(sigma))^sigma = epsilon_sigma$, two applications of Cauchy–Schwarz (using $E_y >= 0$ and $sum_y E_y = I$) yield
$ abs(braket(psi_T^tau, psi_T^sigma)) &= abs(sum_(y in calY) braketop(psi_T^tau, E_y, psi_T^sigma)) <= sum_(y in calY) sqrt(p_y^tau p_y^sigma) \
&= sqrt(p_(f(tau))^tau p_(f(tau))^sigma) + sum_(y != f(tau)) sqrt(p_y^tau p_y^sigma) \
&<= sqrt(p q) + sqrt((1 - p)(1 - q)). $
Taking expectations under $mu$ and applying Cauchy–Schwarz to each of the two terms gives
$ abs(Phi_T) / Phi_0 &<= EE_mu [sqrt(p q)] + EE_mu [sqrt((1 - p)(1 - q))] \
&<= sqrt(EE_mu [p] dot EE_mu [q]) + sqrt((1 - EE_mu [p])(1 - EE_mu [q])). $
Since the $tau$-marginal of $mu$ is uniform on $S_n$, $EE_mu [p] = 1 - overline(epsilon)$ and $1 - EE_mu [p] = overline(epsilon)$. Since the $sigma$-marginal of $mu$ is also uniform on $S_n$, $q' := EE_mu [q] <= EE_mu [epsilon_sigma] = overline(epsilon)$. For any $overline(epsilon) in [0, 1\/2)$, the continuous function $phi(q') := sqrt((1 - overline(epsilon)) q') + sqrt(overline(epsilon)(1 - q'))$ satisfies
$ phi'(q') = 1/2 (sqrt((1 - overline(epsilon)) / q') - sqrt(overline(epsilon) / (1 - q'))) >= 0 quad (0 < q' <= 1 - overline(epsilon)), $
because $q' <= 1 - overline(epsilon) <==> (1 - overline(epsilon))\/q' >= overline(epsilon)\/(1 - q')$. Since $q' <= overline(epsilon) < 1 - overline(epsilon)$ (and at $overline(epsilon) = 0$ we have $q' = 0$ and $phi(0) = 0$), we conclude that
$ abs(Phi_T) <= 2 sqrt(overline(epsilon)(1 - overline(epsilon))) dot Phi_0 $
for *every* transposition-sensitive $f : S_n -> calY$ and *every* $overline(epsilon) in [0, 1\/2)$. (Notice that if $max_tau epsilon_tau <= epsilon < 1\/2$, then $overline(epsilon) <= epsilon < 1\/2$ and monotonicity of $t |-> 2 sqrt(t(1 - t))$ on $[0, 1\/2]$ immediately gives $abs(Phi_T) <= 2 sqrt(epsilon(1 - epsilon)) Phi_0$ as a special case.)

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

== Step 4: Single-query progress and telescoping (Parts 1 and 2)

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
&<= 2 pi sum_(tau in S_n) sum_(i, j = 1)^n norm(beta_(t, i, j)^tau)^2. $
For a fixed-query-cap algorithm, $sum_(i, j = 1)^n norm(beta_(t, i, j)^tau)^2 <= 1$ for every $tau$, so $abs(Phi_t - Phi_(t+1)) <= 2 pi dot n!$. Telescoping over $t = 0, dots, T - 1$ gives
$ Phi_0 - abs(Phi_T) <= abs(Phi_0 - Phi_T) <= sum_(t=0)^(T-1) abs(Phi_t - Phi_(t+1)) <= 2 pi dot n! dot T. $
Substituting $Phi_0 = n! R_n$ and the sharp average-error bound $abs(Phi_T) <= 2 sqrt(overline(epsilon)(1 - overline(epsilon))) Phi_0$ from Step 2 and dividing by $2 pi dot n!$ proves Part 2 (and hence Part 1) of Theorem 1.

== Step 5: Expected-query lower bound under classical stopping (Part 3)

Now let $calA$ be any quantum query algorithm with classical stopping (stopping time $Q$) achieving uniform average-case error $overline(epsilon) in [0, 1\/2)$. Let $overline(Q) := (1\/n!) sum_(tau in S_n) EE_tau [Q]$; we may assume $overline(Q) < infinity$ (otherwise Part 3 holds trivially).

Fix any integer horizon $K >= 1$, and define the truncated $K$-query algorithm $calA_K$ that simulates $calA$ for at most $K$ queries and, if $calA$ has not halted after $K$ queries, halts immediately and outputs an arbitrary fixed default symbol $y_0 in calY$. By deferred measurement, purify $calA_K$ into a unitary $K$-query algorithm on $calH_Q times.o calH_A times.o calH_W times.o calH_H$, where $calH_H$ records the full classical measurement and coin-flip history in mutually orthogonal basis states, including a 1-bit flag $h in {sans("live"), sans("halted")}$. Whenever a branch transitions from $sans("live")$ to $sans("halted")$, we coherently swap its answer qubit $calH_A$ into the state $ket(+)$ (storing its prior contents in $calH_W$) and apply the identity to that branch in all subsequent rounds. Since $O_tau ket2(i, j) ket(+) = ket2(i, j) ket(+)$, halted branches are unaffected by subsequent oracle queries and carry zero amplitude in the $ket(-)$ subspace of $calH_A$.

Consequently, just before query $t + 1$ ($0 <= t < K$), only branches with $Q > t$ contribute to $beta_(t, i, j)^tau$, whence
$ sum_(i, j = 1)^n norm(beta_(t, i, j)^tau)^2 <= Pr_tau [Q > t] quad (forall tau in S_n). $
Substituting this into the Step 4 progress inequality gives $abs(Phi_t - Phi_(t+1)) <= 2 pi sum_(tau in S_n) Pr_tau [Q > t]$. Telescoping over $t = 0, dots, K - 1$ and using $sum_(t=0)^(K-1) Pr_tau [Q > t] = EE_tau [min(Q, K)]$ yields
$ Phi_0 - abs(Phi_K) <= 2 pi sum_(tau in S_n) EE_tau [min(Q, K)] <= 2 pi dot n! dot overline(Q). $
On the other hand, for each $tau in S_n$, the truncated error satisfies $epsilon_(tau, K) := Pr[calA_K^(O_tau) != f(tau)] <= epsilon_tau + Pr_tau [Q > K]$, so the uniform average-case error $overline(epsilon)_K$ of $calA_K$ satisfies
$ overline(epsilon)_K <= overline(epsilon) + 1 / n! sum_(tau in S_n) Pr_tau [Q > K] <= overline(epsilon) + overline(Q) / K --> overline(epsilon) quad (K -> infinity). $
For all sufficiently large $K$, we have $overline(epsilon)_K < 1\/2$, so Step 2 applies to $calA_K$ and gives $abs(Phi_K) <= 2 sqrt(overline(epsilon)_K (1 - overline(epsilon)_K)) Phi_0$, hence
$ overline(Q) >= (1 - 2 sqrt(overline(epsilon)_K (1 - overline(epsilon)_K))) / (2 pi) R_n. $
Letting $K -> infinity$ proves Part 3 and completes the proof of Theorem 1. #h(1fr) $square$

= Proof of Theorem 2 (unified left-swap rectangular adversary)

*Upper bound.* For any $2 <= n <= m$ and any injection $tau in calI_(n, m)$, running classical binary search independently on each of the $n$ columns determines $tau(j) in [m]$ in $ceil(log_2 m)$ edge queries per column, giving an exact deterministic (hence quantum) algorithm using $n ceil(log_2 m) = O(n log m)$ queries.

*Unified left-swap adversary matrix $tilde(W)$.* Fix $2 <= n <= m$, and let $N := abs(calI_(n, m)) = m! \/ (m - n)!$. For each injection $tau in calI_(n, m)$ and each unordered pair ${u, v} subset [m]$ ($1 <= u < v <= m$) satisfying ${u, v} inter Im(tau) != emptyset$, define the *left-swap neighbor* $sigma := trp(u, v) compose tau in calI_(n, m)$, where $trp(u, v) in S_m$ swaps the codomain values $u$ and $v$. Notice that:
- If ${u, v} subset Im(tau)$, then $sigma$ swaps the values at the two columns $tau^(-1)(u)$ and $tau^(-1)(v)$, so $sigma != tau$ differs from $tau$ in two coordinates and uniquely determines ${u, v}$.
- If $abs({u, v} inter Im(tau)) = 1$ (say $u = tau(j)$ and $v in.not Im(tau)$), then $sigma$ replaces $tau(j) = u$ by $v$ while leaving all other coordinates unchanged, so $sigma != tau$ differs from $tau$ in one coordinate $j$ and uniquely determines ${u, v} = {tau(j), sigma(j)}$.

In both cases, $sigma in calI_(n, m)$, $tau = trp(u, v) compose sigma$, and ${u, v}$ is uniquely determined by $(tau, sigma)$. Define the symmetric, nonnegative, zero-diagonal $N times N$ matrix $tilde(W)$ indexed by $calI_(n, m) times calI_(n, m)$ by
$ tilde(W)_(tau, sigma) := cases(1 / (v - u) & "if" sigma = trp(u, v) compose tau "with" 1 <= u < v <= m "and" {u, v} inter Im(tau) != emptyset, 0 & "otherwise.") $

*Exact total weight and asymptotic scaling.* Fix any pair $1 <= u < v <= m$. An injection $tau in calI_(n, m)$ misses ${u, v}$ (i.e., ${u, v} inter Im(tau) = emptyset$) with exact probability $((m - n)(m - n - 1)) \/ (m(m - 1))$ (note that this vanishes identically when $m = n$ or $m = n + 1$, matching the fact that every pair meets $Im(tau)$). Summing $1\/(v - u)$ over all $tau in calI_(n, m)$ and all $1 <= u < v <= m$ gives the exact total weight
$ tilde(Phi)_0 := sum_(tau, sigma in calI_(n, m)) tilde(W)_(tau, sigma) = N (1 - ((m - n)(m - n - 1)) / (m(m - 1))) sum_(1 <= u < v <= m) 1 / (v - u) = N dot R_(n, m). $
At $m = n$, $R_(n, n) = m H_(m-1) - (m - 1) = R_n$ identically (indeed, $tilde(W)$ coincides with $W$ from Theorem 1). For all $2 <= n <= m$, elementary algebra gives
$ 1 - ((m - n)(m - n - 1)) / (m(m - 1)) = (n(2 m - n - 1)) / (m(m - 1)) >= (n(m - 1)) / (m(m - 1)) = n / m, $
whence $R_(n, m) >= (n\/m)(m H_(m-1) - (m - 1)) = n(H_(m-1) - 1 + 1\/m) = Omega(n log m)$ for all $2 <= n <= m$, and $(n(2 m - n - 1))\/(m(m - 1)) = (2 - o(1)) n\/m$ yields $R_(n, m) = (2 - o(1)) n ln m$ as $m\/n -> infinity$. (Note that for $m >= n + 2$, the row sums of $tilde(W)$ depend on $Im(tau)$ and are not constant; accordingly, we apply $tilde(W)$ to *worst-case* error $epsilon in [0, 1\/2)$ in Parts 1–2, and use the regular circular-weight variant $hat(W)$ below for *uniform average-case* error in Part 3.)

*Spectral bound $opnorm(tilde(W) compose D_(i, j)) < pi$.* Fix any query $(i, j) in [m] times [n]$. If $i = m$, then $(M_tau)_(m, j) = 1$ identically, so $D_(m, j) = 0$. Now fix $i in {1, dots, m - 1}$, $j in [n]$, and any $tau in calI_(n, m)$ with $u := tau(j) in [m]$. A left-swap neighbor $sigma = trp(u', v') compose tau$ changes $(M_tau)_(i, j) = ind[i >= tau(j)]$ if and only if $sigma(j)$ and $u = tau(j)$ lie on opposite sides of $i + 1\/2$. In particular $sigma(j) != u$, which forces $u in {u', v'}$, so $sigma = trp(u, v) compose tau$ for a unique $v in [m] without {u}$ on the opposite side of $i + 1\/2$ from $u$. Crucially, *every* such crossing value $v$—whether $v in Im(tau)$ or $v in.not Im(tau)$—satisfies ${u, v} inter Im(tau) != emptyset$ (since $u in Im(tau)$) and therefore produces a valid left-swap neighbor $sigma = trp(u, v) compose tau in calI_(n, m)$ with $sigma(j) = v$ and weight $tilde(W)_(tau, sigma) = 1 \/ abs(v - u)$. Setting $w(tau) := abs(i + 1\/2 - tau(j))^(-1\/2)$ yields the exact same Schur's test sum over $v in {i + 1, dots, m}$ (if $u <= i$) or $v in {1, dots, i}$ (if $u > i$) as in Lemma 1, proving $opnorm(tilde(W) compose D_(i, j)) < pi$ for every $(i, j) in [m] times [n]$.

*Completing Parts 1 and 2.* For worst-case error at most $epsilon in [0, 1\/2)$, every pair $(tau, sigma)$ with $tilde(W)_(tau, sigma) > 0$ satisfies $f(tau) != f(sigma)$, so $p_(f(tau))^tau >= 1 - epsilon$ and $p_(f(tau))^sigma <= epsilon$; as in Step 2 of Theorem 1, $abs(braket(psi_T^tau, psi_T^sigma)) <= 2 sqrt(epsilon(1 - epsilon))$ pointwise, giving $abs(tilde(Phi)_T) <= 2 sqrt(epsilon(1 - epsilon)) tilde(Phi)_0$. For a fixed-query-cap algorithm, Step 4 yields $tilde(Phi)_0 - abs(tilde(Phi)_T) <= 2 pi N T$, proving Part 1 upon dividing by $2 pi N$. For a classical-stopping algorithm with stopping time $Q$ and finite mean $overline(Q)_("rect") := (1\/N) sum_(tau in calI_(n, m)) EE_tau [Q] < infinity$, finiteness of $calI_(n, m)$ implies $EE_tau [Q] < infinity$ for every $tau in calI_(n, m)$, so $delta_K := max_(tau in calI_(n, m)) Pr_tau [Q > K] -> 0$ as $K -> infinity$. Truncating at horizon $K$ gives worst-case error $epsilon_K <= epsilon + delta_K < 1\/2$ for all large $K$, while Step 5 yields $tilde(Phi)_0 - abs(tilde(Phi)_K) <= 2 pi N overline(Q)_("rect")$; letting $K -> infinity$ proves Part 2.

*Part 3 (Regular circular-weight adversary $hat(W)$ for uniform average-case error).* To handle uniform average-case error $overline(epsilon) in [0, 1\/2)$ on $calI_(n, m)$, define the $N times N$ matrix $hat(W)$ on $calI_(n, m) times calI_(n, m)$ by starting from zero and, for every $tau in calI_(n, m)$, every occupied value $u in Im(tau)$, and every $v in [m] without {u}$, adding the circular weight $1\/abs(u - v) + 1\/(m - abs(u - v))$ to the entry $hat(W)_(tau, trp(u, v) compose tau)$. Thus pairs ${u, v}$ with $abs({u, v} inter Im(tau)) = 1$ receive multiplicity $1$, while pairs with ${u, v} subset Im(tau)$ receive multiplicity $2$ (once for $(u, v)$ and once for $(v, u)$). Since $sigma = trp(u, v) compose tau$ preserves $abs({u, v} inter Im(tau))$, $hat(W)$ is symmetric, nonnegative, and has zero diagonal. Moreover, for each fixed $u in Im(tau)$, as $v$ runs over $[m] without {u}$, the distances $abs(u - v)$ and $m - abs(u - v)$ together cover two complete copies of ${1, dots, m - 1}$:
$ sum_(v in [m] without {u}) (1 / abs(u - v) + 1 / (m - abs(u - v))) = 2 H_(m-1). $
Summing over all $n$ occupied values $u in Im(tau)$ shows that *every* row of $hat(W)$ has exact constant sum $2 n H_(m-1)$, so $hat(Phi)_0 = 2 n N H_(m-1)$ and the normalized edge distribution $hat(mu)(tau, sigma) := hat(W)_(tau, sigma) \/ hat(Phi)_0$ has uniform marginals on $calI_(n, m)$.

For any edge query $(i, j) in [m] times [n]$ with $1 <= i <= m - 1$, decompose $hat(W) compose D_(i, j) = A^((1)) + A^((2))$ into its direct-distance part $A^((1))$ (weights $c_(tau, sigma) \/ abs(v - u)$ with $c_(tau, sigma) in {1, 2}$) and its wraparound part $A^((2))$ (weights $c_(tau, sigma) \/ (m - abs(v - u))$). Since $0 <= A^((1)) <= 2 (tilde(W) compose D_(i, j))$ entrywise, the Schur test above gives $opnorm(A^((1))) <= 2 opnorm(tilde(W) compose D_(i, j)) < 2 pi$. For $A^((2))$, whenever $u = tau(j)$ and $v = sigma(j)$ lie on opposite sides of $i + 1\/2$, the wraparound distance decomposes into outer-boundary distances: $m - (v - u) = (u - 1\/2) + (m + 1\/2 - v)$ if $u <= i < v$, and $m - (u - v) = (m + 1\/2 - u) + (v - 1\/2)$ if $v <= i < u$. Defining $hat(w)(tau) := (u - 1\/2)^(-1\/2)$ for $u <= i$ and $hat(w)(tau) := (m + 1\/2 - u)^(-1\/2)$ for $u > i$, every crossing neighbor contributes $m - abs(v - u) = hat(a) + (m' + 1\/2)$ with $hat(a) >= 1\/2$ and $m'$ running over $0, dots, m - i - 1$ (if $u <= i$) or $0, dots, i - 1$ (if $u > i$); since $c_(tau, sigma) <= 2$, the exact same convexity integral from Lemma 1 gives $opnorm(A^((2))) < 2 pi$. By the triangle inequality, $opnorm(hat(W) compose D_(i, j)) <= opnorm(A^((1))) + opnorm(A^((2))) < 4 pi$.

Consequently, each query changes $hat(Phi)_t$ by at most $2 dot 4 pi sum_tau Pr_tau [Q > t] = 8 pi sum_tau Pr_tau [Q > t]$, while Step 2 (direct Cauchy–Schwarz under the regular distribution $hat(mu)$) and Step 5 (truncation at horizon $K -> infinity$) give $(1 - 2 sqrt(overline(epsilon)(1 - overline(epsilon)))) dot 2 n N H_(m-1) <= 8 pi N overline(T)$. Dividing by $8 pi N$ yields Part 3. #h(1fr) $square$

= Numerical verification

The standalone Python script `verify_half_graph.py` in the repository independently verifies every quantitative claim of Theorems 1 and 2:
- *Exact square adversary matrix $W$ ($n = 2, 3, 4, 5, 6$, up to $n! = 720$):* Verified symmetry, zero diagonal, bipartiteness with respect to $sgn(tau)$, exact constant row sums $R_n = n H_(n-1) - (n - 1) = opnorm(W)$ (to $10^(-10)$), and $max_(i, j) opnorm(W compose D_(i, j)) <= max_(i, j, tau) ((W compose D_(i, j)) w)_tau \/ w_tau < pi$:
  - $n = 2$: $R_2 = 1.0000$, $max opnorm(W compose D_(i, j)) = 1.000000$, max Schur ratio $= 1.000000 < pi$;
  - $n = 3$: $R_3 = 2.5000$, $max opnorm(W compose D_(i, j)) = 1.118034$, max Schur ratio $= 1.288675 < pi$;
  - $n = 4$: $R_4 = 4.3333$, $max opnorm(W compose D_(i, j)) = 1.267592$, max Schur ratio $= 1.437746 < pi$;
  - $n = 5$: $R_5 = 6.4167$, $max opnorm(W compose D_(i, j)) = 1.332965$, max Schur ratio $= 1.532237 < pi$;
  - $n = 6$: $R_6 = 8.7000$, $max opnorm(W compose D_(i, j)) = 1.408319$, max Schur ratio $= 1.598904 < pi$.
- *Midpoint convexity sum and harmonic bound:* Verified $sqrt(a) sum_(m=0)^(10^5 - 1) ((a + m + 1\/2) sqrt(m + 1\/2))^(-1) < pi$ across $a in {0.5, 1.5, dots, 199.5}$ (maximum $3.017843 < 3.141593$ at $a = 96.5$), and $R_n > n ln n - n + 1$ for all $n in {2, dots, 1000}$.
- *Full unitary bit-flip oracle simulation ($n = 2, 3, 4$):* Simulated $5$-query quantum circuits with Haar-random unitaries and exact bit-flip oracles $O_tau$ on $calH_Q times.o calH_A times.o calH_W$; verified $abs(Phi_t - Phi_(t+1)) <= 2 pi dot n!$ at every step ($1.3587 <= 12.5664$ for $n = 2$; $4.4673 <= 37.6991$ for $n = 3$; $15.0696 <= 150.7964$ for $n = 4$).
- *Unified left-swap rectangular adversary $tilde(W)$ on $calI_(n, m)$:* Verified symmetry, exact mean row sum $R_(n, m) = (1 - ((m - n)(m - n - 1))\/(m(m - 1)))(m H_(m-1) - (m - 1))$, and $max_(i, j) opnorm(tilde(W) compose D_(i, j)) <= max$ Schur ratio $< pi$ across four rectangular regimes:
  - $(n, m) = (2, 4)$ ($abs(calI) = 12$): $R_(2, 4) = 3.6111$ (row sums in $[3.3333, 4.0000]$), $max opnorm(tilde(W) compose D_(i, j)) = 1.267592$, max Schur $= 1.437746 < pi$;
  - $(n, m) = (2, 5)$ ($abs(calI) = 20$): $R_(2, 5) = 4.4917$ (row sums in $[3.9167, 5.1667]$), $max opnorm(tilde(W) compose D_(i, j)) = 1.332965$, max Schur $= 1.532237 < pi$;
  - $(n, m) = (3, 4)$ ($abs(calI) = 24$): $R_(3, 4) = 4.3333$ (regular, since $m = n + 1$), $max opnorm(tilde(W) compose D_(i, j)) = 1.267592$, max Schur $= 1.437746 < pi$;
  - $(n, m) = (3, 5)$ ($abs(calI) = 60$): $R_(3, 5) = 5.7750$ (row sums in $[5.4167, 6.1667]$), $max opnorm(tilde(W) compose D_(i, j)) = 1.332965$, max Schur $= 1.532237 < pi$.
- *Regular circular-weight rectangular adversary $hat(W)$ on $calI_(n, m)$:* Verified symmetry, exact constant row sum $2 n H_(m-1)$, and $max_(i, j) opnorm(hat(W) compose D_(i, j)) < 4 pi = 12.566371$:
  - $(n, m) = (2, 4)$: exact row sum $= 7.3333$, $max opnorm(hat(W) compose D_(i, j)) = 3.228219 < 4 pi$;
  - $(n, m) = (2, 5)$: exact row sum $= 8.3333$, $max opnorm(hat(W) compose D_(i, j)) = 3.132290 < 4 pi$;
  - $(n, m) = (3, 4)$: exact row sum $= 11.0000$, $max opnorm(hat(W) compose D_(i, j)) = 3.945510 < 4 pi$;
  - $(n, m) = (3, 5)$: exact row sum $= 12.5000$, $max opnorm(hat(W) compose D_(i, j)) = 3.726780 < 4 pi$.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] N. S. Mande, S. Sanyal, and V. Zamaraev. _Complexity of learning matchings and half graphs via edge queries._ Preprint, `arXiv:2507.03151v1` (July 3, 2025) and `arXiv:2507.03151v2` (September 11, 2026). \
\[2\] P. Høyer, J. Neerbek, and Y. Shi. _Quantum complexities of ordered searching, sorting, and element distinctness._ Algorithmica 34(4), 2002, pp. 429–448 (`arXiv:quant-ph/0102078`; preliminary version in ICALP 2001). \
\[3\] A. Ambainis. _Quantum lower bounds by quantum arguments._ Journal of Computer and System Sciences 64(4), 2002, pp. 750–767. \
\[4\] H. Barnum, M. Saks, and M. Szegedy. _Quantum query complexity and semi-definite programming._ Proceedings of the 18th IEEE Annual Conference on Computational Complexity (CCC), 2003, pp. 179–193. \
\[5\] P. Høyer, T. Lee, and R. Špalek. _Negative weights make adversaries stronger._ Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC), 2007, pp. 526–535.
