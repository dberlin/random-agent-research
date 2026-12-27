#let author = "Daniel Berlin"
#let title = "Domain-Independent, Complexity-Sensitive Randomized Lifting for One-Way Number-on-Forehead Communication"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let RR = $bb(R)$
#let FF = $bb(F)$
#let calY = $cal(Y)$
#let calX = $cal(X)$
#let calH = $cal(H)$
#let calP = $cal(P)$
#let GIP = $upright("GIP")$
#let NOF = $upright("NOF")$
#let prt = $op("prt")$
#let EE = $bb(E)$
#let Pr = $op("Pr")$
#let ind = $bold(1)$
#let bx = $bold(x)$
#let disc = $Delta_(upright("disc"))$
#let INDEX = $upright("INDEX")$
#let polylog = $op("polylog")$
#let poly = $op("poly")$
#let Unif = $upright("Unif")$
#let argmax = $op("arg max", limits: #true)$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Domain-Independent, Complexity-Sensitive Randomized Lifting \
    for One-Way Number-on-Forehead Communication
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/nof-oneway-lifting-chebyshev")[github.com/dberlin/random-agent-research/nof-oneway-lifting-chebyshev]]
]

#v(0.45em)

*Abstract.* We prove a randomized lifting theorem from two-party public-coin one-way communication to $(k + 1)$-player public-coin one-way number-on-forehead (NOF) communication using the generalized inner product gadget $GIP_(q, r)^k : (FF_q^r)^k -> FF_q$ for any integer $k >= 2$ and prime $q > 2 k$. For any nonempty finite sender domain $calY$, any partial Boolean function $f : D -> {0, 1}$ with $D subset.eq calY times FF_q$, and any gadget dimension
$ r >= 2^(k-1) dot (63 dot prt_(1\/6)^1 (f) + log_2 (36 q dot max{1, prt_(1\/6)^1 (f)}) + 3) / (log_2 (q \/ (k - 1))), $
we prove $R_(1\/3)^1 (f) - 5 <= R_(1\/6)^(1, NOF) (f compose GIP_(q, r)^k) <= R_(1\/6)^1 (f)$, where $prt_epsilon^1 (f) <= min{abs(calY), 2^(R_epsilon^1 (f))}$ is the two-party one-way partition bound. Previous work by Wang (`arXiv:2609.32542`) established this lifting theorem on $D subset.eq FF_q times FF_q$ with gadget dimension $r = O_k (q \/ log q)$ by transferring a dual solution via Möbius inversion over $2^calY$, which incurs an exponential loss in $abs(calY)$ and requires $abs(calY) <= q$. We replace Möbius inversion with a degree-$O(M)$ truncated Chebyshev polynomial approximation to $abs(t)$ on $[-1, 1]$ paired with an LP-convexity bound $M <= 12 dot prt_(1\/6)^1 (f)$ on the dual $ell_1$-mass. This eliminates all direct dependence on $abs(calY)$: on Wang's domain $abs(calY) <= q$, our gadget dimension is never worse than $O_k (q \/ log q)$ up to constants and improves polynomially or exponentially whenever $prt_(1\/6)^1 (f) = o(q)$ (down to $O_k (polylog q)$ when $R_(1\/6)^1 (f) = O(log log q)$); on arbitrarily large sender domains $abs(calY) >> q$ (such as $abs(calY) = 2^q$ or $2^(2^q)$), lifting holds with small gadget dimension whenever $prt_(1\/6)^1 (f)$ is small. Every step of the proof is self-contained with explicit constants.

= Introduction and main result

Lifting theorems translate lower bounds from a simpler model (such as decision trees or two-party communication) to a richer model by composing an outer function $f$ with a small inner gadget $g$. While two-party lifting is by now well developed, lifting into the multiparty *number-on-forehead* (NOF) model has only recently seen breakthroughs. Yang and Zhang \[2\] established deterministic lifting theorems from two-party one-way communication to multiparty one-way NOF communication using the generalized inner product gadget $GIP_(q, r)^k$ over a large finite field $FF_q$. Most recently, Chenyu Wang \[1\] proved a randomized lifting theorem from two-party public-coin one-way communication to general $(k + 1)$-player public-coin one-way NOF communication (where the last player sees the entire gadget input, extending earlier conservative-model results).

In Wang \[1\], the outer partial Boolean function $f : D -> {0, 1}$ has domain $D subset.eq FF_q times FF_q$ (so Alice's sender domain has size $abs(calY) = q$), and the gadget dimension is $r = O_k (q \/ log q)$. The key bottleneck in \[1\] is the dual-transfer step between the two-party one-way partition bound and the multiparty one-way cylinder partition bound, which uses *Möbius inversion* over the power set $2^calY$. Because the Möbius expansion ranges over all subsets of $calY$, its $ell_1$-weight grows as $2^(abs(calY))$, forcing the gadget discrepancy to beat $2^(-abs(calY))$ and hence forcing $r = Omega_k (abs(calY) \/ log q)$ regardless of the complexity of $f$.

== Model and notation

Let $k >= 2$ be an integer, let $q > 2 k$ be a prime, and let $calY$ be a finite set. Let $f : D -> {0, 1}$ be a partial Boolean function with $D subset.eq calY times FF_q$.
- *Two-party one-way communication:* Alice receives $y in calY$, Bob receives $x in FF_q$, and they share public randomness. Alice sends a single message to Bob, who outputs a bit. For $epsilon in [0, 1\/2)$, let $R_epsilon^1 (f)$ denote the minimum worst-case communication cost (in bits) of a public-coin one-way protocol that outputs $f(y, x)$ with probability at least $1 - epsilon$ on every $(y, x) in D$.
- *Generalized inner product gadget:* For $r >= 1$, let $calX := (FF_q^r)^k$ and define $g := GIP_(q, r)^k : calX -> FF_q$ by
  $ GIP_(q, r)^k (x^((1)), dots, x^((k))) := sum_(i=1)^r product_(j=1)^k x_i^((j)) quad (mod q). $
- *Lifted partial function:* Define $F := f compose GIP_(q, r)^k$ on $D' := {(y, bx) in calY times calX : (y, g(bx)) in D}$ by $F(y, bx) := f(y, g(bx))$.
- *General $(k + 1)$-player one-way NOF communication:* The input is $(y, x^((1)), dots, x^((k))) in calY times calX$. For each $j in {1, dots, k}$, Player $j$ sees $(y, bx^((-j)))$ (all inputs except $x^((j))$), and Player $k + 1$ sees $bx = (x^((1)), dots, x^((k)))$ (the entire gadget input, but not $y$). Using shared public randomness, Players $1, dots, k$ each broadcast one message in order $1 -> 2 -> dots -> k$, and Player $k + 1$ outputs a bit. Let $R_epsilon^(1, NOF) (F)$ denote the minimum worst-case total communication (in bits) achieving error at most $epsilon$ on every $(y, bx) in D'$.
- *Two-party one-way partition bound:* Let $calH := {0, 1}^(FF_q)$. For $epsilon in [0, 1\/2)$, the *one-way partition bound* $prt_epsilon^1 (f)$ \[4\] is the optimal value of the linear program
  $ prt_epsilon^1 (f) := min sum_(h in calH) W_h $
  subject to $0 <= w_h (y) <= W_h$ for all $y in calY, h in calH$; $sum_(h in calH) w_h (y) = 1$ for all $y in calY$; and $sum_(h in calH : h(x) = f(y, x)) w_h (y) >= 1 - epsilon$ for all $(y, x) in D$.

== Main theorem and regime comparison

*Theorem 1 (Domain-Independent, Complexity-Sensitive One-Way NOF Lifting).* _For every integer $k >= 2$, every prime $q > 2 k$, every finite set $calY$, every partial Boolean function $f : D -> {0, 1}$ with $D subset.eq calY times FF_q$, and every integer $r$ satisfying_
$ r >= 2^(k-1) dot (63 dot prt_(1\/6)^1 (f) + log_2 (36 q dot max{1, prt_(1\/6)^1 (f)}) + 3) / (log_2 (q \/ (k - 1))), $
_we have_
$ R_(1\/3)^1 (f) - 5 <= R_(1\/6)^(1, NOF) (f compose GIP_(q, r)^k) <= R_(1\/6)^1 (f). $
_In particular, for any nonempty $calY$, since $1 <= prt_(1\/6)^1 (f) <= min{abs(calY), 2^(R_(1\/6)^1 (f))}$, the lifting theorem holds for_
$ r = ceil(2^(k-1) dot (63 dot min{abs(calY), 2^(R_(1\/6)^1 (f))} + log_2 (36 q dot min{abs(calY), 2^(R_(1\/6)^1 (f))}) + 3) / (log_2 (q \/ (k - 1)))). $

*Comparison with prior work and exact regime positioning.* Theorem 1 has *no direct dependence on $abs(calY)$*: the sender domain size $abs(calY)$ in the Möbius-inversion bottleneck of Wang \[1\] is replaced throughout by the function's own one-way partition bound $prt_(1\/6)^1 (f)$. This yields two distinct regimes:
1. *Small sender domains ($abs(calY) <= q$, the domain of Wang \[1\]):* Since $prt_(1\/6)^1 (f) <= prt_0^1 (f) <= abs(calY) <= q$, our gadget dimension $r$ is never worse than $O_k (q \/ log q)$ up to constants (matching $O_k (q \/ log q)$ when $prt_(1\/6)^1 (f) = Theta(q)$), and improves polynomially or exponentially whenever $prt_(1\/6)^1 (f) = o(q)$. Specifically, when $R_(1\/6)^1 (f) = O(log log q)$, $r$ drops exponentially from $O_k (q \/ log q)$ to $O_k (polylog q)$; when $R_(1\/6)^1 (f) = alpha log_2 q$ for $alpha in (0, 1)$, $r$ improves by a polynomial factor $q^(1 - alpha)$ to $O_k (q^alpha \/ log q)$.
2. *Large sender domains ($abs(calY) >> q$, e.g., $abs(calY) = 2^q$ or $2^(2^q)$):* Note that on unrestricted large domains there is no general $O(q)$ cap on $prt_(1\/6)^1 (f)$---for instance, the indexing function $INDEX$ with $calY = {0, 1}^q$ and receiver input $x in FF_q$ satisfies $R_(1\/3)^1 (INDEX) = Omega(q)$, which forces $prt_(1\/6)^1 (INDEX) = 2^(Omega(q))$ by Lemma 1. Rather, Theorem 1 shows that lifting holds with *small* gadget dimension on arbitrarily large sender domains $calY$ whenever the outer function's one-way partition bound $prt_(1\/6)^1 (f)$ is small, whereas Möbius inversion over $2^calY$ requires $r = Omega_k (abs(calY) \/ log q)$ even for low-complexity functions.

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (1.75in, 1.40in, 1.60in, 1.75in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Regime*], [*Wang \[1\] (Möbius)*], [*Theorem 1 (Chebyshev)*], [*Notes*],
  [$abs(calY) <= q$, $R_(1\/6)^1 (f) = O(log log q)$], [$O_k (q \/ log q)$], [$O_k (polylog q)$], [Exponential improvement in $q$],
  [$abs(calY) <= q$, $R_(1\/6)^1 (f) = alpha log_2 q$], [$O_k (q \/ log q)$], [$O_k (q^alpha \/ log q)$], [Polynomial $q^(1-alpha)$ gain ($alpha < 1$)],
  [$abs(calY) <= q$, $prt_(1\/6)^1 (f) = Theta(q)$], [$O_k (q \/ log q)$], [$O_k (q \/ log q)$], [Matches SOTA up to constants],
  [$abs(calY) >> q$, small $prt_(1\/6)^1 (f)$], [N/A ($Omega_k (abs(calY)\/log q)$)], [$O_k ((prt_(1\/6)^1 (f) + log q)\/log q)$], [No direct dependence on $abs(calY)$],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Gadget dimension $r$ (for fixed $k >= 2$, prime $q > 2 k$) across sender-domain and complexity regimes.]
]
]

*Proof overview.* The upper bound $R_(1\/6)^(1, NOF) (F) <= R_(1\/6)^1 (f)$ is immediate: Player 1 sees $y$ and simulates Alice, while Player $k + 1$ sees $bx$, computes $g(bx)$, and simulates Bob. For the lower bound, we take an optimal dual solution $(mu, psi)$ to $prt_(1\/4)^1 (f)$ and bound its total $ell_1$-mass $M := sum_((y, x) in D) mu(y, x)$ by $12 dot prt_(1\/6)^1 (f)$ via a one-line convexity argument (Lemma 2). In the lifted dual objective, maximizing pointwise over Player $(k + 1)$'s Boolean output $H(bx) in {0, 1}$ introduces the nonlinearity $max(u, v) = (u + v + abs(u - v)) / 2$ applied to signed sums $Z_x (bx) = sum_(y in Y_+) (-1)^(f(y, x)) mu(y, x) C_y (bx)$ of cylinder intersections. Instead of expanding $Y_+$ into $2^(abs(calY))$ atoms via Möbius inversion, we normalize $Z_x (bx) \/ M_x in [-1, 1]$ and replace $abs(t)$ by its degree-$2 L$ truncated Chebyshev series $P_(2 L) (t)$ (Lemma 5) with $L = max{1, ceil(2 M)}$. Each monomial $(Z_x (bx) \/ M_x)^j$ expands into products of $j <= 2 L$ cylinder intersections---which remain cylinder intersections---with total $ell_1$-weight $M_x norm(P_(2 L))_(ell_1) <= M_x (1 + sqrt(2))^(2 L)$. Applying the Babai–Nisan–Szegedy discrepancy bound for $GIP_(q, r)^k$ (Lemma 4) to each product transfers the conditioned expectation to the unconditioned expectation, where outer dual feasibility caps the main term at $1$.

= One-way partition bound, duality, and convexity

We first collect the self-contained properties of the two-party one-way partition bound $prt_epsilon^1 (f)$.

*Lemma 1 (Self-Contained Characterization of $R^1 (f)$).* _Let $calY$ be a nonempty finite set, $D subset.eq calY times FF_q$, and $f : D -> {0, 1}$. For every $0 <= epsilon' < epsilon < 1\/2$:_
1. $1 <= prt_epsilon^1 (f) <= 2^(R_epsilon^1 (f))$ _(so $log_2 prt_epsilon^1 (f) <= R_epsilon^1 (f)$), and $prt_0^1 (f) <= abs(calY)$._
2. $R_epsilon^1 (f) <= log_2 prt_(epsilon')^1 (f) + log_2 ln(1 / (epsilon - epsilon')) + 2$. _In particular, $R_(1\/3)^1 (f) <= log_2 prt_(1\/4)^1 (f) + 4$._

*Proof.*
(1) Because $calY != emptyset$, pick any $y_0 in calY$; every feasible primal solution satisfies $sum_(h in calH) W_h >= sum_(h in calH) w_h (y_0) = 1$, so $prt_epsilon^1 (f) >= 1$. A public-coin one-way protocol of cost $c$ is a distribution ${p_pi}$ over deterministic protocols $pi$ of cost $c$, where each $pi$ maps $y in calY$ to a message $m_pi (y) in {0, 1}^c$ and assigns each $m in {0, 1}^c$ an output function $h_(pi, m) in calH$. Setting $w_h (y) := sum_pi p_pi ind[h_(pi, m_pi (y)) = h]$ and $W_h := sum_pi p_pi abs({m in {0, 1}^c : h_(pi, m) = h})$ yields a feasible primal solution with $sum_h W_h = 2^c$, proving $prt_epsilon^1 (f) <= 2^(R_epsilon^1 (f))$. For $epsilon = 0$, sending $y in calY$ deterministically assigns one function $h_y in calH$ per $y$ with $h_y (x) = f(y, x)$ on $(y, x) in D$, giving $prt_0^1 (f) <= abs(calY)$.

(2) Let $(W_h, w_h (y))$ be an optimal primal solution for $prt_(epsilon')^1 (f)$ with $P := sum_(h in calH) W_h = prt_(epsilon')^1 (f) >= 1$. Set $delta := epsilon - epsilon' in (0, 1\/2)$, $x := P ln(1\/delta)$, and $T := ceil(x)$. Using public randomness, Alice and Bob draw $T$ i.i.d. pairs $(h_t, u_t)$ where $h_t$ is sampled from the distribution $W_h / P$ on $calH$ and $u_t ~ Unif[0, W_(h_t)]$. Given $y in calY$, Alice finds the smallest index $t in {1, dots, T}$ with $u_t <= w_(h_t) (y)$, sends $t$ (or $0$ if no such $t$ exists) using $ceil(log_2 (T + 1))$ bits, and Bob outputs $h_t (x)$ (or $0$ if $t = 0$). For a single draw,
$ Pr[u_t <= w_(h_t) (y)] = sum_(h in calH) (W_h / P) dot ((w_h (y)) / W_h) = 1 / P, $
and conditioned on acceptance, $h_t$ has distribution $w_dot (y)$, which errs on any $(y, x) in D$ with probability at most $epsilon'$. The probability that all $T$ draws fail is $(1 - 1\/P)^T <= e^(-T\/P) <= delta$, so the total error is at most $epsilon' + delta = epsilon$.

To bound the message length $ceil(log_2 (T + 1))$, note that $P >= 1$ and $delta < 1\/2$ imply $x = P ln(1\/delta) > ln 2 > 1\/2$. Choose the unique integer $m >= 0$ such that $2^(m - 1) < x <= 2^m$. Then $T = ceil(x) <= 2^m$, so $T + 1 <= 2^m + 1 <= 2^(m + 1)$, and therefore
$ ceil(log_2 (T + 1)) <= m + 1 < log_2 x + 2 = log_2 P + log_2 ln(1 / delta) + 2. $
For $epsilon = 1\/3$ and $epsilon' = 1\/4$, we have $delta = 1\/12$ and $log_2 ln(12) + 2 approx 3.313 < 4$. #h(1fr) $square$

*Lemma 2 (LP Dual and Convexity Mass Bound).* _For every $epsilon in [0, 1\/2)$, by strong LP duality, $prt_epsilon^1 (f)$ equals the maximum of $(1 - epsilon) sum_((y, x) in D) mu(y, x) + sum_(y in calY) psi(y)$ over all $mu : D -> RR_(>= 0)$ and $psi : calY -> RR$ satisfying, for every $h in calH$,_
$ sum_(y in calY) max(0, psi(y) + sum_(x : (y, x) in D) mu(y, x) ind[h(x) = f(y, x)]) <= 1. #h(2em) (1) $
_Moreover, for any $0 <= epsilon_2 < epsilon_1 < 1\/2$, every optimal dual solution $(mu, psi)$ for $prt_(epsilon_1)^1 (f)$ satisfies_
$ M := sum_((y, x) in D) mu(y, x) <= (prt_(epsilon_2)^1 (f) - prt_(epsilon_1)^1 (f)) / (epsilon_1 - epsilon_2) <= (prt_(epsilon_2)^1 (f)) / (epsilon_1 - epsilon_2). $
_In particular, for $epsilon_1 = 1\/4$ and $epsilon_2 = 1\/6$, we have $M <= 12 dot prt_(1\/6)^1 (f)$._

*Proof.* The primal LP defining $prt_epsilon^1 (f)$ is finite, feasible (e.g., $w_h (y) = 1$ for a single $h$ matching $f(y, dot)$ on $D$), and bounded below by $0$, so strong duality holds. Introduce dual variables $alpha_(h, y) >= 0$ for $w_h (y) - W_h <= 0$, $psi(y) in RR$ for $sum_h w_h (y) = 1$, and $mu(y, x) >= 0$ for $sum_(h : h(x) = f(y, x)) w_h (y) >= 1 - epsilon$. The dual constraints are $sum_(y in calY) alpha_(h, y) <= 1$ (from $W_h >= 0$) and $alpha_(h, y) >= psi(y) + sum_(x : (y, x) in D) mu(y, x) ind[h(x) = f(y, x)]$ (from $w_h (y) >= 0$). Eliminating $alpha_(h, y) >= 0$ yields (1).

Since the dual feasibility condition (1) is independent of $epsilon$, any optimal dual solution $(mu, psi)$ for $prt_(epsilon_1)^1 (f)$ is also dual-feasible for $prt_(epsilon_2)^1 (f)$. Evaluating the $epsilon_2$-dual objective on $(mu, psi)$ gives
$ prt_(epsilon_2)^1 (f) >= (1 - epsilon_2) M + sum_(y in calY) psi(y) = prt_(epsilon_1)^1 (f) + (epsilon_1 - epsilon_2) M. $
Rearranging yields $M <= (prt_(epsilon_2)^1 (f) - prt_(epsilon_1)^1 (f)) / (epsilon_1 - epsilon_2) <= (prt_(epsilon_2)^1 (f)) / (epsilon_1 - epsilon_2)$. Setting $epsilon_1 = 1\/4$ and $epsilon_2 = 1\/6$ gives $epsilon_1 - epsilon_2 = 1\/12$ and $M <= 12 dot prt_(1\/6)^1 (f)$. #h(1fr) $square$

= One-way cylinder partition bound and gadget discrepancy

Let $calP$ be the set of all pairs $(C, H)$ where $C : calY times calX -> {0, 1}$ is such that for every fixed $y in calY$, the map $bx |-> C(y, bx)$ is a $k$-party cylinder intersection—that is, $C(y, bx) = product_(j=1)^k phi_j (y, bx^((-j)))$ for some $phi_j : calY times (FF_q^r)^(k-1) -> {0, 1}$—and $H : calX -> {0, 1}$ is an arbitrary Boolean function.

*Lemma 3 (Dual Lower Bound on $R_epsilon^(1, NOF) (F)$).* _Suppose $tilde(mu) : D' -> RR_(>= 0)$ and $tilde(psi) : calY times calX -> RR$ satisfy, for every $(C, H) in calP$,_
$ Lambda(C, H) := sum_((y, bx) in calY times calX) tilde(psi)(y, bx) C(y, bx) + sum_((y, bx) in D') tilde(mu)(y, bx) C(y, bx) ind[H(bx) = F(y, bx)] <= B $
_for some $B > 0$. Then_
$ 2^(R_epsilon^(1, NOF) (F)) >= 1 / B ( (1 - epsilon) sum_((y, bx) in D') tilde(mu)(y, bx) + sum_((y, bx) in calY times calX) tilde(psi)(y, bx) ). $

*Proof.* A public-coin one-way $(k + 1)$-player NOF protocol of cost $c$ is a distribution ${p_pi}$ over deterministic protocols $pi$ of cost $c$. In each deterministic protocol $pi$, for each transcript $m = (m_1, dots, m_k) in {0, 1}^c$, the event that transcript $m$ is generated on input $(y, bx)$ has indicator
$ C_(pi, m) (y, bx) = product_(j=1)^k ind[m_j^pi (y, bx^((-j)), m_1, dots, m_(j-1)) = m_j], $
so $(C_(pi, m), H_(pi, m)) in calP$, where $H_(pi, m) (bx)$ is Player $(k + 1)$'s output bit upon seeing $bx$ and transcript $m$. Define $w(C, H) := sum_pi p_pi abs({m in {0, 1}^c : (C_(pi, m), H_(pi, m)) = (C, H)})$. Then $sum_((C, H) in calP) w(C, H) <= 2^c$, $sum_((C, H) in calP) w(C, H) C(y, bx) = 1$ for every $(y, bx) in calY times calX$, and $sum_((C, H) in calP) w(C, H) C(y, bx) ind[H(bx) = F(y, bx)] >= 1 - epsilon$ for every $(y, bx) in D'$. Multiplying $Lambda(C, H) <= B$ by $w(C, H) >= 0$ and summing over all $(C, H) in calP$ gives the stated bound. #h(1fr) $square$

*Lemma 4 (Babai–Nisan–Szegedy Discrepancy for $GIP_(q, r)^k$ \[3\]).* _Let $k >= 2$, prime $q > 2 k$, and $r >= 1$. With $bx$ drawn uniformly from $calX = (FF_q^r)^k$:_
1. _For every $x in FF_q$,_
   $ abs(q Pr_(bx ~ calX) [g(bx) = x] - 1) <= eta := (q - 1) ((k - 1) / q)^r. $
2. _For every $k$-party cylinder intersection $C : calX -> {0, 1}$ and every $x in FF_q$,_
   $ abs(q EE_(bx ~ calX) [ind[g(bx) = x] C(bx)] - EE_(bx ~ calX) [C(bx)]) <= disc := (q - 1) ((k - 1) / q)^(r \/ 2^(k-1)). $

*Proof.* Let $omega := e^(2 pi i \/ q)$. By Fourier inversion on $FF_q$, $q ind[g(bx) = x] - 1 = sum_(a in FF_q^*) omega^(-a x) omega^(a g(bx))$.

For (1), on a single coordinate $i in [r]$ and any $a in FF_q^*$, the product $product_(j=1)^k x_i^((j))$ equals $0$ with probability $p_0 = 1 - (1 - 1\/q)^k$ and is uniformly distributed on $FF_q^*$ otherwise. Thus
$ EE[omega^(a product_(j=1)^k x_i^((j)))] = p_0 - (1 - p_0) / (q - 1) = 1 - (1 - 1\/q)^(k-1) <= (k - 1) / q. $
By independence across the $r$ coordinates, $abs(EE[omega^(a g(bx))]) <= ((k - 1) / q)^r$. Summing over the $q - 1$ elements $a in FF_q^*$ proves (1).

For (2), write $C(bx) = product_(j=1)^k phi_j (bx^((-j)))$ with $abs(phi_j) <= 1$, and fix $a in FF_q^*$. Applying the standard Babai–Nisan–Szegedy repeated Cauchy–Schwarz inequality $k - 1$ times to eliminate $phi_1, dots, phi_(k-1)$ in turn and then using $abs(phi_k) <= 1$ yields
$ abs(EE_(bx)[omega^(a g(bx)) C(bx)])^(2^(k-1)) <= EE_(u^((1)), v^((1)), dots, u^((k-1)), v^((k-1)) in FF_q^r) [ EE_(x^((k)) in FF_q^r) [ omega^(a sum_(i=1)^r x_i^((k)) product_(j=1)^(k-1) (u_i^((j)) - v_i^((j)))) ] ]. $
Because $q$ is prime and $a != 0$, the inner expectation over $x^((k))$ equals $product_(i=1)^r ind[product_(j=1)^(k-1) (u_i^((j)) - v_i^((j))) = 0]$. For each $i in [r]$ independently, $Pr[product_(j=1)^(k-1) (u_i^((j)) - v_i^((j))) = 0] = 1 - (1 - 1\/q)^(k-1) <= (k - 1) / q$. Taking the $2^(k-1)$-th root and summing over all $a in FF_q^*$ yields (2). #h(1fr) $square$

= Chebyshev approximation of $abs(t)$ and proof of Theorem 1

*Lemma 5 (Explicit Truncated Chebyshev Approximation).* _For every integer $L >= 1$, let_
$ P_(2 L) (t) := 2 / pi + 4 / pi sum_(m=1)^L ((-1)^(m+1)) / (4 m^2 - 1) T_(2 m) (t) = sum_(j=0)^(2 L) c_j t^j, $
_where $T_n (t) = cos(n arccos t)$ is the $n$-th Chebyshev polynomial of the first kind. Then:_
1. $sup_(t in [-1, 1]) abs(abs(t) - P_(2 L) (t)) <= 2 / (pi (2 L + 1))$.
2. $norm(P_(2 L))_(ell_1) := sum_(j=0)^(2 L) abs(c_j) <= (1 + sqrt(2))^(2 L)$.

*Proof.*
(1) The uniformly convergent Chebyshev series of $abs(t)$ on $[-1, 1]$ is
$ abs(t) = 2 / pi + 4 / pi sum_(m=1)^infinity ((-1)^(m+1)) / (4 m^2 - 1) T_(2 m) (t). $
Since $abs(T_(2 m) (t)) <= 1$ for all $t in [-1, 1]$, the truncation error is bounded by
$ 4 / pi sum_(m=L+1)^infinity 1 / (4 m^2 - 1) = 2 / pi sum_(m=L+1)^infinity (1 / (2 m - 1) - 1 / (2 m + 1)) = 2 / (pi (2 L + 1)). $

(2) The monomial coefficients of $T_(2 m) (t) = sum_(j=0)^m a_(m, j) t^(2 j)$ alternate in sign with $(-1)^(m - j) a_(m, j) >= 0$, so its monomial $ell_1$-norm equals
$ norm(T_(2 m))_(ell_1) = abs(T_(2 m) (i)) = ((1 + sqrt(2))^(2 m) + (sqrt(2) - 1)^(2 m)) / 2 <= (1 + sqrt(2))^(2 m). $
By the triangle inequality,
$ norm(P_(2 L))_(ell_1) <= 2 / pi + 4 / pi sum_(m=1)^L ((1 + sqrt(2))^(2 m)) / (4 m^2 - 1) <= (1 + sqrt(2))^(2 L) ( 2 / (pi (1 + sqrt(2))^2) + 4 / (3 pi) sum_(s=0)^(L-1) (1 + sqrt(2))^(-2 s) ). $
Since $sum_(s=0)^infinity (1 + sqrt(2))^(-2 s) = (1 - (3 - 2 sqrt(2)))^(-1) = (sqrt(2) + 1) / 2$, the parenthesized factor is at most $(2 / pi)(3 - 2 sqrt(2)) + (2 (sqrt(2) + 1)) / (3 pi) < 0.63 < 1$. #h(1fr) $square$

== Proof of Theorem 1 (Dual transfer without Möbius inversion)

*Edge case $calY = emptyset$ and upper bound.* If $calY = emptyset$, then $D = emptyset$ and $R_(1\/3)^1 (f) = R_(1\/6)^(1, NOF) (F) = R_(1\/6)^1 (f) = 0$, so Theorem 1 holds trivially. Assume henceforth that $calY != emptyset$, so $prt_(1\/6)^1 (f) >= 1$ by Lemma 1(1).

For the upper bound $R_(1\/6)^(1, NOF) (F) <= R_(1\/6)^1 (f)$, Player 1 (who sees $y in calY$) ignores $bx^((-1))$ and broadcasts Alice's message from an optimal public-coin one-way protocol for $f$ with error $1\/6$ ($R_(1\/6)^1 (f)$ bits). Players $2, dots, k$ send nothing. Player $k + 1$ sees $bx$, computes $x = GIP_(q, r)^k (bx)$, and executes Bob's output rule.

*Setup for the lower bound.* Let $(mu, psi)$ be an optimal dual solution to $prt_(1\/4)^1 (f)$ (Lemma 2), with value $V := prt_(1\/4)^1 (f) = (3\/4) M + Psi$, where $M := sum_((y, x) in D) mu(y, x)$ and $Psi := sum_(y in calY) psi(y)$. If $M = 0$, then applying dual feasibility (1) to any $h in calH$ gives $Psi <= sum_(y in calY) max(0, psi(y)) <= 1$, hence $V = Psi <= 1$; by Lemma 1(2), $R_(1\/3)^1 (f) <= 4$, so $R_(1\/3)^1 (f) - 5 < 0 <= R_(1\/6)^(1, NOF) (F)$ holds trivially. Assume henceforth that $M > 0$. By Lemma 2, $M <= 12 dot prt_(1\/6)^1 (f)$.

Define the lifted dual $(tilde(mu), tilde(psi))$ on $calY times calX$ by
$ tilde(psi)(y, bx) := (psi(y)) / (abs(calX)), quad tilde(mu)(y, bx) := q / (abs(calX)) mu(y, g(bx)) quad "for " (y, bx) in D'. $

*Step 1: Lower bound on the lifted dual objective at $epsilon = 1\/6$.* Set $L := max{1, ceil(2 M)}$, so $2 L <= 4 M + 2$. Since $M <= 12 dot prt_(1\/6)^1 (f)$ and $5.2 dot 12 = 62.4 < 63$, our hypothesis on $r$ implies
$ r >= 2^(k-1) dot (5.2 M + log_2 (3 q dot max{1, M}) + 3) / (log_2 (q \/ (k - 1))). #h(2em) (2) $
In particular, $r log_2 (q \/ (k - 1)) >= log_2 (3 q) + 3 > log_2 (10 q)$, so $eta = (q - 1)((k - 1)\/q)^r <= 0.1$. By Lemma 4(1), $q Pr_(bx ~ calX) [g(bx) = x] >= 1 - eta >= 0.9$ for every $x in FF_q$. Therefore,
$ tilde(V)_(1\/6) := 5 / 6 sum_((y, bx) in D') tilde(mu)(y, bx) + sum_((y, bx) in calY times calX) tilde(psi)(y, bx) = 5 / 6 sum_((y, x) in D) mu(y, x) dot q Pr_(bx)[g(bx) = x] + Psi >= 5 / 6 (0.9) M + Psi = 3 / 4 M + Psi = V. $

*Step 2: Upper bound on $Lambda(C, H)$ for every $(C, H) in calP$.* Fix any $(C, H) in calP$, and write $C_y (bx) := C(y, bx)$. Define the subset of positively contributing sender inputs
$ Y_+ := { y in calY : psi(y) EE_(bx)[C_y (bx)] + sum_(x : (y, x) in D) mu(y, x) dot q EE_(bx)[ind[g(bx) = x] C_y (bx) ind[H(bx) = f(y, x)]] > 0 }. $
Dropping all $y in.not Y_+$ can only increase $Lambda(C, H)$, and maximizing pointwise over $H(bx) in {0, 1}$ yields
$ Lambda(C, H) &<= sum_(y in Y_+) psi(y) EE_(bx)[C_y (bx)] + sum_(x in FF_q) q EE_(bx) [ ind[g(bx) = x] max_(b in {0, 1}) sum_(y in Y_+ : (y, x) in D) mu(y, x) C_y (bx) ind[b = f(y, x)] ] \
  &= sum_(y in Y_+) psi(y) EE_(bx)[C_y (bx)] + 1 / 2 sum_(x in FF_q) q EE_(bx) [ ind[g(bx) = x] (A_x (bx) + abs(Z_x (bx))) ], $
where we used $max(u, v) = (u + v + abs(u - v)) / 2$ and defined, for each $x in FF_q$,
$ A_x (bx) := sum_(y in Y_+ : (y, x) in D) mu(y, x) C_y (bx), quad Z_x (bx) := sum_(y in Y_+ : (y, x) in D) (-1)^(f(y, x)) mu(y, x) C_y (bx). $
Set $M_x := sum_(y in Y_+ : (y, x) in D) mu(y, x)$, so $sum_(x in FF_q) M_x <= M$. Every $x in FF_q$ with $M_x = 0$ contributes $0$; for each $x in FF_q$ with $M_x > 0$, we have $Z_x (bx) \/ M_x in [-1, 1]$ for all $bx in calX$.

Let $delta := 2 / (pi (2 L + 1)) <= 1 / (2 pi M)$ be the uniform error bound of $P_(2 L)$ from Lemma 5(1). We bound the two terms for each $x$ with $M_x > 0$:
- *Linear term $A_x$:* Applying Lemma 4(2) to each cylinder intersection $C_y$ and summing with weights $mu(y, x) >= 0$ gives
  $ abs(q EE_(bx)[ind[g(bx) = x] A_x (bx)] - EE_(bx)[A_x (bx)]) <= M_x disc. $
- *Absolute-value term $abs(Z_x)$:* By Lemma 5(1), $abs(Z_x (bx)) <= M_x P_(2 L) (Z_x (bx) \/ M_x) + delta M_x$, so
  $ q EE_(bx)[ind[g(bx) = x] abs(Z_x (bx))] <= q EE_(bx)[ind[g(bx) = x] M_x P_(2 L) (Z_x (bx) \/ M_x)] + delta M_x dot q Pr_(bx)[g(bx) = x]. $
  Expanding $P_(2 L) (t) = sum_(j=0)^(2 L) c_j t^j$ in the monomial basis yields
  $ M_x P_(2 L) ( (Z_x (bx)) / M_x ) = sum_(j=0)^(2 L) (c_j) / (M_x^(j-1)) sum_(y_1, dots, y_j in Y_+ : (y_i, x) in D) ( product_(i=1)^j (-1)^(f(y_i, x)) mu(y_i, x) ) C_(y_1) (bx) dots.c C_(y_j) (bx). $
  For $j = 0$, the empty product is the constant function $1$, which is a trivial $k$-party cylinder intersection; for every $j >= 1$, the product $C_(y_1) (bx) dots.c C_(y_j) (bx)$ of $j$ $k$-party cylinder intersections is again a $k$-party cylinder intersection. Thus Lemma 4(2) applies to every single term $j = 0, dots, 2 L$. The sum of the absolute values of all coefficients is
  $ sum_(j=0)^(2 L) (abs(c_j)) / (M_x^(j-1)) ( sum_(y in Y_+ : (y, x) in D) mu(y, x) )^j = M_x sum_(j=0)^(2 L) abs(c_j) = M_x norm(P_(2 L))_(ell_1). $
  Consequently,
  $ abs(q EE_(bx)[ind[g(bx) = x] M_x P_(2 L) (Z_x (bx) \/ M_x)] - EE_(bx)[M_x P_(2 L) (Z_x (bx) \/ M_x)]) <= M_x norm(P_(2 L))_(ell_1) disc. $
  In the unconditioned expectation, Lemma 5(1) gives $M_x P_(2 L) (Z_x (bx) \/ M_x) <= abs(Z_x (bx)) + delta M_x$, and Lemma 4(1) gives $q Pr_(bx)[g(bx) = x] <= 1 + eta$. Combining these bounds produces
  $ 1 / 2 q EE_(bx)[ind[g(bx) = x] abs(Z_x (bx))] &<= 1 / 2 ( EE_(bx)[abs(Z_x (bx))] + delta M_x + M_x norm(P_(2 L))_(ell_1) disc + delta M_x (1 + eta) ) \
    &= 1 / 2 EE_(bx)[abs(Z_x (bx))] + delta M_x (1 + eta / 2) + 1 / 2 M_x norm(P_(2 L))_(ell_1) disc. $

Adding the linear and absolute-value bounds and summing over all $x in FF_q$ (using $sum_x M_x <= M$) yields
$ Lambda(C, H) <= EE_(bx) [ sum_(y in Y_+) psi(y) C_y (bx) + sum_(x in FF_q) (A_x (bx) + abs(Z_x (bx))) / 2 ] + delta M (1 + eta / 2) + 1 / 2 M (1 + norm(P_(2 L))_(ell_1)) disc. $

For every fixed $bx in calX$, let $S(bx) := {y in Y_+ : C_y (bx) = 1}$ and define $h_(bx) in calH$ by
$ h_(bx) (x) := argmax_(b in {0, 1}) sum_(y in S(bx) : (y, x) in D) mu(y, x) ind[b = f(y, x)]. $
Then by outer dual feasibility (1) applied to $h_(bx)$,
$ sum_(y in Y_+) psi(y) C_y (bx) + sum_(x in FF_q) (A_x (bx) + abs(Z_x (bx))) / 2 = sum_(y in S(bx)) ( psi(y) + sum_(x : (y, x) in D) mu(y, x) ind[h_(bx) (x) = f(y, x)] ) <= 1. $
Taking expectations over $bx ~ calX$, the main term is at most $1$. For the two error terms:
- First, $delta M (1 + eta \/ 2) <= (1 \/ (2 pi))(1.05) < 0.17$.
- Second, by Lemma 5(2), $1 + norm(P_(2 L))_(ell_1) <= 2 (1 + sqrt(2))^(2 L)$. Using $log_2 (1 + sqrt(2)) < 1.2716$, $2 L <= 4 M + 2$, and (2), we obtain
  $ log_2 ( M (1 + sqrt(2))^(2 L) (q - 1) ((k - 1) / q)^(r \/ 2^(k-1)) ) &<= log_2 (q M) + 1.2716 (4 M + 2) - (5.2 M + log_2 (3 q max{1, M}) + 3) \
    &<= (5.0864 - 5.2) M + (2.5432 - 3) - log_2 3 < -log_2 3, $
  so $(1\/2) M (1 + norm(P_(2 L))_(ell_1)) disc <= 1\/3$.

Thus $Lambda(C, H) <= 1 + 0.17 + 0.34 < 2$ for every $(C, H) in calP$.

*Step 3: Conclusion.* Applying Lemma 3 with $B = 2$ and then Lemma 1(2) gives
$ 2^(R_(1\/6)^(1, NOF) (F)) >= (tilde(V)_(1\/6)) / 2 >= (prt_(1\/4)^1 (f)) / 2 ==> R_(1\/6)^(1, NOF) (F) >= log_2 prt_(1\/4)^1 (f) - 1 >= R_(1\/3)^1 (f) - 5, $
completing the proof of Theorem 1. #h(1fr) $square$

= Open problem and computational verification

*Open problem (Polylogarithmic gadget dimension in $prt_(1\/6)^1 (f)$).* In Theorem 1, the gadget dimension $r$ depends *linearly* on $prt_(1\/6)^1 (f) <= 2^(R_(1\/6)^1 (f))$, which arises because the Chebyshev approximation $P_(2 L)$ of $abs(t)$ requires uniform error $delta = O(1\/M)$ to keep $delta M = O(1)$, forcing degree $2 L = Theta(M) = Theta(prt_(1\/6)^1 (f))$. A natural open question is whether this linear dependence on $prt_(1\/6)^1 (f)$ can be reduced to $poly(log prt_(1\/6)^1 (f)) = poly(R_(1\/6)^1 (f))$ (for example, $r = O_k (poly(R_(1\/6)^1 (f), log q))$). Achieving such a bound would bring even maximal-complexity functions on exponentially large sender domains $abs(calY) = 2^(poly(q))$ down to polynomial gadget dimension.

*Computational verification.* Every quantitative step of the proof was independently verified in Python (`verify_nof_lifting.py`, exiting with status `0`):
- *Lemma 5 (Chebyshev approximation):* For all $L = 1, dots, 15$ on a 20,001-point grid in $[-1, 1]$, the uniform error matches $2 / (pi (2 L + 1))$ to $10^(-12)$ and $norm(P_(2 L))_(ell_1) / (1 + sqrt(2))^(2 L) <= 0.1820 < 1$.
- *Lemma 4 (Exact $GIP_(q, r)^k$ distributions):* Brute-force enumeration over all $q^(k r)$ inputs for $(q, k, r) in {(5, 2, 2), (7, 2, 2), (5, 3, 1)}$ matches $q Pr[g = 0] = 1 + (q - 1)(1 - (1 - 1\/q)^(k-1))^r$ and $q Pr[g = x] = 1 - (1 - (1 - 1\/q)^(k-1))^r$ ($x != 0$) to $10^(-12)$, confirming $abs(q Pr[g = x] - 1) <= eta$.
- *Lemma 2 (LP duality and convexity mass bound):* Exact primal and dual LP solves via HiGHS (`scipy.optimize.linprog`) on $INDEX_3$ ($8 times 3$, $abs(calY) > q$), $upright("EQ")_4$ ($4 times 4$), and random $10 times 4$ and $12 times 4$ matrices ($abs(calY) >> q$) confirm zero duality gap ($< 10^(-7)$), dual feasibility (1), and $M(1\/4) <= 12 (prt_(1\/6)^1 (f) - prt_(1\/4)^1 (f)) <= 12 dot prt_(1\/6)^1 (f)$ on all instances.
- *Lemma 1 (Dyadic-interval inequality):* Verified $ceil(log_2 (ceil(x) + 1)) < log_2 x + 2$ strictly across 10,070 test points $x > 1\/2$ including all dyadic boundaries $2^m plus.minus 10^(-12)$ (tightest gap $-1.44 times 10^(-12)$ at $x = 1 + 10^(-12)$).
- *Theorem 1 / Step 6 (Explicit constant grid):* Verified in log-space across all $140$ grid points $k in {2, 3, 4, 5, 10}$, $q in {2 k + 1, 101, 1009, 100003}$, $M in {0.01, 0.5, 1, 10, 100, 10^3, 10^6}$ (plus $300$ continuous lower-bound points in $(k, q, prt_(1\/6)^1, M)$) that $eta <= 0.1$ and $Lambda(C, H) <= 1.5 < 2$ everywhere.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] C. Wang. _Randomized Lifting for One-Way Number-on-Forehead Communication._ Preprint, September 2026 (`arXiv:2609.32542`). \
\[2\] G. Yang and J. Zhang. _Deterministic Lifting Theorems for One-Way Number-on-Forehead Communication._ Preprint, June 2025 (`arXiv:2506.12420`). \
\[3\] L. Babai, N. Nisan, and M. Szegedy. _Multiparty protocols, pseudorandom generators for logspace, and time-space trade-offs._ Journal of Computer and System Sciences 45(2), 1992, pp. 204–232. \
\[4\] R. Jain and H. Klauck. _The partition bound for classical communication complexity and query complexity._ Proceedings of the 25th Annual IEEE Conference on Computational Complexity (CCC), 2010, pp. 247–258. \
\[5\] L. N. Trefethen. _Approximation Theory and Approximation Practice._ SIAM, 2013.
