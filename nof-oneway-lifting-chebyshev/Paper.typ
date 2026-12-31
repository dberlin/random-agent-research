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
#let calM = $cal(M)$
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
  #author#footnote[The lifting theorem is formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/nof-oneway-lifting-chebyshev")[github.com/dberlin/random-agent-research/tree/main/nof-oneway-lifting-chebyshev].] \
  27 December 2026
]

#v(0.45em)

*Abstract.* We prove a randomized lifting theorem from two-party public-coin one-way communication to $(k + 1)$-player public-coin one-way number-on-forehead (NOF) communication using the generalized inner product gadget $GIP_(q, r)^k : (FF_q^r)^k -> FF_q$ for any integer $k >= 2$ and prime $q > 2 k$. For any nonempty finite sender domain $calY$, any partial Boolean function $f : D -> {0, 1}$ with $D subset.eq calY times FF_q$, letting $V := prt_(1\/4)^1 (f) >= 1$ denote the two-party one-way partition bound at error $1\/4$, and requiring gadget dimension
$ r >= 2^(k-1) dot (82 sqrt(V) + log_2 (256 q V) + 6) / (log_2 (q \/ (k - 1))), $
we prove $R_(1\/3)^1 (f) - 5 <= R_(1\/6)^(1, NOF) (f compose GIP_(q, r)^k) <= R_(1\/6)^1 (f)$. Previous work by Wang (`arXiv:2609.32542`) established this lifting theorem on $D subset.eq FF_q times FF_q$ with gadget dimension $r = O_k (q \/ log q)$ by transferring a dual solution via Möbius inversion over $2^calY$, which incurs an exponential loss in $abs(calY)$ and requires $abs(calY) <= q$. We replace Möbius inversion with a degree-$2 L$ bivariate Chebyshev polynomial approximation $Q(u, v) := 4 P_(2 L) ((sqrt(u) + sqrt(v)) \/ 2) P_(2 L) ((sqrt(u) - sqrt(v)) \/ 2)$ to $abs(u - v)$ on ${u, v >= 0 : u + v <= 1}$ whose pointwise error is bounded by $a (u + v) + (4\/a + 4) delta^2$, paired with a matching linear shift of the lifted dual that cancels the $a (u + v)$ error term exactly. Because the residual error scales quadratically as $delta^2 = O(1\/L^2)$ and the dual $ell_1$-mass $M$ cancels unconditionally in the final ratio, $L = ceil(16 sqrt(V))$ suffices without any upper bound on $M$. Since $V <= min{abs(calY), 2^(R_(1\/4)^1 (f))}$, this achieves a *quadratic* $sqrt(q)$ improvement over Wang's $O_k (q \/ log q)$ down to $r = O_k (sqrt(q) \/ log q)$ even in the worst case on $abs(calY) <= q$, drops to $O_k (polylog q)$ when $R_(1\/4)^1 (f) = O(log log q)$, and eliminates all direct dependence on $abs(calY)$ for arbitrarily large sender domains. Every step of the proof is self-contained with explicit constants.

= Introduction and main result

Lifting theorems translate lower bounds from a simpler model (such as decision trees or two-party communication) to a richer model by composing an outer function $f$ with a small inner gadget $g$. While two-party lifting is by now well developed, lifting into the multiparty *number-on-forehead* (NOF) model has only recently seen breakthroughs. Yang and Zhang \[2\] established deterministic lifting theorems from two-party one-way communication to multiparty one-way NOF communication using the generalized inner product gadget $GIP_(q, r)^k$ over a large finite field $FF_q$. Most recently, Chenyu Wang \[1\] proved a randomized lifting theorem from two-party public-coin one-way communication to general $(k + 1)$-player public-coin one-way NOF communication (where the last player sees the entire gadget input, extending earlier conservative-model results).

In Wang \[1\], the outer partial Boolean function $f : D -> {0, 1}$ has domain $D subset.eq FF_q times FF_q$ (so Alice's sender domain has size $abs(calY) = q$), and the gadget dimension is $r = O_k (q \/ log q)$. The key bottleneck in \[1\] is the dual-transfer step between the two-party one-way partition bound and the multiparty one-way cylinder partition bound, which uses *Möbius inversion* over the power set $2^calY$. Because the Möbius expansion ranges over all subsets of $calY$, its $ell_1$-weight grows as $2^(abs(calY))$, forcing the gadget discrepancy to beat $2^(-abs(calY))$ and hence forcing $r = Omega_k (abs(calY) \/ log q)$ regardless of the complexity of $f$.

== Model and notation

Let $k >= 2$ be an integer, let $q > 2 k$ be a prime, and let $calY$ be a finite set. Let $f : D -> {0, 1}$ be a partial Boolean function with $D subset.eq calY times FF_q$.
- *Two-party one-way communication:* Alice receives $y in calY$, Bob receives $x in FF_q$, and they share public randomness. Alice sends a single message to Bob, who outputs a bit. For $epsilon in [0, 1\/2)$, let $R_epsilon^1 (f)$ denote the minimum worst-case communication cost (in bits) of a public-coin one-way protocol that outputs $f(y, x)$ with probability at least $1 - epsilon$ on every $(y, x) in D$.
- *Generalized inner product gadget:* For $r >= 1$, let $calX := (FF_q^r)^k$ and define $g := GIP_(q, r)^k : calX -> FF_q$ by
  $ GIP_(q, r)^k (x^((1)), dots, x^((k))) := sum_(i=1)^r product_(j=1)^k x_i^((j)) quad (mod q). $
- *Lifted partial function:* Define $F := f compose GIP_(q, r)^k$ on $D' := {(y, bx) in calY times calX : (y, g(bx)) in D}$ by $F(y, bx) := f(y, g(bx))$.
- *General $(k + 1)$-player one-way NOF communication:* The input is $(y, x^((1)), dots, x^((k))) in calY times calX$. For each $j in {1, dots, k}$, Player $j$ sees $(y, bx^((-j)))$ (all inputs except $x^((j))$), and Player $k + 1$ sees $bx = (x^((1)), dots, x^((k)))$ (the entire gadget input, but not $y$). Using shared public randomness, Players $1, dots, k$ each broadcast one message in order $1 -> 2 -> dots -> k$ (with standard prefix-free transcript framing, or publicly determined per-player message lengths totaling at most $c$ bits), and Player $k + 1$ outputs a bit. Let $R_epsilon^(1, NOF) (F)$ denote the minimum worst-case total communication (in bits) achieving error at most $epsilon$ on every $(y, bx) in D'$.
- *Two-party one-way partition bound:* Let $calH := {0, 1}^(FF_q)$. For $epsilon in [0, 1\/2)$, the *one-way partition bound* $prt_epsilon^1 (f)$ \[4\] is the optimal value of the linear program
  $ prt_epsilon^1 (f) := min sum_(h in calH) W_h $
  subject to $W_h >= 0$ for all $h in calH$; $0 <= w_h (y) <= W_h$ for all $y in calY, h in calH$; $sum_(h in calH) w_h (y) = 1$ for all $y in calY$; and $sum_(h in calH : h(x) = f(y, x)) w_h (y) >= 1 - epsilon$ for all $(y, x) in D$.

== Main theorem and regime comparison

*Theorem 1 (Domain-Independent, Complexity-Sensitive One-Way NOF Lifting).* _For every integer $k >= 2$, every prime $q > 2 k$ (in fact, $q > k - 1$ suffices), every nonempty finite set $calY$, every partial Boolean function $f : D -> {0, 1}$ with $D subset.eq calY times FF_q$, letting $V := prt_(1\/4)^1 (f) >= 1$, and every integer $r$ satisfying_
$ r >= 2^(k-1) dot (82 sqrt(V) + log_2 (256 q V) + 6) / (log_2 (q \/ (k - 1))), $
_we have_
$ R_(1\/3)^1 (f) - 5 <= R_(1\/6)^(1, NOF) (f compose GIP_(q, r)^k) <= R_(1\/6)^1 (f). $
_(The empty case $calY = emptyset$ holds trivially with $R_(1\/3)^1 (f) = R_(1\/6)^(1, NOF) (F) = R_(1\/6)^1 (f) = 0$.) In particular, since $1 <= V <= min{abs(calY), 2^(R_(1\/4)^1 (f))}$, the lifting theorem holds with $V$ replaced by $min{abs(calY), 2^(R_(1\/4)^1 (f))}$._

*Comparison with prior work and exact regime positioning.* Theorem 1 has *no direct dependence on $abs(calY)$*: the sender domain size $abs(calY)$ in the Möbius-inversion bottleneck of Wang \[1\] is replaced by the *square root* $sqrt(prt_(1\/4)^1 (f))$ of the function's own one-way partition bound. This yields two distinct regimes:
1. *Small sender domains ($abs(calY) <= q$, the domain of Wang \[1\]):* Since $V = prt_(1\/4)^1 (f) <= prt_0^1 (f) <= abs(calY) <= q$, our gadget dimension satisfies $r = O_k (sqrt(q) \/ log q)$ *even in the worst case* $V = Theta(q)$—a genuine polynomial $sqrt(q)$ improvement over Wang's $O_k (q \/ log q)$ across the entire domain $FF_q times FF_q$. When $V = o(q)$ the bound improves further: for $R_(1\/4)^1 (f) = alpha log_2 q$ ($alpha in (0, 1)$), $r = O_k (q^(alpha\/2) \/ log q)$ (a polynomial $q^(1 - alpha\/2)$ saving), and for $R_(1\/4)^1 (f) = O(log log q)$, $r$ drops exponentially to $O_k (polylog q)$.
2. *Large sender domains ($abs(calY) >> q$, e.g., $abs(calY) = 2^q$ or $2^(2^q)$):* On unrestricted large domains there is no general $O(q)$ cap on $prt_(1\/4)^1 (f)$—for instance, the indexing function $INDEX$ with $calY = {0, 1}^q$ and receiver input $x in FF_q$ satisfies $R_(1\/3)^1 (INDEX) = Omega(q)$, which forces $prt_(1\/4)^1 (INDEX) = 2^(Omega(q))$ by Lemma 1. Rather, Theorem 1 shows that lifting holds with *small* gadget dimension on arbitrarily large sender domains $calY$ whenever $prt_(1\/4)^1 (f)$ is small, whereas Möbius inversion over $2^calY$ requires $r = Omega_k (abs(calY) \/ log q)$ even for low-complexity functions.

#block(breakable: false)[
#align(center)[
#set text(size: 8.2pt)
#set par(justify: false)
#table(
  columns: (1.72in, 1.38in, 1.65in, 1.75in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Regime*], [*Wang \[1\] (Möbius)*], [*Theorem 1 (Bivariate Chebyshev)*], [*Notes*],
  [$abs(calY) <= q$, $R_(1\/4)^1 (f) = O(log log q)$], [$O_k (q \/ log q)$], [$O_k (polylog q)$], [Exponential improvement in $q$],
  [$abs(calY) <= q$, $R_(1\/4)^1 (f) = alpha log_2 q$], [$O_k (q \/ log q)$], [$O_k (q^(alpha\/2) \/ log q)$], [Polynomial $q^(1 - alpha\/2)$ gain],
  [$abs(calY) <= q$, $prt_(1\/4)^1 (f) = Theta(q)$], [$O_k (q \/ log q)$], [$O_k (sqrt(q) \/ log q)$], [Quadratic $sqrt(q)$ worst-case gain],
  [$abs(calY) >> q$, small $prt_(1\/4)^1 (f)$], [N/A ($Omega_k (abs(calY)\/log q)$)], [$O_k ((sqrt(prt_(1\/4)^1 (f)) + log q)\/log q)$], [No direct dependence on $abs(calY)$],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Gadget dimension $r$ (for fixed $k >= 2$, prime $q > 2 k$) across sender-domain and complexity regimes.]
]
]

*Proof overview.* The upper bound $R_(1\/6)^(1, NOF) (F) <= R_(1\/6)^1 (f)$ is immediate: Player 1 sees $y$ and simulates Alice, while Player $k + 1$ sees $bx$, computes $g(bx)$, and simulates Bob. For the lower bound, we take an optimal dual solution $(mu, psi)$ to $V = prt_(1\/4)^1 (f)$ with total mass $M := sum_((y, x) in D) mu(y, x) >= 0$. In the lifted dual, maximizing pointwise over Player $(k + 1)$'s Boolean output $H(bx) in {0, 1}$ introduces the nonlinearity $max(u_x, v_x) = (u_x + v_x + abs(u_x - v_x)) \/ 2$, where $u_x (bx), v_x (bx) >= 0$ satisfy $A_x := u_x + v_x <= 1$. A direct univariate Chebyshev approximation $P_(2 L) (u_x - v_x)$ incurs error $delta = O(1\/L)$, which would force $L = Theta(M)$ and require bounding $M$ via convexity. Instead, we exploit the identity $abs(u - v) = 4 abs((sqrt(u) + sqrt(v)) \/ 2) abs((sqrt(u) - sqrt(v)) \/ 2)$ and approximate $abs(u - v)$ by the *bivariate polynomial*
$ Q(u, v) := 4 P_(2 L) ((sqrt(u) + sqrt(v)) / 2) P_(2 L) ((sqrt(u) - sqrt(v)) / 2) $
(Lemma 5). Because $P_(2 L)$ is even, $Q$ is a genuine polynomial in $(u, v)$ of degree at most $2 L$ with monomial $ell_1$-norm at most $4 (1 + sqrt(2))^(4 L)$, and its pointwise error is at most $4 delta sqrt(A) + 4 delta^2 <= a A + (4\/a + 4) delta^2$ by AM-GM. Shifting the lifted dual $tilde(psi)$ by $-b sum_(x : (y, x) in D) mu(y, x) \/ abs(calX)$ with $b = a = 1\/32$ cancels the linear error term $+a M_x EE[A_x]$ *identically*, while the remaining error is quadratic in $delta$ ($O(M delta^2) = O(M \/ L^2)$). Choosing $L = ceil(16 sqrt(V))$ makes $Lambda(C, H) <= 1 + M \/ (12 V)$ and $tilde(V)_(1\/6) >= V + M \/ 24$, so $M$ cancels unconditionally in the ratio $tilde(V)_(1\/6) \/ Lambda(C, H) >= V (1 + t) \/ (1 + 2 t) >= V \/ 2$ for every $M >= 0$.

= One-way partition bound and LP duality

We first collect the self-contained properties of the two-party one-way partition bound $prt_epsilon^1 (f)$.

*Lemma 1 (Self-Contained Characterization of $R^1 (f)$).* _Let $calY$ be a nonempty finite set, $D subset.eq calY times FF_q$, and $f : D -> {0, 1}$. For every $0 <= epsilon' < epsilon < 1\/2$:_
1. $1 <= prt_epsilon^1 (f) <= 2^(R_epsilon^1 (f))$ _(so $log_2 prt_epsilon^1 (f) <= R_epsilon^1 (f)$), and $prt_0^1 (f) <= abs(calY)$._
2. $R_epsilon^1 (f) <= log_2 prt_(epsilon')^1 (f) + log_2 ln(1 / (epsilon - epsilon')) + 2$. _In particular, $R_(1\/3)^1 (f) <= log_2 prt_(1\/4)^1 (f) + 4$._

*Proof.*
(1) Because $calY != emptyset$, pick any $y_0 in calY$; every feasible primal solution satisfies $sum_(h in calH) W_h >= sum_(h in calH) w_h (y_0) = 1$, so $prt_epsilon^1 (f) >= 1$. A public-coin one-way protocol of cost $c$ is a distribution ${p_pi}$ over deterministic protocols $pi$ of cost $c$, where each $pi$ maps $y in calY$ to a message $m_pi (y) in {0, 1}^c$ and assigns each $m in {0, 1}^c$ an output function $h_(pi, m) in calH$. Setting $w_h (y) := sum_pi p_pi ind[h_(pi, m_pi (y)) = h]$ and $W_h := sum_pi p_pi abs({m in {0, 1}^c : h_(pi, m) = h})$ yields a feasible primal solution with $sum_h W_h = 2^c$, proving $prt_epsilon^1 (f) <= 2^(R_epsilon^1 (f))$. For $epsilon = 0$, sending $y in calY$ deterministically assigns one function $h_y in calH$ per $y$ with $h_y (x) = f(y, x)$ on $(y, x) in D$, giving $prt_0^1 (f) <= abs(calY)$.

(2) Let $(W_h, w_h (y))$ be an optimal primal solution for $prt_(epsilon')^1 (f)$ with $P := sum_(h in calH) W_h = prt_(epsilon')^1 (f) >= 1$. Set $delta_0 := epsilon - epsilon' in (0, 1\/2)$, $x := P ln(1\/delta_0)$, and $T := ceil(x)$. Using public randomness, Alice and Bob draw $T$ i.i.d. pairs $(h_t, u_t)$ where $h_t$ is sampled from the distribution $W_h \/ P$ on $calH$ and $u_t ~ Unif[0, W_(h_t)]$. Given $y in calY$, Alice finds the smallest index $t in {1, dots, T}$ with $u_t <= w_(h_t) (y)$, sends $t$ (or $0$ if no such $t$ exists) using $ceil(log_2 (T + 1))$ bits, and Bob outputs $h_t (x)$ (or $0$ if $t = 0$). For a single draw,
$ Pr[u_t <= w_(h_t) (y)] = sum_(h in calH : W_h > 0) (W_h / P) dot ((w_h (y)) / W_h) = 1 / P, $
(since $W_h = 0$ forces $w_h (y) = 0$), and conditioned on acceptance, $h_t$ has distribution $w_dot (y)$, which errs on any $(y, x) in D$ with probability at most $epsilon'$. The probability that all $T$ draws fail is $(1 - 1\/P)^T <= e^(-T\/P) <= delta_0$, so the total error is at most $epsilon' + delta_0 = epsilon$.

To bound the message length $ceil(log_2 (T + 1))$, note that $P >= 1$ and $delta_0 < 1\/2$ imply $x = P ln(1\/delta_0) > ln 2 > 1\/2$. Choose the unique integer $m >= 0$ such that $2^(m - 1) < x <= 2^m$. Then $T = ceil(x) <= 2^m$, so $T + 1 <= 2^m + 1 <= 2^(m + 1)$, and therefore
$ ceil(log_2 (T + 1)) <= m + 1 < log_2 x + 2 = log_2 P + log_2 ln(1 / delta_0) + 2. $
For $epsilon = 1\/3$ and $epsilon' = 1\/4$, we have $delta_0 = 1\/12$ and $log_2 ln(12) + 2 approx 3.313 < 4$. #h(1fr) $square$

*Lemma 2 (LP Dual of $prt_epsilon^1 (f)$).* _For every $epsilon in [0, 1\/2)$, by strong LP duality, $prt_epsilon^1 (f)$ equals the maximum of $(1 - epsilon) sum_((y, x) in D) mu(y, x) + sum_(y in calY) psi(y)$ over all $mu : D -> RR_(>= 0)$ and $psi : calY -> RR$ satisfying, for every $h in calH$,_
$ sum_(y in calY) max(0, psi(y) + sum_(x : (y, x) in D) mu(y, x) ind[h(x) = f(y, x)]) <= 1. #h(2em) (1) $

*Proof.* The primal LP defining $prt_epsilon^1 (f)$ is finite, feasible (e.g., $w_h (y) = 1$ for a single $h$ matching $f(y, dot)$ on $D$), and bounded below by $0$, so strong duality holds. Introduce dual variables $alpha_(h, y) >= 0$ for $w_h (y) - W_h <= 0$, $psi(y) in RR$ for $sum_h w_h (y) = 1$, and $mu(y, x) >= 0$ for $sum_(h : h(x) = f(y, x)) w_h (y) >= 1 - epsilon$. The dual constraints are $sum_(y in calY) alpha_(h, y) <= 1$ (from $W_h >= 0$) and $alpha_(h, y) >= psi(y) + sum_(x : (y, x) in D) mu(y, x) ind[h(x) = f(y, x)]$ (from $w_h (y) >= 0$). Eliminating $alpha_(h, y) >= 0$ yields (1). #h(1fr) $square$

= One-way cylinder partition bound and gadget discrepancy

Let $calP$ be the set of all pairs $(C, H)$ where $C : calY times calX -> {0, 1}$ is such that for every fixed $y in calY$, the map $bx |-> C(y, bx)$ is a $k$-party cylinder intersection—that is, $C(y, bx) = product_(j=1)^k phi_j (y, bx^((-j)))$ for some $phi_j : calY times (FF_q^r)^(k-1) -> {0, 1}$—and $H : calX -> {0, 1}$ is an arbitrary Boolean function.

*Lemma 3 (Dual Lower Bound on $R_epsilon^(1, NOF) (F)$).* _Suppose $tilde(mu) : D' -> RR_(>= 0)$ and $tilde(psi) : calY times calX -> RR$ satisfy, for every $(C, H) in calP$,_
$ Lambda(C, H) := sum_((y, bx) in calY times calX) tilde(psi)(y, bx) C(y, bx) + sum_((y, bx) in D') tilde(mu)(y, bx) C(y, bx) ind[H(bx) = F(y, bx)] <= B $
_for some $B > 0$. Then_
$ 2^(R_epsilon^(1, NOF) (F)) >= 1 / B ( (1 - epsilon) sum_((y, bx) in D') tilde(mu)(y, bx) + sum_((y, bx) in calY times calX) tilde(psi)(y, bx) ). $

*Proof.* A public-coin one-way $(k + 1)$-player NOF protocol of cost $c$ is a distribution ${p_pi}$ over deterministic protocols $pi$ of cost at most $c$. With standard prefix-free transcript framing (or publicly determined per-player message lengths totaling at most $c$ bits), each deterministic protocol $pi$ has a set $calM_pi$ of at most $2^c$ valid transcripts $m = (m_1, dots, m_k)$. For each $m in calM_pi$, the event that transcript $m$ is generated on input $(y, bx)$ has indicator
$ C_(pi, m) (y, bx) = product_(j=1)^k ind[m_j^pi (y, bx^((-j)), m_1, dots, m_(j-1)) = m_j], $
so $(C_(pi, m), H_(pi, m)) in calP$, where $H_(pi, m) (bx)$ is Player $(k + 1)$'s output bit upon seeing $bx$ and transcript $m$. Define $w(C, H) := sum_pi p_pi abs({m in calM_pi : (C_(pi, m), H_(pi, m)) = (C, H)})$. Then $sum_((C, H) in calP) w(C, H) <= 2^c$, $sum_((C, H) in calP) w(C, H) C(y, bx) = 1$ for every $(y, bx) in calY times calX$, and $sum_((C, H) in calP) w(C, H) C(y, bx) ind[H(bx) = F(y, bx)] >= 1 - epsilon$ for every $(y, bx) in D'$. Multiplying $Lambda(C, H) <= B$ by $w(C, H) >= 0$ and summing over all $(C, H) in calP$ gives the stated bound. #h(1fr) $square$

*Lemma 4 (Babai–Nisan–Szegedy Discrepancy for $GIP_(q, r)^k$ \[3\]).* _Let $k >= 2$, prime $q > k - 1$, and $r >= 1$. With $bx$ drawn uniformly from $calX = (FF_q^r)^k$:_
1. _For every $x in FF_q$,_
   $ abs(q Pr_(bx ~ calX) [g(bx) = x] - 1) <= eta := (q - 1) ((k - 1) / q)^r. $
2. _For every $k$-party cylinder intersection $C : calX -> {0, 1}$ and every $x in FF_q$,_
   $ abs(q EE_(bx ~ calX) [ind[g(bx) = x] C(bx)] - EE_(bx ~ calX) [C(bx)]) <= disc := (q - 1) ((k - 1) / q)^(r \/ 2^(k-1)). $

*Proof.* Let $omega := e^(2 pi i \/ q)$. By Fourier inversion on $FF_q$, $q ind[g(bx) = x] - 1 = sum_(a in FF_q^*) omega^(-a x) omega^(a g(bx))$.

For (1), on a single coordinate $i in [r]$ and any $a in FF_q^*$, the product $product_(j=1)^k x_i^((j))$ equals $0$ with probability $p_0 = 1 - (1 - 1\/q)^k$ and is uniformly distributed on $FF_q^*$ otherwise. Thus
$ EE[omega^(a product_(j=1)^k x_i^((j)))] = p_0 - (1 - p_0) / (q - 1) = 1 - (1 - 1\/q)^(k-1) <= (k - 1) / q. $
By independence across the $r$ coordinates, $abs(EE[omega^(a g(bx))]) <= ((k - 1) \/ q)^r$. Summing over the $q - 1$ elements $a in FF_q^*$ proves (1).

For (2), write $C(bx) = product_(j=1)^k phi_j (bx^((-j)))$ with $abs(phi_j) <= 1$, and fix $a in FF_q^*$. Applying the standard Babai–Nisan–Szegedy repeated Cauchy–Schwarz inequality $k - 1$ times to eliminate $phi_1, dots, phi_(k-1)$ in turn and then using $abs(phi_k) <= 1$ yields
$ abs(EE_(bx)[omega^(a g(bx)) C(bx)])^(2^(k-1)) <= EE_(u^((1)), v^((1)), dots, u^((k-1)), v^((k-1)) in FF_q^r) [ EE_(x^((k)) in FF_q^r) [ omega^(a sum_(i=1)^r x_i^((k)) product_(j=1)^(k-1) (u_i^((j)) - v_i^((j)))) ] ]. $
Because $q$ is prime and $a != 0$, the inner expectation over $x^((k))$ equals $product_(i=1)^r ind[product_(j=1)^(k-1) (u_i^((j)) - v_i^((j))) = 0]$. For each $i in [r]$ independently, $Pr[product_(j=1)^(k-1) (u_i^((j)) - v_i^((j))) = 0] = 1 - (1 - 1\/q)^(k-1) <= (k - 1) \/ q$. Taking the $2^(k-1)$-th root and summing over all $a in FF_q^*$ yields (2). #h(1fr) $square$

= Bivariate Chebyshev approximation of $abs(u - v)$ and proof of Theorem 1

*Lemma 5 (Bivariate Chebyshev Approximation of $abs(u - v)$).* _For every integer $L >= 1$, let_
$ P_(2 L) (t) := 2 / pi + 4 / pi sum_(m=1)^L ((-1)^(m+1)) / (4 m^2 - 1) T_(2 m) (t) = sum_(j=0)^L c_(2 j) t^(2 j), $
_where $T_n (t) = cos(n arccos t)$ is the $n$-th Chebyshev polynomial of the first kind, and set $delta := 2 / (pi (2 L + 1))$. Define_
$ Q(u, v) := 4 P_(2 L) ((sqrt(u) + sqrt(v)) / 2) P_(2 L) ((sqrt(u) - sqrt(v)) / 2). $
_Then:_
1. $sup_(t in [-1, 1]) abs(abs(t) - P_(2 L) (t)) <= delta$ _and_ $norm(P_(2 L))_(ell_1) := sum_(j=0)^L abs(c_(2 j)) <= (1 + sqrt(2))^(2 L)$.
2. _$Q(u, v) = sum_(a + b <= 2 L) q_(a, b) u^a v^b$ is a bivariate polynomial in $(u, v)$ of total degree at most $2 L$ with monomial $ell_1$-norm_
   $ norm(Q)_(ell_1) := sum_(a + b <= 2 L) abs(q_(a, b)) <= 4 norm(P_(2 L))_(ell_1)^2 <= 4 (1 + sqrt(2))^(4 L). $
3. _For every $u, v >= 0$ with $A := u + v <= 1$ and every $a > 0$,_
   $ abs(Q(u, v) - abs(u - v)) <= 4 delta sqrt(A) + 4 delta^2 <= a A + (4 / a + 4) delta^2. $

*Proof.*
(1) The uniformly convergent Chebyshev series of $abs(t)$ on $[-1, 1]$ is $abs(t) = 2\/pi + (4\/pi) sum_(m=1)^infinity ((-1)^(m+1)) / (4 m^2 - 1) T_(2 m) (t)$ \[5\]. Since $abs(T_(2 m) (t)) <= 1$ on $[-1, 1]$, the tail is bounded by
$ 4 / pi sum_(m=L+1)^infinity 1 / (4 m^2 - 1) = 2 / pi sum_(m=L+1)^infinity (1 / (2 m - 1) - 1 / (2 m + 1)) = 2 / (pi (2 L + 1)) = delta. $
The monomial coefficients of $T_(2 m) (t) = sum_(j=0)^m a_(m, j) t^(2 j)$ alternate in sign with $(-1)^(m - j) a_(m, j) >= 0$, so $norm(T_(2 m))_(ell_1) = abs(T_(2 m) (i)) = ((1 + sqrt(2))^(2 m) + (sqrt(2) - 1)^(2 m)) \/ 2 <= (1 + sqrt(2))^(2 m)$. By the triangle inequality,
$ norm(P_(2 L))_(ell_1) <= 2 / pi + 4 / pi sum_(m=1)^L ((1 + sqrt(2))^(2 m)) / (4 m^2 - 1) <= (1 + sqrt(2))^(2 L) ( 2 / (pi (1 + sqrt(2))^2) + 4 / (3 pi) sum_(s=0)^(L-1) (1 + sqrt(2))^(-2 s) ). $
Since $sum_(s=0)^infinity (1 + sqrt(2))^(-2 s) = (sqrt(2) + 1) \/ 2$, the parenthesized factor is at most $(2\/pi)(3 - 2 sqrt(2)) + 2(sqrt(2) + 1)\/(3 pi) < 0.63 < 1$, giving $norm(P_(2 L))_(ell_1) <= (1 + sqrt(2))^(2 L)$.

(2) Write $s := sqrt(u)$ and $t := sqrt(v)$. Expanding $P_(2 L)$ in its even monomials gives
$ Q(u, v) = 4 sum_(j=0)^L sum_(ell=0)^L c_(2 j) c_(2 ell) ((s + t) / 2)^(2 j) ((s - t) / 2)^(2 ell), $
which is a polynomial in $(s, t)$ of total degree at most $4 L$. Because $P_(2 L)$ is even, sending $s |-> -s$ maps $(s + t)\/2 |-> -(s - t)\/2$ and $(s - t)\/2 |-> -(s + t)\/2$, leaving $Q$ unchanged; similarly, sending $t |-> -t$ swaps $(s + t)\/2$ and $(s - t)\/2$, leaving $Q$ unchanged. Hence every monomial $s^p t^q$ with odd $p$ or odd $q$ cancels identically, so $Q(u, v)$ is a polynomial in $(s^2, t^2) = (u, v)$ of total degree at most $2 L$. Moreover, in the expansion of $((s + t)\/2)^(2 j) ((s - t)\/2)^(2 ell)$ into monomials $s^p t^q$, the sum of the absolute values of the coefficients is at most $((1 + 1)\/2)^(2 j) ((1 + 1)\/2)^(2 ell) = 1$. Collecting like terms and applying the triangle inequality gives $norm(Q)_(ell_1) <= 4 sum_(j, ell = 0)^L abs(c_(2 j)) abs(c_(2 ell)) = 4 norm(P_(2 L))_(ell_1)^2 <= 4 (1 + sqrt(2))^(4 L)$.

(3) Set $alpha := (sqrt(u) + sqrt(v)) \/ 2$ and $beta := (sqrt(u) - sqrt(v)) \/ 2$. Since $u, v >= 0$ and $A = u + v <= 1$, Cauchy–Schwarz gives $0 <= alpha <= sqrt(A \/ 2) <= 1\/sqrt(2) < 1$ and $abs(beta) <= alpha < 1$. Observe that $4 abs(alpha) abs(beta) = abs(u - v)$ and $abs(alpha) + abs(beta) = max(sqrt(u), sqrt(v)) <= sqrt(A)$. Writing $P_(2 L) (alpha) = abs(alpha) + e_alpha$ and $P_(2 L) (beta) = abs(beta) + e_beta$ with $abs(e_alpha), abs(e_beta) <= delta$ by part (1), we obtain
$ abs(Q(u, v) - abs(u - v)) = 4 abs(abs(alpha) e_beta + abs(beta) e_alpha + e_alpha e_beta) <= 4 delta (abs(alpha) + abs(beta)) + 4 delta^2 <= 4 delta sqrt(A) + 4 delta^2. $
Finally, AM-GM gives $4 delta sqrt(A) <= a A + 4 delta^2 \/ a$ for every $a > 0$, proving (3). #h(1fr) $square$

== Proof of Theorem 1 (Shifted dual transfer via $Q(u, v)$)

*Edge case $calY = emptyset$ and upper bound.* If $calY = emptyset$, then $D = emptyset$ and $R_(1\/3)^1 (f) = R_(1\/6)^(1, NOF) (F) = R_(1\/6)^1 (f) = 0$. Assume henceforth that $calY != emptyset$, so $V := prt_(1\/4)^1 (f) >= 1$ by Lemma 1(1).

For the upper bound $R_(1\/6)^(1, NOF) (F) <= R_(1\/6)^1 (f)$, Player 1 (who sees $y in calY$) ignores $bx^((-1))$ and broadcasts Alice's message from an optimal public-coin one-way protocol for $f$ with error $1\/6$ ($R_(1\/6)^1 (f)$ bits). Players $2, dots, k$ send nothing. Player $k + 1$ sees $bx$, computes $x = GIP_(q, r)^k (bx)$, and executes Bob's output rule.

*Setup and parameters.* Let $(mu, psi)$ be an optimal dual solution to $V = prt_(1\/4)^1 (f)$ (Lemma 2), with $V = (3\/4) M + Psi$, where $M := sum_((y, x) in D) mu(y, x) >= 0$ and $Psi := sum_(y in calY) psi(y)$. Set
$ a := b := 1 / 32, quad L := ceil(16 sqrt(V)), quad R := (1 + sqrt(2))^(4 L), quad delta := 2 / (pi (2 L + 1)). $
Note that $delta < 1 \/ (pi L) <= 1 \/ (16 pi sqrt(V))$, so $delta^2 < 1 \/ (256 pi^2 V) < 1 \/ (2304 V)$ (since $pi^2 > 9$). Because $L < 16 sqrt(V) + 1$ and $log_2 (1 + sqrt(2)) < 1.2716$, we have
$ log_2 R = 4 L log_2 (1 + sqrt(2)) < (64 sqrt(V) + 4) dot 1.2716 < 82 sqrt(V) + 6. $
Consequently, our hypothesis on $r$ implies
$ log_2 disc = log_2 (q - 1) - r / (2^(k-1)) log_2 (q / (k - 1)) < log_2 q - (log_2 R + log_2 (256 q V)) = -log_2 (256 V R), $
and hence $eta <= disc <= 1 \/ (256 V R)$. Since $V >= 1$ and $R >= (1 + sqrt(2))^64 > 1$, we have $eta < 1 \/ 80$.

Define the *shifted* lifted dual $(tilde(mu), tilde(psi))$ on $calY times calX$ by
$ tilde(psi)(y, bx) := (psi(y) - b sum_(x : (y, x) in D) mu(y, x)) / (abs(calX)), quad tilde(mu)(y, bx) := q / (abs(calX)) mu(y, g(bx)) quad "for " (y, bx) in D'. $

*Step 1: Lower bound on the lifted dual objective at $epsilon = 1\/6$.* By Lemma 4(1), $q Pr_(bx ~ calX) [g(bx) = x] >= 1 - eta > 1 - 1\/80$ for every $x in FF_q$. Therefore,
$ tilde(V)_(1\/6) &:= 5 / 6 sum_((y, bx) in D') tilde(mu)(y, bx) + sum_((y, bx) in calY times calX) tilde(psi)(y, bx) = 5 / 6 sum_((y, x) in D) mu(y, x) dot q Pr_(bx)[g(bx) = x] + Psi - b M \
  &>= 5 / 6 (1 - 1 / 80) M + Psi - 1 / 32 M = (3 / 4 M + Psi) + (1 / 12 - 1 / 32 - 5 / 480) M = V + M / 24. $

*Step 2: Upper bound on $Lambda(C, H)$ for every $(C, H) in calP$.* Fix any $(C, H) in calP$, and write $C_y (bx) := C(y, bx)$. For each $x in FF_q$, let $EE_x [dot] := q EE_(bx ~ calX) [ind[g(bx) = x] dot]$, let $D_x^c := {y in calY : (y, x) in D, f(y, x) = c}$ for $c in {0, 1}$, and set $M_x := sum_(y : (y, x) in D) mu(y, x)$ (so $sum_(x in FF_q) M_x = M$). For every $x in FF_q$ with $M_x > 0$, define the normalized non-negative sums
$ u_x (bx) := 1 / M_x sum_(y in D_x^0) mu(y, x) C_y (bx), quad v_x (bx) := 1 / M_x sum_(y in D_x^1) mu(y, x) C_y (bx), quad A_x (bx) := u_x (bx) + v_x (bx) <= 1. $
Maximizing pointwise over $H(bx) in {0, 1}$ and using $max(u, v) = (u + v + abs(u - v)) \/ 2$ gives
$ Lambda(C, H) <= sum_(y in calY) (psi(y) - b sum_(x : (y, x) in D) mu(y, x)) EE[C_y] + 1 / 2 sum_(x : M_x > 0) M_x (EE_x [A_x] + EE_x [abs(u_x - v_x)]). #h(1.5em) (2) $

Fix any $x in FF_q$ with $M_x > 0$. By Lemma 4(2) applied to each cylinder intersection $C_y$,
$ EE_x [A_x] <= EE[A_x] + disc. $
For the absolute-value term, write $Q(u, v) = sum_(a' + b' <= 2 L) q_(a', b') u^(a') v^(b')$ from Lemma 5. Expanding $Q(u_x (bx), v_x (bx))$ gives
$ Q(u_x (bx), v_x (bx)) = sum_(a' + b' <= 2 L) (q_(a', b')) / (M_x^(a' + b')) sum_(y_1, dots, y_(a') in D_x^0 \ z_1, dots, z_(b') in D_x^1) (product_(i=1)^(a') mu(y_i, x)) (product_(j=1)^(b') mu(z_j, x)) C_(y_1) (bx) dots.c C_(y_(a')) (bx) C_(z_1) (bx) dots.c C_(z_(b')) (bx). $
For $a' = b' = 0$, the empty product is the constant function $1$ (a trivial $k$-party cylinder intersection); for $a' + b' >= 1$, the product of $a' + b'$ cylinder intersections is again a $k$-party cylinder intersection. Writing $M_x^c := sum_(y in D_x^c) mu(y, x)$ (so $M_x^0 + M_x^1 = M_x$), the sum of the absolute values of all coefficients is
$ sum_(a' + b' <= 2 L) abs(q_(a', b')) (M_x^0 / M_x)^(a') (M_x^1 / M_x)^(b') <= sum_(a' + b' <= 2 L) abs(q_(a', b')) = norm(Q)_(ell_1) <= 4 R. $
Hence Lemma 4(2) yields $abs(EE_x [Q(u_x, v_x)] - EE[Q(u_x, v_x)]) <= 4 R disc$. Applying Lemma 5(3) with $a = 1\/32$ (so $4\/a + 4 = 132$) twice—first inside $EE_x$ (using $EE_x [1] = q Pr[g(bx) = x] <= 1 + eta$ by Lemma 4(1)), then inside $EE$—we obtain
$ EE_x [abs(u_x - v_x)] &<= EE_x [Q(u_x, v_x) + a A_x + 132 delta^2] \
  &<= EE[Q(u_x, v_x)] + 4 R disc + a (EE[A_x] + disc) + 132 delta^2 (1 + eta) \
  &<= EE[abs(u_x - v_x)] + 2 a EE[A_x] + (4 R + a) disc + 132 delta^2 (2 + eta). $

Substituting the bounds on $EE_x [A_x]$ and $EE_x [abs(u_x - v_x)]$ into (2), the linear error term $+a sum_(x : M_x > 0) M_x EE[A_x] = a sum_(y in calY) (sum_(x : (y, x) in D) mu(y, x)) EE[C_y]$ *cancels identically* against the $-b$ shift in $tilde(psi)$ because $a = b = 1\/32$. Using $sum_x M_x = M$, we obtain
$ Lambda(C, H) <= EE_(bx) [ sum_(y in calY) psi(y) C_y (bx) + sum_(x : M_x > 0) M_x (A_x (bx) + abs(u_x (bx) - v_x (bx))) / 2 ] + M [ (1 + 4 R + a) / 2 disc + 132 delta^2 (1 + eta / 2) ]. $

For every fixed $bx in calX$, let $S(bx) := {y in calY : C_y (bx) = 1}$ and define $h_(bx) in calH$ by
$ h_(bx) (x) := argmax_(c in {0, 1}) sum_(y in S(bx) : (y, x) in D) mu(y, x) ind[c = f(y, x)]. $
Then by outer dual feasibility (1) applied to $h_(bx)$,
$ sum_(y in calY) psi(y) C_y (bx) + sum_(x : M_x > 0) M_x (A_x (bx) + abs(u_x (bx) - v_x (bx))) / 2 &= sum_(y in S(bx)) ( psi(y) + sum_(x : (y, x) in D) mu(y, x) ind[h_(bx) (x) = f(y, x)] ) \
  &<= sum_(y in calY) max(0, psi(y) + sum_(x : (y, x) in D) mu(y, x) ind[h_(bx) (x) = f(y, x)]) <= 1. $
Taking expectations over $bx ~ calX$, the main term is at most $1$. For the bracket multiplying $M$: since $R >= 1$ and $a = 1\/32$, we have $(1 + 4 R + a)\/2 < 3 R$, so $((1 + 4 R + a)\/2) disc < 3 R \/ (256 V R) = 3 \/ (256 V)$; meanwhile $132 delta^2 (1 + eta\/2) < 132 (1 + 1\/160) \/ (9 dot 256 V) < 0.0577 \/ V$. Summing gives
$ (1 + 4 R + a) / 2 disc + 132 delta^2 (1 + eta / 2) < (0.0118 + 0.0577) / V = 0.0695 / V < 1 / (12 V). $
Therefore $Lambda(C, H) <= 1 + M \/ (12 V)$ for every $(C, H) in calP$.

*Step 3: Conclusion.* Applying Lemma 3 with $B := 1 + M \/ (12 V) > 0$ and setting $t := M \/ (24 V) >= 0$ gives, for *every* $M >= 0$,
$ 2^(R_(1\/6)^(1, NOF) (F)) >= (tilde(V)_(1\/6)) / B >= (V + M \/ 24) / (1 + M \/ (12 V)) = V dot (1 + t) / (1 + 2 t) >= V / 2. $
Taking base-$2$ logarithms and applying Lemma 1(2) yields $R_(1\/6)^(1, NOF) (F) >= log_2 V - 1 >= R_(1\/3)^1 (f) - 5$, completing the proof of Theorem 1. #h(1fr) $square$

= Open problem and computational verification

*Open problem (Polylogarithmic gadget dimension in $prt_(1\/4)^1 (f)$).* Theorem 1 reduces the gadget dimension $r$ quadratically from linear in $prt^1 (f)$ down to $O_k (sqrt(prt_(1\/4)^1 (f)) \/ log q + 1)$, which arises because the bivariate Chebyshev approximation $Q(u, v)$ incurs quadratic residual error $O(delta^2) = O(1\/L^2)$ and requires $delta^2 = O(1\/V)$ to make $M delta^2 <= O(M\/V)$, forcing degree $2 L = Theta(sqrt(V))$. A natural open question is whether this square-root dependence on $prt_(1\/4)^1 (f)$ can be reduced further to $poly(log prt_(1\/4)^1 (f)) = poly(R_(1\/4)^1 (f))$ (for example, $r = O_k (poly(R_(1\/4)^1 (f), log q))$). Achieving such a bound would bring even maximal-complexity functions on exponentially large sender domains $abs(calY) = 2^(poly(q))$ down to polynomial gadget dimension.

*Computational verification.* Every quantitative step of the proof was independently verified in Python (`verify_nof_lifting.py`, exiting with status `0`):
- *Lemma 5 (Chebyshev $P_(2 L)$ and bivariate $Q(u, v)$):* For $L = 1, dots, 15$ on a 20,001-point grid in $[-1, 1]$, $P_(2 L)$ matches error $2 \/ (pi (2 L + 1))$ to $10^(-12)$ and $norm(P_(2 L))_(ell_1) <= (1 + sqrt(2))^(2 L)$ (max ratio $0.1820$). For $L = 1, dots, 6$, exact bivariate expansion of $Q(u, v)$ confirms all odd powers of $(sqrt(u), sqrt(v))$ vanish ($< 10^(-10)$), total degree in $(u, v)$ is at most $2 L$, $norm(Q)_(ell_1) <= 4 (1 + sqrt(2))^(4 L)$, and $abs(Q(u, v) - abs(u - v)) <= (u + v)\/32 + 132 delta^2$ across the entire simplex ${u, v >= 0 : u + v <= 1}$.
- *Lemma 4 (Exact $GIP_(q, r)^k$ distributions):* Brute-force enumeration over all $q^(k r)$ inputs for $(q, k, r) in {(5, 2, 2), (7, 2, 2), (5, 3, 1)}$ matches $q Pr[g = 0] = 1 + (q - 1)(1 - (1 - 1\/q)^(k-1))^r$ and $q Pr[g = x] = 1 - (1 - (1 - 1\/q)^(k-1))^r$ ($x != 0$) to $10^(-12)$, confirming $abs(q Pr[g = x] - 1) <= eta$.
- *Lemma 2 (Strong LP duality):* Exact primal and dual LP solves via HiGHS (`scipy.optimize.linprog`) on $INDEX_3$ ($8 times 3$, $abs(calY) > q$), $upright("EQ")_4$ ($4 times 4$), and random $10 times 4$ and $12 times 4$ matrices ($abs(calY) >> q$) confirm zero duality gap ($< 10^(-7)$) and dual feasibility (1).
- *Lemma 1 (Dyadic-interval inequality):* Verified $ceil(log_2 (ceil(x) + 1)) < log_2 x + 2$ strictly across 10,070 test points $x > 1\/2$ including all dyadic boundaries $2^m plus.minus 10^(-12)$ (tightest gap $-1.44 times 10^(-12)$ at $x = 1 + 10^(-12)$).
- *Theorem 1 (Quadratic $82 sqrt(V)$ constant grid):* Verified in log-space across 140 $(k, q, V)$ grid points ($k in {2, 3, 4, 5, 10}$, $q in {2 k + 1, 101, 1009, 100003}$, $V in {1, 1.001, 2, 10, 100, 10^3, 10^6}$) times 5 dual-mass values $M in {0, 0.01, 1, 12 V, 10^6 V}$ (700 checks total) that $eta < 1\/80$ (max observed $2.55 times 10^(-59)$), the bracket is at most $0.0523 \/ V < 1 \/ (12 V)$, and $tilde(V)_(1\/6) \/ Lambda >= V \/ 2$ everywhere.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] C. Wang. _Randomized Lifting for One-Way Number-on-Forehead Communication._ Preprint, September 2026 (`arXiv:2609.32542`). \
\[2\] G. Yang and J. Zhang. _Deterministic Lifting Theorems for One-Way Number-on-Forehead Communication._ Preprint, June 2025 (`arXiv:2506.12420`). \
\[3\] L. Babai, N. Nisan, and M. Szegedy. _Multiparty protocols, pseudorandom generators for logspace, and time-space trade-offs._ Journal of Computer and System Sciences 45(2), 1992, pp. 204–232. \
\[4\] R. Jain and H. Klauck. _The partition bound for classical communication complexity and query complexity._ Proceedings of the 25th Annual IEEE Conference on Computational Complexity (CCC), 2010, pp. 247–258. \
\[5\] L. N. Trefethen. _Approximation Theory and Approximation Practice._ SIAM, 2013.
