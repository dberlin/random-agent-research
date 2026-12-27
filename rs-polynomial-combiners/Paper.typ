#let author = "Daniel Berlin"
#let title = "Degree-t Polynomial Combiners for Reed–Solomon Proximity Gaps Down to Minimal Field Size q = n"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#set math.equation(supplement: none)
#let neq(body) = math.equation(block: true, numbering: "(1)", body)
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let FF = $bb(F)$
#let ZZ = $bb(Z)$
#let RS = $upright("RS")$
#let calG = $cal(G)$
#let calL = $cal(L)$
#let Pr = $op("Pr")$
#let deg = $op("deg")$
#let gcd = $op("gcd")$
#let ind = $bold(1)$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Degree-$t$ Polynomial Combiners for Reed–Solomon Proximity Gaps \
    Down to Minimal Field Size $q = n$
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/rs-polynomial-combiners")[github.com/dberlin/random-agent-research/rs-polynomial-combiners]]
]

#v(0.45em)

*Abstract.* Proximity gaps for Reed–Solomon codes are a central tool in algebraic coding theory and interactive oracle proofs of proximity (IOPPs). Classical scalar combiners $f + alpha g$ ($alpha in FF_q$) incur mutual correlated agreement (MCA) error $O(n\/q)$ in the unique-decoding regime \[1\], which becomes trivial at linear field size $q = Theta(n)$. Recently, Chiesa, Weissenberg, Yogev, and Zheng \[2\] introduced *affine combiners* $f(x) + (alpha + beta x) g(x)$, proving MCA up to the Johnson radius $sqrt(rho) n$ with $1$ coordinate of agreement loss and error $O_(rho, eta)(1\/q + n^2\/q^2)$, which attains $O_(rho, eta)(1\/q)$ error for $q >= n^2$ but remains trivial at $q = Theta(n)$.

We study *degree-$t$ polynomial combiners* $h_P (x) := f(x) + P(x) g(x)$ with $P$ drawn uniformly from $FF_q^(<= t)[x]$, over arbitrary finite fields $FF_q$ and arbitrary evaluation domains $D subset.eq FF_q$ of size $n = |D|$. Using a completely elementary, explicit-constant incidence-graph and Johnson-bound proof (requiring no algebraic-geometry or Hensel-lifting machinery), we establish:
(1) *General upper bound (Theorem 1):* For every agreement threshold $A = theta n$ satisfying $theta^2 > sqrt(theta (rho + 2 t\/n)) + (2 t + 2)\/n$, if $(f, g)$ has no MCA of size $A - t$ with $RS[D, d] times RS[D, d - t]$, then $Pr_P [Delta(f + P g, RS[D, d]) <= n - A] <= (theta K \/ gamma) dot max(1\/q, binom(n, t + 1)\/q^(t+1))$, with explicit $K, gamma$ uniformly bounded in $t$ as $t\/n -> 0$. At identical degree and rate parameters, this elementary two-step bound reaches threshold $rho^(1\/3) n$ (compared with the Johnson radius $sqrt(rho) n$ of \[2\] for $t = 1$), strictly beating the unique-decoding radius $((1 + rho)\/2) n$ for all rates $rho < sqrt(5) - 2 approx 0.23607$.
(2) *Polynomial and minimal field-size reduction (Corollaries 1A and 1B):* For every fixed $t >= 1$, the combiner achieves $O_(rho, eta)(1\/q)$ error already at $q >= n^(1 + 1\/t)$. Choosing $t = ceil(2 ln n \/ ln ln n) = O(log n \/ log log n)$ yields $O_(rho, eta)(1\/q) = O_(rho, eta)(1\/n)$ error even at the *minimal possible field size* $q = n$ ($D = FF_q$).
(3) *Matching lower bounds (Theorems 2 and 3):* We prove unconditional lower bounds showing that $t$ coordinates of agreement loss are necessary in the small-field regime $binom(n - A + t, t) >> q^(t-1)$ (which holds for all $t >= 1$ at $q = n$ and for $t = 1$ at all $q$), and that both error terms $1\/q$ and $binom(n - A + t + 1, t + 1)\/q^(t+1)$ are individually unavoidable.

= Introduction, notation, and main results

Let $FF_q$ be an arbitrary finite field and let $D subset.eq FF_q$ be an arbitrary evaluation domain of size $n := |D| >= 2$ (so $q >= n$). For $r in ZZ_(>= 0)$, let $FF_q^(<= r)[x]$ denote the space of univariate polynomials of degree at most $r$, and let
$ RS[D, r] := {(p(x))_(x in D) : p in FF_q^(<= r)[x]} subset.eq FF_q^D $
be the corresponding Reed–Solomon code of length $n$ and dimension $r + 1$. For a word $h : D -> FF_q$, its Hamming distance to $RS[D, d]$ is
$ Delta(h, RS[D, d]) := min_(w in FF_q^(<= d)[x]) |{x in D : h(x) != w(x)}|. $
Given two received words $f, g : D -> FF_q$ and integers $1 <= t <= d < n$, we say that $(f, g)$ has *mutual correlated agreement (MCA) of size $A'$* with $RS[D, d] times RS[D, d - t]$ if there exist polynomials $u in FF_q^(<= d)[x]$ and $v in FF_q^(<= d - t)[x]$ such that
$ |{x in D : f(x) = u(x) "and" g(x) = v(x)}| >= A'. $
For a combiner polynomial $P in FF_q^(<= t)[x]$, define the combined word $h_P (x) := f(x) + P(x) g(x)$ on $D$. Notice that whenever $f in RS[D, d]$ and $g in RS[D, d - t]$, we have $h_P in RS[D, d]$ for every $P in FF_q^(<= t)[x]$.

== Background and exact comparison with prior work

In batch proximity testing and Reed–Solomon IOPPs (such as FRI \[3\]), a verifier combines two words $f, g$ into a single random combination and tests proximity of the combination to $RS[D, d]$. Ben-Sasson, Carmon, Ishai, Kopparty, and Saraf \[1\] proved that *scalar combiners* $f + alpha g$ ($alpha ~ FF_q$) exhibit proximity gaps with correlated agreement up to the Johnson radius $sqrt(rho) n$ ($rho = d\/n$), with error $O(n\/q)$ in the unique-decoding regime $A > ((1 + rho)\/2) n$ and $O(n^2\/q)$ near the Johnson radius; the $Omega(n\/q)$ error is tight for scalar combiners and becomes trivial ($Theta(1)$) at linear field size $q = Theta(n)$.

Recently, Chiesa, Weissenberg, Yogev, and Zheng \[2\] introduced *affine combiners* $f(x) + (alpha + beta x) g(x)$ ($alpha, beta ~ FF_q$, corresponding to $t = 1$). For $d = floor(rho n)$ and agreement threshold $A = ceil((sqrt(rho) + eta) n)$, they proved MCA with $1$ coordinate of agreement loss and error $O_(rho, eta)(1\/q + n^2\/q^2)$. For $q >= n^2$, this gives an $O_(rho, eta)(1\/q)$ error—an asymptotic factor-$n$ improvement over scalar combiners—and they showed that $1$ coordinate of agreement loss is necessary. However, the $n^2\/q^2$ term still requires $q >= n^2$ to reach $O_(rho, eta)(1\/q)$ error and becomes trivial at $q = Theta(n)$.

*Transparent parameter comparison.* Table 1 compares scalar combiners \[1\], affine combiners \[2\], and our degree-$t$ polynomial combiners at identical degree $d = floor(rho n)$, evaluation domain size $n$, and field size $q$. It is important to note the radius–field trade-off: for $t = 1$, Chiesa et al. \[2\] reach the Johnson radius $sqrt(rho) n$, whereas our elementary two-step Johnson-bound proof reaches $rho^(1\/3) n$. Thus our bound is *not* a uniform improvement of the affine decoding radius; rather, it trades the radius from $sqrt(rho) n$ to $rho^(1\/3) n$—which still strictly beats the unique-decoding radius $((1 + rho)\/2) n$ for all rates $rho < sqrt(5) - 2 approx 0.23607$ (including standard IOPP rates $rho = 1\/8, 1\/16, dots$)—in exchange for: (a) a completely elementary, explicit-constant proof; (b) polynomial field-size reduction from $q >= n^2$ to $q >= n^(1 + 1\/t)$ for every fixed $t >= 1$; and (c) $O_(rho, eta)(1\/n)$ error all the way down to the minimal field size $q = n$ ($D = FF_q$) at $t = ceil(2 ln n \/ ln ln n)$.

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (1.50in, 1.05in, 0.85in, 1.48in, 1.62in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Combiner*], [*Agreement $A$*], [*MCA loss*], [*Error bound*], [*Field $q$ for $O_(rho, eta)(1\/q)$ error*],
  [Scalar $f + alpha g$ \[1\]], [$((1+rho)\/2) n$ to $sqrt(rho) n$], [$0$], [$O(n\/q)$ (UD) / $O_(rho, eta)(n^2\/q)$], [Impossible ($Omega(n\/q)$ lower bound)],
  [Affine $f + (alpha + beta x) g$ \[2\]], [$ceil((sqrt(rho) + eta) n)$], [$1$], [$O_(rho, eta)(1\/q + n^2\/q^2)$], [$q >= n^2$ (trivial at $q = Theta(n)$)],
  [Degree-$t$ $f + P g$ (Cor. 1A, fixed $t >= 1$)], [$ceil((rho^(1\/3) + eta) n)$], [$t$], [$O_(rho, eta)(max(1\/q, binom(n, t+1)\/q^(t+1)))$], [$q >= n^(1 + 1\/t)$],
  [Degree-$t$ $f + P g$ (Cor. 1B, $t = ceil((2 ln n)\/(ln ln n))$)], [$ceil((rho^(1\/3) + eta) n)$], [$O((log n)/(log log n))$], [$O_(rho, eta)(1\/q)$], [$q >= n$ (minimal field $q = n$, $D = FF_q$)],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Comparison of univariate Reed–Solomon combiners on $RS[D, d]$ ($|D| = n$, $d = floor(rho n)$). At $t = 1$, \[2\] achieves the tighter Johnson radius $sqrt(rho) n$, whereas Theorem 1 reaches $rho^(1\/3) n$ (strictly beyond unique decoding for all $rho < sqrt(5) - 2 approx 0.23607$) and extends to arbitrary $t >= 1$ down to $q = n$.]
]
]

== Main results

*Theorem 1 (Degree-$t$ Polynomial Combiner Proximity Gap).* _Let $FF_q$ be any finite field, $D subset.eq FF_q$ with $n = |D| >= 2$, $d in {1, dots, n - 1}$ with $rho := d\/n$, $t in {1, dots, d}$, and $A in {d + 2 t + 1, dots, n}$ with $theta := A\/n$. Assume_
#neq($theta^2 > sqrt(theta (rho + (2 t) / n)) + (2 t + 2) / n.$) <eq:gap>
_Define the explicit positive quantities_
$ gamma := (theta^2 - sqrt(theta (rho + 2 t \/ n))) / 2 > (t + 1) / n, quad T_0 := ceil((theta^2 - gamma) n), quad s_0 := T_0 - t, $
_and_
$ K := floor((A (s_0 - (d + 2 t))) / (s_0^2 - A (d + 2 t))) >= 1. $
_Then for every pair of words $f, g : D -> FF_q$: if $(f, g)$ does not have MCA of size $A - t$ with $RS[D, d] times RS[D, d - t]$, then_
#neq($Pr_(P ~ FF_q^(<= t)[x])[Delta(f + P g, RS[D, d]) <= n - A] <= (theta K) / gamma dot max(1 / q, binom(n, t + 1) / q^(t + 1)).$) <eq:main>

Note that solving $rho^(1\/3) = (1 + rho)\/2$ via $u = rho^(1\/3)$ gives $u^3 - 2 u + 1 = (u - 1)(u^2 + u - 1) = 0$, whose unique root in $(0, 1)$ is $u = (sqrt(5) - 1)\/2$. Hence $rho^(1\/3) < (1 + rho)\/2$ holds if and only if $rho < rho^* := u^3 = sqrt(5) - 2 approx 0.23607$, so Theorem 1 operates strictly beyond the unique-decoding radius for all rates $rho < sqrt(5) - 2$.

*Corollary 1A (Fixed Degree $t$: Polynomial Field-Size Reduction).* _Fix $rho in (0, 1)$, $eta > 0$ with $rho^(1\/3) + eta <= 1$, and $t in ZZ_(>= 1)$. There exist $n_0 (rho, eta, t)$ and $C(rho, eta)$ (depending only on $rho$ and $eta$) such that for all $n >= n_0 (rho, eta, t)$, all $q >= n$, all $D subset.eq FF_q$ of size $n$, $d = floor(rho n)$, and $A = ceil((rho^(1\/3) + eta) n)$, the error in (@eq:main) is at most $C(rho, eta) dot max(1\/q, n^(t+1) \/ ((t + 1)! q^(t+1)))$. In particular, whenever $q >= n^(1 + 1\/t)$, the error is at most $C(rho, eta)\/q$._

*Corollary 1B (Minimal Field Size $q = n$).* _Fix $rho in (0, 1)$ and $eta > 0$ with $rho^(1\/3) + eta <= 1$. There exist $n_1 (rho, eta)$ and $C(rho, eta)$ such that for all $n >= n_1 (rho, eta)$, every $q >= n$ (including the minimal field $q = n$ with $D = FF_q$), $d = floor(rho n)$, $A = ceil((rho^(1\/3) + eta) n)$, and $t := ceil(2 ln n \/ ln ln n)$, we have_
$ binom(n, t + 1) / q^(t + 1) <= 1 / (t + 1)! < 1 / n <= 1 / q, $
_and hence the degree-$t$ polynomial combiner achieves MCA with $t = O(log n \/ log log n)$ coordinates of agreement loss and error at most $C(rho, eta)\/q$ (using $(t + 1) log_2 q = O(log^2 n \/ log log n)$ bits of randomness)._

We pair Theorem 1 with two unconditional lower bounds establishing tightness of both the agreement loss and the two error terms.

*Theorem 2 (Necessity of $t$ Coordinates of Agreement Loss in the Small-Field Regime).* _Let $n = |D| <= q$, $1 <= t <= d < A <= n$, and $s_1 := A - t$. Suppose that either (i) $2 s_1 >= n + d - t$, or (ii) $s_1 >= d - t$ and $(q - 1)^(s_1 + 1 - (d - t)) > q^(d - t + 1) binom(n - s_1, s_1 + 1 - (d - t))$. (In particular, for every $rho in (0, 1)$ and $eta > 0$, at least one of (i) or (ii) holds for all sufficiently large $n$ whenever $t = o(n)$ and $A >= (rho^(1\/3) + eta) n$, or more generally whenever $A >= ((rho + 2 t\/n)^(1\/3) + eta) n$.) Then there exist $f, g : D -> FF_q$ with no MCA of size $A - t + 1$ with $RS[D, d] times RS[D, d - t]$ such that_
$ Pr_(P ~ FF_q^(<= t)[x])[Delta(f + P g, RS[D, d]) <= n - A] >= ((q - 1) binom(n - A + t, t)) / q^(t + 1). $

*Remark 1.1 (Scope of Theorem 2 and open problem for large fields).* Comparing Theorem 2's lower bound $((q - 1) binom(n - A + t, t))\/q^(t+1)$ with $1\/q$, we see that it strictly exceeds $O(1\/q)$ whenever $binom(n - A + t, t) >> q^(t-1)$, i.e., in the *small-field regime* (roughly $q << n^(t\/(t-1))$ for $t >= 2$, which always holds for $t = 1$ since $n - A + 1 >> 1$, and holds for every $t >= 1$ in Corollary 1B's minimal-field regime $q = n$ as long as $n - A$ is linear in $n$). In this regime, losing the full $t$ coordinates of agreement is strictly necessary to attain $O(1\/q)$ error. By contrast, when $t >= 2$ and $q >= n^(t\/(t-1))$, the bound of Theorem 2 is $O(1\/q)$, leaving open whether $t - 1$ coordinates of agreement loss suffice for $O(1\/q)$ error in the large-field regime $q >= n^(t\/(t-1))$.

*Theorem 3 (Tightness of Both Error Terms in Theorem 1).* _Let $n = |D| <= q$, $1 <= t <= d$, and $d + 2 <= A <= n$._
1. _*Lower bound $1\/q$:* Taking $f equiv 0$ and $g(x) = x^(d - t + 1)$ on $D$, $(f, g)$ has no MCA of size $A - t$ with $RS[D, d] times RS[D, d - t]$, yet $Pr_P [Delta(f + P g, RS[D, d]) <= n - A] >= 1\/q$._
2. _*Lower bound $binom(n - A + t + 1, t + 1)\/q^(t+1)$:* Let $s_1 := A - t - 1$. Under condition (i) or (ii) of Theorem 2 for this $s_1$, there exist $f, g : D -> FF_q$ with no MCA of size $A - t$ with $RS[D, d] times RS[D, d - t]$ such that_
   $ Pr_(P ~ FF_q^(<= t)[x])[Delta(f + P g, RS[D, d]) <= n - A] >= binom(n - A + t + 1, t + 1) / q^(t + 1). $

*Remark 1.2 (Binomial numerators for fixed vs. growing $t$).* For fixed $t >= 1$ and fixed $theta = A\/n in (0, 1)$, the ratio between Theorem 1's upper-bound numerator $binom(n, t + 1)$ and Theorem 3(2)'s lower-bound numerator $binom(n - A + t + 1, t + 1)$ is asymptotically $(1 - theta)^(-(t + 1)) = O_(theta, t)(1)$, so both terms in Theorem 1 are tight up to a constant factor depending on $(rho, eta, t)$. When $t$ grows with $n$ (as in Corollary 1B), however, $(1 - theta)^(-(t + 1))$ grows exponentially in $t$; we do not claim a constant-factor match between the two binomial terms for growing $t$ (and in Corollary 1B, the $1\/q$ term dominates the upper bound anyway).

= Proof of Theorem 1 and Corollaries 1A and 1B

*Proof of Theorem 1.* We proceed in five self-contained steps.

== Step 1: Parameter verification

By (@eq:gap), $gamma n = ((theta^2 - sqrt(theta (rho + 2 t \/ n))) / 2) n > t + 1$. Since $T_0 = ceil((theta^2 - gamma) n) >= (theta^2 - gamma) n$, we have
$ s_0 = T_0 - t >= (sqrt(theta (rho + 2 t \/ n)) + gamma) n - t > sqrt(A (d + 2 t)) + 1. $
In particular, $s_0^2 > A (d + 2 t)$, and since $A >= d + 2 t + 1$,
$ s_0 > sqrt((d + 2 t + 1)(d + 2 t)) + 1 > d + 2 t + 1, $
so as an integer $s_0 >= d + 2 t + 2 > d + t + 1$. Moreover, because $rho + 2 t\/n = (d + 2 t)\/n < A\/n = theta <= 1$, we have $theta^2 - gamma = (theta^2 + sqrt(theta (rho + 2 t\/n)))\/2 < theta$, so $T_0 <= ceil(theta n) = A$ and hence $s_0 = T_0 - t <= A - t < A$. Since $A > s_0 > d + 2 t$, we obtain
$ A (s_0 - (d + 2 t)) - (s_0^2 - A (d + 2 t)) = s_0 (A - s_0) > 0, $
confirming that $K >= 1$.

== Step 2: Incidence graph $H$ and a high-degree vertex

Let $calG := {P in FF_q^(<= t)[x] : Delta(f + P g, RS[D, d]) <= n - A}$ and $N := |calG|$. If $N = 0$, (@eq:main) is trivial; assume $N >= 1$. For each $P in calG$, fix a codeword $w_P in FF_q^(<= d)[x]$ and an arbitrary subset $S'_P subset.eq {x in D : f(x) + P(x) g(x) = w_P (x)}$ of size *exactly* $A$.

Define an undirected graph $H = (calG, E_H)$ in which ${P, P'} in E_H$ ($P != P'$) if and only if $|S'_P inter S'_(P')| >= T_0$, and set $M_H := |E_H|$. By Cauchy–Schwarz,
$ sum_(P, P' in calG) |S'_P inter S'_(P')| = sum_(x in D) |{P in calG : x in S'_P}|^2 >= 1 / n (sum_(P in calG) |S'_P|)^2 = (N^2 A^2) / n = theta^2 n N^2. $
On the other hand, the $N$ diagonal terms each equal $A$, the $2 M_H$ ordered edge pairs are each at most $A$, and every remaining ordered non-edge pair has intersection at most $T_0 - 1 < (theta^2 - gamma) n$ (strictly, since $T_0 = ceil((theta^2 - gamma) n)$). Therefore,
$ theta^2 n N^2 <= N A + 2 M_H A + N^2 (theta^2 - gamma) n quad ==> quad 2 M_H >= (gamma n) / A N^2 - N = gamma / theta N^2 - N. $
The average degree in $H$ is thus at least $(gamma\/theta) N - 1$, so there exists $P^* in calG$ with
$ deg_H (P^*) >= gamma / theta N - 1. $
If $deg_H (P^*) = 0$, then $N <= theta\/gamma <= (theta K \/ gamma) q^t$ (as $K >= 1$ and $q^t >= 1$), giving $N\/q^(t+1) <= (theta K)\/(gamma q)$ and establishing (@eq:main). Assume henceforth that $deg_H (P^*) >= 1$.

== Step 3: Canonical rational-pair labels

Call a triple $tau = (U, W, Delta) in FF_q [x]^3$ *canonical* if:
- $Delta$ is monic with $0 <= deg(Delta) <= t$,
- $deg(W) <= d$ and $gcd(W, Delta) = 1$,
- $deg(U) <= d + t$.

(Note that if $W equiv 0$, then $gcd(0, Delta) = 1$ forces $Delta equiv 1$ since $Delta$ is monic.) For any canonical $tau = (U, W, Delta)$, define its agreement set with $(f, g)$ by
$ E(tau) := {x in D : Delta(x) != 0, space Delta(x) f(x) = U(x), space Delta(x) g(x) = W(x)}. $

*Claim 2.1 (Pairwise intersection of distinct canonical labels).* _If $tau_1 = (U_1, W_1, Delta_1)$ and $tau_2 = (U_2, W_2, Delta_2)$ are distinct canonical triples, then $|E(tau_1) inter E(tau_2)| <= d + 2 t$._

*Proof.* Suppose for contradiction that $|E(tau_1) inter E(tau_2)| >= d + 2 t + 1$. For every $x in E(tau_1) inter E(tau_2)$, multiplying $Delta_1 (x) g(x) = W_1 (x)$ by $Delta_2 (x)$ and subtracting $Delta_1 (x) (Delta_2 (x) g(x) - W_2 (x)) = 0$ yields $W_1 (x) Delta_2 (x) - W_2 (x) Delta_1 (x) = 0$; similarly, $U_1 (x) Delta_2 (x) - U_2 (x) Delta_1 (x) = 0$. Since $deg(W_1 Delta_2 - W_2 Delta_1) <= d + t < d + 2 t + 1$, we obtain the polynomial identity $W_1 Delta_2 equiv W_2 Delta_1$. Because $gcd(W_1, Delta_1) = gcd(W_2, Delta_2) = 1$ and $Delta_1, Delta_2$ are monic, unique factorization in $FF_q [x]$ forces $Delta_1 equiv Delta_2$ and $W_1 equiv W_2$. Likewise, $deg(U_1 Delta_2 - U_2 Delta_1) <= d + 2 t < d + 2 t + 1$ forces $U_1 Delta_2 equiv U_2 Delta_1$, and since $Delta_1 = Delta_2 != 0$, we conclude $U_1 equiv U_2$, contradicting $tau_1 != tau_2$. #h(1fr) $square$

*Claim 2.2 (Edge labeling).* _For every edge ${P, P'} in E_H$, there exists a canonical triple $tau = tau_(P, P')$ such that_
$ (S'_P inter S'_(P')) without Z(P - P') subset.eq E(tau), $
_where $Z(P - P') := {x in D : P(x) = P'(x)}$ has size at most $t$. Consequently, $|S'_P inter E(tau)| >= s_0$ and $|S'_(P') inter E(tau)| >= s_0$._

*Proof.* Since $P != P'$, $P - P'$ is a nonzero polynomial of degree at most $t$. Let $D_0 := gcd(P - P', w_P - w_(P'))$ (monic), write $P - P' = c D_0 Delta$ with $c in FF_q^*$ and $Delta$ monic, and write $w_P - w_(P') = c D_0 W$. Then $gcd(W, Delta) = 1$, $deg(Delta) <= deg(P - P') <= t$, and $deg(W) <= deg(w_P - w_(P')) <= d$. (If $w_P equiv w_(P')$, then $D_0 = c^(-1)(P - P')$, $Delta equiv 1$, and $W equiv 0$.) Set $U := Delta w_P - P W$. Then $deg(U) <= max(deg(Delta) + d, t + deg(W)) <= d + t$, so $tau = (U, W, Delta)$ is canonical. Moreover,
$ Delta w_(P') - P' W = Delta (w_P - c D_0 W) - (P - c D_0 Delta) W = U, $
so $tau$ is symmetric in $P$ and $P'$. For every $x in (S'_P inter S'_(P')) without Z(P - P')$, we have $Delta(x) != 0$ (since $Delta mid(|) (P - P')$), $(P(x) - P'(x)) g(x) = w_P (x) - w_(P')(x)$ gives $Delta(x) g(x) = W(x)$, and $f(x) = w_P (x) - P(x) g(x)$ gives $Delta(x) f(x) = Delta(x) w_P (x) - P(x) W(x) = U(x)$. Thus $x in E(tau)$. Because $|Z(P - P')| <= deg(P - P') <= t$, we obtain $|S'_P inter E(tau)| >= |S'_P inter S'_(P')| - t >= T_0 - t = s_0$, and similarly for $P'$. #h(1fr) $square$

== Step 4: Bounding incident labels via the Johnson bound

Let $calL := {tau_(P^*, P') : P' in N_H (P^*)}$ be the set of distinct canonical labels on edges incident to $P^*$, and write $k := |calL| >= 1$. For each $tau in calL$, Claim 2.2 gives $|S'_(P^*) inter E(tau)| >= s_0$; pick an arbitrary subset $B_tau subset.eq S'_(P^*) inter E(tau)$ of size *exactly* $s_0$. Since $|S'_(P^*)| = A$ and $|B_(tau_1) inter B_(tau_2)| <= |E(tau_1) inter E(tau_2)| <= d + 2 t$ for $tau_1 != tau_2$ (Claim 2.1), applying Cauchy–Schwarz over $S'_(P^*)$ (the classical Johnson bound \[5\]) yields
$ (k s_0)^2 / A <= sum_(x in S'_(P^*)) (sum_(tau in calL) ind_(B_tau)(x))^2 = k s_0 + sum_(tau_1 != tau_2) |B_(tau_1) inter B_(tau_2)| <= k s_0 + k (k - 1)(d + 2 t). $
Dividing by $k$ and rearranging (using $s_0^2 > A (d + 2 t)$ from Step 1) gives
$ k <= (A (s_0 - (d + 2 t))) / (s_0^2 - A (d + 2 t)) quad ==> quad k <= K. $

By the pigeonhole principle, some label $tau^* in calL$ appears on at least $deg_H (P^*)\/k >= deg_H (P^*)\/K$ neighbors of $P^*$. Defining $calG(tau) := {P in calG : |S'_P inter E(tau)| >= s_0}$ for any canonical $tau$, both $P^*$ (which is not in $N_H (P^*)$) and all these neighbors belong to $calG(tau^*)$ by Claim 2.2. Using $K >= 1$,
#neq($|calG(tau^*)| >= 1 + (deg_H (P^*)) / K >= 1 + ((gamma \/ theta) N - 1) / K = gamma / (theta K) N + (1 - 1 / K) >= gamma / (theta K) N.$) <eq:pigeon>

== Step 5: Bounding $|calG(tau)|$ for every canonical triple

Fix any canonical $tau = (U, W, Delta)$. For every $P in calG(tau)$ and every $x in S'_P inter E(tau)$,
$ Delta(x) w_P (x) = Delta(x) f(x) + P(x) Delta(x) g(x) = U(x) + P(x) W(x). $
Both sides are polynomials of degree at most $d + t$, and they agree on $|S'_P inter E(tau)| >= s_0 >= d + 2 t + 2 > d + t$ points; hence we have the *formal polynomial identity*
#neq($Delta(x) w_P (x) equiv U(x) + P(x) W(x) quad forall P in calG(tau).$) <eq:formal>

We partition into three exhaustive cases for $tau = (U, W, Delta)$:

- *Case 1 ($deg(Delta) = r >= 1$):* If $calG(tau) = emptyset$, the bound $|calG(tau)| <= q^t$ is trivial; otherwise fix $P_0 in calG(tau)$. For every $P in calG(tau)$, subtracting (@eq:formal) for $P_0$ from (@eq:formal) for $P$ gives
  $ Delta(x) (w_P (x) - w_(P_0)(x)) equiv (P(x) - P_0 (x)) W(x). $
  Because $gcd(W, Delta) = 1$, we must have $Delta(x) mid(|) (P(x) - P_0 (x))$. Since $deg(P - P_0) <= t$ and $deg(Delta) = r >= 1$, the set of such $P$ lies in an affine subspace of $FF_q^(<= t)[x]$ of dimension $t + 1 - r$, so $|calG(tau)| <= q^(t + 1 - r) <= q^t$.

- *Case 2 ($Delta equiv 1$, and either $deg(W) > d - t$ or $deg(U) > d$):* Identity (@eq:formal) reads $w_P equiv U + P W$.
  - *Subcase 2a ($deg(W) = d - t + r$ with $1 <= r <= t$):* If $deg(U) > d + r$, then since $deg(P W) <= t + (d - t + r) = d + r < deg(U)$, we have $deg(U + P W) = deg(U) > d$ for every $P in FF_q^(<= t)[x]$, so $|calG(tau)| = 0 <= q^(t + 1 - r)$. Otherwise $deg(U) <= d + r$: writing $P(x) = sum_(j=0)^t alpha_j x^j$, the requirement $deg(U + P W) <= d$ forces the coefficients of $x^(d+r), x^(d+r-1), dots, x^(d+1)$ in $U + P W$ to vanish. Because the leading coefficient of $W$ is nonzero, these $r$ linear equations sequentially and uniquely determine $alpha_t, alpha_(t-1), dots, alpha_(t - r + 1)$ (note $t - r + 1 >= 1$). Hence $|calG(tau)| <= q^(t + 1 - r) <= q^t$.
  - *Subcase 2b ($deg(W) <= d - t$ and $deg(U) > d$):* Then $deg(P W) <= d < deg(U)$, so $deg(U + P W) = deg(U) > d$ for all $P$, giving $|calG(tau)| = 0$.

- *Case 3 ($Delta equiv 1$, $deg(W) <= d - t$, and $deg(U) <= d$):* Then $(U, W) in RS[D, d] times RS[D, d - t]$. By hypothesis, $(f, g)$ has no MCA of size $A - t$, so $|E(tau)| <= A - t - 1$. For every $P in calG(tau)$, (@eq:formal) gives $w_P equiv U + P W$, so for every $x in S'_P without E(tau)$,
  $ (f(x) - U(x)) + P(x) (g(x) - W(x)) = 0. $
  Since $x in.not E(tau)$, we have $(f(x), g(x)) != (U(x), W(x))$. Hence $g(x) - W(x) != 0$ (otherwise $f(x) - U(x) = 0$, a contradiction), which uniquely determines $P(x) = -(f(x) - U(x))\/(g(x) - W(x))$. Because $|S'_P without E(tau)| >= A - (A - t - 1) = t + 1$, each $P in calG(tau)$ agrees with this fixed map on at least one $(t + 1)$-subset $J subset.eq D without E(tau)$. By Lagrange interpolation, each $(t + 1)$-subset $J$ determines at most one $P in FF_q^(<= t)[x]$. Therefore,
  $ |calG(tau)| <= binom(|D without E(tau)|, t + 1) <= binom(n, t + 1). $

Combining all three cases, $|calG(tau^*)| <= max(q^t, binom(n, t + 1))$. Substituting into (@eq:pigeon) and dividing by $q^(t+1)$ yields (@eq:main). #h(1fr) $square$

== Proof of Corollaries 1A and 1B

*Proof.* Fix $rho in (0, 1)$ and $eta > 0$ with $rho^(1\/3) + eta <= 1$. Set $d = floor(rho n)$ (so $rho_n := d\/n <= rho$) and $A = ceil((rho^(1\/3) + eta) n)$ (so $theta_n := A\/n >= rho^(1\/3) + eta$). Since $theta_n^2 - sqrt(theta_n rho) = sqrt(theta_n)(theta_n^(3\/2) - sqrt(rho)) >= (rho^(1\/3) + eta)^(1\/2) ((rho^(1\/3) + eta)^(3\/2) - rho^(1\/2)) > 0$, whenever $t\/n -> 0$ we have for all sufficiently large $n$:
- $gamma >= c_1 (rho, eta) > (t + 1)\/n$ (so (@eq:gap) holds),
- $s_0\/n = (theta_n^2 + sqrt(theta_n (rho_n + 2 t\/n)))\/2 + O(t\/n)$ satisfies $(s_0\/n)^2 - theta_n (rho_n + 2 t\/n) >= c_2 (rho, eta) > 0$,
- $K <= theta_n^2 \/ ((s_0\/n)^2 - theta_n (rho_n + 2 t\/n)) <= c_3 (rho, eta)$,

whence $(theta_n K)\/gamma <= C(rho, eta)$ for a constant $C(rho, eta)$ depending only on $(rho, eta)$.

For *Corollary 1A* (fixed $t >= 1$), we have $binom(n, t + 1)\/q^(t+1) <= n^(t+1)\/((t + 1)! q^(t+1)) <= 1\/q$ whenever $q >= n^(1 + 1\/t)$.

For *Corollary 1B*, set $t := ceil(2 ln n \/ ln ln n)$ (so $t\/n -> 0$). Write $u := ln n > 1$ for $n >= 3$. The function $u |-> (2 u\/ln u)\/sqrt(u) = 2 sqrt(u)\/ln u$ achieves its global minimum on $(1, infinity)$ at $u = e^2$, where its value is $e$. Hence for every integer $n >= 3$,
$ t + 1 >= (2 u) / (ln u) + 1 > e sqrt(u) quad ==> quad ln((t + 1) / e) > 1 / 2 ln ln n. $
Since $t + 1 > 2 ln n \/ ln ln n$, it follows that $(t + 1) ln((t + 1)\/e) > ln n$, so by Stirling's inequality $(t + 1)! > ((t + 1)\/e)^(t+1) > n$. Therefore, for every $q >= n >= n_1 (rho, eta)$,
$ binom(n, t + 1) / q^(t + 1) <= n^(t + 1) / ((t + 1)! q^(t + 1)) <= 1 / (t + 1)! < 1 / n <= 1 / q, $
and (@eq:main) gives error at most $C(rho, eta)\/q$. #h(1fr) $square$

= Unconditional lower bounds: Proofs of Theorems 2 and 3

Both lower bounds rely on a single elementary existence lemma constructing a word $g$ that vanishes on a prescribed set $S$ yet has no larger agreement with $RS[D, d - t]$.

*Lemma 3.1 (Existence of $g$ with controlled agreement).* _Let $n = |D| <= q$, $1 <= t <= d$, and $S subset.eq D$ of size $s_1 in {d - t, dots, n - 1}$. Suppose that either:_
- _(i) $2 s_1 >= n + d - t$, or_
- _(ii) $(q - 1)^(s_1 + 1 - (d - t)) > q^(d - t + 1) binom(n - s_1, s_1 + 1 - (d - t))$._

_Then there exists $r in (FF_q^*)^(D without S)$ such that the word $g : D -> FF_q$ defined by $g(x) = 0$ on $S$ and $g(x) = r_x$ on $D without S$ agrees with every $v in FF_q^(<= d - t)[x]$ on at most $s_1$ points of $D$. Moreover, for every $rho in (0, 1)$ and $eta > 0$, at least one of (i) or (ii) holds for all sufficiently large $n$ (with $d = floor(rho n)$) whenever $t = o(n)$ and $s_1 >= (rho^(1\/3) + eta) n - t - 1$, or more generally whenever $s_1 >= ((rho + 2 t\/n)^(1\/3) + eta) n - t - 1$._

*Proof.* The zero polynomial $v equiv 0$ agrees with $g$ on $S$ alone, which has size $s_1$. Any nonzero $v in FF_q^(<= d - t)[x]$ vanishes on at most $d - t$ points of $S$; thus, to agree with $g$ on at least $s_1 + 1$ points of $D$, $v$ must agree with $r$ on at least $k := (s_1 + 1) - (d - t) >= 1$ points of $D without S$.

- *Under (i):* We have $k = s_1 + 1 - (d - t) > n - s_1 = |D without S|$, so no nonzero $v$ can agree with $g$ on $s_1 + 1$ points for *any* choice of $r : D without S -> FF_q^*$ (for instance, $r_x equiv 1$ works deterministically).
- *Under (ii):* Sample $r : D without S -> FF_q^*$ uniformly at random. For any fixed nonzero $v in FF_q^(<= d - t)[x]$ and any $x in D without S$, $Pr[r_x = v(x)] in {0, 1\/(q - 1)}$ (it is $0$ if $v(x) = 0$ and $1\/(q - 1)$ otherwise). By a union bound over all $q^(d - t + 1) - 1$ nonzero polynomials $v$ and all $k$-subsets of $D without S$, the probability that some nonzero $v$ agrees with $r$ on at least $k$ points of $D without S$ is at most
  $ (q^(d - t + 1) - 1) binom(n - s_1, k) (q - 1)^(-k) < 1, $
  so a valid $r : D without S -> FF_q^*$ exists.

For the asymptotic remark, write $tau := t\/n$. Notice that condition (i) holds whenever $s_1\/n >= (1 + rho - tau)\/2$, while condition (ii) holds for large $n$ (since $q >= n$) whenever $k\/n - (d - t)\/n = s_1\/n - 2(rho - tau) + O(1\/n)$ is bounded below by a positive constant, because then $(q - 1)^k \/ q^(d - t + 1) >= (n - 1)^k \/ n^(d - t + 1) = n^(Omega(n)) >> 2^n >= binom(n - s_1, k)$. In terms of $theta := (s_1 + t)\/n$, condition (i) requires $theta >= (1 + rho + tau)\/2$ and condition (ii) requires $theta > 2 rho - tau$. When $tau = o(1)$, $min((1 + rho)\/2, 2 rho) < rho^(1\/3)$ for all $rho in (0, 1)$ (for $rho <= 1\/3$, $2 rho <= 2\/3 < rho^(1\/3)$ since $8 rho^3 < rho$ for $rho < 1\/(2 sqrt(2)) approx 0.3535$; for $rho > 1\/3$, $(1 + rho)\/2 < rho^(1\/3)$ since $u^3 - 2 u + 1 = (u - 1)(u^2 + u - 1) < 0$ for $u = rho^(1\/3) in ((sqrt(5) - 1)\/2, 1)$ and $3^(-1\/3) approx 0.6934 > 0.6180$). More generally, for all $rho > 0$ and $tau >= 0$ with $rho + 2 tau < 1$, we have $min((1 + rho + tau)\/2, 2 rho - tau) < (rho + 2 tau)^(1\/3)$: if $2 rho - tau <= (1 + rho + tau)\/2$, then $2 rho - tau <= rho + 1\/3$ and $rho - 2 tau <= 1\/3$; checking the two cases $rho + 2 tau <= 1\/3$ (where $2 rho - tau <= 2(rho + 2 tau) < (rho + 2 tau)^(1\/3)$) and $rho + 2 tau > 1\/3$ (where setting $v := (rho + 2 tau)^(1\/3) > 3^(-1\/3)$ gives $(1 + rho + tau)\/2 <= (1 + v^3)\/2 < v$) establishes the inequality everywhere. #h(1fr) $square$

== Proof of Theorem 2

Set $s_1 := A - t$, choose an arbitrary $S subset.eq D$ of size $s_1$, set $f equiv 0$ on $D$, and let $g : D -> FF_q$ be given by Lemma 3.1. Since $g$ agrees with every $v in FF_q^(<= d - t)[x]$ on at most $s_1 = A - t$ points, $(f, g)$ has no MCA of size $A - t + 1$ with $RS[D, d] times RS[D, d - t]$.

Now, for every $t$-subset ${x_1, dots, x_t} subset.eq D without S$ and every nonzero scalar $c in FF_q^*$, consider the degree-$t$ polynomial
$ P(x) := c product_(i=1)^t (x - x_i) in FF_q^(<= t)[x]. $
Then $f + P g = P g$ vanishes on $S union {x_1, dots, x_t}$, which has size $s_1 + t = A$, so $Delta(f + P g, RS[D, d]) <= n - A$ (comparing with the zero codeword). By unique factorization in $FF_q [x]$, all $(q - 1) binom(n - A + t, t)$ such polynomials $P$ are pairwise distinct, yielding
$ Pr_(P ~ FF_q^(<= t)[x])[Delta(f + P g, RS[D, d]) <= n - A] >= ((q - 1) binom(n - A + t, t)) / q^(t + 1), $
which completes the proof of Theorem 2. #h(1fr) $square$

== Proof of Theorem 3

*Part 1 (Lower bound $1\/q$).* Set $f equiv 0$ and $g(x) = x^(d - t + 1)$ on $D$. Any $v in FF_q^(<= d - t)[x]$ satisfies $deg(x^(d - t + 1) - v(x)) = d - t + 1$, so $v$ agrees with $g$ on at most $d - t + 1 < A - t$ points (since $A >= d + 2$). Hence $(f, g)$ has no MCA of size $A - t$ with $RS[D, d] times RS[D, d - t]$. On the other hand, whenever the leading coefficient $alpha_t$ of $P(x) = sum_(j=0)^t alpha_j x^j$ is zero (probability $1\/q$), we have $deg(P g) <= (t - 1) + (d - t + 1) = d$, so $f + P g in RS[D, d]$ has agreement $n >= A$.

*Part 2 (Lower bound $binom(n - A + t + 1, t + 1)\/q^(t+1)$).* Set $s_1 := A - t - 1$, pick $S subset.eq D$ of size $s_1$, and let $g$ be given by Lemma 3.1 (so $g(x) = 0$ on $S$ and $g(x) = r_x in FF_q^*$ on $D without S$). Define $f : D -> FF_q$ by $f(x) = 0$ on $S$ and $f(x) = -x^(t+1) r_x$ on $D without S$. Since $g$ agrees with every $v in FF_q^(<= d - t)[x]$ on at most $s_1 = A - t - 1$ points, $(f, g)$ has no MCA of size $A - t$ with $RS[D, d] times RS[D, d - t]$.

For each $(t + 1)$-subset $J subset.eq D without S$, let $P_J in FF_q^(<= t)[x]$ be the unique Lagrange interpolant satisfying $P_J (x) = x^(t+1)$ for all $x in J$. Then $x^(t+1) - P_J (x)$ is monic of degree $t + 1$ with root set *exactly* $J$, so all $binom(n - A + t + 1, t + 1)$ polynomials $P_J$ are pairwise distinct. Moreover, for each $J$, the combined word $f(x) + P_J (x) g(x)$ equals $0$ on $S$ and equals $r_x (P_J (x) - x^(t+1)) = 0$ on $J$, so it agrees with the zero codeword on $S union J$ of size $(A - t - 1) + (t + 1) = A$. Dividing by $|FF_q^(<= t)[x]| = q^(t+1)$ gives the claimed lower bound. #h(1fr) $square$

= Computational verification

The accompanying script `verify_rs_combiners.py` independently verifies all algebraic lemmas, lower-bound constructions, and numerical inequalities:
- *Step 5 Cases 1 and 2:* Exhaustive enumeration over all $11^4 = 14,641$ polynomials in $FF_(11)^(<= 3)[x]$ across $30$ random trials of Case 1 ($r in {1, 2, 3}$, $gcd(W, Delta) = 1$, testing both empty and nonempty $calG(tau)$), $30$ trials of Case 2a (including $deg(U) > d + r$ where $|calG(tau)| = 0$), and $5$ trials of Case 2b confirmed $|calG(tau)| <= q^(t+1-r) <= q^t$ in every trial with zero failures.
- *Theorem 2 and Theorem 3(2) lower bounds:* Exhaustive enumeration over both $FF_q^(<= d - t)[x]$ (confirming no MCA above $s_1$) and $FF_q^(<= t)[x]$ confirmed Theorem 2 for $(q, n, d, t, A) in {(11, 10, 3, 2, 8), (13, 12, 4, 2, 9), (13, 12, 5, 3, 9)}$ (counts $61 >= 60$, $121 >= 120$, $241 >= 240$, where the extra $+1$ is $P equiv 0$) and exact equality in Theorem 3(2) for $(11, 10, 3, 1, 8)$, $(11, 10, 4, 2, 9)$, and $(13, 12, 4, 2, 10)$ (counts $6 = binom(4, 2)$, $4 = binom(4, 3)$, $10 = binom(5, 3)$).
- *Corollary 1B, crossover, and explicit constants:* Verified $binom(n, t+1)\/n^(t+1) < 1\/(t+1)! < 1\/n$ for $n in {10^2, 10^3, 10^4, 10^5, 10^6\}$ ($t in {7, 8, 9, 10, 11}$), the Stirling bound $ln((t+1)\/e) > (1\/2) ln ln n$ for all integers $n in [3, 5000]$, the exact crossover $rho^* = sqrt(5) - 2 approx 0.23606798$, and explicit Theorem 1 constants (e.g., at $rho = 1\/8$, $theta = 0.55 < (1 + rho)\/2 = 0.5625$, $n = 10^4$, $t = 9$: $gamma approx 0.0192$, $K = 8$, $(theta K)\/gamma approx 229.07$).

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, and S. Saraf. _Proximity gaps for Reed–Solomon codes._ Journal of the ACM 70(5), 2023, Article 31 (preliminary version in FOCS 2020). \
\[2\] A. Chiesa, G. Weissenberg, E. Yogev, and K. Z. Zheng. _Affine combiners for Reed–Solomon proximity gaps._ Preprint, November 2026 (`arXiv:2611.15128`). \
\[3\] E. Ben-Sasson, I. Bentov, Y. Horesh, and M. Riabzev. _Fast Reed–Solomon interactive oracle proofs of proximity._ Proceedings of ICALP 2018, LIPIcs 107, pp. 14:1–14:17. \
\[4\] V. Guruswami and M. Sudan. _Improved decoding of Reed–Solomon and algebraic-geometry codes._ IEEE Transactions on Information Theory 45(6), 1999, pp. 1757–1767. \
\[5\] S. M. Johnson. _A new upper bound for error-correcting codes._ IRE Transactions on Information Theory 8(3), 1962, pp. 203–207. \
\[6\] M. Sudan. _Decoding of Reed Solomon codes beyond the error-correction bound._ Journal of Complexity 13(1), 1997, pp. 180–193.
