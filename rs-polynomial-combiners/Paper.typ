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

We study *degree-$t$ polynomial combiners* $h_P (x) := f(x) + P(x) g(x)$ with $P$ drawn uniformly from $FF_q^(<= t)[x]$, over arbitrary finite fields $FF_q$ and arbitrary evaluation domains $D subset.eq FF_q$ of size $n = |D|$. Using a completely elementary, explicit-constant incidence-graph and Johnson-bound proof (requiring no algebraic-geometry or Hensel-lifting machinery), we establish a complete, matching $(ell, q)$ trade-off across all agreement losses $ell in {0, 1, dots, t}$:
(1) *General $(ell, q)$ upper bound (Theorem 1):* For every agreement threshold $A = theta n$ satisfying $theta^2 > sqrt(theta (rho + t\/n)) + (2 t + 2)\/n$ and every integer $ell in {0, 1, dots, t}$, if $(f, g)$ has no MCA of size $A - ell$ with $RS[D, d] times RS[D, d - t]$, then $Pr_P [Delta(f + P g, RS[D, d]) <= n - A] <= (theta K \/ gamma) dot max(1\/q, binom(n - A + ell + 1, ell + 1)\/q^(ell + 1))$, with explicit $K, gamma$ uniformly bounded in $t$ as $t\/n -> 0$. At identical degree and rate parameters, this elementary two-step bound reaches threshold $rho^(1\/3) n$ (compared with the Johnson radius $sqrt(rho) n$ of \[2\] for $t = 1$), strictly beating the unique-decoding radius $((1 + rho)\/2) n$ for all rates $rho < sqrt(5) - 2 approx 0.23607$.
(2) *Polynomial and minimal field-size reduction (Corollaries 1A and 1B):* For any fixed $1 <= ell <= t$, the combiner achieves $O_(rho, eta)(1\/q)$ error with $ell$ coordinates of agreement loss whenever $q >= n^(1 + 1\/ell)$ (improving $q >= n^2$ to $q >= n^(1 + 1\/t)$ at $ell = t$, and achieving $O_(rho, eta)(1\/q)$ with loss $t - 1$ at $q >= n^(t\/(t-1))$ for $t >= 2$). Choosing $ell = t = ceil(2 ln n \/ ln ln n) = O(log n \/ log log n)$ yields $O_(rho, eta)(1\/q) = O_(rho, eta)(1\/n)$ error even at the *minimal possible field size* $q = n$ ($D = FF_q$).
(3) *Unified deterministic matching lower bounds (Theorem 2):* For every $0 <= ell <= t$, every $q >= n$, and every $d + 2 <= A <= n$ (with no auxiliary hypotheses), explicit deterministic word pairs $(f, g)$ with no $(A - ell)$-MCA achieve proximity probability at least $1\/q$ and at least $theta dot binom(n - A + ell + 1, ell + 1)\/q^(ell + 1)$ (and $binom(n - A + t + 1, t + 1)\/q^(t + 1)$ at $ell = t$), matching Theorem 1's two error terms up to an $O_(rho, eta)(1)$ factor uniformly in all $(t, ell, q)$—including growing $t$.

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

*Transparent parameter comparison.* Table 1 compares scalar combiners \[1\], affine combiners \[2\], and our degree-$t$ polynomial combiners at identical degree $d = floor(rho n)$, evaluation domain size $n$, and field size $q$. It is important to note the radius–field trade-off: for $t = 1$, Chiesa et al. \[2\] reach the Johnson radius $sqrt(rho) n$, whereas our elementary two-step Johnson-bound proof reaches $rho^(1\/3) n$. Thus our bound is *not* a uniform improvement of the affine decoding radius; rather, it trades the radius from $sqrt(rho) n$ to $rho^(1\/3) n$—which still strictly beats the unique-decoding radius $((1 + rho)\/2) n$ for all rates $rho < sqrt(5) - 2 approx 0.23607$ (including standard IOPP rates $rho = 1\/8, 1\/16, dots$)—in exchange for: (a) a completely elementary, explicit-constant proof; (b) the full $(ell, q)$ trade-off reducing the field-size threshold from $q >= n^2$ to $q >= n^(1 + 1\/ell)$ for any $1 <= ell <= t$; and (c) $O_(rho, eta)(1\/n)$ error all the way down to the minimal field size $q = n$ ($D = FF_q$) at $ell = t = ceil(2 ln n \/ ln ln n)$.

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (1.42in, 0.96in, 0.78in, 1.82in, 1.52in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Combiner*], [*Agreement $A$*], [*MCA loss*], [*Error bound*], [*Field $q$ for $O_(rho, eta)(1\/q)$ error*],
  [Scalar $f + alpha g$ \[1\]], [$((1+rho)\/2) n$ to $sqrt(rho) n$], [$0$], [$O(n\/q)$ (UD) / $O_(rho, eta)(n^2\/q)$], [Impossible ($Omega(n\/q)$ lower bound)],
  [Affine $f + (alpha + beta x) g$ \[2\]], [$ceil((sqrt(rho) + eta) n)$], [$1$], [$O_(rho, eta)(1\/q + n^2\/q^2)$], [$q >= n^2$ (trivial at $q = Theta(n)$)],
  [Degree-$t$ $f + P g$ (Cor. 1A, $1 <= ell <= t$)], [$ceil((rho^(1\/3) + eta) n)$], [$ell$], [$O_(rho, eta)(max(1\/q, binom(n - A + ell + 1, ell + 1)\/q^(ell + 1)))$], [$q >= n^(1 + 1\/ell)$],
  [Degree-$t$ $f + P g$ (Cor. 1B, $ell = t = ceil((2 ln n)\/(ln ln n))$)], [$ceil((rho^(1\/3) + eta) n)$], [$O((log n)/(log log n))$], [$O_(rho, eta)(1\/q)$], [$q >= n$ (minimal field $q = n$, $D = FF_q$)],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Comparison of univariate Reed–Solomon combiners on $RS[D, d]$ ($|D| = n$, $d = floor(rho n)$). At $t = 1$, \[2\] achieves the tighter Johnson radius $sqrt(rho) n$, whereas Theorem 1 reaches $rho^(1\/3) n$ (strictly beyond unique decoding for all $rho < sqrt(5) - 2 approx 0.23607$) and extends to arbitrary $t >= 1$ and $ell in {0, dots, t}$ down to $q = n$.]
]
]

== Main results

*Theorem 1 (Degree-$t$ Polynomial Combiner Proximity Gap: Full $(ell, q)$ Trade-Off).* _Let $FF_q$ be any finite field, $D subset.eq FF_q$ with $n = |D| >= 2$, $d in {1, dots, n - 1}$ with $rho := d\/n$, $t in {1, dots, d}$, $ell in {0, 1, dots, t}$, and $A in {d + t + 1, dots, n}$ with $theta := A\/n$. Assume_
#neq($theta^2 > sqrt(theta (rho + t / n)) + (2 t + 2) / n.$) <eq:gap>
_Define the explicit positive quantities_
$ gamma := (theta^2 - sqrt(theta (rho + t \/ n))) / 2 > (t + 1) / n, quad T_0 := ceil((theta^2 - gamma) n), quad s_0 := T_0 - t, $
_and_
$ K := floor((A (s_0 - (d + t))) / (s_0^2 - A (d + t))) >= 1. $
_Then for every pair of words $f, g : D -> FF_q$: if $(f, g)$ does not have MCA of size $A - ell$ with $RS[D, d] times RS[D, d - t]$, then_
#neq($Pr_(P ~ FF_q^(<= t)[x])[Delta(f + P g, RS[D, d]) <= n - A] <= (theta K) / gamma dot max(1 / q, binom(n - A + ell + 1, ell + 1) / q^(ell + 1)).$) <eq:main>

Note that solving $rho^(1\/3) = (1 + rho)\/2$ via $u = rho^(1\/3)$ gives $u^3 - 2 u + 1 = (u - 1)(u^2 + u - 1) = 0$, whose unique root in $(0, 1)$ is $u = (sqrt(5) - 1)\/2$. Hence $rho^(1\/3) < (1 + rho)\/2$ holds if and only if $rho < rho^* := u^3 = sqrt(5) - 2 approx 0.23607$, so Theorem 1 operates strictly beyond the unique-decoding radius for all rates $rho < sqrt(5) - 2$.

*Corollary 1A (Fixed Degree $t$ and Agreement Loss $ell$: Polynomial Field-Size Reduction).* _Fix $rho in (0, 1)$, $eta > 0$ with $rho^(1\/3) + eta <= 1$, and integers $1 <= ell <= t$. There exist $n_0 (rho, eta, t)$ and $C(rho, eta)$ (depending only on $rho$ and $eta$) such that for all $n >= n_0 (rho, eta, t)$, all $q >= n$, all $D subset.eq FF_q$ of size $n$, $d = floor(rho n)$, and $A = ceil((rho^(1\/3) + eta) n)$, the error in (@eq:main) is at most $C(rho, eta) dot max(1\/q, n^(ell + 1) \/ ((ell + 1)! q^(ell + 1)))$. In particular, whenever $q >= n^(1 + 1\/ell)$, the degree-$t$ combiner achieves MCA with $ell$ coordinates of agreement loss and error at most $C(rho, eta)\/q$._

Thus at $ell = t$, $O_(rho, eta)(1\/q)$ error holds already at $q >= n^(1 + 1\/t)$; and for $t >= 2$ in the large-field regime $q >= n^(t\/(t-1))$, taking $ell = t - 1$ achieves $O_(rho, eta)(1\/q)$ error with only $t - 1$ coordinates of agreement loss.

*Corollary 1B (Minimal Field Size $q = n$).* _Fix $rho in (0, 1)$ and $eta > 0$ with $rho^(1\/3) + eta <= 1$. There exist $n_1 (rho, eta)$ and $C(rho, eta)$ such that for all $n >= n_1 (rho, eta)$, every $q >= n$ (including the minimal field $q = n$ with $D = FF_q$), $d = floor(rho n)$, $A = ceil((rho^(1\/3) + eta) n)$, and $ell = t := ceil(2 ln n \/ ln ln n)$, we have_
$ binom(n - A + t + 1, t + 1) / q^(t + 1) <= n^(t + 1) / ((t + 1)! q^(t + 1)) = n / (t + 1)! dot (n / q)^t dot 1 / q < 1 / q, $
_and hence the degree-$t$ polynomial combiner achieves MCA with $t = O(log n \/ log log n)$ coordinates of agreement loss and error at most $C(rho, eta)\/q$ (using $(t + 1) log_2 q = O(log^2 n \/ log log n)$ bits of randomness)._

We pair Theorem 1 with a unified, completely deterministic, hypothesis-free lower bound showing that both terms in (@eq:main) are tight for every $ell in {0, 1, dots, t}$ and every $q >= n$—including growing $t$.

*Theorem 2 (Unified Deterministic Matching Lower Bounds).* _Let $FF_q$ be any finite field, $D subset.eq FF_q$ with $n = |D| <= q$, $1 <= t <= d$, $d + 2 <= A <= n$ ($theta := A\/n$), and $ell in {0, 1, dots, t}$._
1. _*Lower bound $1\/q$:* Taking $f equiv 0$ and $g(x) = x^(d - t + 1)$ on $D$, $(f, g)$ has no MCA of size $A - ell$ with $RS[D, d] times RS[D, d - t]$, yet $Pr_P [Delta(f + P g, RS[D, d]) <= n - A] >= 1\/q$._
2. _*Lower bound matching the $(ell, q)$ binomial term:* Choosing any $S subset.eq D$ of size $s_1 := A - ell - 1$ and setting $g(x) := product_(z in S)(x - z)$ and $f(x) := -x^(t + 1) g(x)$ on $D$, $(f, g)$ has no MCA of size $A - ell$ with $RS[D, d] times RS[D, d - t]$, yet_
   $ Pr_(P ~ FF_q^(<= t)[x])[Delta(f + P g, RS[D, d]) <= n - A] >= cases(binom(n - A + t + 1, t + 1) / q^(t + 1) & "if" ell = t, theta dot binom(n - A + ell + 1, ell + 1) / q^(ell + 1) & "if" 0 <= ell < t.) $

*Remark 1.1 (Complete characterization of the $(ell, q)$ trade-off, including growing $t$).* Comparing (@eq:main) with Theorem 2 shows that for every $ell in {0, 1, dots, t}$ and every $q >= n$ (whether $t$ is fixed or grows with $n$), the optimal proximity-gap error with $ell$ coordinates of agreement loss is pinned down—up to the $O_(rho, eta)(1)$ factor $(theta K)\/gamma$ vs. $theta$—to
$ Theta_(rho, eta)(max(1 / q, binom(n - A + ell + 1, ell + 1) / q^(ell + 1))). $
In particular, $O_(rho, eta)(1\/q)$ error with $ell$ coordinates of agreement loss is achievable if and only if $binom(n - A + ell + 1, ell + 1) = O_(rho, eta)(q^ell)$. For $t = 1$, $ell = 0$ forces error $Omega_theta (n\/q)$ for all $q >= n$, recovering the necessity of $1$ coordinate of agreement loss \[2\]. For general $t >= 1$, losing the full $t$ coordinates is strictly necessary in the small-field regime $binom(n - A + t, t) >> q^(t - 1)$ (which holds for every $t >= 1$ at $q = n$ in Corollary 1B), while for larger fields $q >= n^(1 + 1\/ell)$ losing $ell < t$ coordinates is both necessary and sufficient.

= Proof of Theorem 1 and Corollaries 1A and 1B

*Proof of Theorem 1.* We proceed in five self-contained steps.

== Step 1: Parameter verification

By (@eq:gap), $gamma n = ((theta^2 - sqrt(theta (rho + t \/ n))) / 2) n > t + 1$. Since $T_0 = ceil((theta^2 - gamma) n) >= (theta^2 - gamma) n$, we have
$ s_0 = T_0 - t >= (sqrt(theta (rho + t \/ n)) + gamma) n - t > sqrt(A (d + t)) + 1. $
In particular, $s_0^2 > A (d + t)$, and since $A >= d + t + 1$,
$ s_0 > sqrt((d + t + 1)(d + t)) + 1 > d + t + 1, $
so as an integer $s_0 >= d + t + 2 > d + t$. Moreover, because $rho + t\/n = (d + t)\/n < A\/n = theta <= 1$, we have $theta^2 - gamma = (theta^2 + sqrt(theta (rho + t\/n)))\/2 < theta$, so $T_0 <= ceil(theta n) = A$ and hence $s_0 = T_0 - t <= A - t < A$. Since $A > s_0 > d + t$, we obtain
$ A (s_0 - (d + t)) - (s_0^2 - A (d + t)) = s_0 (A - s_0) > 0, $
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

*Claim 2.1 (Pairwise intersection of distinct canonical labels).* _If $tau_1 = (U_1, W_1, Delta_1)$ and $tau_2 = (U_2, W_2, Delta_2)$ are distinct canonical triples, then $|E(tau_1) inter E(tau_2)| <= d + t$._

*Proof.* Suppose for contradiction that $|E(tau_1) inter E(tau_2)| >= d + t + 1$. For every $x in E(tau_1) inter E(tau_2)$, multiplying $Delta_1 (x) g(x) = W_1 (x)$ by $Delta_2 (x)$ and subtracting $Delta_1 (x) (Delta_2 (x) g(x) - W_2 (x)) = 0$ yields $W_1 (x) Delta_2 (x) - W_2 (x) Delta_1 (x) = 0$. Since $deg(W_1 Delta_2 - W_2 Delta_1) <= d + t < d + t + 1$, we obtain the polynomial identity $W_1 Delta_2 equiv W_2 Delta_1$. Because $gcd(W_1, Delta_1) = gcd(W_2, Delta_2) = 1$ and $Delta_1, Delta_2$ are monic, unique factorization in $FF_q [x]$ forces $Delta_1 equiv Delta_2 =: Delta$ and $W_1 equiv W_2$. Consequently, for every $x in E(tau_1) inter E(tau_2)$ we have $U_1 (x) = Delta(x) f(x) = U_2 (x)$. Since $deg(U_1 - U_2) <= d + t < d + t + 1$, this forces $U_1 equiv U_2$, contradicting $tau_1 != tau_2$. #h(1fr) $square$

*Claim 2.2 (Edge labeling).* _For every edge ${P, P'} in E_H$, there exists a canonical triple $tau = tau_(P, P')$ such that_
$ (S'_P inter S'_(P')) without Z(P - P') subset.eq E(tau), $
_where $Z(P - P') := {x in D : P(x) = P'(x)}$ has size at most $t$. Consequently, $|S'_P inter E(tau)| >= s_0$ and $|S'_(P') inter E(tau)| >= s_0$._

*Proof.* Since $P != P'$, $P - P'$ is a nonzero polynomial of degree at most $t$. Let $D_0 := gcd(P - P', w_P - w_(P'))$ (monic), write $P - P' = c D_0 Delta$ with $c in FF_q^*$ and $Delta$ monic, and write $w_P - w_(P') = c D_0 W$. Then $gcd(W, Delta) = 1$, $deg(Delta) <= deg(P - P') <= t$, and $deg(W) <= deg(w_P - w_(P')) <= d$. (If $w_P equiv w_(P')$, then $D_0 = c^(-1)(P - P')$, $Delta equiv 1$, and $W equiv 0$.) Set $U := Delta w_P - P W$. Then $deg(U) <= max(deg(Delta) + d, t + deg(W)) <= d + t$, so $tau = (U, W, Delta)$ is canonical. Moreover,
$ Delta w_(P') - P' W = Delta (w_P - c D_0 W) - (P - c D_0 Delta) W = U, $
so $tau$ is symmetric in $P$ and $P'$. For every $x in (S'_P inter S'_(P')) without Z(P - P')$, we have $Delta(x) != 0$ (since $Delta mid(|) (P - P')$), $(P(x) - P'(x)) g(x) = w_P (x) - w_(P')(x)$ gives $Delta(x) g(x) = W(x)$, and $f(x) = w_P (x) - P(x) g(x)$ gives $Delta(x) f(x) = Delta(x) w_P (x) - P(x) W(x) = U(x)$. Thus $x in E(tau)$. Because $|Z(P - P')| <= deg(P - P') <= t$, we obtain $|S'_P inter E(tau)| >= |S'_P inter S'_(P')| - t >= T_0 - t = s_0$, and similarly for $P'$. #h(1fr) $square$

== Step 4: Bounding incident labels via the Johnson bound

Let $calL := {tau_(P^*, P') : P' in N_H (P^*)}$ be the set of distinct canonical labels on edges incident to $P^*$, and write $k := |calL| >= 1$. For each $tau in calL$, Claim 2.2 gives $|S'_(P^*) inter E(tau)| >= s_0$; pick an arbitrary subset $B_tau subset.eq S'_(P^*) inter E(tau)$ of size *exactly* $s_0$. Since $|S'_(P^*)| = A$ and $|B_(tau_1) inter B_(tau_2)| <= |E(tau_1) inter E(tau_2)| <= d + t$ for $tau_1 != tau_2$ (Claim 2.1), applying Cauchy–Schwarz over $S'_(P^*)$ (the classical Johnson bound \[5\]) yields
$ (k s_0)^2 / A <= sum_(x in S'_(P^*)) (sum_(tau in calL) ind_(B_tau)(x))^2 = k s_0 + sum_(tau_1 != tau_2) |B_(tau_1) inter B_(tau_2)| <= k s_0 + k (k - 1)(d + t). $
Dividing by $k$ and rearranging (using $s_0^2 > A (d + t)$ from Step 1) gives
$ k <= (A (s_0 - (d + t))) / (s_0^2 - A (d + t)) quad ==> quad k <= K. $

By the pigeonhole principle, some label $tau^* in calL$ appears on at least $deg_H (P^*)\/k >= deg_H (P^*)\/K$ neighbors of $P^*$. Defining $calG(tau) := {P in calG : |S'_P inter E(tau)| >= s_0}$ for any canonical $tau$, both $P^*$ (which is not in $N_H (P^*)$) and all these neighbors belong to $calG(tau^*)$ by Claim 2.2. Using $K >= 1$,
#neq($|calG(tau^*)| >= 1 + (deg_H (P^*)) / K >= 1 + ((gamma \/ theta) N - 1) / K = gamma / (theta K) N + (1 - 1 / K) >= gamma / (theta K) N.$) <eq:pigeon>

== Step 5: Bounding $|calG(tau)|$ for every canonical triple

Fix any canonical $tau = (U, W, Delta)$. For every $P in calG(tau)$ and every $x in S'_P inter E(tau)$,
$ Delta(x) w_P (x) = Delta(x) f(x) + P(x) Delta(x) g(x) = U(x) + P(x) W(x). $
Both sides are polynomials of degree at most $d + t$, and they agree on $|S'_P inter E(tau)| >= s_0 >= d + t + 2 > d + t$ points; hence we have the *formal polynomial identity*
#neq($Delta(x) w_P (x) equiv U(x) + P(x) W(x) quad forall P in calG(tau).$) <eq:formal>

We partition into three exhaustive cases for $tau = (U, W, Delta)$:

- *Case 1 ($deg(Delta) = r >= 1$):* If $calG(tau) = emptyset$, the bound $|calG(tau)| <= q^t$ is trivial; otherwise fix $P_0 in calG(tau)$. For every $P in calG(tau)$, subtracting (@eq:formal) for $P_0$ from (@eq:formal) for $P$ gives
  $ Delta(x) (w_P (x) - w_(P_0)(x)) equiv (P(x) - P_0 (x)) W(x). $
  Because $gcd(W, Delta) = 1$, we must have $Delta(x) mid(|) (P(x) - P_0 (x))$. Since $deg(P - P_0) <= t$ and $deg(Delta) = r >= 1$, the set of such $P$ lies in an affine subspace of $FF_q^(<= t)[x]$ of dimension $t + 1 - r$, so $|calG(tau)| <= q^(t + 1 - r) <= q^t$.

- *Case 2 ($Delta equiv 1$, and either $deg(W) > d - t$ or $deg(U) > d$):* Identity (@eq:formal) reads $w_P equiv U + P W$.
  - *Subcase 2a ($deg(W) = d - t + r$ with $1 <= r <= t$):* If $deg(U) > d + r$, then since $deg(P W) <= t + (d - t + r) = d + r < deg(U)$, we have $deg(U + P W) = deg(U) > d$ for every $P in FF_q^(<= t)[x]$, so $|calG(tau)| = 0 <= q^(t + 1 - r)$. Otherwise $deg(U) <= d + r$: writing $P(x) = sum_(j=0)^t alpha_j x^j$, the requirement $deg(U + P W) <= d$ forces the coefficients of $x^(d+r), x^(d+r-1), dots, x^(d+1)$ in $U + P W$ to vanish. Because the leading coefficient of $W$ is nonzero, these $r$ linear equations sequentially and uniquely determine $alpha_t, alpha_(t-1), dots, alpha_(t - r + 1)$ (note $t - r + 1 >= 1$). Hence $|calG(tau)| <= q^(t + 1 - r) <= q^t$.
  - *Subcase 2b ($deg(W) <= d - t$ and $deg(U) > d$):* Then $deg(P W) <= d < deg(U)$, so $deg(U + P W) = deg(U) > d$ for all $P$, giving $|calG(tau)| = 0$.

- *Case 3 ($Delta equiv 1$, $deg(W) <= d - t$, and $deg(U) <= d$):* Then $(U, W) in RS[D, d] times RS[D, d - t]$. By hypothesis, $(f, g)$ has no MCA of size $A - ell$, so $e := |E(tau)| <= A - ell - 1$. For every $P in calG(tau)$, (@eq:formal) gives $w_P equiv U + P W$, so for every $x in S'_P without E(tau)$,
  $ (f(x) - U(x)) + P(x) (g(x) - W(x)) = 0. $
  Since $x in.not E(tau)$, we have $(f(x), g(x)) != (U(x), W(x))$. Hence $g(x) - W(x) != 0$ (otherwise $f(x) - U(x) = 0$, a contradiction), which uniquely fixes $P(x) = -(f(x) - U(x))\/(g(x) - W(x))$ on $S'_P without E(tau)$. Because $|S'_P without E(tau)| >= A - e >= ell + 1$, each $P in calG(tau)$ contributes at least $binom(A - e, ell + 1)$ subsets $J subset.eq D without E(tau)$ of size $ell + 1$ on which $P$ matches these fixed values. Conversely, for any fixed $(ell + 1)$-subset $J subset.eq D without E(tau)$, the evaluation map $FF_q^(<= t)[x] -> FF_q^J$ is linear and surjective (since $ell + 1 <= t + 1$), so its fibers have size $q^(t - ell)$; thus each $J$ is contributed by at most $q^(t - ell)$ polynomials $P in calG(tau)$. Double counting pairs $(P, J)$ yields
  $ |calG(tau)| <= q^(t - ell) dot binom(n - e, ell + 1) / binom(A - e, ell + 1) = q^(t - ell) product_(j=0)^ell (n - e - j) / (A - e - j). $
  For each $0 <= j <= ell$, since $e <= A - ell - 1$ we have $A - e - j >= 1$, and $(n - e - j)\/(A - e - j) = 1 + (n - A)\/(A - e - j)$ is nondecreasing in $e$ (strictly increasing when $A < n$). The product is therefore maximized at $e = A - ell - 1$, where the denominator equals $binom(ell + 1, ell + 1) = 1$, giving
  $ |calG(tau)| <= q^(t - ell) binom(n - A + ell + 1, ell + 1). $

Combining all three cases, $|calG(tau^*)| <= max(q^t, q^(t - ell) binom(n - A + ell + 1, ell + 1))$. Substituting into (@eq:pigeon) and dividing by $q^(t+1)$ yields (@eq:main). #h(1fr) $square$

== Proof of Corollaries 1A and 1B

*Proof.* Fix $rho in (0, 1)$ and $eta > 0$ with $rho^(1\/3) + eta <= 1$. Set $d = floor(rho n)$ (so $rho_n := d\/n <= rho$) and $A = ceil((rho^(1\/3) + eta) n)$ (so $theta_n := A\/n >= rho^(1\/3) + eta$). Since $theta_n^2 - sqrt(theta_n rho) = sqrt(theta_n)(theta_n^(3\/2) - sqrt(rho)) >= (rho^(1\/3) + eta)^(1\/2) ((rho^(1\/3) + eta)^(3\/2) - rho^(1\/2)) > 0$, whenever $t\/n -> 0$ we have for all sufficiently large $n$:
- $gamma >= c_1 (rho, eta) > (t + 1)\/n$ (so (@eq:gap) holds),
- $s_0\/n = (theta_n^2 + sqrt(theta_n (rho_n + t\/n)))\/2 + O(t\/n)$ satisfies $(s_0\/n)^2 - theta_n (rho_n + t\/n) >= c_2 (rho, eta) > 0$,
- $K <= theta_n^2 \/ ((s_0\/n)^2 - theta_n (rho_n + t\/n)) <= c_3 (rho, eta)$,

whence $(theta_n K)\/gamma <= C(rho, eta)$ for a constant $C(rho, eta)$ depending only on $(rho, eta)$.

For *Corollary 1A* (fixed $1 <= ell <= t$), since $n - A + ell + 1 <= n$ for $A >= ell + 1$, we have
$ binom(n - A + ell + 1, ell + 1) / q^(ell + 1) <= binom(n, ell + 1) / q^(ell + 1) <= n^(ell + 1) / ((ell + 1)! q^(ell + 1)) <= 1 / q $
whenever $q >= n^(1 + 1\/ell)$.

For *Corollary 1B*, set $ell = t := ceil(2 ln n \/ ln ln n)$ (so $t\/n -> 0$). Write $u := ln n > 1$ for $n >= 3$. The function $u |-> (2 u\/ln u)\/sqrt(u) = 2 sqrt(u)\/ln u$ achieves its global minimum on $(1, infinity)$ at $u = e^2$, where its value is $e$. Hence for every integer $n >= 3$,
$ t + 1 >= (2 u) / (ln u) + 1 > e sqrt(u) quad ==> quad ln((t + 1) / e) > 1 / 2 ln ln n. $
Since $t + 1 > 2 ln n \/ ln ln n$, it follows that $(t + 1) ln((t + 1)\/e) > ln n$, so by Stirling's inequality $(t + 1)! > ((t + 1)\/e)^(t+1) > n$. Therefore, for every $q >= n >= n_1 (rho, eta)$ (where $A >= t + 1$ so $n - A + t + 1 <= n$),
$ binom(n - A + t + 1, t + 1) / q^(t + 1) <= n^(t + 1) / ((t + 1)! q^(t + 1)) = n / (t + 1)! dot (n / q)^t dot 1 / q < 1 / q, $
using $(t + 1)! > n$ and $n\/q <= 1$. Substituting into (@eq:main) gives error at most $C(rho, eta)\/q$. #h(1fr) $square$

= Unified deterministic lower bounds: Proof of Theorem 2

*Proof of Theorem 2.*

*Part 1 (Lower bound $1\/q$).* Set $f equiv 0$ and $g(x) = x^(d - t + 1)$ on $D$. Any $v in FF_q^(<= d - t)[x]$ satisfies $deg(x^(d - t + 1) - v(x)) = d - t + 1$, so $v$ agrees with $g$ on at most $d - t + 1$ points of $D$. Since $A >= d + 2$ and $ell <= t$, we have $d - t + 1 < A - ell$, so $(f, g)$ has no MCA of size $A - ell$ with $RS[D, d] times RS[D, d - t]$. On the other hand, whenever the leading coefficient $alpha_t$ of $P(x) = sum_(j=0)^t alpha_j x^j$ is zero (probability $1\/q$), we have $deg(P g) <= (t - 1) + (d - t + 1) = d$, so $f + P g in RS[D, d]$ has agreement $n >= A$.

*Part 2 (Lower bound matching the $(ell, q)$ binomial term).* Set $s_1 := A - ell - 1$. Since $A >= d + 2$ and $ell <= t$, we have $s_1 >= d - t + 1 > d - t$ (and $s_1 <= n - 1$ since $A <= n$ and $ell >= 0$). Choose any subset $S subset.eq D$ of size $s_1$ and define
$ g(x) := product_(z in S)(x - z), quad f(x) := -x^(t + 1) g(x) quad (x in D). $
Because $g$ is monic of degree $s_1 > d - t$, for every polynomial $v in FF_q^(<= d - t)[x]$ the difference $g - v$ is monic of degree $s_1$, and hence has at most $s_1$ roots in $D$. Thus $g$ agrees with every $v in FF_q^(<= d - t)[x]$ on at most $s_1 = A - ell - 1$ points of $D$, so $(f, g)$ has no MCA of size $A - ell$ with $RS[D, d] times RS[D, d - t]$.

Observe that $|D without S| = n - s_1 = n - A + ell + 1 >= ell + 1$. For each $(ell + 1)$-subset $J subset.eq D without S$ and each monic polynomial $R in FF_q [x]$ of degree $t - ell$, define
$ P_(J, R)(x) := x^(t + 1) - (product_(z in J)(x - z)) R(x). $
Since $(product_(z in J)(x - z)) R(x)$ is monic of degree $(ell + 1) + (t - ell) = t + 1$, the $x^(t+1)$ terms cancel and $P_(J, R) in FF_q^(<= t)[x]$. Moreover,
$ f(x) + P_(J, R)(x) g(x) = g(x) (P_(J, R)(x) - x^(t + 1)) = -g(x) R(x) product_(z in J)(x - z) $
vanishes on $S union J$, which has size $s_1 + (ell + 1) = A$. Comparing with the zero codeword gives $Delta(f + P_(J, R) g, RS[D, d]) <= n - A$.

- *Case $ell = t$:* The only monic polynomial of degree $0$ is $R equiv 1$, and $x^(t+1) - P_(J, 1)(x) = product_(z in J)(x - z)$ has root set *exactly* $J$. Thus all $binom(n - A + t + 1, t + 1)$ polynomials $P_(J, 1)$ are pairwise distinct, yielding
  $ Pr_(P ~ FF_q^(<= t)[x])[Delta(f + P g, RS[D, d]) <= n - A] >= binom(n - A + t + 1, t + 1) / q^(t + 1). $

- *Case $0 <= ell < t$:* For each $(ell + 1)$-subset $J subset.eq D without S$, restrict to monic polynomials $R in FF_q [x]$ of degree $t - ell >= 1$ such that $R(x) != 0$ for every $x in (D without S) without J$. For every such pair $(J, R)$, the polynomial $x^(t+1) - P_(J, R)(x) = (product_(z in J)(x - z)) R(x)$ has root set inside $D without S$ equal to *exactly* $J$, and dividing by $product_(z in J)(x - z)$ uniquely recovers $R$. Hence distinct admissible pairs $(J, R)$ yield pairwise distinct polynomials $P_(J, R) in FF_q^(<= t)[x]$.

  To count the admissible $R$ for a fixed $J$, note that there are $q^(t - ell)$ monic polynomials of degree $t - ell >= 1$, and for each fixed $x in (D without S) without J$ the condition $R(x) = 0$ uniquely determines the constant term of $R$ from its remaining $t - ell - 1$ non-leading coefficients, so exactly $q^(t - ell - 1)$ monic polynomials vanish at $x$. Since $|(D without S) without J| = (n - A + ell + 1) - (ell + 1) = n - A$, a union bound leaves at least
  $ q^(t - ell) - (n - A) q^(t - ell - 1) = (1 - (n - A) / q) q^(t - ell) >= (1 - (n - A) / n) q^(t - ell) = theta q^(t - ell) $
  admissible polynomials $R$ per subset $J$ (using $q >= n$). Summing over all $binom(n - A + ell + 1, ell + 1)$ choices of $J$ and dividing by $q^(t + 1)$ gives
  $ Pr_(P ~ FF_q^(<= t)[x])[Delta(f + P g, RS[D, d]) <= n - A] >= theta dot binom(n - A + ell + 1, ell + 1) / q^(ell + 1), $
  completing the proof of Theorem 2. #h(1fr) $square$

= Computational verification

The accompanying script `verify_rs_combiners.py` independently verifies all algebraic lemmas, deterministic lower bounds, and numerical inequalities:
- *Step 5 Cases 1 and 2:* Exhaustive enumeration over all $11^4 = 14,641$ polynomials in $FF_(11)^(<= 3)[x]$ across $30$ random trials of Case 1 ($r in {1, 2, 3}$, $gcd(W, Delta) = 1$, testing both empty and nonempty $calG(tau)$), $30$ trials of Case 2a (including $deg(U) > d + r$ where $|calG(tau)| = 0$), and $5$ trials of Case 2b confirmed $|calG(tau)| <= q^(t+1-r) <= q^t$ in every trial with zero failures.
- *Unified deterministic Theorem 2 lower bound across all $ell in {0, dots, t}$:* Exhaustive enumeration over both $FF_q^(<= d - t)[x]$ (confirming $max_v |{x in D : g(x) = v(x)}| = A - ell - 1 < A - ell$) and $FF_q^(<= t)[x]$ confirmed Theorem 2(2) for every $ell in {0, 1, dots, t}$ at $(q, n, d, t, A) in {(11, 10, 3, 2, 8), (11, 10, 4, 2, 9), (13, 12, 4, 2, 10), (13, 12, 5, 3, 10)}$—including exact equality at $ell = t$ and strict satisfaction of the $theta dot binom(n - A + ell + 1, ell + 1)\/q^(ell + 1)$ bound for every $0 <= ell < t$.
- *Corollary 1B, crossover, and sharpened $d + t$ constants:* Verified $binom(n - A + t + 1, t + 1)\/q^(t+1) <= n\/(t+1)! dot (n\/q)^t dot 1\/q < 1\/q$ for $n in {10^2, 10^3, 10^4, 10^5, 10^6\}$ ($t in {7, 8, 9, 10, 11}$), the Stirling bound $ln((t+1)\/e) > (1\/2) ln ln n$ for all integers $n in [3, 5000]$, the exact crossover $rho^* = sqrt(5) - 2 approx 0.23606798$, and explicit Theorem 1 constants with the sharpened $d + t$ bound (e.g., at $rho = 1\/8$, $theta = 0.55 < (1 + rho)\/2 = 0.5625$, $n = 10^4$, $t = 9$: $gamma approx 0.0197$, $s_0 = 2820$, $K = 8$, $(theta K)\/gamma approx 223.60$).

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, and S. Saraf. _Proximity gaps for Reed–Solomon codes._ Journal of the ACM 70(5), 2023, Article 31 (preliminary version in FOCS 2020). \
\[2\] A. Chiesa, G. Weissenberg, E. Yogev, and K. Z. Zheng. _Affine combiners for Reed–Solomon proximity gaps._ Preprint, November 2026 (`arXiv:2611.15128`). \
\[3\] E. Ben-Sasson, I. Bentov, Y. Horesh, and M. Riabzev. _Fast Reed–Solomon interactive oracle proofs of proximity._ Proceedings of ICALP 2018, LIPIcs 107, pp. 14:1–14:17. \
\[4\] V. Guruswami and M. Sudan. _Improved decoding of Reed–Solomon and algebraic-geometry codes._ IEEE Transactions on Information Theory 45(6), 1999, pp. 1757–1767. \
\[5\] S. M. Johnson. _A new upper bound for error-correcting codes._ IRE Transactions on Information Theory 8(3), 1962, pp. 203–207. \
\[6\] M. Sudan. _Decoding of Reed Solomon codes beyond the error-correction bound._ Journal of Complexity 13(1), 1997, pp. 180–193.
