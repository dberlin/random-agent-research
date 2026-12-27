#let author = "Daniel Berlin"
#let title = "Spectral-Cutting and Min-Norm Sample-Compression Lower Bounds for Probabilistic and Approximate Sign-Rank"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.78in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let RR = $bb(R)$
#let FF = $bb(F)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let calA = $cal(A)$
#let calB = $cal(B)$
#let calD = $cal(D)$
#let calF = $cal(F)$
#let calL = $cal(L)$
#let calT = $cal(T)$
#let sgn = $op("sgn")$
#let signrk = $op("signrk")$
#let psignrk = $op("psignrk")$
#let VC = $op("VC")$
#let unif = $op("Unif")$
#let conv = $op("conv")$
#let cone = $op("cone")$
#let intop = $op("int")$
#let argmin = $op("argmin", limits: #true)$
#let rank = $op("rank")$
#let setop = $op("set")$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Spectral-Cutting and Min-Norm Sample-Compression Lower Bounds \
    for Probabilistic and $epsilon$-Approximate Sign-Rank
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/approx-sign-rank-cutting")[github.com/dberlin/random-agent-research/approx-sign-rank-cutting]]
]

#v(0.45em)

*Abstract.* We establish two completely self-contained lower-bound frameworks for *probabilistic sign-rank* $psignrk_epsilon (A)$ (and average-case rank-$<= d$ sign approximation on a fixed distribution $mu$), which in turn immediately imply the same lower bounds for the fixed-column *$epsilon$-approximate sign-rank* $signrk_epsilon (A)$ of Chornomaz, Moran, and Waknine (STOC 2025) and Bindua, Hatami, Karimi, and Robere (May 2026, `arXiv:2605.01038v2`), requiring no external geometric packing, $epsilon$-net, or restricted-invertibility theorems.
(1) *General non-product distributions (Theorem 1):* combining projective reduction, bottom-vertex triangulation of general bounded polytopes, Seidel-style backwards analysis, and weighted spectral discrepancy $lambda_mu (A)$ (together with the spectral dependence $eta_mu$ of $mu$), we prove that every rank-$<= d$ real matrix $B$ ($d >= 2$) and every real $r >= 1$ satisfy
$ 2 PP_((i, j) tilde mu) [sgn(B_(i, j)) = A_(i, j)] - 1 <= 1 / r + ((lambda_mu (A)) / sqrt(2) + eta_mu / sqrt(2 r)) (2 d sqrt(r))^(d - 1), $
with base case $2 PP_mu [sgn(B_(i, j)) = A_(i, j)] - 1 <= lambda_mu (A)$ for $d = 1$. Applied to the $N times N$ non-vertical affine point-line incidence matrix $A_(FF_p)$ over $FF_p$ ($N = p^2$), which has $VC(A_(FF_p)) = VC^*(A_(FF_p)) = 2$, this yields $signrk_epsilon (A_(FF_p)) >= psignrk_epsilon (A_(FF_p)) = Omega((log N) \/ (log log N + log(1\/gamma)))$ (where $gamma = 1 - 2 epsilon$; Corollary 1), quadratically improving the $Omega(sqrt((log N) \/ (log log N)))$ bound of Bindua, Hatami, Karimi, and Robere for $signrk_epsilon (A_(FF_p))$ while strengthening it to probabilistic sign-rank.
(2) *Product distributions (Theorem 2):* when $mu = mu_X times mu_Y$ is a product distribution, a six-line minimum-norm sample-compression argument via KKT optimality, conic Carathéodory, and exchangeability eliminates the geometric cutting overhead entirely, yielding $gamma \/ 2 <= lambda_mu (A) (10 e \/ gamma)^(d\/2)$. Under the uniform product distribution on $[n] times [n]$, this gives $psignrk_epsilon (A) = Omega(log(n \/ norm(A)_"op") \/ (1 + log(1\/gamma)))$ (quadratically improving the $Omega_epsilon (sqrt(log(n \/ norm(A)_"op") \/ log log n))$ bound of Bindua–Hatami–Karimi–Robere, Corollary 1.5). For *every* $2^m times 2^m$ Hadamard matrix $H$ (not merely Sylvester) and even *average-case* approximation under $unif([2^m] times [2^m])$, this gives $d >= max{1, (m - 2 log_2 (2\/gamma)) \/ log_2 (10 e \/ gamma)} = Omega(m \/ (1 + log(1\/gamma)))$ for all $gamma in (0, 1]$ (Corollary 2)—linear $Omega(m)$ at constant $gamma = Theta(1)$ with no $log m$ loss, $Omega(m \/ log m)$ down to $gamma = 1 \/ op("poly")(m)$, and non-vacuous ($d >= 2$) all the way down to $gamma > 2^(-m\/2)$. We also clarify why Theorem 2 is specific to product distributions and why rectangle-partition methods face an inherent $O(m)$ barrier for Hadamard matrices.

= Introduction, notation, and main results

For a sign matrix $A in {-1, 1}^(m times n)$ and an error parameter $epsilon in [0, 1\/2)$ with *advantage* $gamma := 1 - 2 epsilon in (0, 1]$, we distinguish two natural randomized relaxations of classical sign-rank \[4\]:
- *Probabilistic sign-rank* $psignrk_epsilon (A)$ is the minimum integer $d >= 1$ such that there exists a probability distribution $calD$ over real matrices $B in RR^(m times n)$ of rank at most $d$ satisfying
  $ forall (i, j) in [m] times [n], quad PP_(B tilde calD) [sgn(B_(i, j)) = A_(i, j)] >= 1 - epsilon, $
  where $sgn(z) := +1$ if $z > 0$, $-1$ if $z < 0$, and $sgn(0) := 0$ (so zero entries are counted as errors).
- *Fixed-column $epsilon$-approximate sign-rank* $signrk_epsilon (A)$ (Chornomaz, Moran, and Waknine \[1\]; Bindua, Hatami, Karimi, and Robere \[2\], Definition 1.1) is the minimum integer $d >= 1$ for which there exist *fixed* column vectors $v_1, dots, v_n in RR^d$ such that for every row $i in [m]$ and every distribution $nu$ on $[n]$, there exists $u_i in RR^d$ satisfying $PP_(j tilde nu) [sgn chevron.l u_i, v_j chevron.r = A_(i, j)] >= 1 - epsilon$ (equivalently, by minimax, a distribution over $u_i$ per row with fixed columns $v_j$).

By Yao's minimax principle, our distributional lower bounds hold for the *stronger probabilistic sign-rank model* $psignrk_epsilon (A)$—and indeed even for *average-case* approximation by a single deterministic rank-$<= d$ matrix $B$ on a fixed distribution $mu$ on $[m] times [n]$. They therefore immediately imply the same lower bounds for fixed-column $epsilon$-approximate sign-rank $signrk_epsilon (A)$ (given any $mu$, plug the conditional distribution $mu(dot mid(|) i)$ into Definition 1.1 of \[2\] for each row $i$ with $mu_X (i) > 0$ and assemble the resulting $u_i$'s with the fixed $v_j$'s into a single deterministic rank-$<= d$ matrix $B$ achieving average-case error $<= epsilon$ on $mu$) and, by transposition, for the fixed-row model as well; in particular, $psignrk_epsilon (A) <= signrk_epsilon (A)$.

For any probability distribution $mu$ on $[m] times [n]$, let $mu_X (i) := sum_(j=1)^n mu(i, j)$ and $mu_Y (j) := sum_(i=1)^m mu(i, j)$ denote its row and column marginals, and let $norm(f)_(L^2 (mu_X)) := (sum_(i=1)^m mu_X (i) f(i)^2)^(1\/2)$ and $norm(g)_(L^2 (mu_Y)) := (sum_(j=1)^n mu_Y (j) g(j)^2)^(1\/2)$. Define the *weighted spectral discrepancy* $lambda_mu (A)$ and the *spectral dependence* $eta_mu$ of $mu$ by
$ lambda_mu (A) := sup_(norm(f)_(L^2 (mu_X)) <= 1, \, norm(g)_(L^2 (mu_Y)) <= 1) abs(sum_(i=1)^m sum_(j=1)^n mu(i, j) A_(i, j) f(i) g(j)), $
$ eta_mu := sup_(norm(f)_(L^2 (mu_X)) <= 1, \, norm(g)_(L^2 (mu_Y)) <= 1) abs(sum_(i=1)^m sum_(j=1)^n (mu(i, j) - mu_X (i) mu_Y (j)) f(i) g(j)), $
and put $Lambda_mu (A) := max(lambda_mu (A), eta_mu)$. Note that $eta_mu = 0$ whenever $mu = mu_X times mu_Y$ is a product distribution.

== Prior art and motivation

Chornomaz, Moran, and Waknine \[1\] introduced fixed-column $epsilon$-approximate sign-rank $signrk_epsilon (A)$ as a randomized relaxation of classical sign-rank \[4\] motivated by reductions from classification to stochastic convex optimization, and noted the trivial bound $signrk_epsilon (A) >= epsilon^(-1) - 1$ for matrices of large classical sign-rank. Recently, Bindua, Hatami, Karimi, and Robere \[2\] (`arXiv:2605.01038v2`, henceforth BHKR26) proved the first lower bounds for fixed-column $signrk_epsilon (A)$ going beyond $epsilon^(-1) - 1$ (explicitly distinguishing fixed-column $signrk_epsilon (A)$ from probabilistic sign-rank $psignrk_epsilon (A)$):
- *Monochromatic rectangle theorem (BHKR26, for $signrk_epsilon$):* combining Forster–Barthe isotropic position with Bourgain–Tzafriri restricted invertibility, every $m times n$ sign matrix with fixed-column $signrk_epsilon (A) <= d$ contains a monochromatic rectangle of size $d^(-O(d)) m times d^(-O(d^2)) n$.
- *VC-dimension-2 classes (BHKR26, for $signrk_epsilon$):* applying the rectangle theorem to $N times N$ point-line incidence matrices over $FF_p$ (which have VC-dimension $2$) gives $signrk_epsilon (A_(FF_p)) = Omega(sqrt((log N) \/ (log log N)))$.
- *General spectral bound (BHKR26, Corollary 1.5, for $signrk_epsilon$):* for every $n times n$ sign matrix $A$, $signrk_epsilon (A) = Omega_epsilon (sqrt(log(n \/ norm(A)_"op") \/ log log n))$.
- *Sylvester Hadamard matrices $H_m$ (BHKR26, for $signrk_epsilon$):* adapting Alman–Williams \[3\], $signrk_epsilon (H_m) <= m^(O(sqrt(m) log(1\/epsilon)))$, while a VC-dimension / information-theoretic argument gives $signrk_epsilon (H_m) = Omega((1 - h_2 (epsilon)) m \/ log(1\/(1 - h_2 (epsilon)))) = Omega(gamma^2 m \/ log(1\/gamma))$ for $gamma = 1 - 2 epsilon$.

While BHKR26's monochromatic rectangle theorem for $signrk_epsilon (A)$ incurs a $d^(-O(d^2))$ factor in the column dimension (which causes the square root in $Omega(sqrt((log N) \/ (log log N)))$ and in Corollary 1.5), our spectral-cutting bound (Theorem 1) applies to the stronger *probabilistic* sign-rank $psignrk_epsilon (A)$ and depends only on the *square root* of the number of cutting simplices, $T^(1\/2) <= 2^(-1\/2) (2 d sqrt(r))^(d - 1)$, achieving single-exponential dependence in $d log d$ and thereby quadratically improving the point-line lower bound to $psignrk_epsilon (A_(FF_p)) = Omega((log N) \/ (log log N + log(1\/gamma)))$. Moreover, for *product* distributions, our min-norm sample-compression method (Theorem 2) removes the $d^d$ factor entirely—replacing $(2 d sqrt(r))^(d - 1)$ with $(10 e \/ gamma)^(d\/2)$—which yields $psignrk_epsilon (A) = Omega(log(n \/ norm(A)_"op") \/ (1 + log(1\/gamma)))$ for every $n times n$ sign matrix under the uniform product distribution (quadratically improving BHKR26 Corollary 1.5's $Omega_epsilon (sqrt(log(n \/ norm(A)_"op") \/ log log n))$ to $Omega_epsilon (log(n \/ norm(A)_"op"))$), and gives linear $Omega(m)$ lower bounds at constant $gamma$ and optimal scaling $Omega(m \/ (1 + log(1\/gamma)))$ for *arbitrary* Hadamard matrices even in the average case.

== Main results

Table 1 summarizes the four main results proved in this manuscript.

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (0.80in, 2.00in, 2.35in, 1.35in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.6pt,
  [*Result*], [*Setting / target*], [*Bound ($gamma = 1 - 2 epsilon$)*], [*Method*],
  [Theorem 1], [Arbitrary (non-product) $mu$, rank-$<= d$ $B$], [$2 PP_mu [sgn(B) = A] - 1 <= 1\/r + (lambda_mu (A)\/sqrt(2) + eta_mu \/ sqrt(2 r)) (2 d sqrt(r))^(d-1)$ ($d >= 2$); $<= lambda_mu (A)$ ($d = 1$)], [Bottom-vertex cutting + backwards analysis],
  [Corollary 1], [Non-vertical point-line incidences $A_(FF_p)$, $N = p^2$, $VC = VC^* = 2$], [$signrk_epsilon >= psignrk_epsilon = Omega((log N) \/ (log log N + log(1\/gamma)))$ (quadratically improving BHKR26)], [Theorem 1 + balanced non-product $mu$],
  [Theorem 2], [Product $mu = mu_X times mu_Y$, rank-$<= d$ $B$], [$2 PP_mu [sgn(B) = A] - 1 <= 2 d \/ (s + 1) + lambda_mu (A) (2 e s \/ d)^(d\/2)$; $gamma \/ 2 <= lambda_mu (A) (10 e \/ gamma)^(d\/2)$], [Min-norm compression + KKT + Carathéodory],
  [Corollary 2], [Every $2^m times 2^m$ Hadamard $H$, average-case on $unif$], [$d >= max{1, (m - 2 log_2 (2\/gamma)) \/ log_2 (10 e \/ gamma)} = Omega(m \/ (1 + log(1\/gamma)))$], [Theorem 2 + $lambda_mu (H) = 2^(-m\/2)$],
)
#v(0.15em)
#text(size: 8.2pt)[*Table 1:* Summary of main theorems and corollaries.]
]
]

*Theorem 1 (General Non-Product Spectral-Cutting Bound).* _Let $A in {-1, 1}^(m times n)$ and let $mu$ be any probability distribution on $[m] times [n]$._
- _For $d = 1$ and every real matrix $B in RR^(m times n)$ of rank at most $1$,_
  $ 2 PP_((i, j) tilde mu) [sgn(B_(i, j)) = A_(i, j)] - 1 <= lambda_mu (A). $
- _For every integer $d >= 2$, every real $r >= 1$, and every real matrix $B in RR^(m times n)$ of rank at most $d$,_
  $ 2 PP_((i, j) tilde mu) [sgn(B_(i, j)) = A_(i, j)] - 1 <= 1 / r + ((lambda_mu (A)) / sqrt(2) + eta_mu / sqrt(2 r)) (2 d sqrt(r))^(d - 1). $

_Consequently, for any $epsilon in [0, 1\/2)$ with $gamma := 1 - 2 epsilon > lambda_mu (A)$, every rank-$<= d$ matrix achieving $PP_mu [sgn(B_(i, j)) = A_(i, j)] >= 1 - epsilon$ (and in particular $d := psignrk_epsilon (A) <= signrk_epsilon (A)$) satisfies $d >= 2$ and, setting $r = 2\/gamma$,_
$ (d - 1) log_2 ((2 sqrt(2) \, d) / sqrt(gamma)) >= log_2 (gamma / (2 sqrt(2) \, Lambda_mu (A))). $

*Corollary 1 (VC-Dimension-2 Non-Vertical Affine Point-Line Incidences over $FF_p$).* _Let $p$ be a prime, $N = p^2$, and let $A_(FF_p) in {-1, 1}^(N times N)$ be the incidence matrix between points $(x, y) in FF_p^2$ and non-vertical affine lines $y = a x + b$ ($(a, b) in FF_p^2$), with $+1$ on the $p^3$ incidences and $-1$ on the $p^4 - p^3$ non-incidences. Then $VC(A_(FF_p)) = VC^*(A_(FF_p)) = 2$. Under the balanced distribution $mu$ placing weight $1 \/ (2 p^3)$ on each incidence and $1 \/ (2(p^4 - p^3))$ on each non-incidence, we have $mu_X = mu_Y = unif([N])$ and_
$ lambda_mu (A_(FF_p)) = 1 / (2(1 - 1\/p) sqrt(p)) <= N^(-1\/4), quad eta_mu = (1 - 2 / p) lambda_mu (A_(FF_p)) < lambda_mu (A_(FF_p)). $
_For every $gamma = 1 - 2 epsilon in (N^(-1\/4), 1]$, we have $d := psignrk_epsilon (A_(FF_p)) >= 2$ and_
$ (d - 1) log_2 ((2 sqrt(2) \, d) / sqrt(gamma)) >= 1 / 4 log_2 N - log_2 ((2 sqrt(2)) / gamma). $
_In particular, for every $gamma >= N^(-1\/8)$ (and more generally $gamma >= N^(-(1\/4 - c))$ for any constant $c > 0$),_
$ signrk_epsilon (A_(FF_p)) >= psignrk_epsilon (A_(FF_p)) = Omega((log N) / (log log N + log(1\/gamma))), $
_quadratically improving BHKR26's bound of $Omega(sqrt((log N) \/ (log log N)))$ for $signrk_epsilon (A_(FF_p))$._

*Theorem 2 (Product-Distribution Min-Norm Sample-Compression Bound).* _Let $A in {-1, 1}^(m times n)$ and let $mu = mu_X times mu_Y$ be any *product* probability distribution on $[m] times [n]$. For every integer $d >= 1$, every integer $s >= d$, and every real matrix $B in RR^(m times n)$ of rank at most $d$,_
$ 2 PP_((i, j) tilde mu) [sgn(B_(i, j)) = A_(i, j)] - 1 <= (2 d) / (s + 1) + lambda_mu (A) ((2 e s) / d)^(d\/2). $
_Consequently, for any $gamma in (0, 1]$ with $2 PP_mu [sgn(B_(i, j)) = A_(i, j)] - 1 >= gamma$, setting $s := ceil(4 d \/ gamma')$ for the exact advantage $gamma' := 2 PP_mu [sgn(B_(i, j)) = A_(i, j)] - 1 >= gamma$ yields_
$ gamma / 2 <= gamma' / 2 <= lambda_mu (A) ((10 e) / gamma')^(d\/2) <= lambda_mu (A) ((10 e) / gamma)^(d\/2). $
_In particular, for any $n times n$ sign matrix $A$ under $mu = unif([n] times [n])$ (where $lambda_mu (A) = norm(A)_"op" \/ n$), we obtain $signrk_epsilon (A) >= psignrk_epsilon (A) = Omega(log(n \/ norm(A)_"op") \/ (1 + log(1\/gamma)))$, quadratically improving BHKR26 Corollary 1.5's $Omega_epsilon (sqrt(log(n \/ norm(A)_"op") \/ log log n))$ to $Omega_epsilon (log(n \/ norm(A)_"op"))$._

*Corollary 2 (Arbitrary Hadamard Matrices).* _Let $H in {-1, 1}^(N times N)$ ($N = 2^m$) be *any* Hadamard matrix (not necessarily Sylvester), and let $mu = unif([N] times [N])$. For every $gamma in (0, 1]$ and every rank-$<= d$ real matrix $B$ ($d >= 1$) satisfying $PP_mu [sgn(B_(i, j)) = H_(i, j)] >= (1 + gamma)\/2$ (and in particular for $d = psignrk_((1 - gamma)\/2)(H) <= signrk_((1 - gamma)\/2)(H)$),_
$ d >= max{1, (m - 2 log_2 (2\/gamma)) / (log_2 (10 e \/ gamma))} = Omega(m / (1 + log(1\/gamma))). $
_Specifically:_
- _at constant advantage $gamma = Theta(1)$, $d = Omega(m)$ (linear in $m$, with no $log m$ loss);_
- _at inverse-polynomial advantage $gamma = 1 \/ op("poly")(m)$, $d = Omega(m \/ log m)$ (a polynomial gain in $m$ over BHKR26's $Omega(gamma^2 m \/ log(1\/gamma))$ bound);_
- _at exponentially small advantage $gamma = 2^(-delta m)$ for any constant $delta in (0, 1\/2)$, $d = Omega((1 - 2 delta) \/ delta)$ (hence $Omega(1\/delta)$ for $delta <= 1\/4$);_
- _whenever $gamma > lambda_mu (H) = 2^(-m\/2)$, the $d = 1$ base case of Theorem 1 gives $d >= 2$ (remaining non-vacuous down to the extreme endpoint $gamma = Theta(2^(-m\/2))$, where Theorem 2 gives $Omega(1)$)._

*Remark (Product vs. non-product distributions).* Theorem 2 achieves better dependence on $d$ for large $d$ than Theorem 1 on product distributions (removing the $d^d$ factor), but it applies *only* to product distributions $mu = mu_X times mu_Y$: under a non-product distribution, distinct rows compressed to the same vector $w^((t))$ have row-dependent disagreement sets, so one cannot control the discrepancy $mu - mu_X times mu_Y$ on the union of disagreements via $eta_mu$. Theorem 1's geometric cutting method avoids this obstruction by assigning every row in a simplex $Delta_t$ the *same* conflict set $C_t^"bad"$, which is why Theorem 1 is essential for non-product distributions such as Corollary 1.

= Spectral-cutting bound for general distributions (Theorem 1)

== Base case ($d = 1$)

If $rank(B) <= 1$, write $B_(i, j) = u_i v_j$ with $u in RR^m$ and $v in RR^n$. Perturbing any zero entries of $u$ and $v$ to $plus.minus delta$ yields $M'_(i, j) := sgn(u'_i) sgn(v'_j) = f(i) g(j)$ with $f in {-1, 1}^m$ and $g in {-1, 1}^n$, so $norm(f)_(L^2 (mu_X)) = norm(g)_(L^2 (mu_Y)) = 1$ and $bb(1)[sgn(B_(i, j)) = A_(i, j)] <= bb(1)[M'_(i, j) = A_(i, j)] = (1 + M'_(i, j) A_(i, j))\/2$ (even where $B_(i, j) = 0$). Taking expectation over $(i, j) tilde mu$ gives $2 PP_mu [sgn(B_(i, j)) = A_(i, j)] - 1 <= EE_mu [M' A] = sum_(i, j) mu(i, j) A_(i, j) f(i) g(j) <= lambda_mu (A)$.

== General-position perturbation and projective reduction ($d >= 2$)

Now let $d >= 2$, set $k := d - 1 >= 1$, and write $B = U V^T$ with rows $u_1, dots, u_m in RR^d$ and columns $v_1, dots, v_n in RR^d$. We perform a three-stage perturbation in strict order so that all geometric objects are fixed before avoiding their lower-dimensional faces:
1. *Initial perturbation of rows and columns:* Apply a generic orthogonal rotation of $RR^d$ and an infinitesimal perturbation of $u_1, dots, u_m$ and $v_1, dots, v_n$ to $u_1^((0)), dots, u_m^((0))$ and $v'_1, dots, v'_n$ such that:
   - $(u_i^((0)))_d != 0$ for every $i in [m]$ and $(v'_j)_(1..k) != 0$ for every $j in [n]$;
   - $chevron.l u_i^((0)), v'_j chevron.r != 0$ for all $(i, j) in [m] times [n]$, preserving every nonzero sign of $B_(i, j) = chevron.l u_i, v_j chevron.r$;
   - the affine hyperplanes $H_j := {x in RR^k : sum_(ell=1)^k x_ell (v'_j)_ell + (v'_j)_d = 0}$ ($j in [n]$) are in general position in $RR^k$ (no $k + 1$ share a point, and any $k$ intersect in a unique point), and the coordinate functional $x_1$ is injective on all vertices of the arrangement $calA({H_1, dots, H_n})$.
2. *Choice of generic bounded polytope $B_0$:* Let $tilde(u)_i^((0)) := (u_i^((0)))_d^(-1) ((u_i^((0)))_1, dots, (u_i^((0)))_k) in RR^k$ be the projected rows. Choose $L > 0$ large enough that $[-L, L]^k$ contains all $tilde(u)_1^((0)), dots, tilde(u)_m^((0))$ in its interior, and infinitesimally tilt its $2 k$ facet-supporting hyperplanes to obtain a set $calB$ of $2 k$ hyperplanes bounding a bounded $k$-polytope $B_0 subset RR^k$ such that:
   - $tilde(u)_i^((0)) in intop(B_0)$ for every $i in [m]$;
   - $calB union {H_1, dots, H_n}$ is in general position in $RR^k$, and $x_1$ is injective on all vertices of $calA(calB union {H_1, dots, H_n})$.
3. *Final row perturbation off internal triangulation faces:* Now that $B_0$, $calB$, and $\{H_1, dots, H_n\}$ are completely fixed, the union of all internal $(k - 1)$-faces of the bottom-vertex triangulations $calT_k (calL; B_0)$ (defined below) across all finitely many subsets $calB subset.eq calL subset.eq calB union {H_1, dots, H_n}$ is a finite union of affine $(k - 1)$-dimensional subsets of $RR^k$ (hence of measure zero). Infinitesimally perturb $u_1^((0)), dots, u_m^((0))$ to $u'_1, dots, u'_m$ so that $(u'_i)_d != 0$, all strict signs $sgn chevron.l u'_i, v'_j chevron.r = sgn chevron.l u_i^((0)), v'_j chevron.r$ are preserved, and each projected point $tilde(u)_i := (u'_i)_d^(-1) ((u'_i)_1, dots, (u'_i)_k)$ lies in $intop(B_0)$ and avoids every such internal $(k - 1)$-face.

Define $M'_(i, j) := sgn chevron.l u'_i, v'_j chevron.r in {-1, 1}$. As in the $d = 1$ case, $2 PP_mu [sgn(B_(i, j)) = A_(i, j)] - 1 <= EE_mu [M' A]$, so it suffices to upper-bound $|EE_mu [M' A]|$. Writing $sigma_i := sgn((u'_i)_d) in {-1, 1}$, the identity
$ chevron.l u'_i, v'_j chevron.r = (u'_i)_d dot (chevron.l tilde(u)_i, (v'_j)_(1..k) chevron.r + (v'_j)_d) $
implies that whenever a closed $k$-simplex $Delta subset B_0$ is *not crossed* by $H_j$—meaning $H_j inter intop(Delta) = emptyset$—the affine form $x |-> chevron.l x, (v'_j)_(1..k) chevron.r + (v'_j)_d$ has a constant nonzero sign $tau_(Delta, j) in {-1, 1}$ on $intop(Delta)$, and therefore $M'_(i, j) = sigma_i dot tau_(Delta, j)$ for every $i in [m]$ with $tilde(u)_i in intop(Delta)$.

== Bottom-vertex triangulation of general bounded polytopes

A hyperplane slice of a bounded polytope is a general bounded polytope (not necessarily a box), so we define bottom-vertex triangulations directly for general bounded polytopes (cf. Chazelle \[6\]). Let $P_0 subset RR^k$ be a bounded $k$-polytope whose facets are supported by a protected subset $calB_0 subset.eq calL$, where $calL$ is a finite set of hyperplanes in general position in $RR^k$ with $x_1$ injective on all vertices of $calA(calL)$. Define the *bottom-vertex triangulation* $calT_k (calL; P_0)$ recursively on $k$:
- For $k = 1$, $P_0$ is a bounded closed interval, and the points of $calL$ lying in $P_0$ partition $P_0$ into closed intervals ($1$-simplices).
- For $k >= 2$, $calA(calL)$ partitions $P_0$ into bounded $k$-polytopes (cells) $P subset.eq P_0$. Each cell $P$ has a unique *bottom vertex* $v(P) := argmin_(x in P) x_1$. For each facet $F$ of $P$ not containing $v(P)$ (supported by a unique $H_F in calL$), the slice $P_0 inter H_F$ is a non-empty bounded $(k - 1)$-polytope in the affine $(k - 1)$-space $H_F tilde.eq RR^(k - 1)$ whose facets are supported by the non-empty restricted hyperplanes $calB_0 bar.v_(H_F) := {H inter H_F : H in calB_0 without {H_F}, \, H inter H_F != emptyset}$. Moreover, $calL bar.v_(H_F) := {H inter H_F : H in calL without {H_F}, \, H inter H_F != emptyset}$ is in general position in $H_F$, and since every vertex of $calA(calL bar.v_(H_F))$ is a vertex of $calA(calL)$, the restriction of $x_1$ to $H_F$ is injective on all vertices of $calA(calL bar.v_(H_F))$. Triangulate $P_0 inter H_F$ via $calT_(k - 1)(calL bar.v_(H_F); P_0 inter H_F)$, and for every $(k - 1)$-simplex $tau in calT_(k - 1)(calL bar.v_(H_F); P_0 inter H_F)$ contained in $F$, cone $tau$ to $v(P)$ to form the $k$-simplex $Delta = conv(v(P) union tau)$.

*Lemma 2.1 (Simplex Count via All Bounded Cells).* _Let $calL$ be a set of $M >= 1$ hyperplanes in general position in $RR^k$ with $x_1$ injective on all vertices of $calA(calL)$, and let $P_0 subset RR^k$ be any bounded $k$-polytope whose facets are supported by hyperplanes in $calL$. Then_
$ abs(calT_k (calL; P_0)) <= N_k (M) <= 2^(k - 1) M^k, $
_where $N_k (M)$ denotes the maximum total number of $k$-simplices in the bottom-vertex triangulation of *all* bounded $k$-cells of an arrangement of $M$ hyperplanes in general position in $RR^k$._

*Proof.* Every cell $P subset.eq P_0$ is a bounded $k$-cell of $calA(calL)$, and every slice $P_0 inter H$ ($H in calL$) is a bounded $(k - 1)$-polytope whose cells are bounded $(k - 1)$-cells of $calA(calL bar.v_H)$, so $|calT_k (calL; P_0)| <= N_k (M)$. For $k = 1$, $M$ points in $RR$ form at most $max(M - 1, 0) <= M$ bounded intervals, so $N_1 (M) <= M$. For $k >= 2$, every $k$-simplex $Delta = conv(v(P) union tau)$ in the triangulation of all bounded $k$-cells of $calA(calL)$ arises from a bounded $(k - 1)$-simplex $tau$ on some hyperplane $H in calL$ (which is a $(k - 1)$-simplex in the triangulation of all bounded $(k - 1)$-cells of $calA(calL bar.v_H)$, an arrangement of at most $M - 1$ hyperplanes in $H tilde.eq RR^(k - 1)$). Each such $tau$ lies on the boundary of at most $2$ bounded $k$-cells of $calA(calL)$ (one on each side of $H$), and each bounded $k$-cell $P$ has a unique bottom vertex $v(P)$. Hence $N_k (M) <= 2 M dot N_(k - 1)(M - 1)$. Unrolling the recursion gives $N_k (M) <= 2^(k - 1) M (M - 1) dots.c (M - k + 1) <= 2^(k - 1) M^k$. #h(1fr) $square$

*Lemma 2.2 (Defining Hyperplanes for General Bounded Polytopes).* _Let $P_0 subset RR^k$ be a bounded $k$-polytope with protected facet-supporting hyperplanes $calB_0 subset.eq calL$. Every $k$-simplex $Delta in calT_k (calL; P_0)$ has a defining subset $D(Delta) subset.eq calL$ of size $|D(Delta)| <= q(k) := k(k + 3) \/ 2$ such that for every $H' in calL without (calB_0 union D(Delta))$, we have $Delta in calT_k (calL without {H'}; P_0)$._

*Proof.* We proceed by induction on $k$. For $k = 1$, $P_0$ is a bounded closed interval and any $1$-simplex $Delta = [a, b] in calT_1 (calL; P_0)$ is defined by its $2 = q(1)$ endpoints $D(Delta) := {a, b} subset.eq calL$; removing any $H' in calL without (calB_0 union D(Delta))$ neither removes $a, b$ nor inserts a point into $(a, b)$, so $Delta in calT_1 (calL without {H'}; P_0)$.

For $k >= 2$, write $Delta = conv(v(P) union tau)$, where $P subset.eq P_0$ is a bounded $k$-cell of $calA(calL)$, $v(P)$ is the unique intersection of $k$ hyperplanes $D_0 subset.eq calL$, $F = P inter H_F$ is a facet of $P$ not containing $v(P)$ supported by $H_F in calL$, and $tau in calT_(k - 1)(calL bar.v_(H_F); P_0 inter H_F)$ satisfies $tau subset.eq F$. Applying the induction hypothesis inside $H_F tilde.eq RR^(k - 1)$ to the bounded $(k - 1)$-polytope $P_0 inter H_F$ with protected set $calB_0 bar.v_(H_F)$ (ignoring empty slices) yields a defining subset of $calL bar.v_(H_F)$ of size at most $q(k - 1)$; lifting each element to its unique parent hyperplane in $calL without {H_F}$ (unique by general position) gives $D_(k - 1) subset.eq calL without {H_F}$ with $|D_(k - 1)| <= q(k - 1)$. Set $D(Delta) := D_0 union {H_F} union D_(k - 1)$, so $|D(Delta)| <= k + 1 + q(k - 1) = k(k + 3)\/2 = q(k)$.

Now let $H' in calL without (calB_0 union D(Delta))$. Because $H' in.not calB_0$, removing $H'$ leaves $P_0$ unchanged and enlarges $P$ to a unique bounded $k$-cell $P_"new" supset.eq P$ of $calA(calL without {H'})$ inside $P_0$:
1. Since $v(P)$ uniquely minimizes the linear functional $x_1$ on $P$, it uniquely minimizes $x_1$ on the entire closed cone $K$ cut out by the $k$ halfspaces of $D_0$ containing $P$. Because $H' in.not D_0$, we have $P subset.eq P_"new" subset.eq K$, so $v(P_"new") = v(P)$.
2. Because $H' != H_F$, $P_"new"$ remains on the same side of $H_F$ as $P$, so $F_"new" := P_"new" inter H_F$ is a facet of $P_"new"$ containing $F$ (hence containing $tau$) and not containing $v(P_"new") = v(P)$.
3. If $H' inter H_F = emptyset$, then $(calL without {H'}) bar.v_(H_F) = calL bar.v_(H_F)$, so $tau in calT_(k - 1)((calL without {H'}) bar.v_(H_F); P_0 inter H_F)$ trivially. If $H' inter H_F != emptyset$, then $H' inter H_F in.not calB_0 bar.v_(H_F)$ (since $H' in.not calB_0$ and general position ensures distinct intersections) and $H' inter H_F$ is not in the defining set of $tau$ (since $H' in.not D_(k - 1)$), so by the induction hypothesis $tau in calT_(k - 1)((calL without {H'}) bar.v_(H_F); P_0 inter H_F)$.

Therefore $Delta = conv(v(P_"new") union tau) in calT_k (calL without {H'}; P_0)$. #h(1fr) $square$

== Backwards analysis, weighted spectral discrepancy, and completion of Theorem 1

Fix $r >= 1$ and set $s := ceil(q(k) r) - 1 >= 1$ (since $k >= 1$ implies $q(k) >= 2$). Draw an ordered sample $S = (H_(j_1), dots, H_(j_s))$ of $s$ hyperplanes i.i.d. from $mu_Y$, and write $calT(S) := calT_k (setop(S) union calB; B_0)$ with simplices $Delta_1, dots, Delta_T$. By our stage-3 perturbation, every projected row $tilde(u)_i$ ($i in [m]$) lies in the interior of a *unique* simplex $Delta_S (tilde(u)_i) in calT(S)$.

*Lemma 2.3 (Expected Uncovered Product Mass via Backwards Analysis).* _For every $i in [m]$,_
$ PP_(S, \, h tilde mu_Y) [h inter intop(Delta_S (tilde(u)_i)) != emptyset] <= (q(k)) / (s + 1) <= 1 / r. $

*Proof.* Following Seidel \[5\], draw $S' = (H_(j_1), dots, H_(j_(s+1)))$ i.i.d. from $mu_Y$ and an independent uniform index $a tilde unif([s + 1])$; put $h := H_(j_a)$ and $S := S' without {a}$. Then $(S, h)$ has distribution $mu_Y^(times.o s) times mu_Y$. If $h$ crosses $Delta_S (tilde(u)_i)$ (i.e., $h inter intop(Delta_S (tilde(u)_i)) != emptyset$), then $Delta_S (tilde(u)_i) != Delta_(S') (tilde(u)_i)$ because $h in setop(S')$ cannot intersect $intop(Delta_(S') (tilde(u)_i))$. Since $calT(S)$ triangulates $B_0$ and $tilde(u)_i in intop(Delta_(S') (tilde(u)_i))$, we must have $Delta_(S') (tilde(u)_i) in.not calT(S)$. By Lemma 2.2 (with $P_0 = B_0$, $calB_0 = calB$), this can happen only if $h$ occurs *once* in $S'$ and $h in D(Delta_(S') (tilde(u)_i))$, which holds for at most $|D(Delta_(S') (tilde(u)_i))| <= q(k)$ indices $a in [s + 1]$. Averaging over $a$ and $S'$ yields $<= q(k) \/ (s + 1) <= 1\/r$. #h(1fr) $square$

For each $Delta_t in calT(S)$, define $R_t := {i in [m] : tilde(u)_i in intop(Delta_t)}$ and $C_t^"bad" := {j in [n] : H_j inter intop(Delta_t) != emptyset}$. By Lemma 2.3 and linearity of expectation over $i tilde mu_X$,
$ EE_S [sum_(t=1)^T mu_X (R_t) mu_Y (C_t^"bad")] = sum_(i=1)^m mu_X (i) PP_(S, h tilde mu_Y) [h inter intop(Delta_S (tilde(u)_i)) != emptyset] <= 1 / r. $
Hence there exists a *deterministic* sample $S$ with $U(S) := sum_(t=1)^T mu_X (R_t) mu_Y (C_t^"bad") <= 1\/r$. Since $d >= 2$ ($k = d - 1 >= 1$) and $r >= 1$, the number of hyperplanes in $setop(S) union calB$ is at most
$ s + 2 k <= ((d - 1)(d + 2)) / 2 r + 2(d - 1) <= (d^2 + 5 d - 6) / 2 r <= 2 d^2 r, $
where the last step uses $d^2 + 5 d - 6 <= 4 d^2$ (i.e., $3 d^2 - 5 d + 6 > 0$ for all $d >= 2$). By Lemma 2.1,
$ T <= 2^(d - 2) (2 d^2 r)^(d - 1) = 1 / 2 (4 d^2 r)^(d - 1) ==> sqrt(T) <= 1 / sqrt(2) (2 d sqrt(r))^(d - 1). $

For this deterministic sample $S$, partition $[m] times [n]$ into *uncovered* pairs $union.big_(t=1)^T (R_t times C_t^"bad")$ and *covered* pairs $union.big_(t=1)^T (R_t times C_t^"good")$, where $C_t^"good" := [n] without C_t^"bad"$.
1. *Uncovered mass:* Writing $mu(i, j) = mu_X (i) mu_Y (j) + (mu(i, j) - mu_X (i) mu_Y (j))$, applying the definition of $eta_mu$ to $bb(1)_(R_t)$ and $bb(1)_(C_t^"bad")$ (whose $L^2 (mu_X)$ and $L^2 (mu_Y)$ norms are $sqrt(mu_X (R_t))$ and $sqrt(mu_Y (C_t^"bad"))$), and applying Cauchy–Schwarz over $t in [T]$ gives
   $ mu("uncovered") <= sum_(t=1)^T (mu_X (R_t) mu_Y (C_t^"bad") + eta_mu sqrt(mu_X (R_t) mu_Y (C_t^"bad"))) <= U(S) + eta_mu sqrt(T dot U(S)) <= 1 / r + eta_mu sqrt(T / r). $
2. *Tightened covered correlation:* On each simplex $Delta_t$, for every $(i, j) in R_t times C_t^"good"$, we have $M'_(i, j) = sigma_i dot tau_(t, j)$, where $sigma_i = sgn((u'_i)_d) in {-1, 1}$ and $tau_(t, j) in {-1, 1}$ is the constant sign of $x |-> chevron.l x, (v'_j)_(1..k) chevron.r + (v'_j)_d$ on $intop(Delta_t)$. Set $f_t (i) := bb(1)_(R_t)(i) sigma_i$ and $g_t (j) := bb(1)_(C_t^"good")(j) tau_(t, j)$, so $norm(f_t)_(L^2 (mu_X)) = sqrt(mu_X (R_t))$ and $norm(g_t)_(L^2 (mu_Y)) = sqrt(mu_Y (C_t^"good")) <= 1$. Applying $lambda_mu (A)$ *once per $t$* and then Cauchy–Schwarz with $sum_(t=1)^T mu_X (R_t) = 1$ yields
   $ abs(sum_("covered") mu(i, j) M'_(i, j) A_(i, j)) = abs(sum_(t=1)^T sum_(i, j) mu(i, j) A_(i, j) f_t (i) g_t (j)) <= lambda_mu (A) sum_(t=1)^T sqrt(mu_X (R_t)) <= lambda_mu (A) sqrt(T). $

Combining (1) and (2) and substituting $sqrt(T) <= (1\/sqrt(2)) (2 d sqrt(r))^(d - 1)$ yields
$ 2 PP_mu [sgn(B_(i, j)) = A_(i, j)] - 1 <= mu("uncovered") + abs(sum_("covered") mu(i, j) M'_(i, j) A_(i, j)) <= 1 / r + ((lambda_mu (A)) / sqrt(2) + eta_mu / sqrt(2 r)) (2 d sqrt(r))^(d - 1). $
Finally, when $gamma := 1 - 2 epsilon > lambda_mu (A)$, the $d = 1$ base case forces $d >= 2$; setting $r = 2\/gamma >= 2$ gives $1\/sqrt(2) + 1\/sqrt(2 r) <= 1\/sqrt(2) + 1\/2 < sqrt(2)$, whence $gamma \/ 2 <= sqrt(2) Lambda_mu (A) (2 sqrt(2) d \/ sqrt(gamma))^(d - 1)$, completing the proof of Theorem 1. #h(1fr) $square$

= VC-dimension-2 point-line incidences over $FF_p$ (Corollary 1)

*Proof of Corollary 1.* Let $p$ be a prime, $N = p^2$, and let $I in {0, 1}^(N times N)$ be the $0\/1$ incidence matrix between points $(x, y) in FF_p^2$ and non-vertical affine lines $y = a x + b$ ($(a, b) in FF_p^2$), so $A_(FF_p) = 2 I - J$ (where $J$ is the $N times N$ all-ones matrix).

*Step 1 ($VC(A_(FF_p)) = VC^*(A_(FF_p)) = 2$).* To see $VC(A_(FF_p)) >= 2$, pick any two points $P_1 = (x_1, y_1)$ and $P_2 = (x_2, y_2)$ in $FF_p^2$ with $x_1 != x_2$ (possible for every prime $p >= 2$). Let $ell_0 : y = a x + b$ be the unique non-vertical line through $P_1$ and $P_2$, where $a = (y_2 - y_1)(x_2 - x_1)^(-1)$ and $b = y_1 - a x_1$. All four sign patterns on $\{P_1, P_2\}$ are realized by non-vertical lines:
- $(+1, +1)$ by $ell_0$;
- $(+1, -1)$ by any line through $P_1$ with slope $a' != a$ (exists since $p >= 2$);
- $(-1, +1)$ by any line through $P_2$ with slope $a' != a$;
- $(-1, -1)$ by any parallel line $y = a x + b''$ with $b'' != b$ (exists since $p >= 2$, and misses both $P_1$ and $P_2$).

To see $VC(A_(FF_p)) <= 2$, suppose three distinct points $P_1, P_2, P_3 in FF_p^2$ were shattered. Realizing $(+1, +1, +1)$ requires all three points to lie on a single non-vertical line $ell_0$; hence $P_1, P_2, P_3$ have pairwise distinct $x$-coordinates. In particular, $P_1$ and $P_2$ determine a *unique* non-vertical line, which must be $ell_0$—and $ell_0$ also contains $P_3$, making $(+1, +1, -1)$ impossible. Thus $VC(A_(FF_p)) = 2$. By affine point-line duality, the incidence equation $y = a x + b$ is equivalent to $b = (-x) a + y$, so $A_(FF_p)^T$ is isomorphic to $A_(FF_p)$ under the bijections $(x, y) |-> (-x, y)$ and $(a, b) |-> (a, b)$. Hence $VC^*(A_(FF_p)) = VC(A_(FF_p)^T) = 2$.

*Step 2 (Exact spectral parameters $lambda_mu (A_(FF_p))$ and $eta_mu$).* Every point lies on $p$ non-vertical lines (one per slope $a in FF_p$) and every non-vertical line contains $p$ points (one per $x in FF_p$), so $I J = J I = p J$ and $I$ has $p^3$ ones and $p^4 - p^3$ zeros. Under the balanced distribution $mu$ ($1 \/ (2 p^3)$ on incidences, $1 \/ (2 p^3 (p - 1))$ on non-incidences), each row and column sum is $p dot 1\/(2 p^3) + (p^2 - p) dot 1\/(2 p^3 (p - 1)) = 1\/p^2 = 1\/N$, so $mu_X = mu_Y = unif([N])$. Consequently, for any matrix $W in RR^(N times N)$,
$ sup_(norm(f)_(L^2 (mu_X)) <= 1, \, norm(g)_(L^2 (mu_Y)) <= 1) abs(f^T W g) = N norm(W)_"op". $

Set $K := I - (1\/p) J$. Two distinct lines $(a_1, b_1) != (a_2, b_2)$ share $0$ points if $a_1 = a_2$ (parallel) and $1$ point if $a_1 != a_2$, while every line has $p$ points. Hence $K^T K = I^T I - (1\/p) I^T J - (1\/p) J I + (1\/p^2) J^2 = I^T I - J$ has diagonal entries $p - 1$, off-diagonal entries $-1$ between parallel lines, and $0$ between non-parallel lines; that is, $K^T K = I_p times.o (p I_p - J_p)$. Since $p I_p - J_p$ has eigenvalues $p$ (multiplicity $p - 1$) and $0$ (multiplicity $1$), we obtain $norm(K)_"op" = sqrt(p)$.

Now inspect the matrices $W_"disc"$ with entries $mu(i, j) (A_(FF_p))_(i, j)$ and $W_"dep"$ with entries $mu(i, j) - 1\/p^4$:
$ W_"disc" = (1 / (2 p^3) + 1 / (2 p^3 (p - 1))) I - 1 / (2 p^3 (p - 1)) J = 1 / (2 p^2 (p - 1)) (I - 1 / p J) = 1 / (2 p^2 (p - 1)) K, $
$ W_"dep" = (p - 2) / (2 p^4) I - (p - 2) / (2 p^4 (p - 1)) (J - I) = (1 - 2 / p) W_"disc". $
Multiplying operator norms by $N = p^2$ gives
$ lambda_mu (A_(FF_p)) = p^2 dot sqrt(p) / (2 p^2 (p - 1)) = 1 / (2(1 - 1\/p) sqrt(p)) <= 1 / sqrt(p) = N^(-1\/4), $
since $2(1 - 1\/p) >= 1$ for every prime $p >= 2$, and $eta_mu = (1 - 2\/p) lambda_mu (A_(FF_p)) < lambda_mu (A_(FF_p))$, so $Lambda_mu (A_(FF_p)) = lambda_mu (A_(FF_p)) <= N^(-1\/4)$.

*Step 3 (Application of Theorem 1).* For any $gamma = 1 - 2 epsilon in (N^(-1\/4), 1]$, Theorem 1 gives $d := psignrk_epsilon (A_(FF_p)) >= 2$ and
$ (d - 1) log_2 ((2 sqrt(2) \, d) / sqrt(gamma)) >= 1 / 4 log_2 N - log_2 ((2 sqrt(2)) / gamma). $
If $d >= log_2 N$, the desired lower bound holds trivially; otherwise $log_2 (2 sqrt(2) d \/ sqrt(gamma)) = O(log log N + log(1\/gamma))$, so whenever $gamma >= N^(-(1\/4 - c))$ (for any constant $c > 0$, e.g. $gamma >= N^(-1\/8)$), we obtain $signrk_epsilon (A_(FF_p)) >= psignrk_epsilon (A_(FF_p)) = Omega((log N) \/ (log log N + log(1\/gamma)))$. #h(1fr) $square$

= Product-distribution min-norm sample compression (Theorem 2 and Corollary 2)

== Proof of Theorem 2

Let $mu = mu_X times mu_Y$ be a product distribution on $[m] times [n]$, and let $B = U V^T in RR^(m times n)$ have rank at most $d >= 1$, with rows $u_1, dots, u_m in RR^d$ and columns $v_1, dots, v_n in RR^d$.

1. *Strict-sign perturbation:* Infinitesimally perturb $u_1, dots, u_m$ and $v_1, dots, v_n$ to $u'_1, dots, u'_m$ and $v'_1, dots, v'_n$ so that $chevron.l u'_i, v'_j chevron.r != 0$ for all $(i, j) in [m] times [n]$ and all nonzero signs of $B$ are preserved. Let $M'_(i, j) := sgn chevron.l u'_i, v'_j chevron.r in {-1, 1}$, so $2 PP_mu [sgn(B_(i, j)) = A_(i, j)] - 1 <= EE_mu [M' A]$.

2. *Unique minimum-norm compressor:* Fix an integer $s >= d$ and draw an ordered sample $S = (j_1, dots, j_s) in [n]^s$ of $s$ columns i.i.d. from $mu_Y$. For each row $i in [m]$, the closed convex feasible set
   $ calF_i (S) := {w in RR^d : M'_(i, j_r) chevron.l w, v'_(j_r) chevron.r >= 1 "for all" r in [s]} $
   is non-empty because $c_i u'_i in calF_i (S)$ for $c_i := (min_(j in [n]) |chevron.l u'_i, v'_j chevron.r|)^(-1) > 0$. By strict convexity and coercivity of $w |-> (1\/2) norm(w)_2^2$, there is a *unique* minimum-Euclidean-norm vector
   $ w_i (S) := argmin_(w in calF_i (S)) 1 / 2 norm(w)_2^2. $

3. *KKT optimality and conic Carathéodory:* Put $z_r := M'_(i, j_r) v'_(j_r) in RR^d$. Since $calF_i (S)$ is polyhedral (defined by linear inequalities), KKT optimality is necessary and sufficient for $w^* := w_i (S)$: there exist multipliers $alpha_1, dots, alpha_s >= 0$ with $w^* = sum_(r=1)^s alpha_r z_r$ and $alpha_r (chevron.l w^*, z_r chevron.r - 1) = 0$ for all $r in [s]$. Thus $w^* in cone({z_r : r in A})$, where $A := {r in [s] : chevron.l w^*, z_r chevron.r = 1}$ is the set of tight constraints. By Carathéodory's theorem for cones in $RR^d$, there exists a subset $I subset.eq A$ of size $|I| <= d$ and multipliers $beta_r >= 0$ ($r in I$) such that $w^* = sum_(r in I) beta_r z_r$. These multipliers satisfy the KKT conditions for the reduced subproblem on $S_I := (j_r)_(r in I)$, so by uniqueness $w^*$ is also the unique minimizer on $S_I$. Consequently, for any subsample $S'$ with $S_I subset.eq S' subset.eq S$, $w^*$ is feasible for $S'$ and achieves the minimum possible norm $norm(w_i (S_I))_2$, whence $w_i (S') = w^*$. In particular, deleting any sampled coordinate $r in [s] without I$ leaves $w_i (S)$ unchanged.

4. *Exchangeability (valid even with repeated columns):* Draw $S' = (j_1, dots, j_(s+1)) in [n]^(s+1)$ i.i.d. from $mu_Y$ and an independent uniform index $a tilde unif([s + 1])$; put $j := j_a$ and $S := S' without {a}$. For any fixed row $i in [m]$ and fixed $S'$, let $I' subset.eq [s + 1]$ ($|I'| <= d$) be a Carathéodory support set for $w_i (S')$. For every $a in [s + 1] without I'$, we have $w_i (S' without {a}) = w_i (S')$, and hence $M'_(i, j_a) chevron.l w_i (S' without {a}), v'_(j_a) chevron.r = M'_(i, j_a) chevron.l w_i (S'), v'_(j_a) chevron.r >= 1 > 0$. Thus $PP_(S, j tilde mu_Y) [M'_(i, j) chevron.l w_i (S), v'_j chevron.r <= 0] <= d \/ (s + 1)$ for every $i in [m]$. Averaging over $i tilde mu_X$ (using that $mu = mu_X times mu_Y$ is a product distribution!) gives a *deterministic* sample $S in [n]^s$ such that
   $ PP_((i, j) tilde mu) [tilde(M)_(i, j) != M'_(i, j)] <= d / (s + 1), $
   where $tilde(M)_(i, j) := sgn_+ (chevron.l w_i (S), v'_j chevron.r) in {-1, 1}$ settles ties deterministically via $sgn_+ (z) := +1$ if $z >= 0$ and $-1$ if $z < 0$.

5. *Counting distinct compressed vectors:* For this fixed sample $S = (j_1, dots, j_s)$, each $w_i (S)$ is uniquely determined by its support index set $I subset.eq [s]$ ($|I| <= d$) and the sign pattern $(M'_(i, j_r))_(r in I) in {-1, 1}^I$. Since $s >= d >= 1$, the number $T$ of distinct vectors in $\{w_i (S) : i in [m]\}$ satisfies
   $ T <= sum_(t=0)^d 2^t binom(s, t) <= 2^d (s / d)^d sum_(t=0)^d binom(s, t) (d / s)^t <= 2^d (s / d)^d (1 + d / s)^s <= ((2 e s) / d)^d. $

6. *Correlation loss and spectral bound:* Because $M'_(i, j), tilde(M)_(i, j), A_(i, j) in {-1, 1}$, we have $|M'_(i, j) A_(i, j) - tilde(M)_(i, j) A_(i, j)| = 2 dot bb(1)[tilde(M)_(i, j) != M'_(i, j)]$, so $EE_mu [M' A] <= EE_mu [tilde(M) A] + 2 d \/ (s + 1)$. Partition $[m] = R_1 union.sq dots.c union.sq R_T$ according to the distinct values $w^((1)), dots, w^((T))$ of $w_i (S)$. On each $R_t$, $tilde(M)_(i, j) = g_t (j) := sgn_+ (chevron.l w^((t)), v'_j chevron.r) in {-1, 1}$ depends only on $j$ and satisfies $norm(g_t)_(L^2 (mu_Y)) = 1$. Applying $lambda_mu (A)$ once per $t$ and Cauchy–Schwarz gives
   $ abs(EE_mu [tilde(M) A]) = abs(sum_(t=1)^T sum_(i, j) mu(i, j) A_(i, j) bb(1)_(R_t)(i) g_t (j)) <= lambda_mu (A) sum_(t=1)^T sqrt(mu_X (R_t)) <= lambda_mu (A) sqrt(T) <= lambda_mu (A) ((2 e s) / d)^(d\/2). $
   Combining the two bounds gives $2 PP_mu [sgn(B_(i, j)) = A_(i, j)] - 1 <= 2 d \/ (s + 1) + lambda_mu (A) (2 e s \/ d)^(d\/2)$.

Finally, suppose $gamma' := 2 PP_mu [sgn(B_(i, j)) = A_(i, j)] - 1 >= gamma$ with $gamma in (0, 1]$. Set $s := ceil(4 d \/ gamma')$. Since $d >= 1 >= gamma'$, we have $s >= 4 d >= d$, $2 d \/ (s + 1) < gamma' \/ 2$, and $s < 4 d \/ gamma' + 1 <= 5 d \/ gamma'$, so $2 e s \/ d < 10 e \/ gamma'$. Substituting and using monotonicity in $gamma' >= gamma > 0$ yields $gamma \/ 2 <= gamma' \/ 2 <= lambda_mu (A) (10 e \/ gamma')^(d\/2) <= lambda_mu (A) (10 e \/ gamma)^(d\/2)$. #h(1fr) $square$

== Why Theorem 2 is restricted to product distributions

In Step 4 of Theorem 2, exchangeability bounds the per-row error $PP_(j tilde mu_Y) [tilde(M)_(i, j) != M'_(i, j)] <= d \/ (s + 1)$ under the *marginal* distribution $mu_Y$. When $mu = mu_X times mu_Y$ is a product distribution, averaging over $i tilde mu_X$ immediately controls the joint disagreement probability $PP_((i, j) tilde mu) [tilde(M)_(i, j) != M'_(i, j)]$. For a general non-product distribution $mu$, however, two distinct rows $i_1, i_2$ compressed to the same vector $w^((t))$ (so $i_1, i_2 in R_t$) can have *different* disagreement column sets $D(i_1) != D(i_2)$ because $M'_(i, j)$ varies across $i in R_t$. Consequently, the disagreement set is not a union of $T$ rectangles $R_t times D_t$, and one cannot bound $(mu - mu_X times mu_Y)("disagreements")$ using $eta_mu$ and Cauchy–Schwarz over $t in [T]$. By contrast, Theorem 1's geometric cutting partitions the rows into simplices $Delta_t$ such that every row $i in R_t$ shares the *same* conflict set $C_t^"bad" = {j : H_j inter intop(Delta_t) != emptyset}$, allowing $eta_mu$ to control the non-product discrepancy directly.

== Proof of Corollary 2 (arbitrary Hadamard matrices)

*Proof of Corollary 2.* Let $H in {-1, 1}^(N times N)$ ($N = 2^m$) be any Hadamard matrix ($H^T H = N I_N$), and let $mu = unif([N] times [N])$. Then $mu = mu_X times mu_Y$ is a product distribution with $norm(H)_"op" = sqrt(N)$, so
$ lambda_mu (H) = N dot 1 / N^2 norm(H)_"op" = N^(-1\/2) = 2^(-m\/2). $
For any rank-$<= d$ matrix $B$ ($d >= 1$) achieving $PP_mu [sgn(B_(i, j)) = H_(i, j)] >= (1 + gamma)\/2$ ($gamma in (0, 1]$), let $gamma' := 2 PP_mu [sgn(B_(i, j)) = H_(i, j)] - 1 >= gamma$. By Theorem 2 and monotonicity in $gamma' >= gamma$, we have $gamma \/ 2 <= gamma' \/ 2 <= 2^(-m\/2) (10 e \/ gamma')^(d\/2) <= 2^(-m\/2) (10 e \/ gamma)^(d\/2)$. Taking $log_2$ of both sides and multiplying by $2$ yields
$ d log_2 ((10 e) / gamma) >= m - 2 log_2 (2 / gamma) ==> d >= max{1, (m - 2 log_2 (2\/gamma)) / (log_2 (10 e \/ gamma))}. $
To see that this is $Omega(m \/ (1 + log(1\/gamma)))$ for *all* $gamma in (0, 1]$, split at $log_2 (1\/gamma) = m\/4$:
- If $log_2 (1\/gamma) <= m\/4$ and $m >= 8$, then $m - 2 log_2 (2\/gamma) = m - 2 - 2 log_2 (1\/gamma) >= m\/2 - 2 >= m\/4$, while $log_2 (10 e \/ gamma) = log_2 (10 e) + log_2 (1\/gamma) <= 5(1 + log_2 (1\/gamma))$, so $d >= m \/ (20(1 + log_2 (1\/gamma)))$. (For $m < 8$, $d >= 1 > m \/ (8(1 + log_2 (1\/gamma)))$.)
- If $log_2 (1\/gamma) > m\/4$, then $m \/ (1 + log_2 (1\/gamma)) < 4$, so $d >= 1 > (1\/4) dot m \/ (1 + log_2 (1\/gamma))$.

Inspecting the advantage regimes:
- *Constant advantage $gamma = Theta(1)$:* $d = Omega(m)$ (linear in $m$, with no $log m$ factor), matching BHKR26's VC-dimension bound for Sylvester $H_m$ while holding for *every* Hadamard matrix and even *average-case* approximation.
- *Inverse-polynomial advantage $gamma = 1 \/ op("poly")(m)$:* $d = Omega(m \/ log m)$, achieving a polynomial gain in $m$ over BHKR26's $Omega(gamma^2 m \/ log(1\/gamma))$ bound (which becomes $O(1)$ at $gamma = O(1\/sqrt(m))$).
- *Exponentially small advantage $gamma = 2^(-delta m)$ with constant $delta in (0, 1\/2)$:* $d >= ((1 - 2 delta) m - 2) \/ (delta m + log_2 (10 e)) = Omega((1 - 2 delta) \/ delta)$ (in particular $Omega(1\/delta)$ for $delta in (0, 1\/4]$).
- *Extreme endpoint $gamma = Theta(2^(-m\/2))$:* whenever $gamma > lambda_mu (H) = 2^(-m\/2)$, the $d = 1$ base case of Theorem 1 gives $d >= 2$, while Theorem 2 remains strictly positive down to $gamma > 2 dot 2^(-m\/2)$ and gives $Omega(1)$ at the extreme endpoint $gamma = Theta(2^(-m\/2))$. #h(1fr) $square$

= Discussion: the rectangle-partition barrier

Both Theorem 1 (geometric cutting) and Theorem 2 (min-norm sample compression) approximate a rank-$<= d$ sign matrix (up to error $epsilon$) by a structured sign matrix with at most $T$ row-classes (or $T$ monochromatic rectangles), and then apply weighted spectral discrepancy to bound the correlation by $lambda_mu (A) sqrt(T)$. For $N times N$ Hadamard matrices ($N = 2^m$), Lindsey's lemma (i.e., $lambda_mu (H) = 2^(-m\/2)$) requires $T = Omega(2^m)$ to achieve constant correlation. On the other hand, an arrangement of $r$ hyperplanes in $RR^(d - 1)$ has $Theta(r^(d - 1))$ cells, so any decomposition of a rank-$d$ sign matrix into $T$ monochromatic rectangles up to error $epsilon$ satisfies $T = Omega((1\/epsilon)^d)$ in the worst case—capping all rectangle-partition and row-compression lower bounds for $psignrk_epsilon (H_m)$ (and $signrk_epsilon (H_m)$) at $d = O(m)$.

Closing the gap between $Omega(m)$ and Alman–Williams's $m^(O(sqrt(m) log(1\/epsilon)))$ upper bound \[3\] for $psignrk_epsilon (H_m)$ or $signrk_epsilon (H_m)$—or even for the real probabilistic rank $op("prank")_epsilon (H_m)$—therefore requires a genuinely non-rectangle-partition invariant of low-rank sign matrices.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] B. Chornomaz, S. Moran, and T. Waknine. _Approximate sign-rank and reductions to stochastic convex optimization._ Proceedings of the 57th Annual ACM Symposium on Theory of Computing (STOC), 2025. \
\[2\] P. Bindua, H. Hatami, S. Karimi, and R. Robere. _Lower bounds on approximate sign-rank._ Preprint, `arXiv:2605.01038v2`, May 2026. \
\[3\] J. Alman and R. Williams. _Probabilistic rank and matrix rigidity._ Proceedings of the 49th Annual ACM Symposium on Theory of Computing (STOC), 2017, pp. 641–652. \
\[4\] J. Forster. _A linear lower bound on the unbounded error probabilistic communication complexity._ Journal of Computer and System Sciences 65(4), 2002, pp. 612–625. \
\[5\] R. Seidel. _Backwards analysis of randomized geometric algorithms._ In _New Trends in Discrete and Computational Geometry_, Algorithms and Combinatorics, vol. 10, Springer, 1993, pp. 37–67. \
\[6\] B. Chazelle. _Cutting hyperplanes for divide-and-conquer._ Discrete & Computational Geometry 9(2), 1993, pp. 145–158.
