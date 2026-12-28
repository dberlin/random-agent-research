#let author = "Daniel Berlin"
#let title = "Tight Query Complexity of Testing Unate Distributions with Subcube Conditioning"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.70in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let RR = $bb(R)$
#let CC = $bb(C)$
#let EE = $bb(E)$
#let Pr = $op("Pr")$
#let Unif = $op("Unif")$
#let Rad = $op("Rad")$
#let Bin = $op("Bin")$
#let Bern = $op("Bern")$
#let Var = $op("Var")$
#let sgn = $op("sgn")$
#let supp = $op("supp")$
#let bias = $op("bias")$
#let tr = $op("tr")$
#let artanh = $op("artanh")$
#let clip = $op("clip")$
#let TV = $upright("TV")$
#let KL = $upright("KL")$
#let SUBCOND = `SUBCOND`
#let ind = $bold(1)$
#let calB = $cal(B)$
#let calD = $cal(D)$
#let calE = $cal(E)$
#let calG = $cal(G)$
#let calJ = $cal(J)$
#let calM = $cal(M)$
#let calN = $cal(N)$
#let calU = $cal(U)$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Tight Query Complexity of Testing Unate Distributions \
    with Subcube Conditioning
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/unate-subcond-lb")[github.com/dberlin/random-agent-research/unate-subcond-lb]]
]

#v(0.45em)

*Abstract.* We resolve the query complexity of testing unateness of probability distributions over $\{-1, +1\}^n$ in the subcube-conditioning (#SUBCOND) model at $tilde(Theta)(n \/ epsilon^2)$ throughout the standard parameter window of Theorem 3 ($0 < epsilon <= min(1\/36, sqrt(floor(n\/2)) \/ (5760 ceil(log_2(4 floor(n\/2)))^2))$, which covers every fixed $epsilon in (0, 1\/36]$ for all sufficiently large $n$), matching monotonicity testing up to polylogarithmic factors and closing the polynomial gap between the $tilde(O)(n^(3\/2))$ upper bound and $tilde(Omega)(n^(2\/3))$ $O(1)$-dimensional lower bound of Lee, Nadimpalli, Qiao, and Rubinfeld (`arXiv:2607.01573`, APPROX/RANDOM 2026). We establish four self-contained theorems:
(1) *Sharp Directed $L_2$ Poincaré Inequality (Theorem 1 & Corollary 1):* For every $u : \{0, 1\}^n -> RR$, $min_(w in calM_n) EE_x [(u(x) - w(x))^2] <= (1\/4) sum_(i=1)^n EE_(e in E_i) [(partial_i^- u(e))^2]$ with sharp constant $1\/4$, proved by a $10$-line induction on $n$ (a discrete hypercube counterpart to Ferreira Pinto Jr., `arXiv:2404.17882`). Applied to the Hellinger amplitude $u(x) = sqrt(2^n p(x))$ via cone projection onto $calM_sigma$, any distribution $p$ at total variation distance $>= epsilon$ from all unate distributions satisfies $sum_(i=1)^n min(B_i^+, B_i^-) >= 2 epsilon^2$, with zero logarithmic loss.
(2) *Tight #SUBCOND Unateness Tester (Theorem 2):* Using Corollary 1 and dyadic bias bucketing without ever learning the hidden orientation $sigma$, we give a *two-sided-error* #SUBCOND unateness tester using $O((n log(2 n) dot log^4(2 n\/epsilon)) \/ epsilon^2)$ queries (only full-cube samples and $1$-dimensional subcube queries; trivially accepting at $n = 1$), improving `arXiv:2607.01573` by a full $sqrt(n)$ factor. The same directed Poincaré engine immediately yields an elementary, KMS-free $O((n log^3(2 n\/epsilon)) \/ epsilon^2)$ monotonicity tester.
(3) *Unconditional Full-#SUBCOND Lower Bound (Theorem 3):* For all $n >= 64$ and $0 < epsilon <= min(1\/36, sqrt(floor(n\/2)) \/ (5760 ceil(log_2(4 floor(n\/2)))^2))$, any adaptive two-sided-error $epsilon$-tester for unateness (or monotonicity) in the *unrestricted full #SUBCOND model* (arbitrary subcube dimensions $1 <= |F| <= n$) requires $Omega(n \/ (epsilon^2 log^3 n))$ queries. The proof introduces products of $2$-coordinate correlated blocks with explicit Chebyshev-extrema moment matching on $\{0\} union \{u_0, dots, u_d\}$ ($u_k in [a, 1]$), a $4$-line even-vs.-unate TV lemma via Harris's inequality, a zero-loss non-adaptive reduction to block sufficient statistics, and a Cauchy-integral Hellinger bound.
(4) *Log-Free Mixed-Query Lower Bound (Theorem 4):* In its own separate parameter window ($n >= 200$, $0 < epsilon <= 1\/1200$), for $k$-dimensional #SUBCOND queries combined with unconditional samples in any interleaved adaptive order, any two-sided-error $epsilon$-tester requires *either* $m = Omega(n \/ epsilon^2)$ unconditional samples *or* $q = Omega(n \/ (k epsilon^2))$ $k$-dimensional subcube queries—removing all $log n$ factors when $k = O(1)$ via a Sherrington–Kirkpatrick Ising family and two-phase product-posterior Donsker–Varadhan decoupling.

= Introduction, definitions, and main results

Testing shape properties of high-dimensional probability distributions over the Boolean hypercube $\{-1, +1\}^n$ is exponentially hard given only independent samples, motivating the *subcube-conditioning* (#SUBCOND) oracle introduced by Canonne, Chen, Kamath, Levi, and Waingarten \[3\]. Given a distribution $p$ over $\{-1, +1\}^n$, a #SUBCOND query specifies a subcube $S = (F, y)$ consisting of a set of *free coordinates* $F subset.eq [n]$ and a *fixing assignment* $y in \{-1, +1\}^([n] without F)$, and returns a fresh sample $z ~ p|_S$ drawn from $p$ conditioned on $x_([n] without F) = y$ (if $p(S) = 0$, the oracle returns a uniform sample from $S$). A *full-cube* (or *unconditional*) sample corresponds to $F = [n]$, and a *$k$-dimensional subcube query* satisfies $1 <= |F| <= k$.

A distribution $p$ on $\{-1, +1\}^n$ is *monotone* (non-decreasing) if $p(x) <= p(y)$ whenever $x_i <= y_i$ for all $i in [n]$. More generally, for an *orientation* $sigma in \{-1, +1\}^n$, $p$ is *$sigma$-monotone* (written $p in calM_sigma$) if $p(x) <= p(y)$ whenever $sigma_i x_i <= sigma_i y_i$ for all $i in [n]$. A distribution $p$ is *unate* if it is $sigma$-monotone for some $sigma in \{-1, +1\}^n$; we denote the set of all unate distributions by $calU_n := union.big_(sigma in \{-1, +1\}^n) calM_sigma$. An *$epsilon$-tester* for unateness with error probability at most $1\/3$ accepts every $p in calU_n$ with probability at least $2\/3$ and rejects every $p$ satisfying $d_TV (p, calU_n) := inf_(q in calU_n) d_TV (p, q) >= epsilon$ with probability at least $2\/3$, where $d_TV (p, q) := (1\/2) sum_(x in \{-1, +1\}^n) |p(x) - q(x)|$.

Recently, Chakrabarty, Chen, Ristic, Seshadhri, and Waingarten \[2\] (STOC 2025) pinned down the #SUBCOND query complexity of *monotonicity* testing at $tilde(Theta)(n \/ epsilon^2)$, using a real-valued KMS-type directed isoperimetric inequality for the upper bound and product distributions for the lower bound. For *unateness* testing, Lee, Nadimpalli, Qiao, and Rubinfeld \[1\] (APPROX/RANDOM 2026) established an $tilde(O)(n^(3\/2))$ upper bound (using unconditional samples and $1$-dimensional subcube queries) and an $tilde(Omega)(n^(2\/3))$ lower bound restricted to testers querying $O(1)$-dimensional subcubes, leaving open a large polynomial gap between $n^(2\/3)$ and $n^(3\/2)$ as well as the unrestricted full-#SUBCOND complexity.

Two structural obstacles explain why neither prior toolkit transfers directly to unateness:
- *Upper bound:* Orienting coordinates one by one before testing monotonicity (as in \[1\]) incurs an extra $sqrt(n)$ cost, while the directed Talagrand/KMS machinery of \[2\] does not immediately yield a clean orientation-oblivious energy bound.
- *Lower bound:* Uniformity testing in full #SUBCOND requires only $tilde(O)(sqrt(n) \/ epsilon^2)$ queries \[3\], so any lower bound exceeding $tilde(O)(sqrt(n) \/ epsilon^2)$ in full #SUBCOND must use a *non-uniform* YES distribution. Yet *every* product distribution over $\{-1, +1\}^n$ is unate, so the product-distribution lower bound of \[2\] fails completely for unateness.

We overcome both obstacles simultaneously and settle the #SUBCOND query complexity of unateness testing at $tilde(Theta)(n \/ epsilon^2)$. Table 1 summarizes our results alongside prior work.

#block(breakable: false)[
#align(center)[
#set text(size: 8.0pt)
#set par(justify: false)
#table(
  columns: (1.02in, 1.38in, 1.56in, 1.48in, 1.08in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.4pt,
  [*Result*], [*Property & Model*], [*Query Complexity*], [*Core Technique*], [*Comparison*],
  [Theorem 1 & Cor. 1], [Structural $L_2$ & TV energy on $\{-1, +1\}^n$], [Sharp const. $1\/4$; $sum_i min(B_i^+, B_i^-) >= 2 epsilon^2$], [10-line induction + Hellinger cone projection], [Discrete counterpart to \[5\]; KMS-free],
  [Theorem 2 (Upper)], [Unateness, full-cube + 1D #SUBCOND], [$O((n log n dot log^4(n\/epsilon)) \/ epsilon^2)$ (2-sided error)], [Orientation-oblivious dyadic bias bucketing], [Beats \[1\] ($tilde(O)(n^(3\/2))$) by $sqrt(n)$],
  [Theorem 3 (Lower)], [Unateness & Monotonicity, *full* #SUBCOND], [$Omega(n \/ (epsilon^2 log^3 n))$ (adaptive, 2-sided)], [2-coord blocks + Chebyshev moment matching + Cauchy], [Matches Thm. 2 up to polylog; unrestricted $|F|$],
  [Theorem 4 (Lower)], [Unateness, $m$ uncond. + $q$ $k$-dim #SUBCOND], [$m = Omega(n\/epsilon^2)$ *or* $q = Omega(n\/(k epsilon^2))$], [SK Ising + 2-phase product-posterior Donsker–Varadhan], [Log-free for $k = O(1)$; beats \[1\] ($tilde(Omega)(n^(2\/3))$)],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Summary of our main theorems and comparison with Lee–Nadimpalli–Qiao–Rubinfeld \[1\], Chakrabarty–Chen–Ristic–Seshadhri–Waingarten \[2\], Canonne–Chen–Kamath–Levi–Waingarten \[3\], Daskalakis–Dikkala–Kamath \[4\], and Ferreira Pinto Jr. \[5\].]
]
]

= Sharp directed $L_2$ Poincaré inequality and unateness bias bound

Let $calM_n subset.eq RR^(\{0, 1\}^n)$ denote the closed convex cone of monotone non-decreasing functions on $\{0, 1\}^n$ (i.e., $w(x) <= w(y)$ whenever $x prec.eq y$ coordinatewise). For each coordinate $i in [n]$, let $E_i$ be the set of $2^(n-1)$ edges $e = \{x^(i -> 0), x^(i -> 1)\}$ in direction $i$, and define the negative discrete derivative
$ partial_i^- u(e) := max(0, thin u(x^(i -> 0)) - u(x^(i -> 1))). $

*Theorem 1 (Sharp Directed $L_2$ Poincaré Inequality on $\{0, 1\}^n$).* _For every integer $n >= 0$ and every function $u : \{0, 1\}^n -> RR$,_
$ min_(w in calM_n) EE_(x ~ Unif(\{0, 1\}^n)) [(u(x) - w(x))^2] <= 1 / 4 sum_(i=1)^n EE_(e ~ Unif(E_i)) [(partial_i^- u(e))^2]. $
_The constant $1\/4$ is sharp, attained with equality by $u(x) = -sum_(i=1)^n c_i x_i$ for any $c_1, dots, c_n >= 0$._

*Proof.* We proceed by induction on $n$. For $n = 0$, $calM_0 = RR$ and both sides are $0$.

For $n >= 1$, write $x = (x', x_n)$ with $x' in \{0, 1\}^(n-1)$ and $x_n in \{0, 1\}$, and set $u_b (x') := u(x', b)$ for $b in \{0, 1\}$. By the induction hypothesis applied to $u_0$ and $u_1$ on $\{0, 1\}^(n-1)$, there exist $v_0, v_1 in calM_(n-1)$ such that
$ EE_(x') [(u_b (x') - v_b (x'))^2] <= 1 / 4 sum_(i=1)^(n-1) EE_(e' in E_i^((n-1))) [(partial_i^- u_b (e'))^2] quad (b in \{0, 1\}). $
Averaging over $b in \{0, 1\}$ yields
#grid(
  columns: (1fr, auto),
  align: (center + horizon, right + horizon),
  [$ 1 / 2 EE_(x') [(u_0 - v_0)^2] + 1 / 2 EE_(x') [(u_1 - v_1)^2] <= 1 / 4 sum_(i=1)^(n-1) EE_(e in E_i) [(partial_i^- u(e))^2]. $],
  [(1)],
)

Now define $Delta(x') := (1\/2) max(0, v_0 (x') - v_1 (x')) >= 0$, and construct $w = (w_0, w_1) : \{0, 1\}^n -> RR$ by
$ w_0 (x') := v_0 (x') - Delta(x'), quad w_1 (x') := v_1 (x') + Delta(x'). $

1. _Monotonicity ($w in calM_n$):_ Along coordinate $n$, if $v_0 (x') <= v_1 (x')$ then $Delta(x') = 0$ and $w_0 (x') = v_0 (x') <= v_1 (x') = w_1 (x')$; if $v_0 (x') > v_1 (x')$ then $w_0 (x') = (v_0 (x') + v_1 (x'))\/2 = w_1 (x')$. Along coordinates $1, dots, n - 1$, observe the identities
   $ w_0 (x') = min(v_0 (x'), thin (v_0 (x') + v_1 (x')) / 2), quad w_1 (x') = max(v_1 (x'), thin (v_0 (x') + v_1 (x')) / 2). $
   Since $v_0, v_1 in calM_(n-1)$, their average lies in $calM_(n-1)$, and the pointwise minimum and maximum of monotone functions are monotone. Thus $w_0, w_1 in calM_(n-1)$, so $w in calM_n$.

2. _Pointwise $L_2$ bound:_ Fix any $x' in \{0, 1\}^(n-1)$ and suppress $(x')$. Write $a_0 := u_0 - v_0$, $a_1 := u_1 - v_1$, $b := v_0 - v_1$, and $d_+ := max(0, u_0 - u_1)$. Then $u_0 - w_0 = a_0 + Delta$ and $u_1 - w_1 = a_1 - Delta$, so
   $ (u_0 - w_0)^2 + (u_1 - w_1)^2 - (u_0 - v_0)^2 - (u_1 - v_1)^2 = 2 Delta^2 + 2 Delta (a_0 - a_1). $
   Since $a_0 - a_1 = (u_0 - u_1) - b$ and $Delta b = (1\/2) b_+ dot b = (1\/2) b_+^2 = 2 Delta^2$, this equals $2 Delta (u_0 - u_1) - 2 Delta^2$. Because $Delta >= 0$ and $u_0 - u_1 <= d_+$, completing the square gives
   $ 2 Delta (u_0 - u_1) - 2 Delta^2 <= 2 Delta d_+ - 2 Delta^2 = 1 / 2 d_+^2 - 2 (Delta - 1 / 2 d_+)^2 <= 1 / 2 d_+^2. $

Dividing by $2$, taking expectation over $x' ~ Unif(\{0, 1\}^(n-1))$, and substituting (1) yields
$ EE_x [(u(x) - w(x))^2] <= 1 / 2 EE_(x') [(u_0 - v_0)^2] + 1 / 2 EE_(x') [(u_1 - v_1)^2] + 1 / 4 EE_(x') [d_+^2] <= 1 / 4 sum_(i=1)^n EE_(e in E_i) [(partial_i^- u(e))^2]. $
For sharpness, if $u(x) = -sum_(i=1)^n c_i x_i$ with $c_i >= 0$, the best monotone approximation is the constant $w equiv EE[u] = -(1\/2) sum_i c_i$, giving $EE[(u - w)^2] = (1\/4) sum_i c_i^2 = (1\/4) sum_i EE_e [(partial_i^- u(e))^2]$. #h(1fr) $square$

_Remark._ Theorem 1 is the exact discrete hypercube counterpart to the continuous directed Poincaré inequality on $[0, 1]^d$ established by Ferreira Pinto Jr. \[5\] via the directed heat equation and optimal transport; on $\{0, 1\}^n$, the induction yields the sharp constant $1\/4$ in ten lines.

We now pass from $\{0, 1\}^n$ to distributions $p$ on $\{-1, +1\}^n$. For each $i in [n]$ and each edge $e = \{x^(i -> -1), x^(i -> +1)\} in E_i$, define:
- edge mass $p_i (e) := p(x^(i -> -1)) + p(x^(i -> +1))$ (so $sum_(e in E_i) p_i (e) = 1$),
- edge bias $bias_i (e) := (p(x^(i -> +1)) - p(x^(i -> -1))) \/ (p(x^(i -> +1)) + p(x^(i -> -1))) in [-1, 1]$ if $p_i (e) > 0$, and $0$ if $p_i (e) = 0$,
- signed biases $bias_i^+ (e) := max(0, bias_i (e))$ and $bias_i^- (e) := max(0, -bias_i (e))$,
- positive and negative squared-bias energies:
  $ B_i^+ := EE_(e ~ p_i) [bias_i^+ (e)^2], quad B_i^- := EE_(e ~ p_i) [bias_i^- (e)^2]. $

*Corollary 1 (Log-Free Unateness Directed-Bias Bound).* _Let $p$ be a distribution on $\{-1, +1\}^n$. If $d_TV (p, calU_n) >= epsilon$, then_
$ sum_(i=1)^n min(B_i^+, B_i^-) >= 2 epsilon^2. $

*Proof.* Define the majority-energy orientation $sigma in \{-1, +1\}^n$ by $sigma_i = +1$ if $B_i^+ >= B_i^-$ and $sigma_i = -1$ if $B_i^+ < B_i^-$, so that $B_i^(-sigma_i) = min(B_i^+, B_i^-)$ for every $i in [n]$.

Define the Hellinger amplitude $u(x) := sqrt(2^n p(x)) >= 0$, which satisfies $norm(u)_2^2 := EE_(x ~ U_n) [u(x)^2] = 1$. Let $v in calM_sigma$ be the unique $L_2$-projection of $u$ onto the closed convex cone $calM_sigma$ of $sigma$-monotone functions on $\{-1, +1\}^n$.

1. _Non-negativity and cone normalization:_ Replacing $v$ by $max(v, 0) in calM_sigma$ cannot increase $norm(u - v)_2^2$ (as $u >= 0$), so $v >= 0$ everywhere. Because $calM_sigma$ is a cone, $d / (d t) norm(u - t v)_2^2 |_(t=1) = 0$, giving $chevron.l u, v chevron.r = norm(v)_2^2$ and $norm(u - v)_2^2 = 1 - c^2$ where $c := norm(v)_2$. Since the constant function $EE[u] > 0$ lies in $calM_sigma$, $c^2 = 1 - norm(u - v)_2^2 >= (EE[u])^2 > 0$.

2. _TV distance via Hellinger:_ Define the $sigma$-monotone probability distribution $q(x) := 2^(-n) (v(x) \/ c)^2$. Setting $tilde(v) := v \/ c$, we have $norm(tilde(v))_2 = 1$ and $chevron.l u, tilde(v) chevron.r = c$, so $norm(u - tilde(v))_2^2 = 2 - 2 c$ and $norm(u + tilde(v))_2^2 = 2 + 2 c$. By Cauchy–Schwarz,
   $ epsilon <= d_TV (p, q) = 1 / 2 EE [|u^2 - tilde(v)^2|] <= 1 / 2 norm(u - tilde(v))_2 norm(u + tilde(v))_2 = 1 / 2 sqrt((2 - 2 c)(2 + 2 c)) = sqrt(1 - c^2) = norm(u - v)_2. $

3. _Edge-energy comparison:_ Applying Theorem 1 to $x |-> u(sigma dot.o (2 x - bold(1)))$ on $\{0, 1\}^n$ gives
   $ epsilon^2 <= norm(u - v)_2^2 <= 1 / 4 sum_(i=1)^n EE_(e in E_i) [(partial_i^(-sigma_i) u(e))^2], $
   where for an edge $e = \{x^-, x^+\} in E_i$ with $x_i^- = -sigma_i$ and $x_i^+ = +sigma_i$, $partial_i^(-sigma_i) u(e) := max(0, u(x^-) - u(x^+))$. If $a := p(x^-) > b := p(x^+)$, then $(sqrt(a) + sqrt(b))^2 = a + b + 2 sqrt(a b) >= a + b$, so
   $ (partial_i^(-sigma_i) u(e))^2 = 2^n (sqrt(a) - sqrt(b))^2 = 2^n (a - b)^2 / (sqrt(a) + sqrt(b))^2 <= 2^n (a - b)^2 / (a + b) = 2^n p_i (e) thin bias_i^(-sigma_i) (e)^2. $
   (If $a <= b$, both sides vanish.) Averaging over the $2^(n-1)$ edges in $E_i$ yields
   $ EE_(e in E_i) [(partial_i^(-sigma_i) u(e))^2] <= 2 sum_(e in E_i) p_i (e) thin bias_i^(-sigma_i) (e)^2 = 2 B_i^(-sigma_i). $
   Summing over $i in [n]$ gives $epsilon^2 <= (1\/2) sum_(i=1)^n B_i^(-sigma_i) = (1\/2) sum_(i=1)^n min(B_i^+, B_i^-)$. #h(1fr) $square$

= Two-sided-error $tilde(O)(n \/ epsilon^2)$ #SUBCOND unateness tester

*Theorem 2 (Two-Sided-Error #SUBCOND Unateness Tester).* _There is a two-sided-error #SUBCOND algorithm (using only full-cube samples and $1$-dimensional subcube queries) that distinguishes unate distributions from distributions $epsilon$-far in TV distance from $calU_n$ with success probability at least $2\/3$ (accepting every unate distribution with probability at least $0.99$ and rejecting every $epsilon$-far distribution with probability at least $0.80$), using at most_
$ Q = O((n log n dot log^4(n \/ epsilon)) / epsilon^2) $
_#SUBCOND queries._

*Algorithm.* Given #SUBCOND access to $p$ on $\{-1, +1\}^n$ ($n >= 1$) and $epsilon in (0, 1]$:
1. Set $R := ceil(log_2(n \/ epsilon^2)) >= 0$.
2. For each $j in \{0, 1, dots, floor(log_2 n)\}$, set $tau_j := (epsilon^2 dot 2^j) \/ (2 (R + 1) n)$, and let $calJ := \{j in \{0, dots, floor(log_2 n)\} : tau_j <= 1\}$. For each $j in calJ$, set $K_j := floor((1\/2) log_2(2 \/ tau_j)) >= 0$, $R_j := ceil(4 dot 2^j)$, and for each $k in \{0, 1, dots, K_j\}$ set
   $ rho_(j, k) := (tau_j dot 2^(2 k)) / (2 (K_j + 1)), quad M_(j, k) := ceil(4 / rho_(j, k)). $
3. Compute the exact total edge budget $Q_("edges") := sum_(j in calJ) R_j sum_(k=0)^(K_j) M_(j, k)$, and for each $k$ set
   $ T_k := ceil(32 dot 2^(2 k) ln(100 Q_("edges"))). $
4. For each $j in calJ$, repeat $R_j$ times:
   - Sample a coordinate $i ~ Unif([n])$ and initialize `found_pos = False`, `found_neg = False`.
   - For each $k = 0, 1, dots, K_j$, repeat $M_(j, k)$ times:
     - Draw a full-cube sample $X ~ p$ and form the $1$-dimensional subcube $e = (\{i\}, X_(-i))$ (which has exact marginal law $e ~ p_i$).
     - Make $T_k$ independent $1$-dimensional #SUBCOND queries on $e$, obtaining $Y_1, dots, Y_(T_k) in \{-1, +1\}$, and compute $hat(b) := (1\/T_k) sum_(t=1)^(T_k) Y_t$.
     - If $hat(b) >= 2^(-k-2)$, set `found_pos = True`; if $hat(b) <= -2^(-k-2)$, set `found_neg = True`.
   - If `found_pos` and `found_neg` are both true, *REJECT*.
5. If no iteration rejected, *ACCEPT*.

*Proof of Theorem 2.*

_Soundness (YES case):_ Suppose $p in calM_sigma$ for some $sigma in \{-1, +1\}^n$. For any $i in [n]$ and any edge $e in E_i$ with $p_i (e) > 0$, we have $EE[Y_t] = bias_i (e)$ with $sigma_i bias_i (e) >= 0$. On any edge tested at level $k$, since $Y_t in [-1, 1]$ has range $2$, Hoeffding's inequality gives
$ Pr[sigma_i hat(b) <= -2^(-k-2)] <= Pr[sigma_i (hat(b) - EE[hat(b)]) <= -2^(-k-2)] <= exp(- (2 T_k (2^(-k-2))^2) / 4) = exp(-T_k dot 2^(-2k-5)) <= 1 / (100 Q_("edges")). $
By a union bound over all $Q_("edges")$ tested edges, the probability of ever setting the wrong-sign flag (and hence of rejecting $p$) is at most $0.01$.

_Completeness (NO case):_ Suppose $d_TV (p, calU_n) >= epsilon$. By Corollary 1, $a_i := min(B_i^+, B_i^-) in [0, 1]$ satisfies $sum_(i=1)^n a_i >= 2 epsilon^2$. Coordinates with $a_i < epsilon^2 \/ n$ contribute strictly less than $epsilon^2$ to the sum, so the remaining coordinates lie in $[epsilon^2 \/ n, 1]$ and sum to at least $epsilon^2$. Partitioning $[epsilon^2 \/ n, 1]$ into $R + 1$ dyadic intervals $(2^(-r-1), 2^(-r)]$ ($r = 0, dots, R$), there exists $r^*$ such that $S_(r^*) := \{i in [n] : 2^(-r^*-1) < a_i <= 2^(-r^*)\}$ satisfies $|S_(r^*)| dot 2^(-r^*) >= epsilon^2 \/ (R + 1)$.

Let $j^* in \{0, dots, floor(log_2 n)\}$ be the unique integer with $2^(-j^*-1) < |S_(r^*)| \/ n <= 2^(-j^*)$. Then for every $i in S_(r^*)$,
$ a_i > 2^(-r^*-1) >= epsilon^2 / (2 (R + 1) |S_(r^*)|) >= (epsilon^2 dot 2^(j^*)) / (2 (R + 1) n) = tau_(j^*). $
Since $a_i <= 1$, we have $tau_(j^*) < 1$, so $j^* in calJ$. In outer iteration $j^*$, sampling $R_(j^*) = ceil(4 dot 2^(j^*))$ i.i.d. coordinates hits $S_(r^*)$ with probability at least $1 - (1 - 2^(-j^*-1))^(4 dot 2^(j^*)) >= 1 - e^(-2) > 0.86$.

Condition on the *first* repetition in iteration $j^*$ that samples a coordinate $i in S_(r^*)$ (since all inner randomness is fresh and independent of the choice of repetition). Then $B_i^+ = EE_(e ~ p_i) [Z^+] >= tau_(j^*)$ where $Z^+ := bias_i^+ (e)^2 in [0, 1]$. Discarding $Z^+ < tau_(j^*) \/ 2$ (contributing $< tau_(j^*) \/ 2$) and bucketing $[tau_(j^*) \/ 2, 1]$ into $K_(j^*) + 1$ intervals $(2^(-2k-2), 2^(-2k)]$ ($k = 0, dots, K_(j^*)$), there exists $k_+ in \{0, dots, K_(j^*)\}$ such that
$ Pr_(e ~ p_i) [bias_i^+ (e) > 2^(-k_+ - 1)] >= (tau_(j^*) dot 2^(2 k_+)) / (2 (K_(j^*) + 1)) = rho_(j^*, k_+). $
At level $k_+$, drawing $M_(j^*, k_+) = ceil(4 \/ rho_(j^*, k_+))$ edges hits an edge $e$ with $bias_i^+ (e) > 2^(-k_+ - 1)$ with probability at least $1 - e^(-4) > 0.98$; on that edge, Hoeffding gives $Pr[hat(b) < 2^(-k_+ - 2)] <= exp(-T_(k_+) 2^(-2 k_+ - 5)) <= 0.01$. Thus `found_pos = True` with probability at least $0.97$. Identically, `found_neg = True` with probability at least $0.97$. By a union bound, the algorithm rejects with probability at least $0.86 dot (1 - 0.03 - 0.03) > 0.80 > 2\/3$.

_Query complexity:_ For every $j in calJ$ and $k <= K_j$, we have $2^(-2k) >= tau_j \/ 2$, so $4 \/ rho_(j, k) = 8(K_j + 1) \/ (tau_j dot 2^(2k)) >= 4(K_j + 1) >= 4$. Hence $M_(j, k) <= 10(K_j + 1) \/ (tau_j dot 2^(2k))$ (avoiding any ceiling blowup). Moreover, since $tau_j >= epsilon^2 \/ (2(R + 1)n)$ and $log_2(R + 1) <= R$ for all $R >= 0$, we have $log_2(2 \/ tau_j) <= 2 + log_2(R + 1) + log_2(n \/ epsilon^2) <= 2 R + 2$, whence $K_j <= R + 1$ and $K_j + 1 <= R + 2$ for *all* $n >= 1$ and $epsilon in (0, 1]$. Using $R_j <= 5 dot 2^j$ and $sum_(k >= 0) 2^(-2k) = 4\/3$,
$ Q_("edges") <= sum_(j in calJ) 5 dot 2^j dot (10 (K_j + 1)) / tau_j dot 4 / 3 <= (135 (R + 1)(R + 2)(floor(log_2 n) + 1) n) / epsilon^2, $
so $ln(100 Q_("edges")) = O(log(2 n \/ epsilon))$ (at $n = 1$ every distribution is unate and one may also accept immediately with $0$ queries). The total query count is therefore
$ Q = sum_(j in calJ) R_j sum_(k=0)^(K_j) M_(j, k) (1 + T_k) = sum_(j in calJ) O(2^j) sum_(k=0)^(K_j) O((n log^2(2 n \/ epsilon)) / (epsilon^2 dot 2^j dot 2^(2k))) dot O(2^(2k) log(2 n \/ epsilon)) = O((n log(2 n) dot log^4(2 n \/ epsilon)) / epsilon^2). $
#align(right)[$square$]

_Remark (KMS-free monotonicity tester)._ Fixing the orientation $sigma = +1^n$ in Corollary 1 gives $EE_(i ~ Unif([n]), thin e ~ p_i) [bias_i^- (e)^2] = (1\/n) sum_(i=1)^n B_i^- >= 2 epsilon^2 \/ n$ for every distribution $epsilon$-far from monotone. Drawing a *fresh* coordinate $i ~ Unif([n])$ for each sampled edge $e ~ p_i$ and applying a single dyadic bucketing jointly over the pair $(i, e)$ (so no outer coordinate-scale loop over $j$ is needed, while a single fixed $i$ for the whole run would miss distributions whose violation sits on one coordinate, such as uniform conditioned on $x_1 = -1$) immediately yields an elementary, KMS-free $O((n log^3(2 n \/ epsilon)) \/ epsilon^2)$ monotonicity tester in $1$-dimensional #SUBCOND.

= Unconditional $Omega(n \/ (epsilon^2 log^3 n))$ full-#SUBCOND lower bound

We first record a $4$-line structural lemma used in both lower bounds (Theorems 3 and 4). A distribution $p$ on $\{-1, +1\}^m$ is *even* if $p(-x) = p(x)$ for all $x in \{-1, +1\}^m$.

*Lemma 1 (Even vs. Unate TV Bound via Harris's Inequality).* _For every even distribution $p$ on $\{-1, +1\}^m$ and every unate distribution $q in calU_m$,_
$ d_TV (p, q) >= 1 / 3 d_TV (p, U_m). $

*Proof.* Let $q in calM_sigma$ for some $sigma in \{-1, +1\}^m$, and define $f(x) := q(sigma dot.o x)$ (monotone non-decreasing) and $tilde(f)(x) := f(-x)$ (anti-monotone, corresponding to $tilde(q)(x) := q(-x)$). Let $A := \{x : f(x) >= 2^(-m)\}$, which is an upset, so $-A$ is a downset. By Harris's inequality on $\{-1, +1\}^m$ applied to the monotone function $f$ and anti-monotone indicator $ind_(-A)$,
$ tilde(f)(A) = f(-A) = 2^m EE_(U_m) [f dot ind_(-A)] <= 2^m EE_(U_m) [f] dot EE_(U_m) [ind_(-A)] = U_m (-A) = U_m (A). $
Therefore $d_TV (q, U_m) = f(A) - U_m (A) <= f(A) - tilde(f)(A) <= d_TV (q, tilde(q))$. Since $p$ is even ($p = tilde(p)$), the triangle inequality gives $d_TV (q, tilde(q)) <= d_TV (q, p) + d_TV (tilde(p), tilde(q)) = 2 d_TV (p, q)$, and hence $d_TV (p, U_m) <= d_TV (p, q) + d_TV (q, U_m) <= 3 d_TV (p, q)$. #h(1fr) $square$

*Theorem 3 (Unconditional Full-#SUBCOND Lower Bound).* _Let $n >= 64$, $N := floor(n \/ 2) >= 32$, $d := ceil(log_2(4 N))$, and let_
$ 0 < epsilon <= min(1 / 36, thin sqrt(N) / (5760 d^2)). $
_Then any adaptive, randomized, two-sided-error (error $<= 1\/3$) $epsilon$-tester for unateness (or monotonicity) over $\{-1, +1\}^n$ in the unrestricted full #SUBCOND model (allowing adaptive queries to subcubes of arbitrary dimension $1 <= |F| <= n$) must make_
$ q > N / (4,147,200 d^3 epsilon^2) = Omega(n / (epsilon^2 log^3 n)) $
_queries._

*Proof.* Set the parameters
$ delta_0 := (36 epsilon) / sqrt(N), quad delta := 4 d^2 delta_0 = (144 d^2 epsilon) / sqrt(N), quad a := delta_0 / delta = 1 / (4 d^2). $
By our hypothesis on $epsilon$, we have $delta_0 <= 1 \/ sqrt(N)$ and $delta <= 144 \/ 5760 = 0.025$.

*Step 1 (Explicit Chebyshev-Extrema Moment Matching).* Let $u_(-1) := 0$ and let $u_k := (1 + a)\/2 + ((1 - a)\/2) cos(k pi \/ d) in [a, 1]$ ($k = 0, 1, dots, d$) be the $d + 1$ Chebyshev extrema on $[a, 1]$, strictly ordered as $0 = u_(-1) < u_d < u_(d-1) < dots < u_0 = 1$. Define the Lagrange weights
$ w_i := c / (product_(j in \{-1, 0, dots, d\} without \{i\}) (u_i - u_j)), quad i in \{-1, 0, dots, d\}, $
where $c in RR without \{0\}$ is chosen so that $w_(-1) = 1$.

- _Moment identity:_ For every polynomial $P$ of degree $<= d$, Lagrange interpolation gives $sum_(i=-1)^d w_i P(u_i) = 0$; in particular, $sum_(i=-1)^d w_i u_i^m = 0$ for all $m = 0, 1, dots, d$.
- _Exact mass at $0$:_ Because $u_(-1) < u_d < dots < u_0$ are strictly ordered and $w_(-1) = 1 > 0$, the signs strictly alternate: $sgn(w_k) = (-1)^(d - k + 1)$ for $k = 0, dots, d$. Let $P(u) := T_d ((2 u - (1 + a)) \/ (1 - a))$ be the degree-$d$ Chebyshev polynomial mapped to $[a, 1]$. Then $P(u_k) = (-1)^k$ for $k = 0, dots, d$, and $P(0) = T_d (-(1 + a)\/(1 - a)) = (-1)^d T_d ((1 + a)\/(1 - a))$. Since $w_k P(u_k) = (-1)^(d+1) |w_k|$ has the same sign for all $k = 0, dots, d$, the identity $sum_(k=0)^d w_k P(u_k) + w_(-1) P(0) = 0$ gives $sum_(k=0)^d |w_k| = T_d ((1 + a)\/(1 - a))$.

Splitting $w = w_+ - w_-$ into positive and negative parts and using $sum_(i=-1)^d w_i = 0$ gives $sum w_+ = sum w_- = (1 + T_d ((1 + a)\/(1 - a))) \/ 2$. Define probability distributions on $delta dot \{u_(-1), u_0, dots, u_d\} subset.eq \{0\} union [delta_0, delta]$ by
$ rho_("no") (delta u_i) := (w_i)_+ / (sum w_+), quad rho_("yes") (delta u_i) := (w_i)_- / (sum w_-). $
Then: (i) $supp(rho_("yes")) subset.eq [delta_0, delta]$ and $supp(rho_("no")) subset.eq \{0\} union [delta_0, delta]$; (ii) $EE_(rho_("yes")) [r^m] = EE_(rho_("no")) [r^m]$ for all $m = 0, 1, dots, d$; and (iii) letting $theta > 0$ satisfy $cosh theta = (1 + a)\/(1 - a)$, we have $e^theta = (1 + sqrt(a))\/(1 - sqrt(a)) = (2 d + 1)\/(2 d - 1)$. Since $((2 d + 1)\/(2 d - 1))^d <= 3$ for all $d >= 1$, $T_d ((1 + a)\/(1 - a)) = cosh(d theta) <= (3 + 1\/3)\/2 = 5\/3$, and therefore
$ alpha := rho_("no") (\{0\}) = 2 / (T_d ((1 + a)\/(1 - a)) + 1) >= 2 / (5\/3 + 1) = 3 / 4. $

*Step 2 (Product-of-Pairs Ensembles and Distance to Unateness).* Partition $[2 N]$ into $N$ disjoint pairs $B_j := \{2 j - 1, 2 j\}$ ($j = 1, dots, N$). For $r = (r_1, dots, r_N) in [0, delta]^N$, define the distribution on $\{-1, +1\}^n$ (with an independent uniform bit $x_n$ if $n = 2 N + 1$ is odd):
$ p_r (x) := (product_(j=1)^N (1 + r_j x_(2j-1) + r_j x_(2j) + delta_0 x_(2j-1) x_(2j)) / 4) dot 2^(-(n - 2 N)). $
Define $calD_("yes")$ by drawing $r_1, dots, r_N ~^(upright("i.i.d.")) rho_("yes")$ and $calD_("no")$ by drawing $r_1, dots, r_N ~^(upright("i.i.d.")) rho_("no")$.

- _YES instances are monotone (hence unate):_ For $r_j in [delta_0, delta]$ ($delta <= 0.025$), each block satisfies $p_(r_j) (+1, +1) = (1 + 2 r_j + delta_0)\/4 >= (1 - delta_0)\/4 = p_(r_j) (+1, -1) = p_(r_j) (-1, +1) >= (1 - 2 r_j + delta_0)\/4 = p_(r_j) (-1, -1) > 0$. Thus every $p_r in supp(calD_("yes"))$ is monotone (orientation $+1^n$), hence unate.
- _NO instances are $epsilon$-far from $calU_n$ with high probability:_ Let $S := \{j in [N] : r_j = 0\}$ and $G := \{|S| >= N \/ 2\}$. Since $Pr(r_j = 0) = alpha >= 3\/4$, Hoeffding's inequality gives $Pr_(calD_("no")) (G^c) <= exp(-2 N (1\/4)^2) = e^(-N\/8)$. Fix any $r in G$ and set $m := |S| >= N \/ 2 >= 16$. For any $pi in calU_n$, its marginal $pi_S$ on $union.big_(j in S) B_j$ lies in $calU_(2 m)$, so data processing and Lemma 1 (as $p_(r, S) (x_S) = product_(j in S) (1 + delta_0 x_(2j-1) x_(2j))\/4$ is even) give
  $ d_TV (p_r, calU_n) >= d_TV (p_(r, S), calU_(2 m)) >= 1 / 3 d_TV (p_(r, S), U_S). $
  Under $p_(r, S)$ (resp. $U_S$), the variables $W_j := x_(2j-1) x_(2j)$ ($j in S$) are i.i.d. $Rad(delta_0)$ (resp. $Rad(0)$). Let $theta := 1 \/ sqrt(m) <= 1\/4$ and consider the bounded test function $g(W) := sin(theta sum_(j in S) W_j) in [-1, 1]$. By symmetry $EE_(U_S) [g] = 0$, whereas
  $ EE_(p_(r, S)) [g] = op("Im") ((cos theta + i delta_0 sin theta)^m) = (cos^2 theta + delta_0^2 sin^2 theta)^(m\/2) sin(m phi), quad phi := arctan(delta_0 tan theta). $
  Since $theta <= 1\/4$ and $sqrt(m) delta_0 <= sqrt(N) delta_0 = 36 epsilon <= 1$: $(cos theta)^m >= (1 - 1\/(2m))^m >= (1 - 1\/32)^16 > 1\/2$; $theta <= tan theta <= (16\/15) theta$ implies $delta_0 tan theta <= 16\/(15 m) <= 1\/15$, so $phi >= (1\/(1 + 1\/225)) delta_0 tan theta >= 0.9 delta_0 theta$ and $m phi <= (16\/15) sqrt(m) delta_0 <= 16\/15 < pi\/2$; and $sin(m phi) >= (2\/pi) m phi >= (1.8\/pi) sqrt(m) delta_0 > (1\/2) sqrt(m) delta_0$. Thus $d_TV (p_(r, S), U_S) >= (1\/2) EE_(p_(r, S)) [g] >= (1\/8) sqrt(m) delta_0$, whence
  $ d_TV (p_r, calU_n) >= 1 / 24 sqrt(N / 2) dot (36 epsilon) / sqrt(N) = 3 / (2 sqrt(2)) epsilon > 1.06 epsilon > epsilon. $

*Step 3 (Zero-Loss Non-Adaptive Reduction via Block Sufficient Statistics).* Let $cal(A)$ be any adaptive algorithm making at most $q$ unrestricted full-#SUBCOND queries to $p_r$. On any subcube query $S_t = (F_t, y_t)$, independence across blocks implies that $p_r |_(S_t)$ is a product over $j in [N]$ (plus an independent uniform bit if $n$ is odd and $n in F_t$), where block $B_j$ is sampled from:
- $D_0 (r_j) = p_(r_j) (u, v)$ if $B_j subset.eq F_t$: with probability $(1 + delta_0)\/2$ (independent of $r_j$) we have $u = v ~ Rad(mu_0 (r_j))$ where $mu_0 (r) := 2 r \/ (1 + delta_0)$; with probability $(1 - delta_0)\/2$ we have $u = -v ~ Rad(0)$ (independent of $r_j$);
- $D_+ (r_j) = Rad(mu_+ (r_j))$ if $|B_j inter F_t| = 1$ and the fixed coordinate is $+1$, where $mu_+ (r) := (r + delta_0)\/(1 + r)$;
- $D_- (r_j) = Rad(mu_- (r_j))$ if $|B_j inter F_t| = 1$ and the fixed coordinate is $-1$, where $mu_- (r) := (r - delta_0)\/(1 - r)$.

Consequently, *every* adaptive $q$-query full-#SUBCOND algorithm $cal(A)$ can be simulated with zero error from $N$ independent triples $(K_(0, j), K_(+, j), K_(-, j))$ drawn, given $r_j$, from
$ Q_(r_j) := Bin(q, (1 + mu_0 (r_j)) / 2) times.o Bin(2 q, (1 + mu_+ (r_j)) / 2) times.o Bin(2 q, (1 + mu_- (r_j)) / 2). $
(Generate random permutations of $q, 2q, 2q$ $plus.minus 1$-bits with those counts and consume the next unused bit of the required type on each query to $B_j$; since $B_j$ is queried at most $q$ times, we never run out.)

Let $overline(Q)_("yes") := EE_(r ~ rho_("yes")) [Q_r]$ and $overline(Q)_("no") := EE_(r ~ rho_("no")) [Q_r]$. Using $d_TV (calD_("no"), calD_("no") | G) <= Pr_(calD_("no")) (G^c) <= e^(-N\/8)$, the triangle inequality, data processing, and Hellinger tensorization (with $H^2 (P, Q) := (1\/2) sum_x (sqrt(P(x)) - sqrt(Q(x)))^2$),
$ d_TV (cal(A)(calD_("yes")), cal(A)(calD_("no") | G)) <= d_TV (overline(Q)_("yes")^(times.o N), overline(Q)_("no")^(times.o N)) + e^(-N\/8) <= sqrt(2 N H^2 (overline(Q)_("yes"), overline(Q)_("no"))) + e^(-N\/8). $

*Step 4 (Single-Block Hellinger Bound via Centered Rademacher Sums and Cauchy's Integral Formula).* If $q = 0$, then $d_TV (cal(A)(calD_("yes")), cal(A)(calD_("no") | G)) = 0 < 1\/3$ trivially. Assume henceforth that $1 <= q <= N \/ (4,147,200 d^3 epsilon^2)$, which is equivalent to $q delta^2 <= d \/ 200$ (since $200 dot 144^2 = 4,147,200$). Let $overline(r) := EE_(rho_("yes")) [r] = EE_(rho_("no")) [r] in [delta_0, delta] subset.eq [0, 0.025]$, and take $Q_(overline(r))$ as the reference measure.

For $x = (k_0, k_+, k_-)$, define the *centered Rademacher sums*
$ S_* := 2 k_* - m_* (1 + mu_* (overline(r))) quad (* in \{0, +, -\}, thin m_0 = q, thin m_+ = m_- = 2 q), $
and the typical event $E := \{|S_0| <= Delta_q, thin |S_+| <= Delta_(2 q), thin |S_-| <= Delta_(2 q)\}$ where $Delta_m := sqrt(16 m ln(4 N))$.

1. _Tail bound on $E^c$:_ For every $r in [0, delta]$ and $* in \{0, +, -\}$, $|mu_* (r) - mu_* (overline(r))| <= 2 delta$, so $|EE_(Q_r) [S_*]| <= 2 m_* delta$. Since $N >= 32$ gives $d = ceil(log_2(4 N)) <= 1.7 ln(4 N)$ and $m_* delta^2 <= d \/ 100$, we have $2 m_* delta <= 2 sqrt(m_* dot 0.017 ln(4 N)) < 0.1 Delta_(m_*)$. Because $S_*$ is a sum of $m_*$ independent variables in $[-1 - mu_* (overline(r)), 1 - mu_* (overline(r))]$ (range $2$), Hoeffding's inequality gives
   $ Pr_(Q_r) (|S_*| > Delta_(m_*)) <= 2 exp(- (2 (0.9 Delta_(m_*))^2) / (4 m_*)) = 2 (4 N)^(-6.48) < 2 (4 N)^(-6). $
   Unioning over $* in \{0, +, -\}$ gives $Pr_(Q_r) (E^c) <= 6 (4 N)^(-6)$ for every $r in [0, delta]$, hence $(1\/2)(overline(Q)_("yes") (E^c) + overline(Q)_("no") (E^c)) <= 6 (4 N)^(-6)$.

2. _Pointwise lower bound on $overline(Q)_("yes") \/ Q_(overline(r))$ on $E$:_ For a single $Bin(m, p)$ vs. $Bin(m, overline(p))$ with $p = (1 + mu)\/2$, $overline(p) = (1 + overline(mu))\/2$, and $s = 2 k - m (1 + overline(mu))$, exact algebra yields
   $ ln (p^k (1 - p)^(m - k)) / (overline(p)^k (1 - overline(p))^(m - k)) = -m D_KL (overline(p) || p) + s (artanh(mu) - artanh(overline(mu))). $
   Since $|mu_* (r)| <= 0.05$ and $|mu_0 (r) - mu_0 (overline(r))| <= 2 delta$, $|mu_+ (r) - mu_+ (overline(r))| <= delta$, $|mu_- (r) - mu_- (overline(r))| <= 1.06 delta$, the bound $D_KL (overline(p) || p) <= chi^2 (overline(p) || p) = (mu - overline(mu))^2 \/ (1 - mu^2)$ gives
   $ sum_(* in \{0, +, -\}) m_* D_KL (overline(p)_* || p_*) <= (4 + 2 + 2(1.06)^2) / (1 - 0.05^2) q delta^2 < 8.3 q delta^2 <= 0.0416 d. $
   For $h_* (r) := artanh(mu_* (r))$, direct differentiation on $r, delta_0 in [0, 0.025]$ gives $|h_*'' (r)| <= 4$. Because $EE_(rho_("yes")) [r - overline(r)] = 0$, Taylor's theorem kills the linear term identically: $|EE_(rho_("yes")) [h_* (r) - h_* (overline(r))]| <= 2 delta^2$. On $E$,
   $ sum_(* in \{0, +, -\}) |S_*| dot 2 delta^2 <= 2 delta^2 (1 + 2 sqrt(2)) sqrt(16 q ln(4 N)) < 31 delta sqrt(q delta^2 ln(4 N)) <= 31 (0.025) sqrt(d^2 / 200) < 0.055 d. $
   By Jensen's inequality, for all $x in E$,
   $ (overline(Q)_("yes") (x)) / (Q_(overline(r)) (x)) >= exp(EE_(r ~ rho_("yes")) [ln (Q_r (x)) / (Q_(overline(r)) (x))]) >= e^(-(0.0416 + 0.055) d) > e^(-0.1 d). $

3. _Exact inner-product kernel and Cauchy integral bound:_ Using the Binomial identity $EE_(K ~ Bin(m, (1 + overline(mu))\/2)) [(P_mu (K) P_(mu') (K)) \/ P_(overline(mu)) (K)^2] = (1 + (mu - overline(mu))(mu' - overline(mu)) \/ (1 - overline(mu)^2))^m$, we have
   $ sum_x (overline(Q)_("yes") (x) - overline(Q)_("no") (x))^2 / (Q_(overline(r)) (x)) = EE_(r, r' ~ rho_("yes") - rho_("no")) [F(r, r')], $
   where $F(overline(r) + z, overline(r) + z') := (1 + a_0 (z) a_0 (z'))^q (1 + a_+ (z) a_+ (z'))^(2 q) (1 + a_- (z) a_- (z'))^(2 q)$ and $a_* (z) := (mu_* (overline(r) + z) - mu_* (overline(r))) \/ sqrt(1 - mu_* (overline(r))^2)$.
   For complex $z in CC$ with $|z| <= R := 4.5 delta <= 0.1125 < 0.12$, direct bounds give $|a_0 (z)| <= 2.01 |z|$, $|a_+ (z)| <= 1.14 |z|$, and $|a_- (z)| <= 1.21 |z|$, so on the bidisk $|z| = |z'| = R$:
   $ |F(overline(r) + z, overline(r) + z')| <= exp((2.01^2 + 2(1.14)^2 + 2(1.21)^2) q R^2) <= e^(10 q R^2). $
   Expanding $F(overline(r) + z, overline(r) + z') = sum_(j, k >= 0) c_(j, k) z^j (z')^k$, Cauchy's integral formula gives $|c_(j, k)| <= e^(10 q R^2) R^(-(j + k))$. Because $rho_("yes")$ and $rho_("no")$ match all moments up to degree $d$, every term with $j <= d$ or $k <= d$ vanishes identically. Using $|EE_(rho_("yes") - rho_("no")) [(r - overline(r))^j]| <= 2 delta^j$, $R = 4.5 delta$, and $10 q R^2 = 10 (4.5)^2 q delta^2 <= (202.5 \/ 200) d = 1.0125 d$:
   $ EE_(r, r' ~ rho_("yes") - rho_("no")) [F(r, r')] <= 4 e^(10 q R^2) ((delta \/ R)^(d + 1) / (1 - delta \/ R))^2 <= 4 / (4.5 - 1)^2 (e^(1.0125) / 4.5^2)^d < 0.34 dot (0.136)^d. $

4. _Final assembly:_ Splitting $H^2 (overline(Q)_("yes"), overline(Q)_("no"))$ over $E^c$ and $E$ (using $(sqrt(a) - sqrt(b))^2 <= a + b$ on $E^c$ and $(sqrt(a) - sqrt(b))^2 <= (a - b)^2 \/ a$ on $E$) gives
   $ H^2 (overline(Q)_("yes"), overline(Q)_("no")) <= 6 (4 N)^(-6) + 1 / 2 e^(0.1 d) dot 0.34 dot (0.136)^d < 6 (4 N)^(-6) + 0.17 dot (0.151)^d. $
   Since $0.151 < 1\/6$ and $d >= log_2(4 N)$, $(0.151)^d < 6^(-log_2(4 N)) = (4 N)^(-log_2 6) < (4 N)^(-2.58)$. For all $N >= 32$, $N dot H^2 (overline(Q)_("yes"), overline(Q)_("no")) <= 32 (6 dot 128^(-6) + 0.17 dot 128^(-2.58)) < 2 times 10^(-5)$, whence
   $ d_TV (cal(A)(calD_("yes")), cal(A)(calD_("no") | G)) <= sqrt(2 dot 2 times 10^(-5)) + e^(-32\/8) < 0.0064 + 0.0184 = 0.0248 < 1 / 3, $
   contradicting that $cal(A)$ is a $1\/3$-error $epsilon$-tester. #h(1fr) $square$

= Log-free mixed-query lower bound for $k$-dimensional #SUBCOND

When subcube queries have bounded dimension $|F_t| <= k$ (and may be interleaved with unconditional samples, the exact model of \[1\]), we eliminate all $log n$ factors via the Sherrington–Kirkpatrick (SK) Ising family \[4\]. Let $calM_n^("sym")$ be the set of symmetric $n times n$ matrices $A$ with zero diagonal and entries $A_(i j) in \{-1, +1\}$ for $i != j$. For $A in calM_n^("sym")$ and $beta > 0$, define
$ f_A (x) := 1 / (2 n) x^top A x, quad mu_A := EE_(x ~ U_n) [e^(beta f_A (x))], quad q_A (x) := e^(beta f_A (x)) / (2^n mu_A). $

*Theorem 4 (Log-Free Simultaneous Unconditional + $k$-Dim #SUBCOND Lower Bound).* _For every $n >= 200$, $k in \{1, dots, n\}$, and $epsilon in (0, 1\/15600]$, any adaptive, randomized, two-sided-error (error $<= 1\/3$) $epsilon$-tester for unateness over $\{-1, +1\}^n$ making, in any interleaved adaptive order, at most $m$ unconditional sample queries ($|F_t| = n$) and at most $q$ $k$-dimensional subcube conditional queries ($|F_t| <= k$) must satisfy_
$ m > (10^(-4) n) / (14400 epsilon^2) quad upright("or") quad q > (10^(-4) n) / (14400 k epsilon^2). $
_In particular, for $k = O(1)$, any adaptive tester requires $Omega(n \/ epsilon^2)$ queries with no logarithmic loss._

We establish Theorem 4 through four self-contained lemmas. Throughout, fix $n >= 200$, $k in [n]$, $beta := 120 epsilon in (0, 1\/130]$, $c := 10^(-4)$, $delta := 10^(-3)$, $m := floor(c n \/ beta^2) >= 1$, and $q <= c n \/ (k beta^2)$. By Yao's principle we may assume the tester $cal(A)$ is deterministic; moreover, since unconditional samples take no query input, we may hand all $m$ i.i.d. unconditional samples $X = (x^((1)), dots, x^((m))) ~ p^(times.o m)$ to $cal(A)$ up front before the $q$ adaptive $k$-dimensional subcube queries with answers $Z = (z_1, dots, z_q)$ (strictly strengthening $cal(A)$).

*Lemma 2 (Rademacher Chaos and Deterministic Distance to Unateness).* _Let $W in RR^(d times d)$ be symmetric with zero diagonal._
1. _If $norm(W)_F <= 1\/8$, then $EE_(x ~ U_d) [e^(x^top W x)] <= exp(8 norm(W)_F^2)$._
2. _For any symmetric zero-diagonal $W$, $EE_(x ~ U_d) [(x^top W x)^4] <= 60 norm(W)_F^4$._
3. _For every $A in calM_n^("sym")$, $n >= 200$, and $beta in (0, 1\/130]$, $d_TV (q_A, U_n) >= beta \/ 40$ and hence $d_TV (q_A, calU_n) >= beta \/ 120 = epsilon$._

*Proof.*
(1) Let $delta_1, dots, delta_d ~ Bern(1\/2)$ i.i.d. and $I := \{i : delta_i = 1\}$. Since $EE[delta_i (1 - delta_j)] = 1\/4$ ($i != j$), $x^top W x = 4 EE_delta [sum_(i in I, j in.not I) W_(i j) x_i x_j]$. By Jensen, conditioning on $I, x_(I^c)$, and $cosh(u) <= e^(u^2 \/ 2)$,
$ EE_x [e^(x^top W x)] <= EE_delta EE_(x_(I^c)) product_(i in I) cosh(4 (W_(I, I^c) x_(I^c))_i) <= EE_delta EE_(x_(I^c)) [e^(8 norm(W_(I, I^c) x_(I^c))_2^2)]. $
Introducing $g ~ calN(0, I_(|I|))$ (Hubbard–Stratonovich),
$ EE_(x_(I^c)) [e^(8 norm(W_(I, I^c) x_(I^c))_2^2)] = EE_g EE_(x_(I^c)) [e^(4 g^top W_(I, I^c) x_(I^c))] <= EE_g [e^(8 norm(W_(I, I^c)^top g)_2^2)] = det(I_(|I|) - 16 W_(I, I^c) W_(I, I^c)^top)^(-1\/2). $
The operator norm of $16 W_(I, I^c) W_(I, I^c)^top$ is at most $16 norm(W)_F^2 <= 1\/4$; using $-(1\/2) ln(1 - u) <= u$ on $[0, 1\/4]$ and $norm(W_(I, I^c))_F^2 <= (1\/2) norm(W)_F^2$ yields $exp(16 norm(W_(I, I^c))_F^2) <= exp(8 norm(W)_F^2)$.

(2) Write $x^top W x = 2 sum_e w_e x_e$ over unordered pairs $e = \{i, j\}$. In $EE[(sum_e w_e x_e)^4]$, the surviving terms are single edges ($sum_e w_e^4$), pairs of edges ($6 sum_(e < e') w_e^2 w_(e')^2 = 3(sum_e w_e^2)^2 - 3 sum_e w_e^4$), and $4$-cycles ($24 sum_("4-cycles") product_(e in C) w_e <= 3 tr(W^4) <= 3 norm(W)_F^4$). Since $sum_e w_e^2 = (1\/2) norm(W)_F^2$, $EE[(x^top W x)^4] <= 16 (3 \/ 4 + 3) norm(W)_F^4 = 60 norm(W)_F^4$.

(3) Set $M := 4$ and $g(x) := clip(f_A (x), -M, M) in [-M, M]$. Because $e^u - 1 >= u$ for $u >= 0$ and $e^u - 1 <= u + u^2 \/ 2$ for $u < 0$, every $t in RR$ satisfies $(e^(beta t) - 1) clip(t, -M, M) >= beta (t^2 - t^4 \/ M^2) - (1\/2) beta^2 M t^2$. We have $EE_(U_n) [f_A] = 0$, $EE_(U_n) [f_A^2] = (n - 1)\/(2 n) >= 0.4975$, and by (2), $EE_(U_n) [f_A^4] <= 15\/4$. Also by (1) (since $norm((beta\/(2n)) A)_F < beta\/2 < 1\/8$), $1 <= mu_A <= e^(2 beta^2) < 1.0002$ and $mu_A - 1 <= 3 beta^2$, while $|EE_(U_n) [g]| = |EE_(U_n) [g - f_A]| <= EE_(U_n) [f_A^4] \/ M^3 <= 15 \/ 256$. Hence
$ 2 M mu_A thin d_TV (q_A, U_n) >= EE_(U_n) [(e^(beta f_A) - mu_A) g] >= beta (0.4975 - 15 / 64) - 1 / 2 beta^2 dot 4 dot 0.5 - 3 beta^2 dot 15 / 256 > 0.254 beta, $
giving $d_TV (q_A, U_n) >= 0.254 beta \/ 8.002 > beta \/ 40$. Since $q_A$ is even, Lemma 1 yields $d_TV (q_A, calU_n) >= beta \/ 120 = epsilon$. #h(1fr) $square$

*Lemma 3 (Concentration of $mu_A$ and Good Set $calG$).* _Let $overline(mu) := EE_A [mu_A] = cosh(beta \/ n)^(binom(n, 2))$. Then:_
1. $Var_A (mu_A) \/ overline(mu)^2 <= beta^4 \/ n^3$ _and_ $EE_A [chi^2 (q_A || U_n)] <= 2 beta^2$.
2. _For $calG := calG_1 inter calG_2$ with $calG_1 := \{A : |mu_A \/ overline(mu) - 1| <= delta \/ m\}$ and $calG_2 := \{A : chi^2 (q_A || U_n) <= 2000 beta^2\}$, we have $Pr_A (A in.not calG) <= 0.00105$._
3. _For every $A in calG_2$, letting $(C_A)_(i j) := EE_(q_A) [x_i x_j]$ ($i != j$, zero diagonal), we have $norm(C_A)_F^2 <= 64000 beta^2$, $EE_(q_A) [(x^top C_A x)^2] <= 9 norm(C_A)_F^2$, and $EE_(q_A times.o q_A) [chevron.l x, y chevron.r^4] <= 12 n^2$._

*Proof.*
(1) Set $u := beta \/ n$ and $N_0 := binom(n, 2)$. For independent $x, y ~ U_n$, let $z_i := x_i y_i$ and $s := sum_(i=1)^n z_i$; the number of pairs with $x_i x_j = y_i y_j$ is $N_+ = N_0 \/ 2 + (s^2 - n)\/4$, so
$ (EE_A [mu_A^2]) / overline(mu)^2 = exp(N_0 / 2 (ln cosh(2 u) - 4 ln cosh(u))) EE_z [e^(alpha (s^2 - n))], quad alpha := 1 / 4 ln cosh(2 u) in (0, u^2 / 2]. $
Using $t^2\/2 - t^4\/12 <= ln cosh(t) <= t^2\/2 - t^4\/12 + t^6\/45$ on $[0, 1]$ gives $ln cosh(2 u) - 4 ln cosh(u) <= -u^4 + (64\/45) u^6$. By Hubbard–Stratonovich with $g ~ calN(0, 1)$, $EE_z [e^(alpha s^2)] = EE_g [cosh(sqrt(2 alpha) g)^n] <= (1 - 2 alpha n)^(-1\/2)$. Since $2 alpha n <= beta^2 \/ n < 1\/2$ and $-(1\/2) ln(1 - t) - t\/2 <= t^2\/4 + t^3\/3$ on $[0, 1\/2]$,
$ ln (EE_A [mu_A^2]) / overline(mu)^2 <= (-(n(n - 1)) / 4 + n^2 / 4) u^4 + (16 / 45 n^2 + 1 / 3 n^3) u^6 <= beta^4 / (2 n^3), $
so $Var_A (mu_A) \/ overline(mu)^2 <= beta^4 \/ n^3$. Also $mu_A >= 1$ gives $EE_A [chi^2 (q_A || U_n)] <= EE_(U_n) EE_A [e^(2 beta f_A)] - 1 = cosh(2 beta \/ n)^(N_0) - 1 <= e^(beta^2) - 1 <= 2 beta^2$.

(2) Chebyshev gives $Pr(A in.not calG_1) <= (m^2 \/ delta^2)(beta^4 \/ n^3) <= c^2 \/ (delta^2 n) <= 0.00005$; Markov gives $Pr(A in.not calG_2) <= 0.001$.

(3) For $A in calG_2$, $D := D_KL (q_A || U_n) <= 2000 beta^2 < 1\/8$. Applying Donsker–Varadhan with $W = lambda C_A$, $lambda = min(1\/16, 1\/(8 norm(C_A)_F))$, and Lemma 2(1) gives $lambda norm(C_A)_F^2 <= D + 8 lambda^2 norm(C_A)_F^2$. If $norm(C_A)_F > 2$, then $(1\/8) norm(C_A)_F <= D + 1\/8 < 1\/4$, a contradiction; hence $norm(C_A)_F <= 2$, $lambda = 1\/16$, and $norm(C_A)_F^2 <= 32 D <= 64000 beta^2$. Cauchy–Schwarz against $U_n$ with Lemma 2(2) and $EE_(U_n times.o U_n) [chevron.l x, y chevron.r^8] <= 105 n^4$ yields the last two bounds. #h(1fr) $square$

*Lemma 4 (Phase 1: Unconditional Samples TV Bound).* _Let $overline(P)_calG (X) := EE_(A ~ Unif(calG)) [q_A^(times.o m) (X)]$, $S_(i j) (X_(<= r)) := sum_(s=1)^r x_i^((s)) x_j^((s))$, $R_r (X_(<= r)) := overline(mu)^(-r) product_(1 <= i < j <= n) cosh((beta \/ n) S_(i j) (X_(<= r)))$, and $calB := \{X : max_(1 <= r <= m) Y_r (X) <= 2 m n^2\}$ where $Y_r := sum_(i < j) S_(i j) (X_(<= r))^2$. Then:_
1. $P_U (calB^c) <= 4 \/ (9 n^2) <= 0.00002$ _and_ $overline(P)_calG (calB^c) <= 0.00085$.
2. $EE_(P_U) [ind_calB (X) R_m (X)^2] <= e^(32 c^2) < 1.000001$.
3. $d_TV (overline(P)_calG (X), P_U (X)) <= 0.045$.

*Proof.*
(1) Expand $Y_r = r binom(n, 2) + sum_(1 <= s < t <= r) (chevron.l x^((s)), x^((t)) chevron.r^2 - n)$. Under $P_U$, $M_r := Y_r - r binom(n, 2)$ is a zero-mean martingale with $EE[M_m^2] < m^2 n^2$, so Doob's $L^2$ maximal inequality gives $P_U (calB^c) <= 4 \/ (9 n^2)$. Under $q_A^(times.o m)$ ($A in calG_2$), set $Sigma_A := I + C_A$ and $Z_s := (x^((s)))^top C_A x^((s)) - norm(C_A)_F^2$. Then $Y_r = r binom(n, 2) + binom(r, 2) norm(C_A)_F^2 + M_r^((1)) + r A_(r-1) - B_(r-1)$ where $M_r^((1)) := sum_(s < t) (chevron.l x^((s)), x^((t)) chevron.r^2 - (x^((s)))^top Sigma_A x^((s)))$, $A_r := sum_(s=1)^r Z_s$, and $B_r := sum_(s=1)^r s Z_s$ are zero-mean martingales. Since $r binom(n, 2) <= 0.5 m n^2$ and $binom(r, 2) norm(C_A)_F^2 <= 0.016 m n^2$, $calB^c$ implies one of $|M_r^((1))|$, $m|A_r|$, $|B_r|$ exceeds $0.45 m n^2$ for some $r <= m$. By Lemma 3(3), $EE[(M_m^((1)))^2] <= 6.1 m^2 n^2$ and $m^2 EE[A_m^2], EE[B_m^2] <= 58 m^2 n$, so Doob's maximal inequality yields $P_A (calB^c) <= 6.1 \/ (0.45^2 n^2) + 116 \/ (0.45^2 n^3) <= 0.00085$.

(2) By exact algebra, $R_r (X_(<= r)) = R_(r-1) (X_(< r)) product_(i < j) (1 + w_(i j) x_i^((r)) x_j^((r)))$ with $w_(i j) := tanh((beta \/ n) S_(i j) (X_(< r))) tanh(beta \/ n)$. Using $(1 + t)^2 <= e^(2 t)$, $product_(i < j) (1 + w_(i j) x_i^((r)) x_j^((r)))^2 <= exp((x^((r)))^top W x^((r)))$ for $W_(i j) = w_(i j)$. On $calB_(r-1) := \{max_(s < r) Y_s <= 2 m n^2\}$, $norm(W)_F^2 <= (2 beta^4 \/ n^4) Y_(r-1) <= 4 m beta^4 \/ n^2 < 1\/64$, so Lemma 2(1) gives $EE_(x^((r)) ~ U_n) [(R_r \/ R_(r-1))^2 | X_(< r)] <= exp(32 m beta^4 \/ n^2)$. Peeling from $r = m$ to $1$ yields $EE_(P_U) [ind_calB R_m^2] <= exp(32 m^2 beta^4 \/ n^2) <= e^(32 c^2)$.

(3) For $A in calG_1$, $(overline(mu) \/ mu_A)^m <= (1 - delta \/ m)^(-m) <= e^(2 delta)$, so $L(X) := overline(P)_calG (X) \/ P_U (X) <= (e^(2 delta) \/ Pr(calG)) R_m (X)$. Thus $EE_(P_U) [ind_calB L^2] <= (e^(4 delta) \/ Pr(calG)^2) e^(32 c^2) <= 1 + 0.0062 =: 1 + eta$. With $gamma := overline(P)_calG (calB^c) <= 0.00085$, $EE_(P_U) [ind_calB (L - 1)^2] <= eta + 2 gamma$, so $d_TV (overline(P)_calG (X), P_U (X)) <= (1\/2)(gamma + P_U (calB^c) + sqrt(eta + 2 gamma)) <= 0.045$. #h(1fr) $square$

*Lemma 5 (Phase 2: Adaptive $k$-Dim Subcube Queries Given $X$).* _Define the good transcript event_
$ calE := calB inter {X : max_(1 <= i <= n) sum_(j != i) S_(i j) (X)^2 <= 11 m n} inter {X : L(X) >= 1 / 4 upright(" and ") R_m (X) <= 10}. $
_Then $overline(P)_calG (calE^c) <= 0.071$, and for every $X in calE$, $d_TV (overline(P)_calG (Z | X), P_U (Z | X)) <= 0.095$._

*Proof.*
_Probability of $calE^c$:_ For fixed $i in [n]$, $sum_(j != i) S_(i j) (X)^2 = m(n - 1) + W_i$ where $W_i = x_i^top G^((-i)) x_i$ with $G_(r s)^((-i)) = ind_(r != s) sum_(j != i) x_j^((r)) x_j^((s))$ independent of $x_i$ under $P_U$. Lemma 2(2) gives $EE_(P_U) [W_i^4] <= 60 EE_(P_U) [norm(G^((-i)))_F^4] <= 300 m^4 n^2$, so Markov and a union bound give $P_U (max_i |W_i| > 10 m n) <= 300 \/ (10^4 n) <= 0.00015$. Also $P_U (calB inter \{R_m > 10\}) <= e^(32 c^2) \/ 100 <= 0.0101$. Hence $F := calB^c union \{max_i |W_i| > 10 m n\} union (calB inter \{R_m > 10\})$ satisfies $overline(P)_calG (F) <= P_U (F) + d_TV (overline(P)_calG (X), P_U (X)) <= 0.0555$. Finally, $overline(P)_calG (L < 1\/4) <= (1\/4) P_U (L < 1\/4) <= (1\/3) d_TV <= 0.015$, giving $overline(P)_calG (calE^c) <= 0.071$.

_KL bound on $X in calE$:_ Fix $X in calE$ and let $J_t := I(A; Z_(<= t) | X, A in calG)$ ($J_0 = 0$). At step $t in [q]$ with query $S_t = (F_t, y_t)$ ($|F_t| <= k$), $q_A |_(S_t) (z) prop exp(beta g_A (z))$ where $g_A (z) = (1\/n) sum_(i in F_t) h_i (A, y_t) z_i + (1\/n) sum_(i < j in F_t) A_(i j) z_i z_j$ and $h_i (A, y_t) := sum_(j in.not F_t) A_(i j) y_(t, j)$. Using $D_KL (q_A |_(S_t) || U |_(S_t)) <= ln EE_(U |_(S_t)) [e^(2 beta g_A)]$, Cauchy–Schwarz, $ln cosh(u) <= u^2 \/ 2$, and Lemma 2(1) on the $|F_t| times |F_t|$ matrix $(2 beta \/ n) A_(F_t, F_t)$,
$ D_KL (q_A |_(S_t) || U |_(S_t)) <= (4 beta^2) / n^2 sum_(i in F_t) h_i (A, y_t)^2 + (16 beta^2 k) / n. $
Apply Donsker–Varadhan from $P_(A | X, Z_(< t), calG)$ to $P_(A | X, calG)$:
$ EE_(A | X, Z_(< t), calG) [1 / (8 n) sum_(i in F_t) h_i (A, y_t)^2] <= D_KL (P_(A | X, Z_(< t), calG) || P_(A | X, calG)) + ln EE_(A | X, calG) [exp(1 / (8 n) sum_(i in F_t) h_i (A, y_t)^2)]. $
Compare $P_(A | X, calG)$ to the *entrywise-independent product posterior*
$ tilde(P)_(A | X) (A) := product_(1 <= i < j <= n) (e^((beta \/ n) A_(i j) S_(i j) (X))) / (2 cosh((beta \/ n) S_(i j) (X))). $
On $X in calE$ and $A in calG_1$,
$ (P_(A | X, calG) (A)) / (tilde(P)_(A | X) (A)) <= (e^(2 delta)) / (Pr(calG)) dot (R_m (X)) / (L(X)) <= (40 e^(2 delta)) / (Pr(calG)) < e^4. $
Under $tilde(P)_(A | X)$, the local fields $\{h_i (A, y_t)\}_(i in F_t)$ depend on disjoint edge sets and are *mutually independent*. Writing $h_i = mu_i + tilde(h)_i$:
- $mu_i = sum_(j in.not F_t) tanh((beta \/ n) S_(i j) (X)) y_(t, j)$ satisfies $mu_i^2 <= n sum_(j != i) (beta^2 \/ n^2) S_(i j) (X)^2 <= 11 m beta^2 <= 11 c n$, so $mu_i^2 \/ (4 n) <= 11 c \/ 4$;
- $tilde(h)_i = sum_(j in.not F_t) (A_(i j) - EE[A_(i j)]) y_(t, j)$ is $n$-sub-Gaussian by Hoeffding's lemma, so $EE_(tilde(P)_(A | X)) [e^(tilde(h)_i^2 \/ (4 n))] <= sqrt(2)$.

Using $h_i^2 <= 2 mu_i^2 + 2 tilde(h)_i^2$,
$ ln EE_(A | X, calG) [exp(1 / (8 n) sum_(i in F_t) h_i (A, y_t)^2)] <= 4 + |F_t| ((11 c) / 4 + (ln 2) / 2) <= 4 + k <= 5 k. $
Taking $EE_(Z_(< t) | X, calG)$ gives
$ d_t := EE_(A, Z_(< t) | X, calG) [D_KL (q_A |_(S_t) || U |_(S_t))] <= (32 beta^2) / n J_(t-1) + (176 beta^2 k) / n. $
Since $J_t - J_(t-1) <= d_t$, induction yields $d_t <= (176 beta^2 k \/ n)(1 + 32 beta^2 \/ n)^(t-1)$, so
$ D_KL (overline(P)_calG (Z | X) || P_U (Z | X)) <= sum_(t=1)^q d_t <= e^(32 beta^2 q \/ n) (176 beta^2 k q) / n <= e^(32 c) dot 176 c <= 0.0177. $
By Pinsker's inequality, $d_TV (overline(P)_calG (Z | X), P_U (Z | X)) <= sqrt(0.0177 \/ 2) < 0.095$. #h(1fr) $square$

*Proof of Theorem 4.* Combining Lemmas 3, 4, and 5 via the triangle inequality gives
$ d_TV (overline(P), P_U) <= Pr_A (A in.not calG) + d_TV (overline(P)_calG (X), P_U (X)) + overline(P)_calG (calE^c) + sup_(X in calE) d_TV (overline(P)_calG (Z | X), P_U (Z | X)) $
$ <= 0.00105 + 0.045 + 0.071 + 0.095 = 0.21205 < 1 / 3. $
Since $U_n in calU_n$ and every $q_A$ satisfies $d_TV (q_A, calU_n) >= epsilon$ by Lemma 2(3), no $1\/3$-error $epsilon$-tester can simultaneously satisfy $m <= c n \/ beta^2 = 10^(-4) n \/ (14400 epsilon^2)$ and $q <= c n \/ (k beta^2) = 10^(-4) n \/ (14400 k epsilon^2)$. #h(1fr) $square$

= Independent computational verification

All structural inequalities, exact constants, moment-matching constructions, and numerical bounds in Theorems 1–4 are verified by the standalone script `verify_unate_subcond.py` (exiting with code `0`):
- *Theorem 1 & Corollary 1:* Verified the sharp constant $1\/4$ in Theorem 1 across random functions and extremal linear functions $u(x) = -sum_i c_i x_i$ for $n in \{2, 3, 4\}$ (exact isotonic projection via quadratic programming, $0$ violations), and verified $sum_i min(B_i^+, B_i^-) >= 2 d_TV (p, calU_n)^2$ via exact linear programming for $d_TV (p, calU_n) = min_sigma d_TV (p, calM_sigma)$ across Dirichlet and XOR distributions on $n in \{2, 3\}$.
- *Theorem 2:* Verified $K_j + 1 <= R + 2$, $4 \/ rho_(j, k) >= 4$, and $Q_("edges") <= 135(R+1)(R+2)(floor(log_2 n) + 1) n \/ epsilon^2$ across all $(n, epsilon) in \{1, 2, 10, 10^2, 10^3, 10^5\} times \{1, 0.25, 0.1, 0.01\}$, including the corner case $n = 1, epsilon = 1$.
- *Theorem 3:* Verified the Chebyshev-extrema Lagrange weights ($d in \{1, dots, 16\}$: exact moment matching to $< 10^(-13)$, $alpha = 2 \/ (T_d ((1+a)\/(1-a)) + 1) >= 3\/4$), the $sin$-test TV lower bound across $m in [16, 100]$, all complex kernel bounds ($|a_0(z)| <= 2.01 |z|$, $|a_+(z)| <= 1.14 |z|$, $|a_-(z)| <= 1.21 |z|$ on $|z| <= 0.12$), the explicit Cauchy radius $R = 4.5 delta$, and the end-to-end TV bound $< 0.025 < 1\/3$ for all $N >= 32$.
- *Theorem 4:* Verified Lemma 2(3) ($d_TV (q_A, U_n) >= 0.0317 beta > beta \/ 40$) and every numerical inequality in Lemmas 3–5 yielding total $d_TV <= 0.2090 < 1\/3$ for all $n >= 200$, $beta <= 1\/130$.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] D. Lee, S. Nadimpalli, M. Qiao, and R. Rubinfeld. _Testing unate distributions._ Proceedings of APPROX/RANDOM 2026 (`arXiv:2607.01573`). \
\[2\] D. Chakrabarty, X. Chen, S. Ristic, C. Seshadhri, and E. Waingarten. _Monotonicity testing of high-dimensional distributions with subcube conditioning._ Proceedings of STOC 2025 (`arXiv:2502.16355`). \
\[3\] C. L. Canonne, X. Chen, G. Kamath, A. Levi, and E. Waingarten. _Random restrictions of high-dimensional distributions and uniformity testing with subcube conditioning._ Proceedings of SODA 2021, pp. 321–336. \
\[4\] C. Daskalakis, N. Dikkala, and G. Kamath. _Testing Ising models._ Proceedings of SODA 2018, pp. 1989–2007. \
\[5\] R. Ferreira Pinto Jr. _Directed isoperimetry and monotonicity testing: A dynamical approach._ Preprint, April 2024 (`arXiv:2404.17882`). \
\[6\] T. E. Harris. _A lower bound for the critical probability in a certain percolation process._ Mathematical Proceedings of the Cambridge Philosophical Society 56(1), 1960, pp. 13–20.
