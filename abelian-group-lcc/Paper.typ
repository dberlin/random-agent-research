#let author = "Daniel Berlin"
#let title = "Sub-Exponential Constant-Query Locally Correctable Codes Over Arbitrary Abelian Groups and Fields"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.85in, y: 0.68in), numbering: "1")
#set text(size: 9.8pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.2pt)
#show heading.where(level: 2): set text(size: 10.6pt)
#show heading.where(level: 3): set text(size: 10.0pt)

#let FF = $bb(F)$
#let QQ = $bb(Q)$
#let RR = $bb(R)$
#let ZZ = $bb(Z)$
#let calC = $cal(C)$
#let calD = $cal(D)$
#let calI = $cal(I)$
#let Unif = $op("Unif")$
#let Pr = $op("Pr")$
#let wt = $op("wt")$
#let supp = $op("supp")$
#let charop = $op("char")$
#let RM = $op("RM")$
#let Od = $O_d$
#let Otd = $tilde(O)_d$
#let qed = [~#h(1fr)$square.filled$]

#align(center)[
  #text(size: 13.8pt, weight: "bold", hyphenate: false)[
    Sub-Exponential Constant-Query Locally Correctable Codes \
    Over Arbitrary Abelian Groups and Fields
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/abelian-group-lcc")[github.com/dberlin/random-agent-research/abelian-group-lcc]]
]

#v(0.45em)

*Abstract.* Locally correctable codes (LCCs) allow any symbol of a codeword to be recovered with high probability from a small number of queries to a corrupted version of the codeword. While constant-query LCCs of sub-exponential blocklength $N = 2^(Od (K^(1\/d)))$ are classical over fixed finite fields $FF_p$ (via Reed–Muller codes), and Dvir (November 2026) recently constructed $(2 d + 1)$-query LCCs of blocklength $2^(Od (K^(1\/d) log K))$ over $RR$ via quadratic-curve interpolation, constructing constant-query LCCs over *arbitrary abelian groups* $(G, +)$—without assuming field division, multiplicative inverses, or prime characteristic—remained open until Stade (December 2026) obtained the first $3$-query LCC over arbitrary abelian groups, at super-exponential blocklength $N = (5 K)^K = 2^(Theta(K log K))$ and decoding radius $delta = 1\/60$.

We construct the first *sub-exponential* constant-query LCCs over arbitrary abelian groups $G$, via a single *universal, division-free, $ZZ$-linear* code and non-adaptive decoder that work simultaneously over every abelian group $G$ (finite or infinite, cyclic, torsion, mixed, or torsion-free) and every field $FF$ of any characteristic. Specifically, for every integer $d >= 1$ and $m >= 1$, our degree-$d$ integer-valued polynomial code $calC_(m, d, L)(G) subset.eq G^({0, dots, L - 1}^m)$ with $L = d (d + 2)(m + 1)$, message length $K = binom(m + d, d)$, and blocklength $N = L^m$ satisfies:
(1) split injectivity over $ZZ$ (lower unitriangular evaluation matrix of determinant $1$, hence exact $FF$-dimension $K$ even when $d >= charop(FF)$);
(2) sub-exponential blocklength $log_2 N = ((d!)^(1\/d) / d) K^(1\/d) log_2 K + Od (K^(1\/d))$ (e.g., at $d = 2$: a $21$-query LCC of blocklength $2^(O(sqrt(K) log K))$);
(3) non-adaptive $ZZ$-linear $(q(d), delta(d))$-local correction with $q(d) = (2^(d + 1) - 1)(d + 1)$ queries and $delta(d) = 1 / (3 e dot q(d))$, combining multivariate $(d + 1)$-st finite differences, exact integer-coefficient Lagrange extrapolation $ell_(d, t)(k) = (-1)^(d - t) binom(k, t) binom(k - t - 1, d - t) in ZZ$, and coordinatewise injective Euclidean-division wrapping; and
(4) constant relative minimum distance $> 1 / (e dot q(d))$.
In addition, for $d = 1$ we obtain a sharpened $3$-query $ZZ$-linear LCC over arbitrary abelian groups with $N = k^n$ and $delta = (1\/9)((k - 1)\/k)^n$ for all $n >= 1$ and $k >= 2$: at $k = n + 1$, it shrinks Stade's blocklength by a factor of $(5 n / (n + 1))^n > 5^n \/ e$ while raising the radius to $delta > 1 / (9 e) approx 0.04087 > 1\/25$ for all $n >= 1$ ($> 2.45 times$ Stade's $1\/60$); at $k = 5 n$ (matching Stade's blocklength), it achieves $delta = (1\/9)(1 - 1\/(5 n))^n >= 4\/45 approx 0.08889 > 1\/12$ for all $n >= 1$ ($> 5.33 times$ Stade's $1\/60$), increasing monotonically to $1 / (9 e^(1\/5)) approx 0.09097$ as $n -> infinity$.

= Introduction and main results

Locally correctable codes (LCCs) \[1, 2\] are error-correcting codes $calC subset.eq Sigma^N$ for which any coordinate $f(x)$ of a codeword $f in calC$ can be recovered with high probability by querying only $q$ coordinates of a received word $w in Sigma^N$ that agrees with $f$ on a $(1 - delta)$-fraction of positions. A central question in coding theory and complexity theory is the tradeoff between query complexity $q$, message length $K$, blocklength $N$, and the algebraic structure of the alphabet $Sigma$.

Over a fixed finite field $Sigma = FF_p$, classical Reed–Muller codes $RM(d, m)$ achieve constant query complexity $q = Od (1)$ and sub-exponential blocklength $N = 2^(Od (K^(1\/d)))$ by evaluating degree-$d$ polynomials on $FF_p^m$ and decoding along affine lines. Over fields of characteristic $0$ such as $RR$ or $CC$, however, the ambient space is infinite, and restricting to a finite grid introduces boundary effects that break standard line-based local correction. Very recently, two breakthroughs addressed non-finite-field alphabets:
- *Characteristic-$0$ fields (Dvir, November 2026 \[3\]):* Over $RR$, Dvir constructed $(2 d + 1)$-query LCCs of sub-exponential blocklength $N = 2^(Od (K^(1\/d) log K))$ using polynomial evaluations on finite integer grids decoded via quadratic-curve interpolation. Crucially, this decoder relies on field division and polynomial interpolation over $RR$ (characteristic $0$), and does not apply to arbitrary abelian groups $G$, composite modular rings $ZZ \/ r ZZ$, or small-characteristic finite fields $FF_p$.
- *Arbitrary abelian groups (Stade, December 2026 \[4\]):* Over an *arbitrary* abelian group $(G, +)$—where only addition, subtraction, and integer scalar multiplication are available, with no division or field structure—Stade constructed the first constant-query LCC, achieving $q = 3$ queries, decoding radius $delta = 1\/60$, and *super-exponential* blocklength $N = (5 K)^K = 2^(Theta(K log K))$. Prior group-based LCCs on the Boolean cube ${0, 1}^m$ by Amireddy, Behera, Paraashar, Srinivasan, and Sudan \[5, 6\] worked over arbitrary abelian groups but required super-constant $Otd ((log m)^d)$ queries.

This landscape leaves a natural structural question: *Can constant-query, division-free, $ZZ$-linear LCCs over arbitrary abelian groups $G$ achieve sub-exponential blocklength $N = 2^(Od (K^(1\/d) log K))$?*

We answer this question affirmatively. We construct a single *universal, division-free, $ZZ$-linear* family of codes and non-adaptive decoders that operate identically over *every* abelian group $G$ (whether finite or infinite, cyclic or non-cyclic, torsion, mixed, or torsion-free) and *every* field $FF$ of *any* characteristic—never dividing by any integer in $G$ or $FF$. In exchange for universality across all abelian groups without field division, our query complexity $q(d) = (2^(d + 1) - 1)(d + 1)$ grows exponentially in $d$, whereas Dvir's characteristic-$0$ construction \[3\] achieves $q = 2 d + 1$ (linear in $d$) using field division over $RR$, and classical Reed–Muller codes achieve $N = 2^(Od (K^(1\/d)))$ (saving the $log K$ factor) over fixed finite fields $FF_p$. Table 1 summarizes the exact landscape.

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto, auto),
  inset: 4.5pt,
  align: (left, left, left, left, left),
  stroke: 0.45pt + luma(160),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Construction*], [*Alphabet $Sigma$*], [*Queries $q$*], [*Blocklength $N$*], [*Decoder type*],
  [Reed–Muller $RM(d, m)$], [Fixed finite field $FF_p$], [$Od (1)$], [$2^(Od (K^(1\/d)))$], [$FF_p$-linear (field division)],
  [Dvir \[3\] (Nov 2026)], [$RR$ (char. $0$)], [$2 d + 1$], [$2^(Od (K^(1\/d) log K))$], [$RR$-linear (field division)],
  [Amireddy et al. \[5, 6\]], [Arbitrary abelian $G$], [$Otd ((log m)^d)$], [$2^(Od (K^(1\/d)))$], [Group-linear on ${0, 1}^m$],
  [Stade \[4\] (Dec 2026)], [Arbitrary abelian $G$], [$3$], [$(5 K)^K = 2^(Theta(K log K))$], [$ZZ$-linear ($delta = 1\/60$)],
  [*Theorem 2 (this work)*], [*Arbitrary abelian $G$*], [*$3$*], [*$(K + 1)^K$ or $(5 K)^K$*], [*$ZZ$-linear ($delta > 1\/25$ or $>= 4\/45$)*],
  [*Theorem 1 (this work)*], [*Arbitrary abelian $G$ & any field $FF$*], [*$(2^(d + 1) - 1)(d + 1)$*], [*$2^(Od (K^(1\/d) log K))$*], [*Universal $ZZ$-linear (division-free)*],
)
]
#v(0.2em)
#align(center)[#text(size: 8.4pt)[*Table 1:* Comparison of constant-query and group-alphabet locally correctable codes.]]
]

== Main theorems

For any integers $m >= 1$, $d >= 1$, let $calI_(m, d) := { alpha in ZZ_(>= 0)^m : |alpha| <= d }$, where $|alpha| := sum_(i=1)^m alpha_i$, so $|calI_(m, d)| = binom(m + d, d)$. For $x in ZZ^m$ and $alpha in ZZ_(>= 0)^m$, write the multivariate binomial polynomial
$ binom(x, alpha) := product_(i=1)^m binom(x_i, alpha_i) in ZZ, $
where $binom(n, r) := (n (n - 1) dots (n - r + 1)) / r! in ZZ$ for $n in ZZ$ and $r in ZZ_(>= 0)$ (with $binom(n, 0) := 1$). For any abelian group $(G, +)$ and $n in ZZ, g in G$, the $ZZ$-module action $n dot g in G$ denotes repeated addition or subtraction.

*Theorem 1 (Sub-Exponential Constant-Query LCCs Over Arbitrary Abelian Groups).*
_Let $d >= 1$ and $m >= 1$ be integers, and let $(G, +)$ be any abelian group. Set_
$ k := d (d + 2) m + d, quad L := d (d + 2)(m + 1) = k + d (d + 1), quad N := L^m, quad K := binom(m + d, d), $
_and define the degree-$d$ integer-valued polynomial code $calC_(m, d, L)(G) subset.eq G^Omega$ on $Omega := {0, 1, dots, L - 1}^m$ by_
$ f_c (x) := sum_(alpha in calI_(m, d)) binom(x, alpha) dot c_alpha quad (c = (c_alpha)_(alpha in calI_(m, d)) in G^K). $
_Then:_
1. _*Split injectivity over $ZZ$:* The restriction of $c |-> f_c$ to $calI_(m, d) subset.eq Omega$ is represented by a $K times K$ lower unitriangular integer matrix $M$ with $det M = 1$. Hence the encoding $G^K -> G^Omega$ is split injective over $ZZ$: for every finite abelian group $G$, $|calC_(m, d, L)(G)| = |G|^K$, and for every field $FF$ of any characteristic (including $d >= charop(FF)$), $calC_(m, d, L)(FF)$ is an $FF$-linear code of exact dimension $K$._
2. _*Sub-exponential blocklength:* For every fixed $d >= 1$, $m = (d! K)^(1\/d) + Od (1)$, and therefore_
   $ log_2 N = ((d!)^(1\/d) / d) K^(1\/d) log_2 K + Od (K^(1\/d)), quad "i.e.," quad N = 2^(Od (K^(1\/d) log K)). $
   _In particular, at $d = 2$ this yields a $21$-query LCC of blocklength $N = 2^((sqrt(2)\/2) K^(1\/2) log_2 K + O(K^(1\/2)))$._
3. _*Universal division-free local correction:* $calC_(m, d, L)(G)$ is a non-adaptive, $ZZ$-linear $(q(d), delta(d))$-LCC with_
   $ q(d) := (2^(d + 1) - 1)(d + 1), quad delta(d) := 1 / (3 e dot q(d)) $
   _(and in fact finite-$m$ radius $1 / (3 (1 + 1\/m)^m q(d)) > delta(d)$), using a single universal decoder whose integer coefficients depend only on $(d, m)$ and are completely independent of $G$._
4. _*Constant relative minimum distance:* Every nonzero codeword $f in calC_(m, d, L)(G)$ has Hamming weight_
   $ wt(f) >= N / ((1 + 1\/m)^m q(d)) > N / (e dot q(d)). $

Our second theorem sharpens Stade's $3$-query ($d = 1$) LCC over arbitrary abelian groups simultaneously in blocklength and decoding radius, with exact finite-$n$ bounds valid for every $n >= 1$.

*Theorem 2 (Sharpened $3$-Query $ZZ$-Linear LCC Over Arbitrary Abelian Groups).*
_Let $n >= 1$ and $k >= 2$ be integers, and let $(G, +)$ be any abelian group. Define the homogeneous linear code $calC_(n, k)^("lin")(G) subset.eq G^Omega$ on $Omega := {0, 1, dots, k - 1}^n$ (message length $K = n$, blocklength $N = k^n$) by $f_c (x) := sum_(i=1)^n x_i dot c_i$ for $c in G^n$. Then $c |-> f_c$ is split injective over $ZZ$, and $calC_(n, k)^("lin")(G)$ is a non-adaptive, $ZZ$-linear $(3, delta)$-LCC with_
$ delta = 1 / 9 ((k - 1) / k)^n, $
_decoded via the $ZZ$-linear identity $x = k q + r - (k - 1) y$ with $y_i tilde Unif({0, dots, k - 1} without {x_i})$. In particular:_
- _At $k = n + 1$: $N = (n + 1)^n$, which is shorter than Stade's $(5 n)^n$ by the exact factor $(5 n / (n + 1))^n > 5^n \/ e$ for all $n >= 1$, while achieving_
  $ delta = 1 / 9 (n / (n + 1))^n > 1 / (9 e) approx 0.04087 > 1 / 25 quad "for all " n >= 1 $
  _(strictly decreasing from $1\/18$ at $n = 1$ to $1\/(9 e)$ as $n -> infinity$, and $> 2.45 times$ Stade's $delta = 1\/60$)._
- _At $k = 5 n$: matching Stade's blocklength $N = (5 n)^n$, the code achieves_
  $ delta = 1 / 9 (1 - 1 / (5 n))^n >= 4 / 45 approx 0.08889 > 1 / 12 quad "for all " n >= 1 $
  _($>= 16\/3 approx 5.33 times$ Stade's $1\/60$), increasing monotonically from $4\/45$ at $n = 1$ to $1 / (9 e^(1\/5)) approx 0.09097$ as $n -> infinity$._

== Key ideas

Three elementary but tightly interlocking ideas enable division-free local correction on a finite integer box ${0, dots, L - 1}^m$:
1. *Binomial basis for universal rank:* Standard monomials $x^alpha$ fail to span all integer-valued polynomials and can collapse modulo $p$ when $d >= p$. The binomial basis $binom(x, alpha)$ takes integer values on all of $ZZ^m$ and has a lower unitriangular evaluation matrix on $calI_(m, d)$ with determinant $1$, guaranteeing split injectivity over $ZZ$ and exact rank $K = binom(m + d, d)$ over every field $FF$.
2. *Finite differences + integer Lagrange extrapolation:* For any degree-$d$ polynomial $f_c$ and shifts $y_1, dots, y_(d + 1)$, the $(d + 1)$-st multivariate finite difference recovers $f_c (x)$ from $f_c (x + sum_(j in S) y_j)$ over nonempty $S subset.eq [d + 1]$ using only signs $(-1)^(|S| - 1) in {plus.minus 1}$. Because $x + sum_(j in S) y_j$ may leave the box $Omega$, we wrap each coordinate via Euclidean division by $k$: $x + sum_(j in S) y_j = u_S + k b_S$ with $u_S in {0, dots, k - 1}^m$ and $b_S in {0, dots, d + 1}^m$. Evaluating along the integer line $u_S + t b_S$ at the $d + 1$ consecutive nodes $t in {0, dots, d}$ stays inside $Omega = {0, dots, k + d(d + 1) - 1}^m$, and extrapolating to $t = k$ uses *exact integer* Lagrange coefficients $ell_(d, t)(k) = (-1)^(d - t) binom(k, t) binom(k - t - 1, d - t) in ZZ$.
3. *Coordinatewise injective wrapping:* Choosing $y_j in {0, dots, k - 1 - d}^m$ ensures that in every coordinate $i$, the wrapped query map $y_i |-> ((c_i + y_i) mod k) + t floor((c_i + y_i) \/ k)$ is *injective* on ${0, dots, k - 1 - d}$ for every $t in {0, dots, d}$: a wrap-around increases $b$ by $1$ (adding $t <= d$) while decreasing $u$ by at least $d + 1$, preventing any collision. Balancing $k - d = d(d + 2) m$ against $L = d(d + 2)(m + 1)$ yields smoothness $(L / (k - d))^m \/ N = (1 + 1\/m)^m \/ N < e \/ N$.

= Preliminaries

Let $(G, +)$ be an abelian group and $Omega$ be a finite index set of size $N := |Omega|$. For $w, f in G^Omega$, let $Delta(w, f) := |{z in Omega : w(z) != f(z)}|$ denote their Hamming distance, and let $wt(f) := |supp(f)|$ where $supp(f) := {z in Omega : f(z) != 0}$.

*Definition 1 (Locally Correctable Code).*
A code $calC subset.eq G^Omega$ is a *$(q, delta)$-locally correctable code* ($(q, delta)$-LCC) if there exists a randomized decoding algorithm $calD$ that, given any $x in Omega$ and oracle access to any $w in G^Omega$ satisfying $Delta(w, f) <= delta N$ for some $f in calC$, makes at most $q$ queries to $w$ and satisfies $Pr[calD^w (x) = f(x)] >= 2\/3$. The decoder $calD$ is *non-adaptive* if all $q$ query locations $Q_1, dots, Q_q in Omega$ are sampled before reading any oracle values, and *$ZZ$-linear* (or *division-free group-linear*) if it outputs $sum_(j=1)^q lambda_j dot w(Q_j)$ for deterministic integers $lambda_1, dots, lambda_q in ZZ$ independent of $G$.

*Lemma 0 (Smoothness Implies Local Correction and Minimum Distance).*
_Suppose $calC subset.eq G^Omega$ admits a non-adaptive $ZZ$-linear decoder $calD$ making $q$ queries $Q_1, dots, Q_q in Omega$ such that:_
1. _(Exactness): For every $f in calC$ and $x in Omega$, $sum_(j=1)^q lambda_j dot f(Q_j) = f(x)$ holds with probability $1$._
2. _($c$-Smoothness): For every $x in Omega$, $j in [q]$, and $z in Omega$, $Pr[Q_j = z] <= c \/ N$._

_Then $calC$ is a non-adaptive $ZZ$-linear $(q, delta)$-LCC with $delta = 1 / (3 c q)$, and every nonzero $f in calC$ satisfies $wt(f) >= N / (c q)$._

_Proof._ For any $f in calC$ and $w in G^Omega$ with $E := {z in Omega : w(z) != f(z)}$ of size $|E| <= delta N = N / (3 c q)$, exactness implies $calD^w (x) = f(x)$ whenever $Q_j in.not E$ for all $j in [q]$. By the union bound and $c$-smoothness,
$ Pr[calD^w (x) != f(x)] <= sum_(j=1)^q Pr[Q_j in E] = sum_(j=1)^q sum_(z in E) Pr[Q_j = z] <= q dot |E| dot c / N <= c q delta = 1 / 3. $
For the minimum distance, let $f in calC$ be nonzero and pick $x in supp(f)$. If $wt(f) < N / (c q)$, then by the union bound $Pr[exists j in [q] : Q_j in supp(f)] <= q dot wt(f) dot c \/ N < 1$. Hence there exists a realization of the decoder's randomness for which $f(Q_j) = 0$ for all $j in [q]$; exactness and $ZZ$-linearity then force $f(x) = sum_(j=1)^q lambda_j dot 0 = 0$, contradicting $x in supp(f)$. Thus $wt(f) >= N / (c q)$. #qed

= Proof of Theorem 1

Fix integers $d >= 1$ and $m >= 1$, an abelian group $(G, +)$, and set $k := d(d + 2) m + d$, $L := d(d + 2)(m + 1) = k + d(d + 1)$, $Omega := {0, dots, L - 1}^m$, $N := L^m$, and $K := binom(m + d, d)$. Notice that every $f_c (x) = sum_(alpha in calI_(m, d)) binom(x, alpha) dot c_alpha$ is naturally defined on all of $ZZ^m$, and $calC_(m, d, L)(G)$ consists of the restrictions of these functions to $Omega$.

== Part 1: Split injectivity over $ZZ$ and exact rank over arbitrary fields

Since $d >= 1$ and $m >= 1$, we have $L = d(d + 2)(m + 1) >= 2 d(d + 2) > d$, so $calI_(m, d) subset.eq {0, dots, d}^m subset.eq Omega$. Order the $K$ multi-indices in $calI_(m, d)$ by non-decreasing total degree $|alpha|$ (breaking ties lexicographically), and consider the $K times K$ integer evaluation matrix $M = (M_(beta, alpha))_(beta, alpha in calI_(m, d))$ with entries
$ M_(beta, alpha) := binom(beta, alpha) = product_(i=1)^m binom(beta_i, alpha_i) in ZZ. $
- On the diagonal ($alpha = beta$), $M_(beta, beta) = product_(i=1)^m binom(beta_i, beta_i) = 1$.
- Strictly above the diagonal ($alpha != beta$ and $|alpha| >= |beta|$), there must exist at least one coordinate $i in [m]$ with $alpha_i > beta_i$ (otherwise $alpha_i <= beta_i$ for all $i$ together with $alpha != beta$ would imply $|alpha| < |beta|$). Because $beta_i >= 0$ and $alpha_i > beta_i$, we have $binom(beta_i, alpha_i) = 0$, and hence $M_(beta, alpha) = 0$.

Thus $M$ is lower unitriangular over $ZZ$, so $det M = 1$ and $M^(-1) in ZZ^(K times K)$. For any abelian group $G$, restricting $f_c$ to $calI_(m, d)$ yields the vector $M c in G^K$, from which $c = M^(-1)(M c)$ is recovered by a $ZZ$-linear map. Therefore $c |-> f_c$ is split injective over $ZZ$: for any finite $G$, $|calC_(m, d, L)(G)| = |G|^K$, and for any field $FF$ of arbitrary characteristic (even when $d >= charop(FF)$), reducing $M$ modulo $charop(FF)$ remains lower unitriangular of determinant $1$, so $calC_(m, d, L)(FF)$ has exact $FF$-dimension $K$.

== Part 2: Sub-exponential blocklength

Since $K = binom(m + d, d) = ((m + 1)(m + 2) dots (m + d)) / d!$, we have the exact finite-$m$ bounds
$ m^d / d! < K <= (m + d)^d / d!. $
Taking $d$-th roots gives $m < (d! K)^(1\/d) <= m + d$, and hence
$ (d! K)^(1\/d) - d <= m < (d! K)^(1\/d), quad "so" quad m = (d! K)^(1\/d) + Od (1). $
Consequently, $m + 1 = (d! K)^(1\/d)(1 + Od (K^(-1\/d)))$, and substituting into $L = d(d + 2)(m + 1)$ gives
$ log_2 L = log_2(m + 1) + log_2(d(d + 2)) = 1 / d log_2 K + 1 / d log_2(d!) + log_2(d(d + 2)) + Od (K^(-1\/d)) = 1 / d log_2 K + Od (1). $
Multiplying by $m = (d! K)^(1\/d) + Od (1)$ yields
$ log_2 N = m log_2 L = ((d! K)^(1\/d) + Od (1))(1 / d log_2 K + Od (1)) = ((d!)^(1\/d) / d) K^(1\/d) log_2 K + Od (K^(1\/d)), $
where the cross-term $Od (1) dot (1\/d) log_2 K = Od (log K)$ is absorbed into $Od (K^(1\/d))$. In particular, $N = 2^(Od (K^(1\/d) log K))$, and at $d = 2$ we obtain $log_2 N = (sqrt(2)\/2) K^(1\/2) log_2 K + O(K^(1\/2))$.

== Part 3: Division-free local correction

We first establish the two $ZZ$-linear algebraic identities on $ZZ^m$ that drive our decoder.

*Lemma 1.1 (Multivariate $(d + 1)$-st Finite Difference).*
_For every $f_c (x) = sum_(alpha in calI_(m, d)) binom(x, alpha) dot c_alpha$ (with $c_alpha in G$) and all $x, y_1, dots, y_(d + 1) in ZZ^m$,_
$ f_c (x) = sum_(emptyset != S subset.eq [d + 1]) (-1)^(|S| - 1) dot f_c (x + sum_(j in S) y_j). $

_Proof._ By $ZZ$-linearity, it suffices to verify for each $alpha in calI_(m, d)$ that the integer-valued polynomial $p_alpha (x) := binom(x, alpha) in QQ[x_1, dots, x_m]$ satisfies $sum_(S subset.eq [d + 1]) (-1)^(|S|) p_alpha (x + sum_(j in S) y_j) = 0$ in $ZZ$, then act on $c_alpha in G$ and sum over $alpha in calI_(m, d)$. For any shift $y in ZZ^m$, the forward difference operator $(Delta_y g)(x) := g(x + y) - g(x)$ lowers the total degree of any polynomial $g in QQ[x_1, dots, x_m]$ by at least $1$ (for any monomial $x^beta$ with $|beta| >= 1$, $(x + y)^beta - x^beta$ has total degree at most $|beta| - 1$, and constants are annihilated). Since $p_alpha$ has total degree $|alpha| <= d$, applying $d + 1$ commuting difference operators gives
$ (Delta_(y_1) compose dots compose Delta_(y_(d + 1)) p_alpha)(x) = sum_(S subset.eq [d + 1]) (-1)^(d + 1 - |S|) p_alpha (x + sum_(j in S) y_j) = 0. $
Multiplying by $(-1)^(d + 1)$ and isolating the $S = emptyset$ term yields the claimed identity. #qed

*Lemma 1.2 (Integer-Coefficient Lagrange Extrapolation).*
_For every $f_c (x) = sum_(alpha in calI_(m, d)) binom(x, alpha) dot c_alpha$ (with $c_alpha in G$), all $u, b in ZZ^m$, and every integer $k in ZZ$,_
$ f_c (u + k b) = sum_(t = 0)^d ell_(d, t)(k) dot f_c (u + t b), quad "where" quad ell_(d, t)(k) := (-1)^(d - t) binom(k, t) binom(k - t - 1, d - t) in ZZ. $

_Proof._ Again by $ZZ$-linearity, it suffices to check the identity in $ZZ$ for each basis polynomial $p_alpha (x) = binom(x, alpha)$ with $|alpha| <= d$. The univariate restriction $h(z) := p_alpha (u + z b) in QQ[z]$ has degree at most $|alpha| <= d$. By Lagrange interpolation at the $d + 1$ distinct integer nodes $0, 1, dots, d$, we have $h(k) = sum_(t = 0)^d L_(d, t)(k) h(t)$, where
$ L_(d, t)(k) = product_(0 <= s <= d \ s != t) (k - s) / (t - s) = ((product_(s = 0)^(t - 1) (k - s)) / t!) dot ((product_(s = t + 1)^d (k - s)) / ((-1)^(d - t) (d - t)!)) = (-1)^(d - t) binom(k, t) binom(k - t - 1, d - t) = ell_(d, t)(k). $
Because $binom(n, r) in ZZ$ for all $n in ZZ$ and $r >= 0$, every $ell_(d, t)(k)$ is an integer. Multiplying $h(k) = sum_(t = 0)^d ell_(d, t)(k) h(t)$ by $c_alpha in G$ and summing over $alpha in calI_(m, d)$ yields the identity in $G$. #qed

*The Universal Non-Adaptive $ZZ$-Linear Decoder.*
Given a target point $x in Omega = {0, dots, L - 1}^m$ and oracle access to $w : Omega -> G$:
1. Sample $y_1, dots, y_(d + 1) in {0, dots, k - 1 - d}^m$ independently and uniformly at random (note $k - d = d(d + 2) m >= 3$).
2. For each nonempty $S subset.eq [d + 1]$, perform coordinatewise Euclidean division by $k$ on $x + sum_(j in S) y_j$: write
   $ x_i + sum_(j in S) y_(j, i) = u_(S, i) + k dot b_(S, i), quad u_(S, i) in {0, dots, k - 1}, quad b_(S, i) in ZZ_(>= 0) quad (i in [m]). $
3. For each nonempty $S subset.eq [d + 1]$ and each $t in {0, dots, d}$, form the query point
   $ q_(S, t) := u_S + t dot b_S in ZZ^m. $
4. Query $w(q_(S, t))$ non-adaptively for all $(2^(d + 1) - 1)(d + 1) = q(d)$ pairs $(S, t)$, and output
   $ hat(f)(x) := sum_(emptyset != S subset.eq [d + 1]) (-1)^(|S| - 1) sum_(t = 0)^d ell_(d, t)(k) dot w(q_(S, t)). $

We verify domain containment, exactness, and smoothness in three claims.

*Claim 1.3 (Domain Containment).*
_For all $x in Omega$, $y_1, dots, y_(d + 1) in {0, dots, k - 1 - d}^m$, every nonempty subset $S subset.eq [d + 1]$, every $t in {0, dots, d}$, and every $i in [m]$, we have $0 <= b_(S, i) <= d + 1$ and $q_(S, t, i) in {0, dots, L - 1}$, so $q_(S, t) in Omega$._

_Proof._ Since $x_i <= L - 1 = k + d(d + 1) - 1$, $|S| <= d + 1$, and $y_(j, i) <= k - 1 - d$, we have
$ 0 <= x_i + sum_(j in S) y_(j, i) <= (k + d^2 + d - 1) + (d + 1)(k - 1 - d) = (d + 2) k - d - 2 < (d + 2) k. $
Dividing by $k$ gives $0 <= b_(S, i) = floor((x_i + sum_(j in S) y_(j, i)) \/ k) <= d + 1$. Therefore, for every $t in {0, dots, d}$,
$ 0 <= q_(S, t, i) = u_(S, i) + t dot b_(S, i) <= (k - 1) + d(d + 1) = L - 1, $
which proves $q_(S, t) in Omega$. #qed

*Claim 1.4 (Exactness).*
_If $w(q_(S, t)) = f_c (q_(S, t))$ for all nonempty $S subset.eq [d + 1]$ and $t in {0, dots, d}$, then $hat(f)(x) = f_c (x)$._

_Proof._ For each nonempty $S subset.eq [d + 1]$, since $x + sum_(j in S) y_j = u_S + k b_S$, Lemma 1.2 gives
$ sum_(t = 0)^d ell_(d, t)(k) dot f_c (q_(S, t)) = sum_(t = 0)^d ell_(d, t)(k) dot f_c (u_S + t b_S) = f_c (u_S + k b_S) = f_c (x + sum_(j in S) y_j). $
Substituting this into the outer sum and applying Lemma 1.1 yields $hat(f)(x) = f_c (x)$. #qed

*Claim 1.5 (Coordinatewise Injectivity and Smoothness).*
_For every $x in Omega$, nonempty $S subset.eq [d + 1]$, $t in {0, dots, d}$, and $z in Omega$,_
$ Pr[q_(S, t) = z] <= 1 / (k - d)^m = (1 + 1\/m)^m / N < e / N. $

_Proof._ Fix a nonempty $S subset.eq [d + 1]$ and choose any index $j^* in S$. Condition on all vectors $y_j$ for $j in S without {j^*}$, and set $c := x + sum_(j in S without {j^*}) y_j in ZZ_(>= 0)^m$. Write $y := y_(j^*) tilde Unif({0, dots, k - 1 - d}^m)$. Then each coordinate $i in [m]$ of $q_(S, t)$ is given independently by
$ q_(S, t, i) = phi_t (c_i, y_i) := ((c_i + y_i) mod k) + t dot floor((c_i + y_i) / k). $
We show that for every fixed integer $c_i >= 0$ and every $t in {0, dots, d}$, the map $y_i |-> phi_t (c_i, y_i)$ is *injective* on ${0, dots, k - 1 - d}$. Suppose $phi_t (c_i, y) = phi_t (c_i, y')$ for some $0 <= y < y' <= k - 1 - d$. Write $c_i + y = u + k b$ and $c_i + y' = u' + k b'$ with $u, u' in {0, dots, k - 1}$. Because $0 < y' - y <= k - 1 - d < k$, we have $b' in {b, b + 1}$:
- If $b' = b$, then $u' - u = y' - y > 0$, so $phi_t (c_i, y') - phi_t (c_i, y) = u' - u > 0$, a contradiction.
- If $b' = b + 1$, then $u' - u = (y' - y) - k$, so
  $ phi_t (c_i, y') - phi_t (c_i, y) = (u' - u) + t (b' - b) = (y' - y) - k + t <= (k - 1 - d) - k + d = -1 < 0, $
  again a contradiction.

Hence $y_i |-> phi_t (c_i, y_i)$ is injective on ${0, dots, k - 1 - d}$ for every $i in [m]$. Since $y_1, dots, y_m$ are independent and uniform on ${0, dots, k - 1 - d}$, we have $Pr[q_(S, t) = z | (y_j)_(j != j^*)] <= (k - d)^(-m)$. Averaging over $(y_j)_(j != j^*)$ gives $Pr[q_(S, t) = z] <= (k - d)^(-m)$. Finally, since $k - d = d(d + 2) m$ and $L = d(d + 2)(m + 1)$, we have $L / (k - d) = (m + 1) / m = 1 + 1\/m$, whence
$ 1 / (k - d)^m = (L / (k - d))^m dot 1 / L^m = (1 + 1\/m)^m / N < e / N.
$
This completes the proof of Claim 1.5. #qed

== Part 4: Local correction radius and constant relative minimum distance

Applying Lemma 0 with $q = q(d) = (2^(d + 1) - 1)(d + 1)$ and smoothness $c = (1 + 1\/m)^m < e$ (from Claims 1.3–1.5) immediately shows that $calC_(m, d, L)(G)$ is a non-adaptive $ZZ$-linear $(q(d), delta)$-LCC with $delta = 1 / (3 (1 + 1\/m)^m q(d)) > 1 / (3 e dot q(d)) = delta(d)$, and that every nonzero codeword $f in calC_(m, d, L)(G)$ satisfies $wt(f) >= N / ((1 + 1\/m)^m q(d)) > N / (e dot q(d))$. This completes the proof of Theorem 1. #qed

= Proof of Theorem 2

Fix integers $n >= 1$, $k >= 2$, and an abelian group $(G, +)$. Set $Omega := {0, 1, dots, k - 1}^n$ ($N = k^n$), and for $c in G^n$ let $f_c (x) := sum_(i=1)^n x_i dot c_i$. Since $k >= 2$, the $n$ standard basis vectors $e_1, dots, e_n in {0, 1}^n subset.eq Omega$ satisfy $f_c (e_i) = c_i$, giving an explicit $ZZ$-linear left inverse and hence split injectivity over $ZZ$.

*The $3$-Query $ZZ$-Linear Decoder.*
Given $x in Omega$ and oracle $w : Omega -> G$:
1. Independently for each coordinate $i in [n]$, sample $y_i tilde Unif(Y_i)$, where $Y_i := {0, dots, k - 1} without {x_i}$ has size $k - 1 >= 1$.
2. Define $q, r in ZZ^n$ coordinatewise via Euclidean division of $x_i + (k - 1) y_i$ by $k$:
   $ x_i + (k - 1) y_i = k dot q_i + r_i, quad r_i in {0, dots, k - 1}, quad q_i := floor((x_i + (k - 1) y_i) / k). $
   Equivalently, $r_i = (x_i - y_i) mod k$ and $q_i = y_i + floor((x_i - y_i) / k)$.
3. Query $w(q), w(r), w(y)$ non-adaptively and output
   $ hat(f)(x) := k dot w(q) + w(r) - (k - 1) dot w(y). $

*Exactness.* Since $x = k q + r - (k - 1) y$ in $ZZ^n$ and $f_c$ is $ZZ$-linear in $x$, whenever $w$ agrees with $f_c$ on ${q, r, y}$ we have
$ hat(f)(x) = k dot f_c (q) + f_c (r) - (k - 1) dot f_c (y) = f_c (k q + r - (k - 1) y) = f_c (x). $

*Domain Containment and Exact Bijectivity.* Fix $i in [n]$ and $x_i in {0, dots, k - 1}$, and let $y_i$ range over $Y_i = {0, dots, k - 1} without {x_i}$:
- The identity map $y_i |-> y_i$ is a bijection from $Y_i$ onto $Y_i subset.eq {0, dots, k - 1}$.
- Since $r_i = (x_i - y_i) mod k$ vanishes if and only if $y_i = x_i$, the map $y_i |-> r_i$ is a bijection from $Y_i$ onto ${1, dots, k - 1} subset.eq {0, dots, k - 1}$.
- For $q_i = y_i + floor((x_i - y_i) / k)$:
  - if $0 <= y_i < x_i$, then $0 < x_i - y_i <= k - 1$, so $floor((x_i - y_i) / k) = 0$ and $q_i = y_i in {0, dots, x_i - 1}$;
  - if $x_i < y_i <= k - 1$, then $-(k - 1) <= x_i - y_i < 0$, so $floor((x_i - y_i) / k) = -1$ and $q_i = y_i - 1 in {x_i, dots, k - 2}$.
  Thus $y_i |-> q_i$ is a bijection from $Y_i$ onto ${0, dots, k - 2} subset.eq {0, dots, k - 1}$.

In particular, $y, r, q in Omega$ always hold, and each of the three queries $Q in {y, r, q}$ is uniformly distributed over a product of $n$ sets of size $k - 1$. Therefore, for every $z in Omega$ and $Q in {y, r, q}$,
$ Pr[Q = z] <= 1 / (k - 1)^n = (k / (k - 1))^n dot 1 / N. $
Applying Lemma 0 with $q = 3$ and $c = (k / (k - 1))^n$ gives the non-adaptive $ZZ$-linear $(3, delta)$-LCC bound with $delta = 1 / (9 (k / (k - 1))^n) = (1\/9)((k - 1) / k)^n$.

*Finite-$n$ Instantiations.*
- *At $k = n + 1$:* The blocklength is $N = (n + 1)^n$, so the ratio to Stade's $(5 n)^n$ is $(5 n)^n / (n + 1)^n = 5^n / (1 + 1\/n)^n > 5^n \/ e$ for all $n >= 1$. Since $(1 + 1\/n)^n$ is strictly increasing in $n >= 1$ with limit $e$, the decoding radius
  $ delta = 1 / 9 (n / (n + 1))^n = 1 / (9 (1 + 1\/n)^n) $
  is strictly decreasing from $1\/18 approx 0.05556$ at $n = 1$ to $1 / (9 e) approx 0.04087$, and hence satisfies $delta > 1 / (9 e) > 1\/25$ for *every* $n >= 1$.
- *At $k = 5 n$:* The blocklength matches Stade's $N = (5 n)^n$, and the decoding radius is $delta_n := (1\/9)(1 - 1\/(5 n))^n$. By AM–GM applied to $n$ copies of $1 - 1\/(5 n)$ and one copy of $1$,
  $ (1 - 1 / (5 n))^(n / (n + 1)) dot 1^(1 / (n + 1)) < (n (1 - 1 / (5 n)) + 1) / (n + 1) = 1 - 1 / (5 (n + 1)), $
  so $(1 - 1\/(5 n))^n < (1 - 1\/(5 (n + 1)))^(n + 1)$ for all $n >= 1$. Thus $delta_n$ is *strictly increasing* in $n >= 1$, rising from its minimum $delta_1 = (1\/9)(4\/5) = 4\/45 approx 0.08889 > 1\/12$ at $n = 1$ to $lim_(n -> infinity) delta_n = 1 / (9 e^(1\/5)) approx 0.09097$ from below. In particular, $delta_n >= 4\/45 > 1\/12$ holds for *every* $n >= 1$ (at least $16\/3 approx 5.33 times$ Stade's $1\/60$). #qed

= Discussion and open problems

Theorem 1 establishes that sub-exponential blocklength $N = 2^(Od (K^(1\/d) log K))$ is achievable by constant-query LCCs over *arbitrary* abelian groups $G$ without field division. Two natural open problems remain:
1. *Query complexity as a function of $d$:* Our division-free decoder uses $q(d) = (2^(d + 1) - 1)(d + 1)$ queries (exponential in $d$), whereas Dvir's characteristic-$0$ construction \[3\] achieves $q = 2 d + 1$ (linear in $d$) using quadratic-curve interpolation over $RR$. Can a universal division-free $ZZ$-linear LCC achieve $N = 2^(Od (K^(1\/d) log K))$ with $q = O(d)$ (or polynomial in $d$) queries over arbitrary abelian groups?
2. *Sub-exponential $3$-query LCCs over arbitrary abelian groups:* Over finite fields, matching-vector codes \[7, 8\] achieve sub-exponential blocklength $N = 2^(2^(O(sqrt(log K log log K))))$ with $q = 3$ queries, whereas Theorem 2 (like Stade \[4\]) achieves $3$-query $ZZ$-linear decoding at super-exponential blocklength $(K + 1)^K$. Whether $3$-query LCCs over arbitrary abelian groups can break the exponential barrier remains wide open.

= Computational verification

All algebraic identities, rank claims, domain bounds, smoothness bounds, adversarial decoding guarantees, minimum weights, and finite-$n$ inequalities in Theorems 1 and 2 were verified computationally in the accompanying Python suite `verify_abelian_group_lcc.py` (exit code $0$, zero violations):
- *Split injectivity and $FF_2$ full rank ($d >= charop(FF_2)$):* Verified lower unitriangularity ($det M = 1$) over $ZZ$ and over $FF_2$ for all $d in {1, 2, 3, 4}$ and $m in {1, 2}$ (including $d = 3, m = 2, K = 10$ and $d = 4, m = 2, K = 15$ over $FF_2$).
- *Identities (Lemmas 1.1 & 1.2) and extreme corners:* Verified over cyclic groups $ZZ, ZZ\/2 ZZ, ZZ\/5 ZZ, ZZ\/6 ZZ, ZZ\/12 ZZ$ ($d = 1..4, m = 1..3$) and over the non-cyclic mixed torsion/free group $G = ZZ\/2 ZZ times ZZ\/6 ZZ times ZZ$ ($d = 1..5, m = 1..2$) at all extreme corners $x in {0, L - 1}^m$ and $y_j in {0, k - 1 - d}^m$, cross-checking $ell_(d, t)(k)$ against exact rational Lagrange basis products.
- *Injectivity, smoothness, adversarial decoding, and minimum weight:* Exhaustively verified 1D injectivity ($d = 1..3, m = 1..2$), exact 2D worst-corner smoothness at $(d, m) in {(1, 2), (2, 1)}$ matching $(1 + 1\/m)^m \/ N < e \/ N$, worst-case $1$-error adversarial decoding at $(d, m) = (1, 2)$ ($N = 81, q = 6$, worst failure probability $0.15818 <= 1\/3$), and exact minimum Hamming weight $36 > N / (e dot q(1)) approx 4.97$ over $ZZ\/2 ZZ$.
- *Theorem 2 ($3$-query LCC):* Exhaustively verified bijectivity and smoothness over $ZZ\/6 ZZ$ for $n = 1, 2, 3, 4$, exact decoding over $ZZ\/2 ZZ times ZZ\/6 ZZ times ZZ$ for $n = 1, 2, 3$ and $k in {2, n + 1, 5 n}$, and exact finite-$n$ monotonicity of $delta$ for $k = n + 1$ and $k = 5 n$ up to $n = 1000$.

#v(0.4em)
= References

#set par(hanging-indent: 1.6em, first-line-indent: 0em)
#set text(size: 8.8pt)

\[1\] J. Katz and L. Trevisan, "On the efficiency of local decoding procedures for error-correcting codes," in _Proc. 32nd Annual ACM Symposium on Theory of Computing (STOC)_, pp. 80–86, 2000.

\[2\] S. Yekhanin, "Locally decodable codes," _Foundations and Trends in Theoretical Computer Science_, vol. 6, no. 3, pp. 139–255, 2012.

\[3\] Z. Dvir, "Locally correctable codes over the reals," _arXiv:2611.13281_, November 2026.

\[4\] J. Stade, "3-query locally correctable codes over arbitrary abelian groups," _arXiv:2612.07561_, December 2026.

\[5\] P. Amireddy, A. Behera, M. Paraashar, S. Srinivasan, and M. Sudan, "Low-degree testing over the reals and abelian groups," _arXiv:2403.20305_, March 2024.

\[6\] P. Amireddy, A. Behera, M. Paraashar, S. Srinivasan, and M. Sudan, "Local correction of low-degree polynomials over grids and abelian groups," _arXiv:2411.07374_, November 2024.

\[7\] S. Yekhanin, "Towards 3-query locally decodable codes of subexponential length," _Journal of the ACM_, vol. 55, no. 1, Article 1, 2008.

\[8\] K. Efremenko, "3-query locally decodable codes of subexponential length," _SIAM Journal on Computing_, vol. 41, no. 6, pp. 1694–1703, 2012.
