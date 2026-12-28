#let author = "Daniel Berlin"
#let title = "Sub-Exponential Waring Rank Debordering Without the Logarithmic Factor: Arbitrary Cactus Schemes, Stable-Range Border Rank, and Partial-Derivative Dimension"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.85in, y: 0.68in), numbering: "1")
#set text(size: 9.8pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.2pt)
#show heading.where(level: 2): set text(size: 10.6pt)
#show heading.where(level: 3): set text(size: 10.0pt)

#let CC = $bb(C)$
#let PP = $bb(P)$
#let ZZ = $bb(Z)$
#let fm = $frak(m)$
#let calM = $cal(M)$
#let WR = $op("WR")$
#let bWR = $underline(op("WR"))$
#let cr = $op("cr")$
#let Spec = $op("Spec")$
#let Soc = $op("Soc")$
#let Ann = $op("Ann")$
#let gr = $op("gr")$
#let span = $op("span")$
#let reg = $op("reg")$
#let ev = $op("ev")$

#align(center)[
  #text(size: 13.8pt, weight: "bold", hyphenate: false)[
    Sub-Exponential Waring Rank Debordering Without the Logarithmic Factor: \
    Arbitrary Cactus Schemes, Stable-Range Border Rank, and \
    Partial-Derivative Dimension
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/cactus-waring-debordering")[github.com/dberlin/random-agent-research/cactus-waring-debordering]]
]

#v(0.45em)

*Abstract.* Bounding the Waring rank $WR(f)$ of a homogeneous degree-$d$ polynomial $f in CC[x_0, dots, x_n]_d$ in terms of its border Waring rank $bWR(f)$ or its cactus rank $cr(f)$ is a central problem in algebraic complexity theory and classical algebraic geometry. Recently, Shpilka (2025) broke the long-standing exponential barrier $d dot 4^r$ for border Waring rank, proving the sub-exponential bound $WR(f) <= d dot r^(O(sqrt(r))) = d dot 2^(O(sqrt(r) log r))$.

We remove the logarithmic factor from the exponent completely, proving three unified results via local Artinian Gorenstein duality, Macaulay's growth theorem, and telescoping Vandermonde interpolation:
(1) *Full non-homogeneous cactus debordering (Theorem 1):* For every homogeneous polynomial $f in CC[x_0, dots, x_n]_d$ ($d >= 1$) of *cactus rank* $r = cr(f) >= 1$—apolar to an arbitrary, possibly non-homogeneous and non-smoothable $0$-dimensional scheme $Z subset PP^n$ of length $r$—we have
$ WR(f) <= d dot 2^(10 sqrt(r)), quad "and asymptotically" quad WR(f) <= d dot 2^((2 sqrt(5) + o(1)) sqrt(r)) approx d dot 2^(4.472 sqrt(r)). $
(2) *Stable-range border Waring rank debordering (Corollary 1):* For every homogeneous form $f$ of border Waring rank $bWR(f) = r$ in the *stable range* $d >= r - 1$—and more generally for every non-wild form satisfying $cr(f) <= bWR(f)$—we obtain $WR(f) <= d dot 2^(10 sqrt(r))$ (asymptotically $d dot 2^((2 sqrt(5) + o(1)) sqrt(r))$), removing the $log r$ factor from Shpilka's exponent. We explicitly delineate the boundary at $d < r - 1$, where *wild forms* can exhibit $bWR(f) < cr(f)$.
(3) *Degree-free bound from partial-derivative dimension (Theorem 2) and arbitrary cactus binary-form lifting (Proposition 3):* For every homogeneous $f in CC[x_1, dots, x_n]_d$ ($d >= 1$) with total partial-derivative dimension $r = dim(partial^* f)$ and $s = dim(partial^1 f)$ essential variables, unconditionally $WR(f) <= binom(s + d - 1, d) <= 2^(6 sqrt(r))$ (in fact $2^(4.27 sqrt(r))$, with no factor of $d$, and optimal constant $sqrt(8) approx 2.828$ in the $s <= d - 1$ regime). For small cactus rank $c$, a one-paragraph binary-form lifting argument yields $WR(f) <= d dot 4^(c - 1)$ for all $d >= 1$, generalizing Dutta–Gesmundo–Ikenmeyer–Landsberg–Lysikov (STACS 2024) to arbitrary non-smoothable schemes.

= Introduction and main results

For a homogeneous polynomial $f in CC[x_0, x_1, dots, x_n]_d$ of degree $d >= 1$, the *Waring rank* $WR(f)$ is the minimum integer $k$ such that $f = sum_(i=1)^k ell_i^d$ for linear forms $ell_i in CC[x_0, dots, x_n]_1$. The *border Waring rank* $bWR(f)$ is the minimum $k$ such that $f$ lies in the Zariski (equivalently Euclidean) closure of the set of polynomials of Waring rank at most $k$. Via Macaulay's apolarity theory \[1\], a broader scheme-theoretic measure is the *cactus rank* $cr(f)$ \[2, 3\]: the minimum length $r = dim_CC H^0(Z, cal(O)_Z)$ of a $0$-dimensional scheme $Z subset PP^n$ whose saturated homogeneous ideal $I_Z subset CC[partial_0, dots, partial_n]$ is apolar to $f$ (meaning $I_Z subset.eq Ann(f)$).

Relating $WR(f)$ to $bWR(f)$ and $cr(f)$—known as *Waring rank debordering*—is fundamental both to geometric complexity theory \[4\] and to tensor/polynomial decomposition. For decades, the only general upper bounds were exponential in $r$: Ballico and Bernardi \[5\] and Buczyńska–Buczyński \[3\] gave bounds depending on the scheme structure, while Dutta, Gesmundo, Ikenmeyer, Landsberg, and Lysikov (DGIL) \[6\] proved $WR(f) <= d dot 4^(bWR(f))$ (and refinements for smoothable schemes). In a recent breakthrough, Shpilka \[7\] established the first sub-exponential debordering bound for border Waring rank,
$ WR(f) <= d dot r^(O(sqrt(r))) = d dot 2^(O(sqrt(r) log r)), $
leaving open whether the $log r$ factor in the exponent is inherent and whether sub-exponential debordering extends to arbitrary (non-smoothable, non-homogeneous) cactus schemes.

We answer both questions affirmatively. Our main engine combines local Artinian Gorenstein duality on $A = cal(O)_(Z, p)$ with Macaulay's growth theorem on the associated graded ring $R = gr_fm (A)$ and a telescoping Vandermonde interpolation along nested annihilator-adapted generating sets. Crucially, the proof handles *completely arbitrary non-homogeneous and non-smoothable local schemes*—where the Hilbert function of $R = gr_fm (A)$ need not be symmetric or even unimodal.

== Main theorems and scope

*Theorem 1 (Full non-homogeneous cactus debordering).*
_Let $f in CC[x_0, x_1, dots, x_n]_d$ ($d >= 1$) be any homogeneous polynomial of cactus rank $r = cr(f) >= 1$ (apolar to an arbitrary, possibly non-homogeneous and non-smoothable $0$-dimensional scheme $Z subset PP^n$ of length $r$). Then_
$ WR(f) <= d dot 2^(10 sqrt(r)). $
_Moreover, as $r -> infinity$,_
$ WR(f) <= d dot 2^((2 sqrt(5) + o(1)) sqrt(r)) quad (2 sqrt(5) approx 4.4721). $

*Corollary 1 (Border Waring rank in the stable range $d >= r - 1$ and non-wild forms).*
_Let $f in CC[x_0, dots, x_n]_d$ ($d >= 1$) have border Waring rank $bWR(f) = r >= 1$. Whenever $d >= r - 1$ (the stable range), or more generally whenever $f$ is a non-wild form satisfying $cr(f) <= bWR(f)$, we have_
$ WR(f) <= d dot 2^(10 sqrt(r)), quad "and asymptotically" quad WR(f) <= d dot 2^((2 sqrt(5) + o(1)) sqrt(r)). $

*Remark on wild forms and the $d >= r - 1$ scope.*
The hypothesis $d >= r - 1$ in Corollary 1 is essential for arbitrary border-rank forms. By Buczyńska and Buczyński \[3\], every smoothable $0$-dimensional scheme $Z subset PP^n$ of length $r$ has Castelnuovo–Mumford regularity $reg(Z) <= r$, so its Hilbert function stabilizes at $H_Z (d) = r$ for all $d >= r - 1$; consequently, the saturation of any flat limit of ideals of $r$ distinct points in $PP^n$ is apolar to $f$, giving $cr(f) <= bWR(f)$ unconditionally whenever $d >= r - 1$. In contrast, when $d < r - 1$, *wild forms* with $bWR(f) < cr(f)$ are known to exist (Buczyńska–Buczyński \[3\], Huang–Michałek–Ventura \[8\], Dias–Gondim \[9\]). Thus our comparison against Shpilka's $d dot r^(O(sqrt(r)))$ bound \[7\] applies unconditionally to all forms of cactus rank $r$ (for all $d >= 1$), to all border-rank-$r$ forms in the stable range $d >= r - 1$, and to all non-wild forms, eliminating the $log r$ factor from the exponent in every such regime.

*Theorem 2 (Degree-free Waring rank from total partial-derivative dimension).*
_Let $f in CC[x_1, dots, x_n]_d$ ($d >= 1$) be a nonzero homogeneous polynomial with total partial-derivative dimension $r := dim_CC (partial^* f) = sum_(k=0)^d dim_CC (partial^k f)$ and $s := dim_CC (partial^1 f)$ essential variables. Then, with zero dependence on $d$ or $n$,_
$ WR(f) <= binom(s + d - 1, d) <= 2^((4 dot 6^(1\/4)) / (e^(3\/4) ln 2) sqrt(r)) < 2^(4.27 sqrt(r)) <= 2^(6 sqrt(r)). $
_Furthermore, whenever $s <= d - 1$, the bound sharpens to $WR(f) <= binom(s + d - 1, d) <= 2^(sqrt(8 r))$ ($sqrt(8) approx 2.8284$), which is asymptotically tight as $s = d - 1 -> infinity$._

*Proposition 3 (Binary-form lifting for arbitrary cactus rank).*
_Let $f in CC[x_0, dots, x_n]_d$ ($d >= 1$) have arbitrary cactus rank $c = cr(f) >= 1$ (apolar to an arbitrary, possibly non-smoothable $0$-dimensional scheme $Z subset PP^n$ of length $c$). Then_
$ WR(f) <= d dot 4^(c - 1). $

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto),
  inset: 5pt,
  align: (left, left, left, left),
  [*Result*], [*Parameter $r$*], [*Scope*], [*Waring rank upper bound*],
  [DGIL \[6\]], [Border rank $bWR(f)$], [All $d >= 1$ (smoothable)], [$d dot 4^r$],
  [Shpilka \[7\]], [Border rank $bWR(f)$], [All $d >= 1$], [$d dot r^(O(sqrt(r))) = d dot 2^(O(sqrt(r) log r))$],
  [*Proposition 3*], [Cactus rank $cr(f) = c$], [All $d >= 1$, non-smoothable], [$d dot 4^(c - 1)$],
  [*Theorem 1*], [Cactus rank $cr(f) = r$], [All $d >= 1$, arbitrary schemes], [$d dot 2^(10 sqrt(r))$; asymp. $d dot 2^((2 sqrt(5) + o(1)) sqrt(r))$],
  [*Corollary 1*], [Border rank $bWR(f) = r$], [$d >= r - 1$ or non-wild forms], [$d dot 2^(10 sqrt(r))$; asymp. $d dot 2^((2 sqrt(5) + o(1)) sqrt(r))$],
  [*Theorem 2*], [Deriv. dim. $dim(partial^* f) = r$], [All $d >= 1$, degree-free], [$binom(s + d - 1, d) <= 2^(4.27 sqrt(r)) <= 2^(6 sqrt(r))$],
)
]
]

= Preliminaries: apolarity, Macaulay's theorem, and binomial entropy

== Apolarity and dual surjectivity

Let $S = CC[x_0, dots, x_n]$ and $T = CC[partial_0, dots, partial_n]$ act on $S$ by differentiation, inducing a non-degenerate pairing between $T_d$ and $S_d$ for every $d >= 0$. For a $0$-dimensional scheme $Z subset PP^n$, its saturated homogeneous ideal $I_Z subset T$ decomposes over its connected (local) components $Z = union.sq_(i=1)^t Z_i$ as $I_Z = inter.big_(i=1)^t I_(Z_i)$. In every degree $d >= 1$, we have $(I_Z)_d = inter.big_(i=1)^t (I_(Z_i))_d subset T_d$. By exactness of finite-dimensional linear duality, taking orthogonal complements in $S_d$ gives *dual surjectivity* for *every* $d >= 1$ (with no regularity or $d >= r - 1$ restriction):
$ (I_Z)_d^perp = sum_(i=1)^t (I_(Z_i))_d^perp. $

For a single local scheme $Z = Spec(A)$ of length $r = dim_CC (A)$ supported at $p in PP^n$, after a linear change of coordinates placing $p = [1 : 0 : dots.c : 0]$, we may write $A = CC[y_1, dots, y_n] \/ I$ as a local Artinian $CC$-algebra with maximal ideal $fm = (y_1, dots, y_n) A$. Writing $X := x_0 dot 1_A + sum_(j=1)^n x_j y_j in A times.o_CC S_1$, a form $f in S_d$ lies in $(I_Z)_d^perp$ if and only if there exists a $CC$-linear functional $ell in A^*$ such that
$ f(x_0, x_1, dots, x_n) = ell(X^d). $
Indeed, for any $P in T_d$, $P(partial) X^d = d! dot P(1_A, y_1, dots, y_n) in A$, which vanishes for $P in (I_Z)_d$; conversely, any $f in (I_Z)_d^perp$ defines $P |-> (1\/d!) P(partial) f$ on $T_d \/ (I_Z)_d arrow.hook A$, which extends to some $ell in A^*$ satisfying $ell(X^d) = f$.

== Macaulay's growth theorem and backward Macaulay

For integers $h >= 1$ and $k >= 1$, the *$k$-th Macaulay (binomial) representation* of $h$ is the unique expansion
$ h = binom(a_k, k) + binom(a_(k-1), k-1) + dots.c + binom(a_delta, delta), quad a_k > a_(k-1) > dots.c > a_delta >= delta >= 1. $
Define the Macaulay upper-shift operator $h^(chevron.l k chevron.r) := sum_(i=delta)^k binom(a_i + 1, i + 1)$ (with $0^(chevron.l k chevron.r) := 0$). By Macaulay's theorem \[10\], the Hilbert function $h_j = dim_CC (R_j)$ of any standard graded $CC$-algebra $R = plus.o.big_(j >= 0) R_j$ (generated in degree $1$ over $R_0 = CC$) satisfies $h_(j+1) <= h_j^(chevron.l j chevron.r)$ for all $j >= 1$. Since $h |-> h^(chevron.l j chevron.r)$ is strictly increasing on $ZZ_(>= 0)$, iterating yields *backward Macaulay*: for any $1 <= j <= k$,
$ h_j >= sum_(i = max(delta, k - j + 1))^k binom(a_i - (k - j), i - (k - j)), $
because any strictly smaller value of $h_j$ would yield $h_k < h_k$ after $k - j$ forward shifts. Summing the right-hand side over $j = 1, dots, k$ and applying the Hockey-Stick identity $sum_(u=1)^i binom(m + u, u) = binom(m + i + 1, i) - 1$ (with $m = a_i - i >= 0$) yields
$ sum_(j=1)^k h_j >= sum_(i=delta)^k (binom(a_i + 1, i) - 1). $

== Universal binomial entropy inequality

*Lemma 0 (Universal binomial inequality).*
_For all integers $a, b >= 0$, $binom(a + b, b) <= 2^(2 sqrt(a b))$._

_Proof._ If $a = 0$ or $b = 0$, both sides equal $1$. For $a, b >= 1$, set $p = b \/ (a + b) in (0, 1)$. From $1 = (p + (1 - p))^(a+b) >= binom(a + b, b) p^b (1 - p)^a$, we get $log_2 binom(a + b, b) <= (a + b) H_2 (p)$, where $H_2 (p) = -p log_2 p - (1 - p) log_2 (1 - p)$. We claim $g(p) := 2 sqrt(p(1 - p)) - H_2 (p) >= 0$ for all $p in (0, 1)$. By symmetry $g(p) = g(1 - p)$, consider $p in (0, 1\/2]$. We have $g(0^+) = g(1\/2) = 0$ and
$ g'(p) = (1 - 2p) / sqrt(p(1 - p)) - (1 / (ln 2)) ln((1 - p) / p), quad g''(p) = 1 / (p(1 - p)) (1 / (ln 2) - 1 / (2 sqrt(p(1 - p)))). $
On $(0, 1\/2]$, $sqrt(p(1 - p))$ increases strictly from $0$ to $1\/2$, so $g''(p)$ changes sign exactly once, from negative to positive. Since $g'(0^+) = +infinity$ and $g'(1\/2) = 0$ with $g''(1\/2) > 0$, $g'(p)$ starts positive, crosses zero once, and remains negative on the remainder of $(0, 1\/2)$. Hence $g$ increases from $0$ to a unique maximum and decreases back to $0$, proving $g(p) >= 0$. Substituting $p = b \/ (a + b)$ yields $(a + b) H_2 (p) <= (a + b) dot 2 sqrt(a b \/ (a + b)^2) = 2 sqrt(a b)$. #h(1fr) $square$

= Proof of Theorem 1 and Corollary 1

== Step 1: Reduction to a single local Artinian Gorenstein algebra

Let $Z = union.sq_(i=1)^t Z_i subset PP^n$ be an apolar $0$-dimensional scheme of total length $r = sum_(i=1)^t r_i$ with $r_i >= 1$. By dual surjectivity (Section 2.1), $f = sum_(i=1)^t f_i$ with $f_i in (I_(Z_i))_d^perp$ for all $d >= 1$, so $WR(f) <= sum_(i=1)^t WR(f_i)$.

Note that for every constant $C >= sqrt(2) + 1 approx 2.4142$, the function $Phi_C (x) := 2^(C sqrt(x))$ is strictly superadditive on $[1, infinity)$: its derivative $Phi'_C (x) = (C ln 2 \/ (2 sqrt(x))) 2^(C sqrt(x))$ is increasing on $[1, infinity)$ (since $C ln 2 > 1$), so for any $a >= b >= 1$,
$ Phi_C (a + b) - Phi_C (a) >= Phi_C (2b) - Phi_C (b) = Phi_C (b) (2^(C (sqrt(2) - 1) sqrt(b)) - 1) >= Phi_C (b). $
In particular, both $2^(10 sqrt(x))$ and $2^(C_epsilon sqrt(x))$ for $C_epsilon = 2 sqrt(5) (1 + epsilon)$ ($epsilon > 0$) are superadditive on $[1, infinity)$. Thus, proving Theorem 1 for a single local scheme of length $r$ immediately implies Theorem 1 for arbitrary disconnected schemes of total length $r$.

Now fix a single local scheme $Z = Spec(A)$ of length $r$ with $f(x) = ell(X^d)$ as in Section 2.1. If $f = 0$, $WR(f) = 0$ trivially. Otherwise, define the kernel ideal
$ J := {a in A : ell(a A) = 0} subset.eq ker(ell). $
Then $ell$ descends to a functional $overline(ell) : overline(A) := A \/ J -> CC$ with $overline(ell)(overline(X)^d) = f(x)$, and the bilinear pairing $(a, b) |-> overline(ell)(a b)$ on $overline(A)$ is *non-degenerate*. Hence $overline(A)$ is a *local Artinian Gorenstein* $CC$-algebra of dimension $overline(r) = dim_CC (overline(A)) <= r$. If $overline(r) = 1$, then $f(x) = overline(ell)(1) x_0^d$ has $WR(f) <= 1 <= d dot 2^(10 sqrt(r))$.

Replacing $(A, ell, r)$ by $(overline(A), overline(ell), overline(r))$, we assume henceforth that $A$ is a local Artinian Gorenstein $CC$-algebra of dimension $r >= 2$, with maximal ideal $fm$, Loewy length (socle degree) $e := max{k >= 0 : fm^k != 0} in [1, r - 1]$, and unique $1$-dimensional socle
$ Soc(A) := Ann_A (fm) = fm^e, quad dim_CC (Soc(A)) = 1. $
For $0 <= k <= e + 1$, define the annihilator filtration $S_k := Ann_A (fm^k) = {a in A : a fm^k = 0}$. By non-degeneracy of the Gorenstein pairing $(a, b) |-> ell(a b)$, we have $S_k = (fm^k)^perp$, hence $dim_CC (S_k) = r - dim_CC (fm^k)$, with $S_0 = 0$, $S_1 = Soc(A) = fm^e$, and $S_e = fm$ (since $fm dot fm^e = 0$ while $1 in.not S_e$).

== Step 2: Gorenstein annihilator–cotangent duality

*Lemma 1 (Gorenstein duality).*
_For every $1 <= k <= e$, define $c(k) := dim_CC (fm \/ (fm^2 + S_k))$. Then_
$ c(k) = dim_CC (S_2 inter fm^k) - 1. $

_Proof._ For $1 <= k <= e$, $fm^k != 0$, so $S_k$ contains no unit and hence $S_k subset.eq fm$, giving $fm^2 + S_k subset.eq fm$. Under the non-degenerate Gorenstein pairing $(a, b) |-> ell(a b)$, we have $(fm^2)^perp = Ann_A (fm^2) = S_2$ and $(S_k)^perp = ((fm^k)^perp)^perp = fm^k$. Therefore
$ (fm^2 + S_k)^perp = (fm^2)^perp inter (S_k)^perp = S_2 inter fm^k. $
Taking dimensions gives $dim_CC (fm^2 + S_k) = r - dim_CC (S_2 inter fm^k)$, and since $dim_CC (fm) = r - 1$,
$ c(k) = dim_CC (fm) - dim_CC (fm^2 + S_k) = (r - 1) - (r - dim_CC (S_2 inter fm^k)) = dim_CC (S_2 inter fm^k) - 1. $
#v(-1.4em) #h(1fr) $square$

== Step 3: Master telescoping interpolation

*Lemma 2 (Master telescoping interpolation).*
_Let $0 = k_0 < k_1 < k_2 < dots.c < k_L = e$ be any strictly increasing integer sequence ($L >= 1$), and set $c_i := c(k_i) = dim_CC (fm \/ (fm^2 + S_(k_i)))$ for $0 <= i <= L - 1$ (with $S_0 = 0$, so $c_0 = dim_CC (fm \/ fm^2) <= r - 1$). Then_
$ WR(f) <= 1 + 2 d e sum_(i=0)^(L-1) binom(c_i + k_(i+1), k_(i+1)). $

_Proof._ We construct nested finite subsets $emptyset = G_L subset.eq G_(L-1) subset.eq dots.c subset.eq G_1 subset.eq G_0 subset fm$ by downward induction on $i = L, L - 1, dots, 0$, maintaining the invariants $W_i + fm^2 + S_(k_i) = fm$ (where $W_i := span_CC (G_i)$), $|G_i| = c_i$, and $G_i without G_(i+1) subset.eq S_(k_(i+1))$ for $i < L$.
- *Base $i = L$:* Since $k_L = e$ and $S_e = fm$, we have $c(k_L) = 0$, so $G_L = emptyset$ satisfies the invariants.
- *Inductive step $i + 1 -> i$:* Because $fm^2 + S_(k_i) subset.eq fm^2 + S_(k_(i+1)) subset.eq fm$, the images of $G_(i+1)$ form a basis of $fm \/ (fm^2 + S_(k_(i+1)))$ and are therefore linearly independent modulo $fm^2 + S_(k_i)$. Together with $S_(k_(i+1))$, they span all of $fm \/ (fm^2 + S_(k_i))$. Hence we may extend $G_(i+1)$ by a set $Delta_i subset S_(k_(i+1))$ of size $c_i - c_(i+1)$ to form $G_i = G_(i+1) union.sq Delta_i$ whose image is a basis of $fm \/ (fm^2 + S_(k_i))$.

At $i = 0$, $S_0 = 0$ gives $W_0 + fm^2 = fm$. Since $fm^(e+1) = 0$, iterating $fm = W_0 + fm^2$ yields $fm = W_0 + W_0^2 + dots.c + W_0^e$; thus $G_0 = {g_1, dots, g_(c_0)}$ generates $fm$ as a non-unital $CC$-algebra. Every coordinate $y_j in fm$ ($1 <= j <= n$) can therefore be written as $y_j = P_j (g_1, dots, g_(c_0))$ for a polynomial $P_j in CC[T_1, dots, T_(c_0)]$ with zero constant term and total degree at most $e$. Define
$ Q(x; T) := x_0 + sum_(j=1)^n x_j P_j (T_1, dots, T_(c_0)), $
which is homogeneous linear in $x = (x_0, dots, x_n)$ and of total degree at most $e$ in $T = (T_1, dots, T_(c_0))$, with $Q(x; G_0) = X$.

For each $0 <= i <= L$, let $pi_i (T)$ set $T_m = 0$ whenever $g_m in.not G_i$ and leave $T_m$ free for $g_m in G_i$. Put $Q_i (x; T) := Q(x; pi_i (T))$ and $X_i := Q_i (x; G_0) in A times.o_CC S_1$. Then $X_0 = X$ (so $ell(X_0^d) = f(x)$) and $X_L = x_0 dot 1_A$ (so $ell(X_L^d) = ell(1_A) x_0^d$ has Waring rank at most $1$). Telescoping gives
$ f(x) = ell(X_L^d) + sum_(i=0)^(L-1) (ell(X_i^d) - ell(X_(i+1)^d)). $

Fix $0 <= i <= L - 1$ and view $D_i (x; T) := Q_i (x; T)^d - Q_(i+1) (x; T)^d$ as a polynomial in the $c_i$ active variables ${T_m : g_m in G_i}$ of total degree at most $d e$ (with zero constant term in $T$, as $Q_i (x; 0) = Q_(i+1) (x; 0) = x_0$). Every monomial $T^alpha$ appearing in $D_i (x; T)$ must contain at least one variable $T_m$ with $g_m in G_i without G_(i+1) = Delta_i subset.eq S_(k_(i+1))$. When we evaluate $T^alpha$ at $T = G_0$, it factors as $g_m$ times a product of $|alpha| - 1$ elements of $G_i subset fm$. Whenever $|alpha| > k_(i+1)$ (i.e., $|alpha| - 1 >= k_(i+1)$), the remaining factor lies in $fm^(k_(i+1))$, so $g_m in S_(k_(i+1)) = Ann_A (fm^(k_(i+1)))$ forces $G_0^alpha = 0$ in $A$. Writing $D_i (x; T) = sum_(m=1)^(d e) D_(i, m) (x; T)$ for the homogeneous decomposition in $T$, only terms of degree $|alpha| <= k_(i+1)$ survive:
$ ell(X_i^d) - ell(X_(i+1)^d) = sum_(|alpha| <= k_(i+1)) ell(G_0^alpha) dot [T^alpha] D_i (x; T). $

We extract this linear combination using two interpolations:
1. *Univariate degree truncation:* Let $s_1, dots, s_(d e) in CC^*$ be distinct nonzero scalars (e.g., $d e$-th roots of unity). Since $D_i (x; s T) = sum_(m=1)^(d e) s^m D_(i, m) (x; T)$ and the $d e times d e$ Vandermonde matrix $(s_u^m)_(1 <= u, m <= d e)$ is invertible, there exist scalars $lambda_(m, u) in CC$ with $D_(i, m) (x; T) = sum_(u=1)^(d e) lambda_(m, u) D_i (x; s_u T)$. Setting $gamma_u := sum_(m=1)^(k_(i+1)) lambda_(m, u)$, the degree-$<= k_(i+1)$ truncation $D_i^(<= k_(i+1)) (x; T) := sum_(m=1)^(k_(i+1)) D_(i, m) (x; T)$ satisfies
   $ D_i^(<= k_(i+1)) (x; T) = sum_(u=1)^(d e) gamma_u D_i (x; s_u T). $
2. *Multivariate evaluation on degree $<= k_(i+1)$:* Let $calM_i := {alpha in ZZ_(>= 0)^(c_i) : |alpha| <= k_(i+1)}$, of cardinality $N_i := binom(c_i + k_(i+1), k_(i+1))$. Because point-evaluation functionals $ev_p$ ($p in CC^(c_i)$) span the dual of the $N_i$-dimensional space of $c_i$-variate polynomials of degree at most $k_(i+1)$, there exist $N_i$ points $p_1, dots, p_(N_i) in CC^(c_i)$ and weights $w_1, dots, w_(N_i) in CC$ such that $sum_(q=1)^(N_i) w_q p_q^alpha = ell(G_0^alpha)$ for all $alpha in calM_i$.

Combining both steps gives
$ ell(X_i^d) - ell(X_(i+1)^d) = sum_(q=1)^(N_i) w_q D_i^(<= k_(i+1)) (x; p_q) = sum_(q=1)^(N_i) sum_(u=1)^(d e) w_q gamma_u (Q_i (x; s_u p_q)^d - Q_(i+1) (x; s_u p_q)^d). $
For every $(q, u)$, both $Q_i (x; s_u p_q)$ and $Q_(i+1) (x; s_u p_q)$ are homogeneous *linear forms* in $x$. Thus slice $i$ has Waring rank at most $2 d e N_i = 2 d e binom(c_i + k_(i+1), k_(i+1))$. Summing over $i = 0, dots, L - 1$ and adding $1$ for $ell(X_L^d)$ completes the proof. #h(1fr) $square$

== Step 4: Macaulay socle-slice bound

Let $R := gr_fm (A) = plus.o.big_(j=0)^e R_j$ (where $R_j = fm^j \/ fm^(j+1)$) be the associated graded ring of $A$, with Hilbert function $h_j := dim_CC (R_j)$, so $sum_(j=0)^e h_j = r$ and $h_0 = h_e = 1$. Note that $R$ is a standard graded $CC$-algebra, even when $A$ is non-homogeneous and $R$ is not Gorenstein.

*Lemma 3 (Macaulay socle-slice bound).*
_For every integer $k$ satisfying $ceil((6r)^(1\/3)) <= k <= e$, we have:_
1. _$h_k <= 3r \/ k$ (and in fact $k h_k <= 3r - 3$);_
2. _$c(k) <= h_k + 2r \/ k <= 5r \/ k$._

_Proof._ *Part 1.* Write the $k$-th Macaulay representation $h_k = binom(a_k, k) + binom(a_(k-1), k-1) + dots.c + binom(a_delta, delta)$ with $a_k > a_(k-1) > dots.c > a_delta >= delta >= 1$.
- *Case A ($a_k >= k + 2$):* By backward Macaulay (Section 2.2) on the leading term alone, $h_j >= binom(a_k - (k - j), j) >= binom(j + 2, 2)$ for all $1 <= j <= k$. Including $h_0 = 1 = binom(2, 2)$ gives
  $ r >= sum_(j=0)^k h_j >= sum_(j=0)^k binom(j + 2, 2) = binom(k + 3, 3) > k^3 / 6, $
  contradicting $k >= ceil((6r)^(1\/3))$. Thus Case A is impossible.
- *Case B ($a_k <= k + 1$):* Since $a_k > a_(k-1) > dots.c > a_delta >= delta$ and $a_i >= i$ for every $i$, there exist integers $L in {0, 1, dots, k}$ and $M in {0, 1, dots, k - L}$ such that $a_i = i + 1$ for $i = k, k - 1, dots, k - L + 1$ and $a_i = i$ for the next $M$ consecutive indices $i = k - L, dots, k - L - M + 1$. Therefore
  $ h_k = sum_(i = k - L + 1)^k (i + 1) + M, $
  and by backward Macaulay + Hockey-Stick (Section 2.2, plus $h_0 = 1$),
  $ r >= r_min (L, M) := 1 + sum_(i = k - L + 1)^k (binom(i + 2, 2) - 1) + sum_(i = k - L - M + 1)^(k - L) i. $
  Define $Delta(L, M) := 3 r_min (L, M) - k h_k (L, M)$. For fixed $L$, the sum $sum_(i = k - L - M + 1)^(k - L) i = M(k - L) - M(M - 1)\/2$ is a *concave* quadratic in $M$, while $-k h_k$ is linear in $M$. Hence $Delta(L, M)$ is concave in $M in [0, k - L]$, so its minimum over $M$ is achieved at one of the *two endpoints* $M = k - L$ or $M = 0$. We verify both endpoints explicitly:
  - *Endpoint $M = k - L$:* Write $Delta(L, k - L) = 3 + F(L)$. Direct evaluation gives $F(0) = (k^2 + 3k)\/2 > 0$ and $F(k) = (3k^2 + 5k)\/2 > 0$. For $1 <= L <= k$, set $i := k - L + 1$ (decreasing from $k$ to $1$ as $L$ increases from $1$ to $k$). Passing from $L - 1$ to $L$ changes $h_k$ by $(i + 1) - 1 = i$ and $r_min$ by $(binom(i + 2, 2) - 1) - i = (i^2 + i)\/2$, so
    $ F(L) - F(L - 1) = 3 dot (i^2 + i) / 2 - k i = i ( (3(i + 1)) / 2 - k ). $
    Because $(3(i + 1))\/2 - k$ is strictly decreasing in $L$, $F(L)$ is unimodal (first increasing, then decreasing), hence $F(L) >= min(F(0), F(k)) = (k^2 + 3k)\/2 > 0$ and $Delta(L, k - L) > 3$.
  - *Endpoint $M = 0$:* Write $Delta(L, 0) = 3 + G(L)$. Here $G(0) = 0$ and $G(k) = F(k) = (3k^2 + 5k)\/2 > 0$. For $1 <= L <= k$ with $i = k - L + 1$, passing from $L - 1$ to $L$ changes $h_k$ by $i + 1$ and $r_min$ by $binom(i + 2, 2) - 1 = (i^2 + 3i)\/2$, giving
    $ (G(L) - G(L - 1)) / (i + 1) = 3 / 2 (i + 2 - 2 / (i + 1)) - k. $
    As $L$ increases from $1$ to $k$, $i$ decreases from $k$ to $1$, so $i + 2 - 2\/(i + 1)$ is strictly decreasing in $L$. Thus $G(L)$ is unimodal and $G(L) >= min(G(0), G(k)) = 0$, giving $Delta(L, 0) >= 3 > 0$.

  Combining both endpoints yields $Delta(L, M) >= 3$ for all $L, M$, so $k h_k <= 3r - 3 < 3r$ and $h_k <= 3r \/ k$.

*Part 2.* By Lemma 1, $c(k) = dim_CC (S_2 inter fm^k) - 1$. Filtering $S_2 inter fm^k$ by the $fm$-adic filtration gives
$ dim_CC (S_2 inter fm^k) = sum_(j=k)^e d_j, quad d_j := dim_CC (V_j), quad V_j := ((S_2 inter fm^j) + fm^(j+1)) / fm^(j+1) subset.eq R_j. $
If $k = e$, then $c(e) = 0 <= h_e + 2r\/e$. Assume $k <= e - 1$. Since $d_e <= h_e = 1$ and $d_(e-1) <= h_(e-1)$, we have
$ c(k) = sum_(j=k)^e d_j - 1 <= sum_(j=k)^(e-2) d_j + h_(e-1). $
Now fix any $j$ with $k <= j <= e - 2$. Because $A$ is local Artinian Gorenstein, $Soc(A) = Ann_A (fm) = fm^e$. For any $a in S_2 inter fm^j$, we have $(a fm) fm = a fm^2 = 0$, so $a fm subset.eq Ann_A (fm) = fm^e subset.eq fm^(j+2)$ (since $j + 2 <= e$). Passing to $R = gr_fm (A)$, every element of $V_j$ is annihilated by $R_1$:
$ V_j dot R_1 = 0 quad "in" R_(j+1), quad "i.e.," V_j subset.eq Soc(R)_j. $
Therefore $V_j$ is a homogeneous *ideal* of $R$ concentrated solely in degree $j$! Consider the standard graded quotient $overline(R) := R \/ V_j$, whose Hilbert function satisfies $overline(h)_j = h_j - d_j$ and $overline(h)_(j+1) = h_(j+1)$. By Macaulay's theorem on $overline(R)$, $h_(j+1) <= (h_j - d_j)^(chevron.l j chevron.r)$.

Since $j >= k >= ceil((6r)^(1\/3))$, Part 1 (Case A) implies that the $j$-th Macaulay representation of $h_j$—and hence also of $overline(h)_j = h_j - d_j <= h_j$—has top parameter at most $j + 1$. Writing $overline(h)_j = sum_(i = j - overline(L) + 1)^j (i + 1) + overline(M)$ with $0 <= overline(L) <= j$ and $0 <= overline(M) <= j - overline(L)$, one forward Macaulay shift increases each of the $overline(L)$ top terms by $1$ and leaves the $overline(M)$ unit terms unchanged:
$ overline(h)_j^(chevron.l j chevron.r) = overline(h)_j + overline(L). $
Moreover, $overline(h)_j >= sum_(i = j - overline(L) + 1)^j (i + 1) = overline(L)(j + 1) - overline(L)(overline(L) - 1)\/2 >= overline(L)(j + 1)\/2$ (as $overline(L) <= j$), so $overline(L) <= 2 overline(h)_j \/ (j + 1) < 2 h_j \/ j$. Thus $h_(j+1) <= (h_j - d_j) + 2 h_j \/ j$, i.e.,
$ d_j <= (h_j - h_(j+1)) + (2 h_j) / j quad (k <= j <= e - 2). $
Summing over $j = k, dots, e - 2$ and adding $h_(e-1)$ telescopes the $h_(e-1)$ term exactly:
$ c(k) <= sum_(j=k)^(e-2) (h_j - h_(j+1)) + h_(e-1) + sum_(j=k)^(e-2) (2 h_j) / j = h_k + sum_(j=k)^(e-2) (2 h_j) / j <= h_k + (2 r) / k <= (5 r) / k, $
where the last inequality uses Part 1 ($h_k <= 3r \/ k$). #h(1fr) $square$

== Step 5: Dyadic schedule, gap-free analytic closure, and $(1 + epsilon)$-geometric schedule

*Explicit universal bound $WR(f) <= d dot 2^(10 sqrt(r))$.*
Choose the dyadic schedule $k_0 = 0$, $k_1 = min(e, ceil((6r)^(1\/3)))$, and while $k_i < e$, set $k_(i+1) = min(2 k_i, e)$, terminating at $k_L = e$. Since $e <= r - 1 < r$, we have $L - 1 <= ceil(log_2 r)$.
- For $i = 0$: $c_0 <= r - 1$ and $k_1 <= e <= r - 1$, so $c_0 + k_1 < 2r$ and $binom(c_0 + k_1, k_1) <= (2r)^(k_1)$.
- For every $1 <= i <= L - 1$: $k_i >= k_1 = ceil((6r)^(1\/3))$ (note that if $k_1 = e$, then $L = 1$ and no $i >= 1$ terms occur). By Lemma 3, $c_i <= 5r \/ k_i$, and since $k_(i+1) <= 2 k_i$, we have $c_i k_(i+1) <= 10 r$. Lemma 0 gives $binom(c_i + k_(i+1), k_(i+1)) <= 2^(2 sqrt(c_i k_(i+1))) <= 2^(2 sqrt(10 r))$.

Substituting into Lemma 2 (using $e < r$ and $d >= 1$) yields
$ WR(f) <= d dot B(r), quad B(r) := 1 + 2 r (2r)^(k_1) + 2 r ceil(log_2 r) dot 2^(2 sqrt(10 r)). $
We prove $B(r) <= 2^(10 sqrt(r))$ for all $r >= 2$:
- *Finite range $2 <= r <= 63$:* Direct numerical evaluation (verified in `verify_cactus_debordering.py`) confirms $log_2 B(r) <= 10 sqrt(r)$ for every $r in [2, 63]$, with maximum ratio $(log_2 B(r)) \/ sqrt(r) approx 8.628 < 10$ at $r = 5$.
- *Analytic closure for all $r >= 64$:* Let $u := (r\/64)^(1\/6) >= 1$. Using $ln u <= u - 1$ and $6 \/ ln 2 < 8.66$,
  $ log_2 (2r) = 7 + 6 log_2 u <= 7 + (6 / (ln 2)) (u - 1) < 4.33 r^(1\/6) - 1.65. $
  Since $k_1 + 1 <= 6^(1\/3) r^(1\/3) + 2 < 1.82 r^(1\/3) + 2$ and $r^(1\/6) >= 2$ (so $8.66 r^(1\/6) - 3.003 r^(1\/3) <= 2.654 r^(1\/6) <= 0.664 sqrt(r)$),
  $ (k_1 + 1) log_2 (2r) < (1.82 r^(1\/3) + 2)(4.33 r^(1\/6) - 1.65) <= 8.55 sqrt(r) < 9 sqrt(r). $
  For the third term, $log_2 (2r ceil(log_2 r)) <= 2 log_2 (2r) < 8.66 r^(1\/6) <= 2.165 sqrt(r)$ (since $r^(1\/3) >= 4$), so $log_2 (2r ceil(log_2 r) dot 2^(2 sqrt(10 r))) < (2 sqrt(10) + 2.165) sqrt(r) < 8.50 sqrt(r) < 9 sqrt(r)$.
  Therefore, for all $r >= 64$, $B(r) < 3 dot 2^(9 sqrt(r)) < 2^(2 + 9 sqrt(r)) <= 2^(10 sqrt(r))$ (as $sqrt(r) >= 8 >= 2$).

*Asymptotic bound $WR(f) <= d dot 2^((2 sqrt(5) + o(1)) sqrt(r))$.*
Replace the dyadic ratio $2$ by $1 + epsilon$ for $epsilon in (0, 1)$: set $k_0 = 0$, $k_1 = min(e, ceil((6r)^(1\/3)))$, and $k_(i+1) = min(ceil((1 + epsilon) k_i), e)$ while $k_i < e$. Then $L <= 1 + ceil(log_(1+epsilon) r) = O((log r)\/epsilon)$, and for every $i >= 1$, $k_(i+1) <= (1 + epsilon) k_i + 1$, so Lemma 3 gives
$ c_i k_(i+1) <= (5r) / k_i ((1 + epsilon) k_i + 1) <= 5(1 + epsilon) r + 5 r^(2\/3). $
Applying Lemma 0 and Lemma 2 with $epsilon := 1 \/ log_2 r$ (for $r >= 4$) yields $L = O(log^2 r)$, $(2r)^(k_1) = 2^(O(r^(1\/3) log r))$, and $2 sqrt(5(1 + epsilon) r + 5 r^(2\/3)) = (2 sqrt(5) + O(1 \/ log r)) sqrt(r)$, proving $WR(f) <= d dot 2^((2 sqrt(5) + o(1)) sqrt(r))$ for a single local scheme. Finally, for any fixed $delta > 0$, there is a constant $K_delta$ such that $WR(f_i) <= d dot K_delta dot 2^(2 sqrt(5)(1 + delta) sqrt(r_i))$ for all $r_i >= 1$; superadditivity of $2^(2 sqrt(5)(1 + delta) sqrt(x))$ on $[1, infinity)$ extends the bound to arbitrary disconnected schemes $Z = union.sq Z_i$ of total length $r$, completing the proof of Theorem 1.

*Proof of Corollary 1.* If $bWR(f) = r$ and $d >= r - 1$, then by Buczyńska–Buczyński \[3\] every smoothable length-$r$ scheme has Castelnuovo–Mumford regularity at most $r$, so $cr(f) <= bWR(f) = r$. The same inequality $cr(f) <= bWR(f)$ holds by definition for any non-wild form. Applying Theorem 1 completes the proof. #h(1fr) $square$

= Proof of Theorem 2 (degree-free partial-derivative bound)

Let $f in CC[x_1, dots, x_n]_d$ ($d >= 1$) be a nonzero homogeneous polynomial with $r = dim_CC (partial^* f) = sum_(j=0)^d h_j$, where $h_j := dim_CC (partial^j f)$ and $s := h_1$ is the number of essential variables of $f$. After a linear change of coordinates, $f in CC[x_1, dots, x_s]_d$, and since $CC[x_1, dots, x_s]_d$ is spanned by $d$-th powers of linear forms,
$ WR(f) <= dim_CC CC[x_1, dots, x_s]_d = binom(s + d - 1, d). $
Moreover, the apolar algebra $A_f := CC[partial_1, dots, partial_n] \/ Ann(f)$ is a standard graded Artinian Gorenstein $CC$-algebra of socle degree $d$ with Hilbert function $(h_0, h_1, dots, h_d)$ satisfying $h_0 = h_d = 1$, $h_j >= 1$ for all $0 <= j <= d$, and *Gorenstein symmetry* $h_j = h_(d-j)$ for all $0 <= j <= d$.

*Low degrees $d in {1, 2}$ and $s = 1$.*
- If $s = 1$, then $WR(f) = 1 = binom(d, d) <= 2^(sqrt(8 r))$.
- If $d = 1$, then $s = 1$, $r = 2$, and $binom(1, 1) = 1 <= 2^(sqrt(8 dot 2))$.
- If $d = 2$ and $s >= 2$, then $h = (1, s, 1)$, so $r = s + 2$. By Lemma 0,
  $ binom(s + 1, 2) = binom((s - 1) + 2, 2) <= 2^(2 sqrt(2(s - 1))) < 2^(sqrt(8 r)) < 2^(4.27 sqrt(r)) <= 2^(6 sqrt(r)). $

*General case $d >= 3$, $s >= 2$.*
Set $k := d - 1 >= 2$. By Gorenstein symmetry, $h_k = h_(d-1) = h_1 = s$. Write the $k$-th Macaulay representation $s = h_k = binom(a_k, k) + binom(a_(k-1), k-1) + dots.c + binom(a_delta, delta)$. We consider two cases:

- *Case 1 ($a_k <= k + 1$):* By the exact same Macaulay slice inequality proved in Lemma 3 Part 1 (which used only $h_0 = 1$, $a_k <= k + 1$, and backward Macaulay on $h_1, dots, h_k$), we have $k s <= 3(r - 1) < 3r$ (the extra $h_d = 1$ only increases $r$). Since $d = k + 1 <= (3\/2) k$ for $k >= 2$, we obtain $(s - 1) d < s d <= (9\/2) r$. By Lemma 0,
  $ binom(s + d - 1, d) = binom((s - 1) + d, d) <= 2^(2 sqrt((s - 1) d)) < 2^(sqrt(18 r)) < 2^(4.25 sqrt(r)) <= 2^(6 sqrt(r)). $

- *Case 2 ($a_k >= k + 2$):* By backward Macaulay + Hockey-Stick (Section 2.2) on the leading term $binom(a_k, k)$ alone, together with $h_0 = h_d = 1$,
  $ r >= 1 + binom(a_k + 1, k) >= 1 + binom(k + 3, 3) > (k + 1)^3 / 6 = d^3 / 6, $
  so $d < (6r)^(1\/3)$. Meanwhile, since $h_0 = h_d = 1$, $h_1 = s$, and $h_j >= 1$ for $2 <= j <= d - 1$, we have $r = sum_(j=0)^d h_j >= s + d$, hence $s + d - 1 <= r - 1 < r$. Using the standard inequality $binom(m, d) <= (e m \/ d)^d$ and the fact that $d |-> d log_2 (e r \/ d)$ increases on $(0, r]$,
  $ log_2 binom(s + d - 1, d) <= d log_2 ((e r) / d) <= (6r)^(1\/3) log_2 (e / 6^(1\/3) r^(2\/3)). $
  Let $y := (e \/ 6^(1\/3)) r^(2\/3)$. Applying the elementary inequality $ln u <= u \/ e$ (valid for all $u > 0$) to $u = y^(1\/4)$ gives $log_2 y = (4 \/ ln 2) ln(y^(1\/4)) <= (4 \/ (e ln 2)) y^(1\/4)$, and therefore
  $ log_2 binom(s + d - 1, d) <= (6r)^(1\/3) dot 4 / (e ln 2) (e / 6^(1\/3))^(1\/4) r^(1\/6) = (4 dot 6^(1\/4)) / (e^(3\/4) ln 2) sqrt(r) < 4.2664 sqrt(r) <= 6 sqrt(r). $

*Sharpness and the $s <= d - 1$ regime.*
When $2 <= s <= d - 1 = k$, the $k$-th Macaulay representation of $s$ is $s = binom(k, k) + binom(k - 1, k - 1) + dots.c + binom(k - s + 1, k - s + 1)$, so backward Macaulay + Hockey-Stick (plus $h_0 = h_d = 1$) yields $r >= 2 + sum_(i = k - s + 1)^k i = 2 + s(d - 1) - s(s - 1)\/2$. Direct expansion gives
$ 2r - (s - 1) d >= 4 + (s + 1)(d - s) > 0, $
so Lemma 0 yields $binom(s + d - 1, d) <= 2^(2 sqrt((s - 1) d)) < 2^(sqrt(8 r))$. This constant $sqrt(8) approx 2.8284$ is asymptotically sharp for the binomial upper bound: at $s = d - 1$, $r_min = 2 + d(d - 1)\/2 tilde d^2\/2$ while $log_2 binom(2d - 2, d) = (2 - o(1)) d = (sqrt(8) - o(1)) sqrt(r_min)$. #h(1fr) $square$

= Proof of Proposition 3 (binary-form lifting for arbitrary cactus rank)

Let $Z = union.sq_(i=1)^t Z_i subset PP^n$ be an arbitrary (possibly non-smoothable) $0$-dimensional apolar scheme of length $c = sum_(i=1)^t c_i$. By dual surjectivity (Section 2.1), $(I_Z)_d^perp = sum_(i=1)^t (I_(Z_i))_d^perp$ for *every* $d >= 1$, so $f = sum_(i=1)^t f_i$ with $f_i in (I_(Z_i))_d^perp$. For each local component $Z_i = Spec(A_i)$ of length $c_i >= 1$ (placed at $[1 : 0 : dots.c : 0]$), write $A_i = CC[y_1, dots, y_n] \/ I_i$ with maximal ideal $fm_i = (y_1, dots, y_n) A_i$ and $f_i (x) = ell_i ((x_0 dot 1 + sum_(j=1)^n x_j y_j)^d)$. Let
$ m_i := dim_CC ((CC[y]_1 + I_i) / I_i) = dim_CC (span_CC {y_1, dots, y_n} subset.eq fm_i) <= dim_CC (fm_i) = c_i - 1. $
(Note that $m_i$ is the dimension of the linear span of the coordinates inside $fm_i$, which may exceed the Zariski cotangent dimension $dim_CC (fm_i \/ fm_i^2)$ when $I_i$ is non-homogeneous, yet always satisfies $m_i <= c_i - 1$.) Choosing a basis $u_1, dots, u_(m_i)$ of this linear span, we write $sum_(j=1)^n x_j y_j = sum_(k=1)^(m_i) L_k (x) u_k$ for linear forms $L_1, dots, L_(m_i) in S_1$. Since $u_k in fm_i$ and $fm_i^(c_i) = 0$, expanding $(x_0 dot 1 + sum_(k=1)^(m_i) L_k (x) u_k)^d$ yields $f_i (x) = sum_(s=0)^(min(d, c_i - 1)) x_0^(d - s) P_s (L_1 (x), dots, L_(m_i) (x))$ with $P_s in CC[t_1, dots, t_(m_i)]_s$. Each $P_s$ is a linear combination of at most $N_s = dim_CC CC[t_1, dots, t_(m_i)]_s = binom(m_i + s - 1, s)$ (with $N_0 = 1$) pure $s$-th powers $M_(s, j) (L(x))^s$, expressing $f_i$ as a linear combination of at most
$ sum_(s=0)^(min(d, c_i - 1)) N_s <= sum_(s=0)^(c_i - 1) binom(m_i + s - 1, s) = binom(m_i + c_i - 1, c_i - 1) <= binom(2(c_i - 1), c_i - 1) <= 4^(c_i - 1) $
binary monomials of the form $x_0^(d - s) M_(s, j)^s$ (for $m_i = 0$, the sum is $1 <= 4^(c_i - 1)$). Every binary monomial $u^(d - s) v^s$ has Waring rank at most $d$: for $s in {0, d}$ the rank is $1 <= d$, and for $1 <= s <= d - 1$, setting $a := max(d - s, s) <= d - 1$, $b := min(d - s, s)$, and $omega := e^(2 pi i \/ (a + 1))$, the $(a + 1)$-term root-of-unity identity $sum_(q=0)^a omega^(-q b) (u + omega^q v)^d = (a + 1) binom(d, b) u^a v^b$ (valid because $0 <= j <= d = a + b < b + a + 1$ forces $j = b$) gives $WR(u^(d - s) v^s) <= a + 1 <= d$. Hence $WR(f_i) <= d dot 4^(c_i - 1)$, and superadditivity of $4^(x - 1)$ on $x >= 1$ yields $WR(f) <= sum_(i=1)^t d dot 4^(c_i - 1) <= d dot 4^(c - 1)$. #h(1fr) $square$

= Computational verification

The accompanying script `verify_cactus_debordering.py` independently verifies: (i) the universal binomial inequality $binom(a + b, b) <= 2^(2 sqrt(a b))$ and $H_2 (p) <= 2 sqrt(p(1 - p))$; (ii) Lemma 3 Part 1 at both endpoints $M = 0$ and $M = k - L$ and all interior $M$ for $1 <= k < 80$; (iii) Theorem 1's finite range $2 <= r <= 63$, all analytic closure bounds for $r >= 64$, and the $(1 + epsilon)$ geometric schedule convergence toward $2 sqrt(5)$; (iv) Lemmas 1–3 and explicit telescoping Waring reconstruction on three concrete non-homogeneous local Artinian Gorenstein algebras (including a cusp $CC[z_1, z_2] \/ (z_1^2 - z_2^3, z_2^7)$ and a connected sum with a non-symmetric Hilbert function $h = (1, 6, 6, 1, 1, 1, 1, 1)$); (v) Theorem 2 across $1 <= d < 50$, $1 <= s < 200$; and (vi) Proposition 3's explicit root-of-unity binary decomposition and Hockey-Stick bound.

= References

#set par(hanging-indent: 1.8em, first-line-indent: 0em)
#set text(size: 9.0pt)

\[1\] A. Iarrobino and V. Kanev, _Power Sums, Gorenstein Algebras, and Determinantal Loci_, Lecture Notes in Mathematics 1721, Springer, 1999.

\[2\] K. Ranestad and F.-O. Schreyer, _On the rank of a symmetric form_, J. Algebra 346 (2011), 340–342.

\[3\] W. Buczyńska and J. Buczyński, _Secant varieties to high degree Veronese reembeddings, catalecticant matrices and smoothable Gorenstein schemes_, J. Algebraic Geom. 23 (2014), 63–90 (`arXiv:1305.1726`).

\[4\] J. M. Landsberg, _Geometry and Complexity Theory_, Cambridge Studies in Advanced Mathematics 169, Cambridge University Press, 2017.

\[5\] E. Ballico and A. Bernardi, _Decomposition of homogeneous polynomials with low rank_, Math. Z. 271 (2012), 1141–1149.

\[6\] P. Dutta, F. Gesmundo, C. Ikenmeyer, J. M. Landsberg, and V. Lysikov, _Fixed-parameter debordering of Waring rank_, STACS 2024 (`arXiv:2401.07631`).

\[7\] A. Shpilka, _Sub-exponential upper bound on Waring rank in terms of border Waring rank_, `arXiv:2502.03150` (2025).

\[8\] H. Huang, M. Michałek, and E. Ventura, _Vanishing Hessian, wild forms and their border VSP_, Math. Ann. 378 (2020), 1505–1532 (`arXiv:1912.13174`).

\[9\] T. Dias and R. Gondim, _Waring problems and the Lefschetz properties_, Selecta Math. (N.S.) 29 (2023), Paper No. 50 (`arXiv:2006.10865`).

\[10\] F. S. Macaulay, _Some properties of enumeration in the theory of modular systems_, Proc. London Math. Soc. 26 (1927), 531–555.
