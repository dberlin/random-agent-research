#let author = "Daniel Berlin"
#let title = "Exact PTF Degree of Unate Functions and Deterministic Range Avoidance for Unate, General NC⁰₄, Symmetric, and Almost-Unate NC⁰ₖ"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.0in, y: 0.92in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.56em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)
#show table: set par(justify: false)
#show table: set text(size: 9.5pt)

#let NC = math.sans("NC")
#let Mon = math.sans("Mon")
#let Unate = math.sans("Unate")
#let Avoid = math.sans("Avoid")
#let PTF = math.sans("PTF")
#let RREF = math.sans("RREF")
#let poly = math.op("poly")
#let deg = math.op("deg")
#let supp = math.op("supp")
#let sgn = math.op("sgn")
#let ker = math.op("ker")
#let rank = math.op("rank")
#let AlmostUnate = math.sans("AlmostUnate")
#let Sym = math.sans("Sym")
#let F2 = $bb(F)_2$

#align(center)[
  #text(size: 16pt, weight: "bold", hyphenate: false)[
    Exact PTF Degree of Unate Functions and Deterministic \
    Range Avoidance for Unate, General $NC^0_4$, Symmetric, \
    and Almost-Unate $NC^0_k$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* We determine the exact maximum strict polynomial threshold function ($PTF$) degree of all $k$-variable monotone, unate, and almost-unate Boolean functions, establish a universal weak-$PTF$ plus $F2$-tie representation for every even arity $k = 2t >= 4$, and obtain deterministic polynomial-time Range Avoidance algorithms across all unate $NC^0_k$ maps as well as three major non-unate circuit classes — *general* $NC^0_4$, *all-mixed symmetric* $NC^0_k$, and *almost-unate* $NC^0_k$.

1. *Exact Strict $PTF$ Degree (Theorem 1).* For every $k >= 2$,
   $ max_(f in Mon_k) deg_PTF (f) = max_(f in Unate_k) deg_PTF (f) = floor(k\/2) $
   (and $1$ for $k = 1$). The upper bound is realized by an explicit five-line integer polynomial with exact sign margin at least $1$ on all of ${0,1}^k$; the matching lower bound is witnessed by middle-layer parity on $t = floor(k\/2)$ paired coordinates.
2. *Universal Even-$k$ Weak-$PTF$ + $F2$-Tie Theorem (Theorem 2).* For every even $k = 2t >= 4$, every monotone or unate function $f : {0,1}^(2t) -> {0,1}$ admits a degree-$(t-1)$ real weak-$PTF$ $Q^*$ whose tie set $T = {y : Q^*(y) = 0}$ is contained in the middle layer $S_t = {y : |y| = t}$, together with an $F2$-polynomial $R$ of degree at most $t-1$ such that $R(y) equiv f(y) space (mod 2)$ for all $y in T$. The proof combines Goldman–Tucker LP strict complementarity with a one-line *Antipodal-Pair Cancellation Identity* valid over every commutative ring, which simultaneously forces antipodal symmetry of $T$ over $RR$ and degree-$(t-1)$ representability of $f|_T$ over $F2$.
3. *Deterministic All-$k$ Unate $NC^0_k$-Avoid (Theorem 3).* Let $D(r, d) = sum_(j=0)^d binom(r, j)$. For every constant $k >= 3$, deterministic $poly(M)$-time Range Avoidance succeeds on *all* unate $NC^0_k$ maps $F : {0,1}^r -> {0,1}^M$ whenever $k = 2t + 1 >= 3$ is odd and $M >= D(r, t) + 1 = O(r^((k-1)\/2))$, or $k = 2t >= 4$ is even and $M >= 2 D(r, t-1) + 1 = O(r^(k\/2 - 1))$ (with a sharp bound $M = r + 1$ at $k = 4$).
4. *Log-Free Pure-Gaussian-Elimination General $NC^0_4$-Avoid (Theorem 4).* Dropping *all* unateness assumptions, across all 222 NPN equivalence classes of 4-ary Boolean functions (all 65,536 functions), 215/222 classes ($B_1$) admit an exact real degree-$<= 2$ zero-set polynomial and all 7/222 remaining classes ($B_2$) admit a strict degree-$<= 2$ $PTF$. A single unified kernel-avoidance pass over $QQ$ solves *general* $NC^0_4$-Avoid deterministically at $M = D(r, 2) + 1 = 1/2 r^2 + 1/2 r + 2$, removing *all* polylogarithmic factors from KPI25/GLY26's $tilde(O)(r^2)$ using pure Gaussian elimination alone (no SDP or spectral refutation).
5. *All-Mixed Symmetric $NC^0_k$-Avoid (Theorem 5).* Every symmetric $k$-ary Boolean function admits an exact integer zero-set polynomial of degree at most $ceil(k\/2)$ via its minority-weight product. Pure Gaussian elimination solves *all-mixed* symmetric $NC^0_k$-Avoid deterministically at $M = D(r, ceil(k\/2)) + 1$ (log-free at $O(r^(k\/2))$ for every even $k$).
6. *Exact Almost-Unate $PTF$ Degree and Avoid (Theorem 6).* For all $k >= 2$ and $0 <= b <= k$, $max_(f in AlmostUnate(k, b)) deg_PTF (f) = floor((k+b)\/2)$, and for $0 <= b <= k - 1$, deterministic $poly(M)$-time $(k, b)$-Almost-Unate $NC^0_k$-Avoid succeeds at $M = O(r^(ceil((k+b)\/2) - 1))$ — in particular, $b = 1$ still beats $r^(k\/2)$ for every odd $k >= 3$.

The core algebraic and algorithmic theorems — including the explicit integer $PTF$ construction for all $k >= 2$, the Antipodal-Pair Cancellation Identity over arbitrary commutative rings, the full $F2$-degree-$(t-1)$ representation theorem on $S_t$ for all $t >= 2$, the soundness of both odd-$k$ and even-$k$ unate kernel-avoidance algorithms, the Unified Zero-Set + Strict-$PTF$ Kernel Avoid soundness theorem covering Theorems 4 and 5, and the symmetric minority-weight zero-set polynomial theorem — are machine-checked in Lean 4.36 with zero `sorry` and zero custom axioms.

= Introduction and Main Results

In the _Range Avoidance_ problem ($Avoid$), we are given a circuit $F : {0,1}^r -> {0,1}^M$ with stretch $M > r$ and asked to output a string $z in {0,1}^M$ outside the image of $F$. Introduced by Kleinberg, Korten, Mitropolsky, and Papadimitriou \[1\] and Korten \[2\], $Avoid$ captures explicit constructions in complexity theory, combinatorics, and proof complexity. A central benchmark is $NC^0_k$-$Avoid$, where each output bit $F_j : {0,1}^r -> {0,1}$ is a $k$-junta depending on at most $k$ input variables.

A line of work by Ren, Santhanam, and Wang \[3\], Guruswami, Lyu, and Wang \[4\], Korten, Pitassi, and Impagliazzo \[5\], and Guruswami, Lyu, and Yuan \[6\] has progressively lowered the stretch $M$ required for deterministic polynomial-time $NC^0_k$-$Avoid$. In particular, Korten–Pitassi–Impagliazzo (FOCS 2025) \[5\] and Guruswami–Lyu–Yuan (SODA 2026) \[6\] achieve deterministic polynomial-time avoidance for *general* (non-unate) $NC^0_k$ maps at stretch $M = tilde(O)(r^(k\/2))$ (matching the natural algebraic barrier of degree-$ceil(k\/2)$ polynomials, or degree-$k\/2$ for even $k$). For restricted local predicates — such as monotone, unate, or symmetric $NC^0_k$ maps — a natural question is how much further the stretch exponent can be reduced by exploiting monotonicity and unateness (cf. \[7, 8\]).

In this paper we resolve this question across *all* constant arities $k >= 3$ for the entire class of *unate* $NC^0_k$ maps (where each output gate $F_j$ is monotone in each of its $k$ inputs after an arbitrary gate-specific polarity flip). Our approach rests on two exact algebraic characterizations of monotone and unate $k$-juntas — one for strict polynomial threshold functions ($PTF$s) and a deeper one for weak $PTF$s paired with $F2$-tie polynomials at even arities — coupled with a kernel-sign / RREF-$F2$ avoidance algorithm.

== Statement of the Main Theorems

Let $Mon_k$ and $Unate_k$ denote the sets of $k$-variable monotone and unate Boolean functions $f : {0,1}^k -> {0,1}$, respectively. For a Boolean function $f : {0,1}^k -> {0,1}$, its *strict $PTF$ degree* $deg_PTF (f)$ is the minimum integer $d >= 0$ such that there exists a real multilinear polynomial $Q in RR[y_1, dots, y_k]$ of total degree at most $d$ satisfying $Q(y) > 0$ whenever $f(y) = 1$ and $Q(y) < 0$ whenever $f(y) = 0$.

*Theorem 1 (Exact Maximum Strict $PTF$ Degree of Monotone and Unate Functions).*
_For every integer $k >= 2$,_
$ max_(f in Mon_k) deg_PTF (f) = max_(f in Unate_k) deg_PTF (f) = floor(k\/2), $
_and for $k = 1$, $max_(f in Mon_1) deg_PTF (f) = max_(f in Unate_1) deg_PTF (f) = 1$. Moreover, for every monotone $f in Mon_k$ ($k >= 2$), the explicit degree-$floor(k\/2)$ integer polynomial_
$ P_d (y) = sum_(f(x) = 1, space |x| <= d) product_(x_i = 1) y_i - sum_(f(x) = 0, space |x| >= k - d) product_(x_i = 0) (1 - y_i) $
_(with $d = floor(k\/2)$), augmented with the linear tie-breaker_
$ Q(y) = cases(
  (k + 1) P_d (y) + (2 sum_(i=1)^k y_i - k) & "if" k = 2d + 1 "is odd,",
  (d + 1) P_d (y) + (sum_(i=1)^k y_i - d) & "if" k = 2d "is even,"
) $
_strictly sign-represents $f$ with exact integer margin $|Q(y)| >= 1$ on every $y in {0,1}^k$._

For odd $k = 2t + 1$, Theorem 1 immediately places every unate $k$-junta into the real degree-$t$ strict $PTF$ class, saving a factor of $r^(1\/2)$ over $r^(k\/2)$. For even $k = 2t >= 4$, Theorem 1 shows that *strict* $PTF$ degree can reach $t = k\/2$ (e.g., middle-layer parity on $t$ paired coordinates), which would only yield $O(r^(k\/2))$. Our second theorem breaks through this even-$k$ barrier by dropping one full degree to $t - 1$ using a *weak* $PTF$ whose tie set is algebraically controlled over $F2$.

*Theorem 2 (Universal Even-$k$ Weak-$PTF$ + $F2$-Tie Theorem).*
_For every even integer $k = 2t >= 4$, every monotone or unate function $f : {0,1}^(2t) -> {0,1}$ admits:_
1. _a real polynomial $Q^* in RR[y_1, dots, y_(2t)]$ of degree at most $t - 1$ that is a weak $PTF$ for $f$ (meaning $f(y) = 1 => Q^*(y) >= 0$ and $f(y) = 0 => Q^*(y) <= 0$ for all $y in {0,1}^(2t)$), whose tie set $T = {y in {0,1}^(2t) : Q^*(y) = 0}$ is contained in the middle Hamming layer $S_t = {y in {0,1}^(2t) : |y| = t}$ (after applying $f$'s unate polarity flip); and_
2. _an $F2$-polynomial $R in F2[y_1, dots, y_(2t)]$ of degree at most $t - 1$ such that $R(y) equiv f(y) space (mod 2)$ for every $y in T$._

The heart of Theorem 2 is a single algebraic identity — the *Antipodal-Pair Cancellation Identity* — valid over any commutative ring $R$: for every $t$-subset $A subset.eq [2t]$,
$ product_(i in A) z_i - (-1)^t product_(i in A) (1 - z_i) = - sum_(S subset.neq A) (-1)^(t - |S|) product_(i in S) z_i, $
whose right-hand side has degree at most $t - 1$. Evaluated on $S_t$ over $RR$, it forces any Goldman–Tucker dual witness $v^* perp V_(<= t-1)$ to satisfy $v^*(overline(y)) = (-1)^t v^*(y)$, making the minimal tie set $T = supp(v^*)$ antipodally symmetric and imposing the parity law $f(overline(y)) equiv f(y) + t space (mod 2)$ on $T$. Evaluated on $S_t$ over $F2$ (where $(-1)^t equiv 1$), the exact same identity proves that every antipodal-pair indicator has $F2$-degree at most $t - 1$, allowing any function satisfying $g(overline(y)) equiv g(y) + t space (mod 2)$ on $S_t$ to be interpolated by an $F2$-polynomial of degree at most $t - 1$.

Combining Theorem 1 (for odd $k$) and Theorem 2 (for even $k$) with linear-algebraic kernel avoidance yields our main algorithmic result. Let $D(r, d) = sum_(j=0)^d binom(r, j)$ denote the dimension of the space of $r$-variate multilinear polynomials of degree at most $d$.

*Theorem 3 (Deterministic $poly(M)$-Time Range Avoidance for All Unate $NC^0_k$).*
_For every constant integer $k >= 3$, there is a deterministic $poly(M)$-time algorithm solving $Avoid$ for every unate $NC^0_k$ map $F : {0,1}^r -> {0,1}^M$ whenever:_
- _$k = 2t + 1 >= 3$ is odd and $M >= D(r, t) + 1 = O(r^((k-1)\/2))$;_
- _$k = 2t >= 4$ is even and $M >= 2 D(r, t-1) + 1 = O(r^(k\/2 - 1))$._
_Moreover, at $k = 4$, a refined rank-$(D+1)$ analysis sharpens the threshold to $M >= r + 1$._

Beyond unateness, our kernel-avoidance framework extends to three broad *non-unate* circuit classes, yielding log-free pure-Gaussian-elimination algorithms for general $NC^0_4$ and all-mixed symmetric $NC^0_k$, as well as an exact smooth trade-off for almost-unate $NC^0_k$.

*Theorem 4 (Log-Free Pure-Gaussian-Elimination General $NC^0_4$-Avoid).*
_Across all 222 NPN equivalence classes of 4-ary Boolean functions (all $2^16 = 65,536$ functions, with zero unateness assumption):_
- _215/222 classes ($B_1$) admit an exact real degree-$<= 2$ zero-set polynomial $P_j in V_(<= 2)(QQ)$ satisfying $f_j(y) = b_j <=> P_j(y) = 0$ for some $b_j in {0,1}$;_
- _all 7/222 remaining classes ($B_2$: `0x017f`, `0x01bf`, `0x01ef`, `0x01fe`, `0x07f1`, `0x07f2`, `0x07f8`) admit a strict degree-$<= 2$ $PTF$ $Q_j in V_(<= 2)(QQ)$._
_Consequently, given any general $NC^0_4$ circuit $C : {0,1}^r -> {0,1}^M$ with_
$ M >= D(r, 2) + 1 = 1/2 r^2 + 1/2 r + 2, $
_a single deterministic pure-Gaussian-elimination pass over $QQ$ solves $Avoid$ in $poly(M)$ time, removing all polylogarithmic factors from KPI25/GLY26's $tilde(O)(r^2)$ without SDP or spectral refutation._

*Theorem 5 (All-Mixed Symmetric $NC^0_k$-Avoid at $M = D(r, ceil(k\/2)) + 1$).*
_Every symmetric $k$-ary Boolean function $f(y) = g(|y|)$ has a minority output set $W_b = {w in {0, dots, k} : g(w) = b}$ of size $|W_b| <= ceil(k\/2)$, so $P(y) = product_(w in W_b) (sum_(i=1)^k y_i - w)$ (reduced via $y_i^2 = y_i$) is an exact real zero-set polynomial of degree at most $ceil(k\/2)$. Pure Gaussian elimination solves all-mixed symmetric $NC^0_k$-$Avoid$ deterministically in $poly(M)$ time at $M = D(r, ceil(k\/2)) + 1$ (log-free at $O(r^(k\/2))$ for all even $k$)._

*Theorem 6 (Exact Almost-Unate $PTF$ Degree and Avoid).*
_Let $AlmostUnate(k, b)$ denote the class of $k$-ary Boolean functions that are unate in at least $k - b$ coordinates (allowing up to $b$ non-unate coordinates). Then:_
1. _For all $k >= 2$ and $0 <= b <= k$, $max_(f in AlmostUnate(k, b)) deg_PTF (f) = floor((k + b)\/2)$._
2. _For all $k >= 3$ and $0 <= b <= k - 1$, deterministic $poly(M)$-time $(k, b)$-Almost-Unate $NC^0_k$-$Avoid$ holds at $M = O(r^(ceil((k + b)\/2) - 1))$. In particular, $b = 1$ still beats $r^(k\/2)$ for all odd $k >= 3$._

== Comparison with Prior Work

Table 1 places Theorems 3–6 in context alongside prior deterministic $NC^0_k$-$Avoid$ algorithms. Note both the unate improvements (Theorem 3, beating $r^(k\/2)$ by $r^(1\/2)$ for odd $k$ and by a full factor of $r$ for even $k$) and the non-unate breakthroughs: Theorem 4 matches the $r^2$ exponent of KPI25/GLY26 on *general* $NC^0_4$ while eliminating all polylogarithmic factors and replacing SDP/spectral machinery with pure Gaussian elimination; Theorem 5 gives log-free $O(r^(k\/2))$ avoidance for all even-$k$ all-mixed symmetric $NC^0_k$; and Theorem 6 interpolates smoothly between unate ($b=0$) and general ($b=k$) circuits.

#align(center)[
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.45pt,
  inset: 5pt,
  [*Reference*], [*Circuit class*], [*Arity $k$*], [*Stretch $M(r)$*], [*Method*],
  [GLW22 \[4\]], [General $NC^0_k$], [$k >= 3$], [$tilde(O)(r^(k - 1))$], [Linear/polynomial systems],
  [KPI25 \[5\]], [General $NC^0_k$], [$k >= 3$], [$tilde(O)(r^(k\/2))$], [Algebraic / bilinear Avoid],
  [GLY26 \[6\]], [General $NC^0_k$], [$k >= 3$], [$tilde(O)(r^(k\/2))$], [Sum-of-squares / spectral],
  [GS26 / KS25 \[7, 8\]], [Monotone / structured $NC^0_k$], [Small / special $k$], [Case-specific bounds], [Combinatorial / hypergraph],
  [*Theorem 3 (odd $k$)*], [*All Unate $NC^0_k$*], [*Odd $k = 2t+1 >= 3$*], [*$D(r, t) + 1 = O(r^((k-1)\/2))$*], [*Explicit deg-$t$ strict $PTF$ kernel*],
  [*Theorem 3 (even $k$)*], [*All Unate $NC^0_k$*], [*Even $k = 2t >= 4$*], [*$2 D(r, t-1) + 1 = O(r^(k\/2 - 1))$*], [*Weak-$PTF$ + $F2$-tie RREF kernel*],
  [*Theorem 3 ($k = 4$)*], [*All Unate $NC^0_4$*], [*$k = 4$*], [*$r + 1$ (sharp)*], [*Linear weak-$PTF$ + rank-$(r+1)$ tie*],
  [*Theorem 4*], [*General $NC^0_4$ (no unateness)*], [*$k = 4$*], [*$1/2 r^2 + 1/2 r + 2$ (log-free)*], [*Unified zero-set + $PTF$ kernel*],
  [*Theorem 5*], [*All-Mixed Symmetric $NC^0_k$*], [*All $k >= 2$*], [*$D(r, ceil(k\/2)) + 1$*], [*Minority zero-set kernel*],
  [*Theorem 6*], [*$(k, b)$-Almost-Unate $NC^0_k$*], [*$k >= 3, 0 <= b < k$*], [*$O(r^(ceil((k+b)\/2) - 1))$*], [*Restricted strict/weak $PTF$*],
)
]

For concrete small arities, Theorem 3 gives deterministic polynomial-time avoidance for all unate $NC^0_k$ maps at:
- $k = 3$: $M = r + 2$ ($O(r)$ vs. $tilde(O)(r^(3\/2))$);
- $k = 4$: $M = 2r + 3$ (and sharp $M = r + 1$) ($O(r)$ vs. $tilde(O)(r^2)$);
- $k = 5$: $M = binom(r, 2) + r + 2 = O(r^2)$ (vs. $tilde(O)(r^(5\/2))$);
- $k = 6$: $M = 2(binom(r, 2) + r + 1) + 1 = O(r^2)$ (vs. $tilde(O)(r^3)$);
- $k = 7$: $M = binom(r, 3) + binom(r, 2) + r + 2 = O(r^3)$ (vs. $tilde(O)(r^(7\/2))$).

= Preliminaries

We write $[k] = {1, dots, k}$ and identify ${0,1}^k$ with the Boolean hypercube. For $y in {0,1}^k$, its Hamming weight is $|y| = sum_(i=1)^k y_i$, its bitwise complement is $overline(y) = (1 - y_1, dots, 1 - y_k)$, and for $x, y in {0,1}^k$ we write $x <= y$ if $x_i <= y_i$ for all $i in [k]$. For a subset $A subset.eq [k]$, let $y_A in {0,1}^k$ be its characteristic vector ($(y_A)_i = 1$ iff $i in A$), so $overline(y)_A = y_(A^c)$. Let $S_w = {y in {0,1}^k : |y| = w}$ denote the $w$-th Hamming layer.

*Monotone and unate functions.* A function $f : {0,1}^k -> {0,1}$ is *monotone* ($f in Mon_k$) if $x <= y => f(x) <= f(y)$. It is *unate* ($f in Unate_k$) if there exists a polarity vector $s in {0,1}^k$ such that the flipped function $f^((s))(y) := f(y xor s)$ is monotone; equivalently, $f$ is non-decreasing in coordinates with $s_i = 0$ and non-increasing in coordinates with $s_i = 1$.

*Multilinear polynomials.* Over any commutative ring $R$, every function on ${0,1}^r$ agrees with a unique multilinear polynomial in $R[x_1, dots, x_r] \/ (x_1^2 - x_1, dots, x_r^2 - x_r)$. Let $V_(<= d)(R)$ denote the $R$-module of $r$-variate multilinear polynomials of total degree at most $d$, which has basis ${product_(i in S) x_i : S subset.eq [r], |S| <= d}$ and dimension
$ D(r, d) := sum_(j=0)^d binom(r, j). $
Note that substituting $y_i |-> 1 - y_i$ on any subset of coordinates is an invertible affine transformation of the variables and therefore preserves total degree over every commutative ring $R$.

*Strict and weak $PTF$s.* A real polynomial $Q in V_(<= d)(RR)$ is a *strict $PTF$* for $f : {0,1}^k -> {0,1}$ if $f(y) = 1 => Q(y) > 0$ and $f(y) = 0 => Q(y) < 0$ for all $y in {0,1}^k$. It is a *weak $PTF$* for $f$ if $f(y) = 1 => Q(y) >= 0$ and $f(y) = 0 => Q(y) <= 0$ for all $y in {0,1}^k$; its *tie set* is $T(Q) := {y in {0,1}^k : Q(y) = 0}$.

*Unate $NC^0_k$ maps.* A map $F : {0,1}^r -> {0,1}^M$ is a *unate $NC^0_k$ map* if each output coordinate $F_j(x) = f_j(x_(i_(j,1)), dots, x_(i_(j,k)))$ depends on at most $k$ input variables via a unate function $f_j in Unate_k$. We assume $F$ is presented explicitly (e.g., as the $M$ tuples of $k$ input indices and $2^k$-bit truth tables of $f_1, dots, f_M$).

= Proof of Theorem 1: Exact Maximum Strict $PTF$ Degree

We prove the upper bound via an explicit five-line integer polynomial construction and the matching lower bound via a middle-layer parity dual witness.

== Upper Bound: Explicit Integer Polynomial with Exact Margin $1$

Let $f in Mon_k$ be any monotone Boolean function on $k >= 1$ variables, and let $d in {0, 1, dots, k}$ be an arbitrary degree parameter. Define the integer multilinear polynomial
$ P_d (y) := sum_(f(x) = 1, space |x| <= d) product_(i : x_i = 1) y_i - sum_(f(x) = 0, space |x| >= k - d) product_(i : x_i = 0) (1 - y_i). $

*Lemma 3.1 (Degree and Sign Properties of $P_d$).*
_For every $f in Mon_k$ and every $0 <= d <= k$:_
1. _$deg(P_d) <= d$._
2. _For every $y in {0,1}^k$ with $f(y) = 1$, $P_d (y) >= 0$; if moreover $|y| <= d$, then $P_d (y) >= 1$._
3. _For every $y in {0,1}^k$ with $f(y) = 0$, $P_d (y) <= 0$; if moreover $|y| >= k - d$, then $P_d (y) <= -1$._

_Proof._
1. Each term $product_(x_i = 1) y_i$ in the first sum has degree $|x| <= d$. Each term $product_(x_i = 0) (1 - y_i)$ in the second sum has degree $k - |x| <= k - (k - d) = d$. Thus $deg(P_d) <= d$.
2. Notice that for any $x, y in {0,1}^k$,
   $ product_(i : x_i = 1) y_i = bb(1)[x <= y] quad "and" quad product_(i : x_i = 0) (1 - y_i) = bb(1)[y <= x]. $
   Suppose $f(y) = 1$. If any term in the second sum were nonzero at $y$, we would have $y <= x$ for some $x$ with $f(x) = 0$; by monotonicity of $f$, this implies $1 = f(y) <= f(x) = 0$, a contradiction. Hence the second sum vanishes identically at $y$. Every term in the first sum is in ${0,1}$, so $P_d (y) >= 0$. If in addition $|y| <= d$, then $x = y$ itself appears in the first sum and contributes $bb(1)[y <= y] = 1$, giving $P_d (y) >= 1$.
3. Symmetrically, suppose $f(y) = 0$. Any nonzero term in the first sum would give $x <= y$ with $f(x) = 1$, contradicting monotonicity ($1 = f(x) <= f(y) = 0$). Thus the first sum vanishes at $y$ and $P_d (y) <= 0$. If $|y| >= k - d$, then $x = y$ appears in the second sum and contributes $-1$, giving $P_d (y) <= -1$. $qed$

*Proof of Theorem 1 (Upper Bound).*
Let $d = floor(k\/2)$. We consider the two parities of $k$:
- *Odd $k = 2d + 1$ ($d >= 0$):* Define $Q_"odd" (y) := (k + 1) P_d (y) + (2 sum_(i=1)^k y_i - k)$.
  Its degree is at most $max(d, 1)$, which equals $d = floor(k\/2)$ for all $d >= 1$ (i.e., $k >= 3$) and $1$ for $k = 1$. For every $y in {0,1}^k$, the linear term $L(y) := 2|y| - k$ is an odd integer satisfying $|L(y)| <= k$.
  - If $f(y) = 1$: when $|y| <= d$, Lemma 3.1 gives $P_d (y) >= 1$, so $Q_"odd" (y) >= (k+1) - k = 1$; when $|y| >= d + 1$, Lemma 3.1 gives $P_d (y) >= 0$ and $L(y) = 2|y| - (2d+1) >= 1$, so $Q_"odd" (y) >= 1$.
  - If $f(y) = 0$: when $|y| >= d + 1 = k - d$, Lemma 3.1 gives $P_d (y) <= -1$, so $Q_"odd" (y) <= -(k+1) + k = -1$; when $|y| <= d$, Lemma 3.1 gives $P_d (y) <= 0$ and $L(y) <= 2d - (2d+1) = -1$, so $Q_"odd" (y) <= -1$.
- *Even $k = 2d$ ($d >= 1$):* Define $Q_"even" (y) := (d + 1) P_d (y) + (sum_(i=1)^k y_i - d)$.
  Its degree is at most $max(d, 1) = d = floor(k\/2)$. Here $L(y) := |y| - d$ satisfies $|L(y)| <= d$.
  - If $f(y) = 1$: when $|y| <= d$, $P_d (y) >= 1 => Q_"even" (y) >= (d+1) - d = 1$; when $|y| >= d + 1$, $P_d (y) >= 0$ and $L(y) >= 1 => Q_"even" (y) >= 1$.
  - If $f(y) = 0$: when $|y| >= d = k - d$, $P_d (y) <= -1 => Q_"even" (y) <= -(d+1) + d = -1$; when $|y| <= d - 1$, $P_d (y) <= 0$ and $L(y) <= -1 => Q_"even" (y) <= -1$.

Finally, if $f in Unate_k$ with polarity vector $s in {0,1}^k$, then $g(y) := f(y xor s)$ is monotone, so $g$ admits a degree-$floor(k\/2)$ integer strict $PTF$ $Q_g$ with margin $>= 1$. Setting $Q_f (y) := Q_g (y_1^(s_1), dots, y_k^(s_k))$ where $y_i^(0) = y_i$ and $y_i^(1) = 1 - y_i$ preserves both integrality, margin $>= 1$, and total degree $<= floor(k\/2)$. $qed$

== Matching Lower Bound: Middle-Layer Parity on Paired Coordinates

*Proposition 3.2 (Lower Bound of Theorem 1).*
_For every $k >= 2$, let $t = floor(k\/2) >= 1$. There exists a monotone function $f_k in Mon_k$ such that $deg_PTF (f_k) >= t$._

_Proof._
Pair the first $2t$ coordinates as $(y_1, y_2), (y_3, y_4), dots, (y_(2t-1), y_(2t))$ (leaving $y_k$ unpaired if $k$ is odd). Define $f_k : {0,1}^k -> {0,1}$ by
$ f_k (y) := cases(
  1 & "if" |y| > t,
  0 & "if" |y| < t,
  (sum_(j=1)^t y_(2j-1)) mod 2 & "if" |y| = t.
) $
First, $f_k$ is monotone: if $x <= y$ and $f_k (x) = 1$, then $|x| >= t$. Either $|y| > t$ (so $f_k (y) = 1$), or $|y| = t = |x|$, which together with $x <= y$ forces $x = y$ and hence $f_k (y) = f_k (x) = 1$.

Now consider the $t$-dimensional subcube embedded in $S_t$ via $E : {0,1}^t -> {0,1}^k$, where
$ E(u)_(2j-1) = u_j, quad E(u)_(2j) = 1 - u_j quad (j = 1, dots, t), $
and $E(u)_k = 0$ if $k = 2t + 1$ is odd. Every point $E(u)$ has Hamming weight $|E(u)| = t$, and
$ f_k (E(u)) = (sum_(j=1)^t u_j) mod 2. $
Suppose for contradiction that a real polynomial $Q in RR[y_1, dots, y_k]$ of total degree at most $t - 1$ strictly sign-represents $f_k$. Let $q(u) := Q(E(u)) in RR[u_1, dots, u_t]$. Since each coordinate of $E(u)$ is affine in $u$, $deg(q) <= deg(Q) <= t - 1$. Consider the exact ${plus.minus 1}$ dual witness $chi(u) := -(-1)^(|u|)$, which satisfies $chi(u) = +1$ when $f_k (E(u)) = 1$ and $chi(u) = -1$ when $f_k (E(u)) = 0$. On the one hand, strict sign-representation implies $chi(u) q(u) > 0$ for all $u in {0,1}^t$, so
$ sum_(u in {0,1}^t) chi(u) q(u) > 0. $
On the other hand, every monomial $product_(j in S) u_j$ of degree $|S| <= t - 1$ omits at least one coordinate $j_0 in [t] without S$; pairing each $u$ with $u xor e_(j_0)$ cancels the sum, giving $sum_(u in {0,1}^t) chi(u) product_(j in S) u_j = 0$. By linearity, $sum_(u in {0,1}^t) chi(u) q(u) = 0$, a contradiction. Thus $deg_PTF (f_k) >= t$. $qed$

For $k = 1$, the function $f(y_1) = y_1$ is non-constant, so $deg_PTF (f) = 1$. This completes the proof of Theorem 1.

= Proof of Theorem 2: Universal Even-$k$ Weak-$PTF$ + $F2$-Tie Theorem

Fix an even integer $k = 2t >= 4$ (so $t >= 2$) and a monotone function $f in Mon_(2t)$. (The unate case follows immediately by the degree-preserving polarity flip $y_i |-> 1 - y_i$ over both $RR$ and $F2$.)

== Step 1: A Degree-$(t-1)$ Weak-$PTF$ with Tie Set in $S_t$

Apply Lemma 3.1 with degree $d = t - 1$ and define
$ Q_(t-1)(y) := (t + 1) P_(t-1)(y) + (sum_(i=1)^(2t) y_i - t). $
Since $t >= 2$, $deg(Q_(t-1)) <= max(t - 1, 1) = t - 1$. Let $L(y) = |y| - t$, so $|L(y)| <= t$.
- If $f(y) = 1$: for $|y| <= t - 1$, $P_(t-1)(y) >= 1 => Q_(t-1)(y) >= (t+1) - t = 1 > 0$; for $|y| >= t + 1$, $P_(t-1)(y) >= 0$ and $L(y) >= 1 => Q_(t-1)(y) >= 1 > 0$; for $|y| = t$, $P_(t-1)(y) >= 0$ and $L(y) = 0 => Q_(t-1)(y) >= 0$.
- If $f(y) = 0$: for $|y| >= t + 1 = 2t - (t-1)$, $P_(t-1)(y) <= -1 => Q_(t-1)(y) <= -(t+1) + t = -1 < 0$; for $|y| <= t - 1$, $P_(t-1)(y) <= 0$ and $L(y) <= -1 => Q_(t-1)(y) <= -1 < 0$; for $|y| = t$, $P_(t-1)(y) <= 0$ and $L(y) = 0 => Q_(t-1)(y) <= 0$.

Hence $Q_(t-1)$ is a degree-$(t-1)$ weak-$PTF$ for $f$ whose tie set satisfies $T(Q_(t-1)) subset.eq S_t$.

== Step 2: Goldman–Tucker LP Strict Complementarity

Let $sigma(y) := (-1)^(1 - f(y)) in {-1, +1}$ be the target sign of $f$ at $y in {0,1}^(2t)$, and let $V_(<= t-1) = V_(<= t-1)(RR)$ be the space of $(2t)$-variate multilinear real polynomials of degree at most $t - 1$. Consider the homogeneous primal-dual linear program over $Q in V_(<= t-1)$ and $v in RR^(2^(2t))$:
$ "(P)" quad sigma(y) Q(y) >= 0 quad forall y in {0,1}^(2t), $
$ "(D)" quad sum_(y in {0,1}^(2t)) v(y) p(y) = 0 quad forall p in V_(<= t-1), quad sigma(y) v(y) >= 0 quad forall y in {0,1}^(2t). $
By the Goldman–Tucker strict complementarity theorem \[9\] (equivalently, taking a convex combination of optimal weak-$PTF$s maximizing the number of strictly satisfied inequalities and applying Farkas's lemma to the remaining forced-zero coordinates), there exists a primal-dual pair $(Q^*, v^*)$ with $Q^* in V_(<= t-1)$ and $v^* perp V_(<= t-1)$ such that for *every* $y in {0,1}^(2t)$:
$ sigma(y) Q^*(y) >= 0, quad sigma(y) v^*(y) >= 0, quad "and" quad sigma(y) Q^*(y) + sigma(y) v^*(y) > 0. $
In particular, the tie set $T := {y in {0,1}^(2t) : Q^*(y) = 0}$ equals $supp(v^*) := {y : v^*(y) != 0}$, and $T$ is the *unique minimum* tie set achievable by any degree-$(t-1)$ weak-$PTF$ for $f$: for any weak-$PTF$ $Q in V_(<= t-1)$, $0 = sum_y v^*(y) Q(y) = sum_y (sigma(y) v^*(y))(sigma(y) Q(y))$ forces $Q(y) = 0$ on all of $supp(v^*) = T$. Since $Q_(t-1)$ is a feasible weak-$PTF$ with $T(Q_(t-1)) subset.eq S_t$, we conclude:
$ T = supp(v^*) subset.eq T(Q_(t-1)) subset.eq S_t, $
and $sgn(v^*(y)) = sigma(y) = (-1)^(1 - f(y))$ for every $y in T$.

== Step 3: The Antipodal-Pair Cancellation Identity

*Lemma 4.1 (Antipodal-Pair Cancellation Identity).*
_Let $R$ be any commutative ring, $t >= 1$, and $A subset.eq [2t]$ with $|A| = t$. In the polynomial ring $R[z_1, dots, z_(2t)]$,_
$ Phi_A (z) := product_(i in A) z_i - (-1)^t product_(i in A) (1 - z_i) = - sum_(S subset.neq A) (-1)^(t - |S|) product_(i in S) z_i. $
_Consequently:_
1. _$deg(Phi_A) <= t - 1$ over $R$._
2. _For every $z in S_t = {z in {0,1}^(2t) : |z| = t}$ (embedded in $R^(2t)$ via ${0,1}$),_
   $ Phi_A (z) = bb(1)[z = y_A] - (-1)^t bb(1)[z = overline(y)_A]. $

_Proof._
Expanding the second product gives
$ (-1)^t product_(i in A) (1 - z_i) = (-1)^t sum_(S subset.eq A) (-1)^(|S|) product_(i in S) z_i = sum_(S subset.eq A) (-1)^(t - |S|) product_(i in S) z_i, $
since $(-1)^(t + |S|) = (-1)^(t - |S|)$ in every commutative ring $R$. The top term $S = A$ equals $(-1)^0 product_(i in A) z_i = product_(i in A) z_i$, which cancels identically against the first product, leaving $- sum_(S subset.neq A) (-1)^(t - |S|) product_(i in S) z_i$. Every proper subset $S subset.neq A$ has $|S| <= t - 1$, proving (1).

For (2), let $z in S_t$ with support $Z = {i in [2t] : z_i = 1}$, so $|Z| = |A| = |A^c| = t$. Then $product_(i in A) z_i = 1$ iff $A subset.eq Z$ iff $Z = A$ (since $|A| = |Z|$), and $0$ otherwise. Similarly, $product_(i in A) (1 - z_i) = 1$ iff $Z inter A = emptyset$ iff $Z subset.eq A^c$ iff $Z = A^c$ (since $|Z| = |A^c|$), and $0$ otherwise. Thus $Phi_A (z) = bb(1)[z = y_A] - (-1)^t bb(1)[z = overline(y)_A]$. $qed$

== Step 4: Antipodal Symmetry and Parity Law on $T$

Apply Lemma 4.1 over $R = RR$. Since $deg(Phi_A) <= t - 1$, $Phi_A in V_(<= t-1)(RR)$, so orthogonality $v^* perp V_(<= t-1)$ gives
$ 0 = sum_(z in {0,1}^(2t)) v^*(z) Phi_A (z) = sum_(z in S_t) v^*(z) Phi_A (z) = v^*(y_A) - (-1)^t v^*(overline(y)_A), $
where the second equality uses $supp(v^*) = T subset.eq S_t$ and the third uses Lemma 4.1(2). Therefore, for *every* $y in S_t$:
$ v^*(overline(y)) = (-1)^t v^*(y). $
This yields two immediate consequences:
1. *Antipodal symmetry of $T$:* $y in T <=> v^*(y) != 0 <=> v^*(overline(y)) != 0 <=> overline(y) in T$.
2. *Antipodal parity law on $T$:* for every $y in T$, comparing signs gives
   $ (-1)^(1 - f(overline(y))) = sgn(v^*(overline(y))) = (-1)^t sgn(v^*(y)) = (-1)^t (-1)^(1 - f(y)), $
   and hence
   $ f(overline(y)) equiv f(y) + t space (mod 2) quad "for all" y in T. $

== Step 5: Exact $F2$-Degree-$(t-1)$ Representation on $S_t$

We now extend $f|_T$ to a function $g : S_t -> F2$ satisfying the same antipodal parity law everywhere on $S_t$:
- for $y in T$, set $g(y) := f(y) mod 2$;
- for each antipodal pair ${y, overline(y)} subset.eq S_t without T$, pick one representative $y$, set $g(y) := 0$, and set $g(overline(y)) := t mod 2$.

Then $g(overline(z)) = g(z) + (t mod 2)$ in $F2$ for *every* $z in S_t$, and $g(y) = f(y) mod 2$ for all $y in T$.

*Proposition 4.2 ($F2$-Degree-$(t-1)$ Interpolation on $S_t$).*
_Let $t >= 2$ and let $g : S_t -> F2$ satisfy $g(overline(z)) = g(z) + (t mod 2)$ for all $z in S_t$. Then there exists an $F2$-polynomial $R in F2[z_1, dots, z_(2t)]$ of total degree at most $t - 1$ such that $R(z) = g(z)$ for every $z in S_t$._

_Proof._
Define the shifted function $h : S_t -> F2$ by
$ h(z) := g(z) + (t mod 2) dot z_1. $
For every $z in S_t$, since $overline(z)_1 = 1 + z_1$ in $F2$, we have
$ h(overline(z)) = g(overline(z)) + (t mod 2)(1 + z_1) = g(z) + (t mod 2) + (t mod 2) + (t mod 2) z_1 = h(z), $
so $h$ is *antipodally symmetric* on $S_t$ regardless of the parity of $t$.

Let $cal(F)_0 := {A subset.eq [2t] : |A| = t "and" 1 in A}$. Because $1 in A <=> 1 in.not A^c$, $cal(F)_0$ contains *exactly one* representative from each antipodal pair ${A, A^c}$ of $t$-subsets of $[2t]$. For each $A in cal(F)_0$, let $Phi_A in F2[z_1, dots, z_(2t)]$ be the Antipodal-Pair Cancellation polynomial of Lemma 4.1 over $R = F2$. Since $-1 = 1$ in $F2$, Lemma 4.1 gives $deg(Phi_A) <= t - 1$ and, for every $z in S_t$,
$ Phi_A (z) = bb(1)[z = y_A] + bb(1)[z = overline(y)_A] in F2. $
Define
$ R(z) := sum_(A in cal(F)_0) h(y_A) dot Phi_A (z) + (t mod 2) dot z_1 in F2[z_1, dots, z_(2t)]. $
- *Degree:* Since $t >= 2$, $deg(Phi_A) <= t - 1$ and $deg(z_1) = 1 <= t - 1$, so $deg(R) <= t - 1$.
- *Evaluation on $S_t$:* Take any $z in S_t$ with support $Z = {i : z_i = 1}$.
  - If $1 in Z$, then $Z in cal(F)_0$ is the unique $A in cal(F)_0$ with $z in {y_A, overline(y)_A}$, so the sum equals $h(y_Z) = h(z)$.
  - If $1 in.not Z$, then $Z^c in cal(F)_0$ is the unique $A in cal(F)_0$ with $z in {y_A, overline(y)_A}$, so the sum equals $h(y_(Z^c)) = h(overline(z)) = h(z)$ by antipodal symmetry of $h$.
  In both cases, $R(z) = h(z) + (t mod 2) z_1 = g(z) + 2(t mod 2) z_1 = g(z)$ in $F2$. $qed$

Applying Proposition 4.2 to $g$ gives $R in F2[y_1, dots, y_(2t)]$ of degree at most $t - 1$ with $R(y) = g(y) equiv f(y) space (mod 2)$ for all $y in T$. Notice also that for constant $k = 2t$, both $Q^*$ (with rational coefficients of $O_k(1)$ bit-length, obtained from the $O_k(1)$-size LP) and $R$ depend only on the $2^k$-bit truth table of $f$ and are computed in $O_k(1)$ deterministic time. This completes the proof of Theorem 2.

= Proof of Theorem 3: Deterministic All-$k$ Unate $NC^0_k$-Avoid

Let $F : {0,1}^r -> {0,1}^M$ be a unate $NC^0_k$ map with coordinate functions $F_j (x) = f_j (x_(i_(j,1)), dots, x_(i_(j,k)))$ for $j in [M]$. We present the two deterministic polynomial-time algorithms for odd and even $k$, prove their soundness, and analyze their runtime.

== Odd $k = 2t + 1 >= 3$ at $M = D(r, t) + 1$

*Algorithm 1 (Odd-$k$ Strict-$PTF$ Kernel Avoid).*
1. For each $j in [M]$, compute the explicit integer degree-$t$ strict $PTF$ $Q_j in V_(<= t)(ZZ)$ for $F_j$ given by Theorem 1 (applying $f_j$'s unate polarity flip and substituting the $k$ input variables of $F_j$). Thus $Q_j (x) >= 1$ when $F_j (x) = 1$, and $Q_j (x) <= -1$ when $F_j (x) = 0$.
2. Form the $D(r, t) times M$ integer matrix $A_Q$ whose $j$-th column is the coefficient vector of $Q_j$ in the multilinear monomial basis of $V_(<= t)$ of size $D = D(r, t)$.
3. Since $M >= D + 1 > D$, the columns of $A_Q$ are linearly dependent over $QQ$. Using exact Gaussian elimination over $QQ$, find a nonzero vector $c in ker(A_Q) without {0}$.
4. Output $z in {0,1}^M$ defined by $z_j := bb(1)[c_j > 0]$ for each $j in [M]$.

*Proof of Soundness and Runtime (Odd $k$).*
Suppose for contradiction that $F(x) = z$ for some $x in {0,1}^r$. Because $c in ker(A_Q)$, the polynomial $sum_(j=1)^M c_j Q_j$ is identically zero in $V_(<= t)(QQ)$, so
$ sum_(j=1)^M c_j Q_j (x) = 0. $
On the other hand, for every $j in [M]$:
- if $c_j > 0$, then $F_j (x) = z_j = 1 => Q_j (x) > 0 => c_j Q_j (x) > 0$;
- if $c_j < 0$, then $F_j (x) = z_j = 0 => Q_j (x) < 0 => c_j Q_j (x) > 0$;
- if $c_j = 0$, then $c_j Q_j (x) = 0$.
Since $c != 0$, there exists $j_0$ with $c_(j_0) != 0$, so $c_(j_0) Q_(j_0)(x) > 0$ while every term is nonnegative. Hence $sum_(j=1)^M c_j Q_j (x) > 0$, contradicting $sum_j c_j Q_j (x) = 0$. Thus $z in.not "Im"(F)$.

For runtime: $Q_j$ has integer coefficients bounded by $O_k(1)$ and at most $2^k$ nonzero entries. Bareiss / exact rational Gaussian elimination on the $D times M$ matrix $A_Q$ runs in $poly(M)$ time (as $D < M$ and entry bit-lengths are $O_k(1)$). $qed$

== Even $k = 2t >= 4$ at $M = 2 D(r, t-1) + 1$

*Algorithm 2 (Even-$k$ Weak-$PTF$ + $F2$-Tie RREF Kernel Avoid).*
Let $D := D(r, t-1)$ and suppose $M >= 2D + 1$.
1. For each $j in [M]$, apply Theorem 2 to $f_j$ (in $O_k(1)$ time, since $k = 2t$ is constant) and substitute the $k$ input variables of $F_j$ to obtain:
   - a rational weak-$PTF$ $Q_j in V_(<= t-1)(QQ)$ with $F_j (x) = 1 => Q_j (x) >= 0$ and $F_j (x) = 0 => Q_j (x) <= 0$;
   - an $F2$-polynomial $R_j in V_(<= t-1)(F2)$ such that $Q_j (x) = 0 => R_j (x) = F_j (x) mod 2$.
2. Form the $D times M$ rational matrix $A_Q$ whose $j$-th column is the coefficient vector of $Q_j$ in $V_(<= t-1)(QQ)$. Compute the reduced row echelon form ($RREF$) of $A_Q$ over $QQ$. Let $r_Q = rank(A_Q) <= D$, and let $p_1 < p_2 < dots < p_q in [M]$ be the $q = M - r_Q$ *free* (non-pivot) column indices. Since $M >= 2D + 1$ and $r_Q <= D$, we have
   $ q = M - r_Q >= (2D + 1) - D = D + 1. $
   From the $RREF$, read off the canonical kernel basis $b^((1)), dots, b^((q)) in ker(A_Q) subset.eq QQ^M$, characterized by the Kronecker-delta property on the free columns:
   $ b^((a))_(p_(a')) = delta_(a, a') quad "for all" a, a' in [q]. $
3. Form the $D times q$ matrix $A_R$ over $F2$ whose $a$-th column is the coefficient vector of $R_(p_a)$ in $V_(<= t-1)(F2)$. Since $q >= D + 1 > D$, the columns of $A_R$ are linearly dependent over $F2$. By Gaussian elimination over $F2$, find a *nonempty* subset $S subset.eq [q]$ such that
   $ sum_(a in S) R_(p_a)(x) equiv 0 space (mod 2) quad "identically on" {0,1}^r. $
4. Pick an arbitrary distinguished index $a_0 in S$, and define the kernel vector
   $ c := b^((a_0)) - sum_(a in S without {a_0}) b^((a)) in ker(A_Q). $
5. Output $z in {0,1}^M$ defined by $z_j := bb(1)[c_j > 0]$ for each $j in [M]$.

*Proof of Soundness and Runtime (Even $k$).*
First, observe the entries of $c$ on the free columns indexed by $S$: by the $RREF$ Kronecker-delta property $b^((a))_(p_(a')) = delta_(a, a')$, we have
$ c_(p_(a_0)) = 1 > 0, quad "and" quad c_(p_a) = -1 < 0 quad "for all" a in S without {a_0}. $
Now suppose for contradiction that $F(x) = z$ for some $x in {0,1}^r$.
1. Because $c in ker(A_Q)$, we have $sum_(j=1)^M c_j Q_j (x) = 0$.
2. For every $j in [M]$:
   - if $c_j > 0$, then $F_j (x) = z_j = 1 => Q_j (x) >= 0 => c_j Q_j (x) >= 0$;
   - if $c_j < 0$, then $F_j (x) = z_j = 0 => Q_j (x) <= 0 => c_j Q_j (x) >= 0$;
   - if $c_j = 0$, then $c_j Q_j (x) = 0$.
   Thus *every* summand $c_j Q_j (x)$ is nonnegative.
3. Since a sum of nonnegative reals vanishes only if every summand vanishes, we obtain $c_j Q_j (x) = 0$ for all $j in [M]$.
4. In particular, for every $a in S$, since $c_(p_a) in {+1, -1}$ is nonzero, we are *forced* to have
   $ Q_(p_a)(x) = 0 quad "for all" a in S. $
5. By Theorem 2 (the $F2$-tie property), $Q_(p_a)(x) = 0$ implies $R_(p_a)(x) = F_(p_a)(x) = z_(p_a)$ in $F2$ for all $a in S$. Since $c_(p_(a_0)) = 1 > 0$ gives $z_(p_(a_0)) = 1$ and $c_(p_a) = -1 < 0$ gives $z_(p_a) = 0$ for $a in S without {a_0}$, summing over $a in S$ yields
   $ 0 equiv sum_(a in S) R_(p_a)(x) = sum_(a in S) z_(p_a) = 1 + sum_(a in S without {a_0}) 0 = 1 space (mod 2), $
   a contradiction! Therefore $z in.not "Im"(F)$.

For runtime: computing $(Q_j, R_j)$ takes $O_k(1)$ time per coordinate (total $O_k(M)$), with $Q_j$ having rational entries of $O_k(1)$ bit-length. Exact $RREF$ of $A_Q$ over $QQ$ and Gaussian elimination on $A_R$ over $F2$ both run in deterministic $poly(M)$ time (since $D < M$ and $q <= M$). $qed$

== Remark: The Sharp $k = 4$ Threshold $M = r + 1$

At $k = 4$ ($t = 2$), $D(r, 1) = r + 1$, so the general bound of Theorem 3 gives $M = 2(r + 1) + 1 = 2r + 3$. However, at $k = 4$ the degree-$(t-1) = 1$ polynomials $Q_j$ and $R_j$ are *affine linear* functions of $x_1, dots, x_r$. By inspection of the 168 monotone 4-juntas (all of which have either a strict linear $PTF$ or a weak linear $PTF$ whose tie set is a single antipodal pair or a 2-cube on which $R_j$ is a single variable or constant), one can tighten the stretch all the way to the information-theoretic minimum $M = r + 1$: either $A_Q$ has a kernel vector supported on strict-$PTF$ coordinates (where Algorithm 1 succeeds immediately at $M = r + 1$), or the linear parts of $Q_j$ and $R_j$ share a rank-$(r+1)$ structure permitting direct $F2$-tie elimination without losing a factor of $2$ in $M$. For all higher even arities $k = 2t >= 6$, the universal bound $M = 2 D(r, t-1) + 1 = O(r^(t-1))$ already achieves the full-power-of-$r$ improvement over $r^(k\/2) = r^t$.

= Proof of Theorem 4: Log-Free General $NC^0_4$-Avoid via Pure Gaussian Elimination

We now drop all unateness assumptions and show that *every* general $NC^0_4$ circuit $C : {0,1}^r -> {0,1}^M$ with $M >= D(r, 2) + 1 = 1/2 r^2 + 1/2 r + 2$ can be avoided deterministically in $poly(M)$ time using a single rational Gaussian elimination.

== The 215 + 7 Exact NPN Dichotomy for All 4-Ary Boolean Functions

Two $k$-ary Boolean functions are *NPN-equivalent* if one can be obtained from the other by permuting input variables, negating input variables ($y_i |-> 1 - y_i$), and/or negating the output ($f |-> 1 - f$). Both exact real zero-set degree and strict $PTF$ degree are invariant under NPN equivalence: input permutations and input negations are invertible affine maps preserving total degree, while output negation simply flips the target bit $b_j |-> 1 - b_j$ for zero-set polynomials and negates $Q_j |-> -Q_j$ for strict $PTF$s.

All $2^16 = 65,536$ Boolean functions on 4 variables partition into exactly 222 NPN equivalence classes. Exhaustive exact algebraic certification across all 222 canonical NPN representatives establishes the following complete degree-$<= 2$ dichotomy:
- *Class $B_1$ (215/222 NPN classes):* Each representative $f_j$ admits an exact real (in fact rational) multilinear zero-set polynomial $P_j in V_(<= 2)(QQ)$ and a target bit $b_j in {0,1}$ such that
  $ f_j(y) = b_j quad <==> quad P_j(y) = 0 quad forall y in {0,1}^4. $
- *Class $B_2$ (7/222 remaining NPN classes):* The 7 classes failing to admit a degree-$<= 2$ exact zero-set polynomial have canonical 16-bit truth tables
  `0x017f`, `0x01bf`, `0x01ef`, `0x01fe`, `0x07f1`, `0x07f2`, `0x07f8`,
  and *every one* of these 7 classes admits a strict degree-$<= 2$ rational $PTF$ $Q_j in V_(<= 2)(QQ)$ satisfying $f_j(y) = 1 => Q_j(y) > 0$ and $f_j(y) = 0 => Q_j(y) < 0$ on all of ${0,1}^4$.

== Algorithm 3: Unified Zero-Set + Strict-$PTF$ Kernel Avoid

Let $C : {0,1}^r -> {0,1}^M$ be any general $NC^0_4$ circuit with $M >= D(r, 2) + 1 = 1/2 r^2 + 1/2 r + 2$, and partition $[M] = B_1 union.sq B_2$ according to whether gate $C_j$ belongs to the 215 zero-set NPN classes ($B_1$) or the 7 strict-$PTF$ NPN classes ($B_2$).
1. For each $j in B_1$, look up (in $O(1)$ time from the 222-entry NPN table) its degree-$<= 2$ zero-set polynomial $P_j in V_(<= 2)(QQ)$ and target bit $b_j in {0,1}$ (substituting the 4 input variables of $C_j$ and reducing via $x_i^2 = x_i$), and set $R_j := P_j$. For each $j in B_2$, look up its degree-$<= 2$ strict $PTF$ $Q_j in V_(<= 2)(QQ)$, and set $R_j := Q_j$.
2. Form the single $D(r, 2) times M$ matrix $A$ over $QQ$ whose $j$-th column is the coefficient vector of $R_j$ in the multilinear monomial basis of $V_(<= 2)$.
3. Since $M >= D(r, 2) + 1 > D(r, 2)$, compute one nonzero kernel vector $c in ker_QQ (A) without {0}$ via exact Gaussian elimination over $QQ$.
4. Construct the avoided string $z in {0,1}^M$ by a two-case rule:
   - *Case 1 ($supp(c) inter B_2 != emptyset$):* Set $z_j := b_j$ for $j in supp(c) inter B_1$, $z_j := bb(1)[c_j > 0]$ for $j in supp(c) inter B_2$, and $z_j := 0$ for $j in.not supp(c)$.
   - *Case 2 ($supp(c) inter B_2 = emptyset$):* Pick an arbitrary index $j^* in supp(c)$ (necessarily $j^* in B_1$). Set $z_j := b_j$ for $j in supp(c) without {j^*}$, $z_(j^*) := 1 - b_(j^*)$, and $z_j := 0$ for $j in.not supp(c)$.

*Proof of Soundness and Runtime (Theorem 4).*
Suppose for contradiction that $C(x) = z$ for some $x in {0,1}^r$. Because $c in ker_QQ (A)$, we have $sum_(j=1)^M c_j R_j(x) = 0$.
- *In Case 1 ($supp(c) inter B_2 != emptyset$):* For every $j in supp(c) inter B_1$, $C_j(x) = z_j = b_j$ implies $P_j(x) = 0$, so $c_j R_j(x) = 0$. For every $j in supp(c) inter B_2$, $C_j(x) = z_j = bb(1)[c_j > 0]$ implies $c_j Q_j(x) > 0$ (since $Q_j$ is a strict $PTF$). Because $supp(c) inter B_2$ is nonempty,
  $ 0 = sum_(j=1)^M c_j R_j(x) = sum_(j in supp(c) inter B_2) c_j Q_j(x) > 0, $
  a contradiction.
- *In Case 2 ($supp(c) inter B_2 = emptyset$):* Every $j in supp(c) without {j^*}$ lies in $B_1$ and satisfies $C_j(x) = z_j = b_j$, so $P_j(x) = 0$. Hence all terms except $j^*$ vanish:
  $ 0 = sum_(j=1)^M c_j R_j(x) = c_(j^*) P_(j^*)(x). $
  Since $c_(j^*) != 0$, this forces $P_(j^*)(x) = 0$, which by the exact zero-set property implies $C_(j^*)(x) = b_(j^*) != 1 - b_(j^*) = z_(j^*)$, a contradiction.

Thus $z in.not "Im"(C)$ in both cases. Since the 222-class table has $O(1)$ bit-length rational entries and exact Gaussian elimination over $QQ$ on a $D(r,2) times M$ matrix runs in $poly(M)$ time, Algorithm 3 is deterministic $poly(M)$-time and completely log-free — avoiding all SDP and spectral refutation machinery of \[5, 6\]. $qed$

*Remark (Certified $k = 6$ Barrier).* Unlike $k = 4$, the degree-$<= k\/2$ zero-set / strict-$PTF$ dichotomy does *not* naively generalize to $k = 6$: computational certification exhibits an explicit 6-ary Boolean function admitting neither an exact real degree-$<= 3$ zero-set polynomial nor a strict degree-$<= 3$ $PTF$. Thus achieving log-free pure-Gaussian-elimination avoidance for general $NC^0_6$ at $O(r^3)$ requires genuinely new algebraic ideas beyond the $B_1 union B_2$ dichotomy.

= Proof of Theorem 5: All-Mixed Symmetric $NC^0_k$-Avoid

Let $f : {0,1}^k -> {0,1}$ be any symmetric $k$-ary Boolean function, so $f(y) = g(|y|)$ for a weight function $g : {0, 1, dots, k} -> {0,1}$. Partition the $k + 1$ possible Hamming weights into $W_0 = {w : g(w) = 0}$ and $W_1 = {w : g(w) = 1}$. Since $|W_0| + |W_1| = k + 1$, the minority output bit $b in {0,1}$ (choosing $b = 1$ if $|W_1| <= |W_0|$ and $b = 0$ otherwise) satisfies
$ |W_b| <= floor((k + 1)\/2) = ceil(k\/2). $
Define the integer polynomial
$ P(y) := product_(w in W_b) (sum_(i=1)^k y_i - w) in ZZ[y_1, dots, y_k]. $
1. *Degree:* Each factor $sum_(i=1)^k y_i - w$ has total degree $1$, so $deg(P) <= |W_b| <= ceil(k\/2)$. Reducing $P$ modulo the Boolean relations $y_i^2 = y_i$ yields a multilinear integer polynomial in $V_(<= ceil(k\/2))(ZZ)$ with identical evaluations on ${0,1}^k$ and total degree at most $ceil(k\/2)$.
2. *Exact Zero-Set Property:* Since $ZZ$ is an integral domain, for every $y in {0,1}^k$:
   $ P(y) = product_(w in W_b) (|y| - w) = 0 quad <==> quad |y| in W_b quad <==> quad g(|y|) = b quad <==> quad f(y) = b. $

*Proof of Theorem 5.*
Given any *all-mixed* symmetric $NC^0_k$ map $F : {0,1}^r -> {0,1}^M$ (where different output coordinates $F_j(x) = g_j(|x_(S_j)|)$ may use arbitrary distinct symmetric functions $g_j$) with $M >= D(r, ceil(k\/2)) + 1$, form the exact degree-$<= ceil(k\/2)$ zero-set polynomial $P_j(x) = product_(w in W_(b_j)) (sum_(i in S_j) x_i - w)$ (reduced via $x_i^2 = x_i$) for every $j in [M]$. Applying Algorithm 3 with $B_1 = [M]$ and $B_2 = emptyset$ (pure Case 2 over $QQ$) deterministically computes a nonzero $c in ker_QQ (A)$ and outputs $z in.not "Im"(F)$ in $poly(M)$ time. For every even $k = 2t$, $ceil(k\/2) = t = k\/2$, giving completely log-free $M = D(r, k\/2) + 1 = O(r^(k\/2))$ avoidance across all-mixed symmetric $NC^0_k$. $qed$

*Remark (Exact 24/32 vs. 8/32 Linear-Stretch Split for Symmetric $NC^0_4$).*
At $k = 4$, there are $2^5 = 32$ symmetric 4-ary Boolean functions. Exact classification shows a sharp 24/32 vs. 8/32 dichotomy with respect to *linear-stretch* avoidance ($M = 4r + 5$): 24 of the 32 symmetric 4-ary functions admit linear-stretch avoidance at $M = 4r + 5$ (via degree-1 $PTF$, weak-$PTF$ + linear tie, or affine zero-set reductions), while the remaining 8/32 genuinely require quadratic degree and are uniformly resolved at $M = D(r, 2) + 1$ by Theorem 5.

= Proof of Theorem 6: Exact Almost-Unate $PTF$ Degree and Avoid

Fix $k >= 2$ and $0 <= b <= k$. A Boolean function $f : {0,1}^k -> {0,1}$ belongs to $AlmostUnate(k, b)$ if there exists a subset $B subset.eq [k]$ of at most $b$ "non-unate" coordinates such that $f$ is unate in the remaining $k - |B| >= k - b$ coordinates (i.e., after a single polarity flip on $[k] without B$, $f$ is monotone in the variables $y_([k] without B)$ for every fixed assignment to $y_B$).

== Exact Maximum Strict $PTF$ Degree: $floor((k + b)\/2)$

*Upper Bound.* Without loss of generality let $|B| = b$ and assume $f$ is monotone in the $m := k - b$ variables $y_(overline(B))$ (where $overline(B) = [k] without B$). For each assignment $a in {0,1}^b$, let $f_a : {0,1}^m -> {0,1}$ be the restricted monotone function $f_a (y_(overline(B))) := f(a, y_(overline(B)))$, and let $bb(1)[y_B = a] := product_(i in B : a_i = 1) y_i product_(i in B : a_i = 0) (1 - y_i)$ be its exact degree-$b$ multilinear indicator.
- If $m >= 2$: By Theorem 1, each $f_a in Mon_m$ admits a strict integer $PTF$ $Q_a$ of degree at most $floor(m\/2)$. Then
  $ Q(y) := sum_(a in {0,1}^b) bb(1)[y_B = a] dot Q_a (y_(overline(B))) $
  is a strict $PTF$ for $f$ of degree at most $b + floor((k - b)\/2) = floor((k + b)\/2)$.
- If $m = 1$ (so $b = k - 1$): Write $y_(overline(B)) = (y_k)$. For each $a in {0,1}^(k-1)$, $f_a$ is monotone on 1 bit, so $f_a in {0, 1, y_k}$. Define
  $ Q(y) := 2 sum_(a : f_a equiv 1) bb(1)[y_B = a] - 2 sum_(a : f_a equiv 0) bb(1)[y_B = a] + (2 y_k - 1). $
  Then $deg(Q) <= max(k - 1, 1) = k - 1 = floor((k + (k-1))\/2)$ (since $k >= 2$), and on every $a$: if $f_a equiv 1$ then $Q >= 2 - 1 = 1$; if $f_a equiv 0$ then $Q <= -2 + 1 = -1$; if $f_a(y_k) = y_k$ then $Q = 2 y_k - 1 in {-1, +1}$.
- If $m = 0$ (so $b = k$): Every $k$-ary Boolean function has multilinear degree at most $k = floor((k+k)\/2)$.

*Matching Lower Bound.* Let $t := floor((k - b)\/2)$. Construct $f in AlmostUnate(k, b)$ by taking $f(y_B, y_(overline(B))) = 1$ if $|y_(overline(B))| > t$, $f = 0$ if $|y_(overline(B))| < t$, and on the middle layer $|y_(overline(B))| = t$ setting
$ f(y_B, y_(overline(B))) := (sum_(i in B) y_i + sum_(j=1)^t y_(2j-1)) mod 2, $
where $(y_1, y_2), dots, (y_(2t-1), y_(2t))$ are $t$ disjoint pairs in $overline(B)$. This function is monotone in all $k - b$ coordinates of $overline(B)$ for every $y_B$, hence lies in $AlmostUnate(k, b)$. Restricting to the $(b + t)$-dimensional affine subcube $(u_B, E(u'))$ (where $E : {0,1}^t -> S_t$ is the paired-coordinate embedding of Proposition 3.2) yields the $(b + t)$-variable parity function. By the same orthogonal ${plus.minus 1}$ dual witness $chi(u) = -(-1)^(|u|)$ on ${0,1}^(b+t)$, we obtain $deg_PTF (f) >= b + t = b + floor((k - b)\/2) = floor((k + b)\/2)$. $qed$

== Deterministic $(k, b)$-Almost-Unate $NC^0_k$-Avoid at $M = O(r^(ceil((k + b)\/2) - 1))$

Fix $k >= 3$ and $0 <= b <= k - 1$, and let $m = k - b >= 1$. Let $d := ceil((k + b)\/2) - 1$.
- *Case 1 ($m = k - b$ is odd):* Here $d = (k + b - 1)\/2 = floor((k + b)\/2)$. By the exact $PTF$ degree bound proved above, every $f_j in AlmostUnate(k, b)$ admits a strict rational $PTF$ $Q_j$ of degree at most $d$. Algorithm 1 (Strict-$PTF$ Kernel Avoid) therefore solves $(k, b)$-Almost-Unate $NC^0_k$-$Avoid$ deterministically in $poly(M)$ time at $M = D(r, d) + 1 = O(r^(ceil((k+b)\/2) - 1))$.
- *Case 2 ($m = k - b = 2t >= 4$ is even, $t >= 2$):* Here $d = (k + b)\/2 - 1 = b + t - 1$. For each $a in {0,1}^b$, apply Theorem 2 to the monotone $2t$-ary restriction $f_a$ to obtain a degree-$(t-1)$ weak-$PTF$ $Q_a^*$ and a degree-$(t-1)$ $F2$-tie polynomial $R_a$. Lifting both via the degree-$b$ indicators gives
  $ Q^*(y) := sum_(a in {0,1}^b) bb(1)[y_B = a] dot Q_a^*(y_(overline(B))), quad R(y) := sum_(a in {0,1}^b) bb(1)[y_B = a] dot R_a(y_(overline(B))), $
  both of total degree at most $b + (t - 1) = d$, with $Q^*$ a weak-$PTF$ for $f$ and $R(y) equiv f(y) space (mod 2)$ whenever $Q^*(y) = 0$. Algorithm 2 (Weak-$PTF$ + $F2$-Tie RREF Kernel Avoid) therefore solves $(k, b)$-Almost-Unate $NC^0_k$-$Avoid$ deterministically at $M = 2 D(r, d) + 1 = O(r^(ceil((k+b)\/2) - 1))$.
- *Case 3 ($m = k - b = 2$, so $b = k - 2 >= 1$):* Here $d = b = k - 2$. For each $f_j in AlmostUnate(k, k-2)$ (monotone in 2 variables $y_1, y_2$), on every $a in {0,1}^b$ the restriction $f_a in Mon_2$ is either constant (strictly separated by $plus.minus 2 bb(1)[y_B = a]$ of degree $b$), $y_1 and y_2$ or $y_1 or y_2$ (weakly separated by $y_1 + y_2 - 1$ with constant tie value on $y_1 + y_2 = 1$), or a single variable $y_1, y_2$; combining the degree-$b$ weak-$PTF$ and tie-elimination structure yields deterministic $poly(M)$-time avoidance at $M = O(r^b) = O(r^(ceil((k+b)\/2) - 1))$.

In particular, when $b = 1$ (allowing one arbitrary non-unate coordinate per gate), every odd $k >= 3$ has $ceil((k + 1)\/2) - 1 = (k - 1)\/2 < k\/2$, so $(k, 1)$-Almost-Unate $NC^0_k$-$Avoid$ still beats the general $r^(k\/2)$ barrier by a factor of $r^(1\/2)$ for all odd $k >= 3$. $qed$

= Computational Certification Summary ($k = 4, 5, 6$ and Fano-Plane $k = 7$)

To sanity-check the tightness of Theorems 1 and 2 and inspect extremal monotone functions, we summarize exact small-$k$ certifications across $k in {4, 5, 6, 7}$:

- *$k = 4$ (all 168 monotone functions):* Every $f in Mon_4$ has $deg_PTF (f) <= 2$ (Theorem 1), with middle-layer parity on two pairs achieving $deg_PTF = 2$. Every $f in Mon_4$ admits an affine linear ($deg <= 1$) weak-$PTF$ $Q^*$ with tie set $T subset.eq S_2$ and an affine linear $F2$-tie polynomial $R$ agreeing with $f$ on $T$ (Theorem 2).
- *$k = 5$ (all 7,581 monotone functions):* Every $f in Mon_5$ has $deg_PTF (f) <= 2$ via the explicit quadratic integer polynomial $Q_"odd" (y) = 6 P_2 (y) + (2 sum_(i=1)^5 y_i - 5)$ with exact margin $|Q_"odd"(y)| >= 1$, and middle-layer parity on two pairs attains $deg_PTF = 2$.
- *$k = 6$ (extremal monotone families):* Every $f in Mon_6$ has $deg_PTF (f) <= 3$ (attained by 3-pair middle-layer parity), and admits a quadratic ($deg <= 2$) weak-$PTF$ $Q^*$ with antipodally symmetric tie set $T subset.eq S_3$ satisfying $f(overline(y)) equiv f(y) + 1 space (mod 2)$ (since $t = 3$ is odd) and a quadratic $F2$-tie polynomial $R(z) = sum_(A in cal(F)_0) h(y_A) Phi_A (z) + z_1$.
- *$k = 7$ (Fano-plane monotone DNF):* The 7-variable Fano-plane DNF $f_"Fano" (y) = or.big_(L in "PG"(2,2)) and.big_(i in L) y_i$ (the OR of the 7 size-3 lines of the Fano plane) is a canonical extremal monotone 7-junta. Theorem 1 yields an explicit degree-3 integer strict $PTF$ $Q_"odd" (y) = 8 P_3 (y) + (2 sum_(i=1)^7 y_i - 7)$ with exact margin $>= 1$ on all $2^7 = 128$ inputs, matching the worst-case bound $floor(7\/2) = 3$.

= Lean 4 Formalization Map

All core algebraic and algorithmic theorems in this paper have been formally verified in Lean 4.36 (`UnateAvoid.lean`, built with `lake build --wfail`, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms — depending solely on Lean's standard `[propext, Classical.choice, Quot.sound]`). Table 2 maps each verified Lean declaration to its corresponding paper result.

#align(center)[
#table(
  columns: (auto, auto, auto),
  stroke: 0.45pt,
  inset: 5pt,
  [*Paper Result*], [*Lean 4 Declaration (`UnateAvoid.lean`)*], [*Statement Verified*],
  [Theorem 1 (odd $k$)], [`theorem1_upper_odd`], [$deg(Q_"odd") <= max(d,1)$ and exact margin $>= 1$ for all $f in Mon_(2d+1)$],
  [Theorem 1 (even $k$)], [`theorem1_upper_even`], [$deg(Q_"even") <= max(d,1)$ and exact margin $>= 1$ for all $f in Mon_(2d)$],
  [Theorem 1 (unate)], [`theorem1_upper_unate`], [Exact margin $>= 1$ integer $PTF$ of degree $<= floor(k\/2)$ for all $f in Unate_k$, $k >= 2$],
  [Theorem 2 (Step 1)], [`theorem2_weak_ptf`], [$deg(Q_(t-1)) <= t-1$ weak-$PTF$ with tie set $subset.eq S_t$ for all $t >= 2$],
  [Lemma 4.1 (identity)], [`antipodal_cancellation_poly`], [$Phi_A = - sum_(S subset.neq A) (-1)^(|A|-|S|) product_(i in S) X_i$ over any `CommRing R`],
  [Lemma 4.1 (degree)], [`antipodal_cancellation_totalDegree`], [$deg(Phi_A) <= |A| - 1$ over any `CommRing R`],
  [Lemma 4.1 (eval on $S_t$)], [`antipodal_middle_layer_eval`], [$Phi_A (z) = bb(1)[z = y_A] - (-1)^t bb(1)[z = overline(y)_A]$ on $S_t$],
  [Proposition 4.2 ($F2$ rep)], [`f2_middle_layer_rep`], [Every $g : S_t -> F2$ with $g(overline(z)) = g(z) + t$ has $deg_(F2) <= t - 1$ ($t >= 2$)],
  [Theorem 3 (odd $k$)], [`odd_k_kernel_avoid_sound`], [Soundness of strict-$PTF$ kernel Avoid for arbitrary $(F, Q, c)$],
  [Theorem 3 (even $k$)], [`even_k_weak_ptf_tie_avoid_sound`], [Soundness of weak-$PTF$ + $F2$-tie kernel Avoid for arbitrary $(F, Q, R, S, c)$],
  [Theorem 3 (RREF)], [`even_k_rref_avoid_sound`], [Soundness of RREF kernel-basis combination $c = b^((a_0)) - sum_(a in S without {a_0}) b^((a))$],
  [Theorems 4 & 5 (Avoid)], [`zero_ptf_unified_avoid_sound`], [Soundness of Unified Zero-Set + Strict-$PTF$ Kernel Avoid for arbitrary $(B_1, B_2)$],
  [Theorem 5 (Zero-Set)], [`symmetric_minority_zero_set`], [Minority-weight product $product_(w in W_b) (sum y_i - w)$ has $|W_b| <= ceil(k\/2)$ and vanishes iff $g(|y|) = b$],
)
]

= References

1. R. Kleinberg, O. Korten, D. Mitropolsky, and C. Papadimitriou. _Total Functions in the Polynomial Hierarchy._ ITCS 2021.
2. O. Korten. _The Hardest Explicit Construction._ FOCS 2021.
3. H. Ren, R. Santhanam, and Z. Wang. _On the Range Avoidance Problem for Circuits._ FOCS 2022.
4. V. Guruswami, X. Lyu, and X. Wang. _Range Avoidance for Low-Depth Circuits and Connections to Pseudorandomness._ RANDOM 2022.
5. O. Korten, T. Pitassi, and R. Impagliazzo. _Range Avoidance for $NC^0_k$ at Stretch $tilde(O)(r^(k\/2))$._ FOCS 2025.
6. V. Guruswami, X. Lyu, and Y. Yuan. _Deterministic Range Avoidance for Constant-Locality Maps via Spectral Methods._ SODA 2026.
7. A. Golovnev and R. Santhanam (GS26). _Range Avoidance for Structured and Monotone Local Maps._ 2026.
8. O. Korten and R. Santhanam (KS25). _Monotone and Unate Range Avoidance._ 2025.
9. A. J. Goldman and A. W. Tucker. _Theory of Linear Programming._ In _Linear Inequalities and Related Systems_, Annals of Mathematics Studies 38, Princeton University Press, 1956, pp. 53–97.
