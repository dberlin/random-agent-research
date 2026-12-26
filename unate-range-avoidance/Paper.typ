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
4. *Pure-Gaussian-Elimination General $NC^0_4$-Avoid (Theorem 4).* Dropping *all* unateness assumptions, across all 222 NPN equivalence classes of 4-ary Boolean functions (all 65,536 functions), 215/222 classes ($B_1$) admit an exact real degree-$<= 2$ zero-set polynomial and all 7/222 remaining classes ($B_2$) admit a strict degree-$<= 2$ $PTF$. A single unified kernel-avoidance pass over $QQ$ solves *general* $NC^0_4$-Avoid deterministically at $M = D(r, 2) + 1 = 1/2 r^2 + 1/2 r + 2$. While this quadratic stretch does not improve on Guruswami–Lyu–Yuan's $O(r^(3\/2) log r)$ bound (Theorem 5 of `arXiv:2507.22265`), it replaces spectral refutation with a 10-line pure Gaussian elimination algorithm without $log$ factors.
5. *All-Mixed Symmetric $NC^0_k$-Avoid (Theorem 5).* Every symmetric $k$-ary Boolean function admits an exact integer zero-set polynomial of degree at most $ceil(k\/2)$ via its minority-weight product. Pure Gaussian elimination solves *all-mixed* symmetric $NC^0_k$-Avoid deterministically at $M = D(r, ceil(k\/2)) + 1$ (log-free at $O(r^(k\/2))$ for every even $k$).
6. *Exact Almost-Unate $PTF$ Degree and Avoid (Theorem 6).* For all $k >= 2$ and $0 <= b <= k$, let $AlmostUnate(k, b)$ denote $k$-ary Boolean functions that are unate (with consistent polarity across all slices) in at least $k - b$ coordinates; then $max_(f in AlmostUnate(k, b)) deg_PTF (f) = floor((k+b)\/2)$. Moreover, for all $k >= 3$ and $0 <= b <= k - 1$, deterministic $poly(M)$-time $(k, b)$-Almost-Unate $NC^0_k$-Avoid succeeds at $M = O(r^(ceil((k+b)\/2) - 1))$ — in particular, $b = 1$ still achieves $O(r^((k-1)\/2))$ (saving a $log r$ factor over GLY25 without spectral refutation) for every odd $k >= 3$.

A partial Lean 4.36 formalization (`UnateAvoid.lean`, 13 theorems, zero `sorry` and zero custom axioms) machine-checks the core algebraic identities and soundness kernels — including the explicit integer $PTF$ construction for all $k >= 2$, the Antipodal-Pair Cancellation Identity over arbitrary commutative rings, the $F2$-degree-$(t-1)$ representation theorem on $S_t$ for all $t >= 2$, the symmetric minority-weight zero-set polynomial, and the soundness lemmas for odd-$k$, even-$k$, and unified zero-set/$PTF$ kernel avoidance (taking kernel/tie data as hypotheses; it does not formalize LP/Gaussian-elimination existence, the sharp $k = 4$ proof, the $215 + 7$ NPN classification, or Theorem 6).

= Introduction and Main Results

In the _Range Avoidance_ problem ($Avoid$), we are given a circuit $F : {0,1}^r -> {0,1}^M$ with stretch $M > r$ and asked to output a string $z in {0,1}^M$ outside the image of $F$. Introduced by Kleinberg, Korten, Mitropolsky, and Papadimitriou \[1\] and Korten \[2\], $Avoid$ captures explicit constructions in complexity theory, combinatorics, and proof complexity. A central benchmark is $NC^0_k$-$Avoid$, where each output bit $F_j : {0,1}^r -> {0,1}$ is a $k$-junta depending on at most $k$ input variables.

A line of work by Ren, Santhanam, and Wang \[3\], Guruswami, Lyu, and Wang \[4\], Korten, Pitassi, and Impagliazzo \[5\], and Guruswami, Lyu, and Yuan \[6\] has progressively lowered the stretch $M$ required for deterministic polynomial-time $NC^0_k$-$Avoid$. In particular, Korten–Pitassi–Impagliazzo (FOCS 2025) \[5\] achieve deterministic polynomial-time avoidance for *general* (non-unate) $NC^0_k$ maps at stretch $M = tilde(O)(r^(ceil(k\/2)))$, and Guruswami–Lyu–Yuan (Theorem 5 of `arXiv:2507.22265`, hereafter GLY25) \[6\] improve this via spectral refutation to $M = O_k(r^((k-1)\/2) log r)$ for all $k >= 3$. For restricted local predicates — such as monotone, unate, or symmetric $NC^0_k$ maps — a natural question is how much further the stretch exponent and algorithmic complexity can be improved by exploiting monotonicity and unateness (cf. Kuntewar–Sarma \[7\] and Gajulapalli–Saraogi \[8\]).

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

*Theorem 4 (Pure-Gaussian-Elimination General $NC^0_4$-Avoid).*
_Across all 222 NPN equivalence classes of 4-ary Boolean functions (all $2^16 = 65,536$ functions, with zero unateness assumption):_
- _215/222 classes ($B_1$) admit an exact real degree-$<= 2$ zero-set polynomial $P_j in V_(<= 2)(QQ)$ satisfying $f_j(y) = b_j <=> P_j(y) = 0$ for some $b_j in {0,1}$;_
- _all 7/222 remaining classes ($B_2$: `0x017f`, `0x01bf`, `0x01ef`, `0x01fe`, `0x07f1`, `0x07f2`, `0x07f8`) admit a strict degree-$<= 2$ $PTF$ $Q_j in V_(<= 2)(QQ)$._
_Consequently, given any general $NC^0_4$ circuit $C : {0,1}^r -> {0,1}^M$ with_
$ M >= D(r, 2) + 1 = 1/2 r^2 + 1/2 r + 2, $
_a single deterministic pure-Gaussian-elimination pass over $QQ$ solves $Avoid$ in $poly(M)$ time without $log$ factors, SDP, or spectral refutation (matching KPI25's $r^2$ exponent without polylogarithmic factors, though not improving on GLY25's $O(r^(3\/2) log r)$ stretch)._

*Theorem 5 (All-Mixed Symmetric $NC^0_k$-Avoid at $M = D(r, ceil(k\/2)) + 1$).*
_Every symmetric $k$-ary Boolean function $f(y) = g(|y|)$ has a minority output set $W_b = {w in {0, dots, k} : g(w) = b}$ of size $|W_b| <= ceil(k\/2)$, so $P(y) = product_(w in W_b) (sum_(i=1)^k y_i - w)$ (reduced via $y_i^2 = y_i$) is an exact real zero-set polynomial of degree at most $ceil(k\/2)$. Pure Gaussian elimination solves all-mixed symmetric $NC^0_k$-$Avoid$ deterministically in $poly(M)$ time at $M = D(r, ceil(k\/2)) + 1$ (log-free at $O(r^(k\/2))$ for all even $k$)._

*Theorem 6 (Exact Almost-Unate $PTF$ Degree and Avoid).*
_Let $AlmostUnate(k, b)$ denote the class of $k$-ary Boolean functions that are unate (with consistent polarity across all assignments to the remaining $b$ coordinates) in at least $k - b$ coordinates. Then:_
1. _For all $k >= 2$ and $0 <= b <= k$, $max_(f in AlmostUnate(k, b)) deg_PTF (f) = floor((k + b)\/2)$._
2. _For all $k >= 3$ and $0 <= b <= k - 1$, deterministic $poly(M)$-time $(k, b)$-Almost-Unate $NC^0_k$-$Avoid$ holds at $M = O(r^(ceil((k + b)\/2) - 1))$. In particular, $b = 1$ achieves $O(r^((k-1)\/2))$ (saving a $log r$ factor over GLY25 via pure Gaussian elimination) for all odd $k >= 3$._

== Comparison with Prior Work

Table 1 places Theorems 3–6 in context alongside prior deterministic $NC^0_k$-$Avoid$ algorithms, including Guruswami–Lyu–Yuan Theorem 5 (`arXiv:2507.22265`, GLY25) \[6\], which achieves $M = O_k(r^((k-1)\/2) log r)$ for general $NC^0_k$ via spectral refutation. Compared directly against GLY25's $O_k(r^((k-1)\/2) log r)$:
- For *odd $k$*, Theorem 3 ($M = D(r, (k-1)\/2) + 1 = O(r^((k-1)\/2))$) saves a $log r$ factor and replaces spectral refutation with pure Gaussian elimination.
- For *even $k$*, Theorem 3 ($M = 2 D(r, k\/2 - 1) + 1 = O(r^(k\/2 - 1))$, sharpened to $M = r + 1$ at $k = 4$) saves a full half power $r^(1\/2)$ as well as the $log r$ factor.
- For *general $k = 4$*, Theorem 4's quadratic bound ($M = 1/2 r^2 + 1/2 r + 2$) is *not* a stretch improvement over GLY25's $O(r^(3\/2) log r)$; its value is replacing spectral refutation with a 10-line pure Gaussian elimination algorithm without $log$ factors.
- Theorem 5 gives a log-free pure-Gaussian-elimination algorithm for all-mixed symmetric $NC^0_k$ at $M = D(r, ceil(k\/2)) + 1$, and Theorem 6 interpolates smoothly between unate ($b = 0$) and general ($b = k$) circuits.

#align(center)[
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.45pt,
  inset: 5pt,
  [*Reference*], [*Circuit class*], [*Arity $k$*], [*Stretch $M(r)$*], [*Method*],
  [GLW22 \[4\]], [General $NC^0_k$], [$k >= 3$], [$tilde(O)(r^(k - 1))$], [Linear/polynomial systems],
  [KPI25 \[5\]], [General $NC^0_k$], [$k >= 3$], [$tilde(O)(r^(ceil(k\/2)))$], [Algebraic / bilinear Avoid],
  [GLY25 \[6\]], [General $NC^0_k$], [$k >= 3$], [$O_k(r^((k-1)\/2) log r)$], [Spectral refutation (Thm. 5)],
  [KS25 / GS26 \[7, 8\]], [Monotone / structured $NC^0_k$], [Small / special $k$], [Case-specific bounds], [Combinatorial / hypergraph],
  [*Theorem 3 (odd $k$)*], [*All Unate $NC^0_k$*], [*Odd $k = 2t+1 >= 3$*], [*$D(r, t) + 1 = O(r^((k-1)\/2))$*], [*Explicit deg-$t$ strict $PTF$ kernel*],
  [*Theorem 3 (even $k$)*], [*All Unate $NC^0_k$*], [*Even $k = 2t >= 4$*], [*$2 D(r, t-1) + 1 = O(r^(k\/2 - 1))$*], [*Weak-$PTF$ + $F2$-tie RREF kernel*],
  [*Theorem 3 ($k = 4$)*], [*All Unate $NC^0_4$*], [*$k = 4$*], [*$r + 1$ (sharp)*], [*Linear weak-$PTF$ + affine-hull cuts*],
  [*Theorem 4*], [*General $NC^0_4$ (no unateness)*], [*$k = 4$*], [*$1/2 r^2 + 1/2 r + 2$ (log-free)*], [*Unified zero-set + $PTF$ kernel*],
  [*Theorem 5*], [*All-Mixed Symmetric $NC^0_k$*], [*All $k >= 2$*], [*$D(r, ceil(k\/2)) + 1$*], [*Minority zero-set kernel*],
  [*Theorem 6*], [*$(k, b)$-Almost-Unate $NC^0_k$*], [*$k >= 3, 0 <= b < k$*], [*$O(r^(ceil((k+b)\/2) - 1))$*], [*Restricted strict/weak $PTF$*],
)
]

For concrete small arities, Theorem 3 gives deterministic polynomial-time avoidance for all unate $NC^0_k$ maps (compared against GLY25's $O_k(r^((k-1)\/2) log r)$) at:
- $k = 3$: $M = r + 2$ ($O(r)$ vs. $O(r log r)$);
- $k = 4$: $M = 2r + 3$ and sharp $M = r + 1$ ($O(r)$ vs. $O(r^(3\/2) log r)$);
- $k = 5$: $M = binom(r, 2) + r + 2 = O(r^2)$ (vs. $O(r^2 log r)$);
- $k = 6$: $M = 2(binom(r, 2) + r + 1) + 1 = O(r^2)$ (vs. $O(r^(5\/2) log r)$);
- $k = 7$: $M = binom(r, 3) + binom(r, 2) + r + 2 = O(r^3)$ (vs. $O(r^3 log r)$).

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

== Sharp $k = 4$ Threshold $M = r + 1$ via Iterative Affine-Hull Cuts

At $k = 4$ ($t = 2$), $D(r, 1) = r + 1$, so Algorithm 2 gives $M = 2(r + 1) + 1 = 2r + 3$. Notice that a naive kernel argument at $M = r + 1 = D(r, 1)$ does not suffice (for instance, $x_1 x_2 or x_3 x_4$ forces all six weight-2 ties, and $M = r + 1$ columns in $V_(<= 1)$ need not have a nontrivial affine kernel). Nevertheless, we can tighten the threshold all the way to the information-theoretic minimum $M = r + 1$ by maintaining a rational affine subspace of surviving inputs and buying one extra dimension cut from the tie geometry at every step.

*Proof of the Sharp $M = r + 1$ Bound at $k = 4$.*
For each gate $i in [M]$, apply Theorem 2 (with $t = 2$) to obtain an affine linear weak-$PTF$ $Q_i(x) = ell_i(x) + alpha_i in V_(<= 1)(QQ)$ whose tie set $T_i = {y in {0,1}^4 : Q_i(y) = 0}$ is contained in the middle layer $S_2$ (after $i$'s unate polarity flip). We maintain a rational affine subspace $H subset.eq QQ^r$ containing all surviving inputs $x in {0,1}^r$ consistent with the outputs assigned so far, together with the set $U subset.eq [M]$ of unassigned output coordinates, preserving the strict invariant
$ |U| > dim H. $
Initially $H = QQ^r$ ($dim H = r$) and $U = [M]$ ($|U| = M >= r + 1 > r$). In each iteration:
1. Restrict the linear parts ${ell_i|_H : i in U}$ to the direction space $V_H$ of $H$ (of dimension $dim H$). Since $|U| > dim H$, there exists a *minimal* (inclusion-minimal support) nontrivial linear dependence $sum_(i in S) c_i ell_i|_H = 0$ over $QQ$ with $S subset.eq U$, $s := |S| >= 1$, and $c_i != 0$ for all $i in S$.
2. Because $sum_(i in S) c_i Q_i(x)$ is constant on $H$, let $gamma in QQ$ denote this constant value, and negate $c$ if necessary so that $gamma <= 0$.
3. *Case A ($gamma < 0$):* Assign $z_i := bb(1)[c_i > 0]$ for all $i in S$ and assign the remaining bits arbitrarily. Any surviving $x in H inter {0,1}^r$ satisfies $c_i Q_i(x) >= 0$ for every $i in S$, giving $0 <= sum_(i in S) c_i Q_i(x) = gamma < 0$, a contradiction. Thus $z in.not "Im"(F)$ and we terminate.
4. *Case B ($gamma = 0$):* For *either* global orientation $plus.minus c$, assigning $z_i := bb(1)[plus.minus c_i > 0]$ for $i in S$ yields $0 <= sum_(i in S) (plus.minus c_i) Q_i(x) = 0$ for every surviving $x in H inter {0,1}^r$, forcing $Q_i(x) = 0$ for all $i in S$. Since $S$ is a *minimal* linear dependence of ${ell_i|_H}$, any $s - 1$ of the functionals ${ell_i|_H : i in S}$ are linearly independent on $V_H$, so the forced tie subspace
   $ H' := H inter inter.big_(i in S) {x : Q_i(x) = 0} $
   satisfies $dim H' = dim H - (s - 1)$. (If $H' = emptyset$, no input survives and we terminate.)
5. Pick any participating gate $i_0 in S$ (if $f_(i_0)$ is constant, then $T_(i_0) = emptyset$ and no input survives, so we terminate). Otherwise $Q_(i_0)$ is nonconstant on ${0,1}^4$, so the coordinate projection $pi(H') subset.eq QQ^4$ of $H'$ onto gate $i_0$'s four (polarity-flipped) variables lies inside the proper hyperplane ${Q_(i_0) = 0} subset.neq QQ^4$ and therefore has dimension $j := dim pi(H') <= 3$. Let $P := pi(H') inter T_(i_0) subset.eq S_2$ be the set of tied Boolean patterns of gate $i_0$ lying in $pi(H')$. We claim:
   $ |P| <= cases(1 & "if" j = 0, 2 & "if" j = 1, 4 & "if" j = 2, 6 & "if" j = 3.) $
   Indeed, for $j <= 2$, projecting $pi(H')$ onto $j$ free coordinates embeds $pi(H') inter {0,1}^4$ injectively into ${0,1}^j$ (size at most $2^j$), while for $j = 3$, $P subset.eq S_2$ and $|S_2| = binom(4, 2) = 6$.
6. Partition $P = P_0 union.sq P_1$ according to $f_(i_0)(y) in {0, 1}$, and choose the global orientation $plus.minus c$ so that $z_(i_0) := bb(1)[plus.minus c_(i_0) > 0]$ is the *minority label* of $f_(i_0)$ on $P$; hence $|P_(z_(i_0))| <= floor(|P|\/2) <= j$ (specifically, $0, 1, 2, 3$ for $j = 0, 1, 2, 3$ respectively). Assign $z_i := bb(1)[plus.minus c_i > 0]$ for all $i in S$ and remove $S$ from $U$.
   - If $P_(z_(i_0)) = emptyset$ (which is forced whenever $j = 0$), no $x in H' inter {0,1}^r$ survives; assigning the remaining bits arbitrarily produces $z in.not "Im"(F)$ and we terminate.
   - Otherwise, $P_(z_(i_0))$ consists of at most $j$ points, so its affine hull $K := "aff"(P_(z_(i_0))) subset.neq pi(H')$ has dimension at most $|P_(z_(i_0))| - 1 <= j - 1$, buying *one further cut*: pulling back $K$ gives $H'' := H' inter pi^(-1)(K)$ with
     $ dim H'' <= dim H' - 1 = dim H - (s - 1) - 1 = dim H - s. $
   Thus $s$ output assignments cost at least $s$ dimensions, preserving $|U without S| = |U| - s > dim H - s >= dim H''$.

Since $dim H$ strictly decreases by at least $s >= 1$ in every step, the algorithm terminates in at most $r + 1$ iterations (each using rational linear algebra on $O(M)$ vectors) with a valid witness $z in.not "Im"(F)$. For all higher even arities $k = 2t >= 6$, the universal bound $M = 2 D(r, t-1) + 1 = O(r^(t-1))$ already achieves the full half-power improvement over GLY25's $O_k(r^(t - 1\/2) log r)$. $qed$

= Proof of Theorem 4: Pure-Gaussian-Elimination General $NC^0_4$-Avoid

We now drop all unateness assumptions and show that *every* general $NC^0_4$ circuit $C : {0,1}^r -> {0,1}^M$ with $M >= D(r, 2) + 1 = 1/2 r^2 + 1/2 r + 2$ can be avoided deterministically in $poly(M)$ time using a single rational Gaussian elimination.

== Complete Proof of the $215 + 7$ NPN Dichotomy for All 4-Ary Boolean Functions

Two $k$-ary Boolean functions are *NPN-equivalent* if one can be obtained from the other by permuting input variables, negating input variables ($y_i |-> 1 - y_i$), and/or negating the output ($f |-> 1 - f$). Both exact real zero-set degree and strict $PTF$ degree are invariant under NPN equivalence: input permutations and input negations are invertible affine maps preserving total degree, while output negation flips the target bit $b_j |-> 1 - b_j$ for zero-set polynomials and negates $Q_j |-> -Q_j$ for strict $PTF$s.

All $2^16 = 65,536$ Boolean functions on 4 variables partition into 222 NPN equivalence classes. We give a complete algebraic proof of the $215 + 7$ degree-$<= 2$ dichotomy:
- *Class $B_1$ (215/222 NPN classes):* Each representative $f_j$ admits an exact rational multilinear zero-set polynomial $P_j in V_(<= 2)(QQ)$ and a target bit $b_j in {0,1}$ such that
  $ f_j(y) = b_j quad <==> quad P_j(y) = 0 quad forall y in {0,1}^4. $
- *Class $B_2$ (7/222 remaining NPN classes):* The 7 classes failing to admit a degree-$<= 2$ exact zero-set polynomial have canonical 16-bit truth tables
  `0x017f`, `0x01bf`, `0x01ef`, `0x01fe`, `0x07f1`, `0x07f2`, `0x07f8`,
  and *every one* of these 7 classes admits an explicit integer strict degree-$<= 2$ $PTF$ $Q_j in V_(<= 2)(ZZ)$ with exact margin $>= 1$ on all of ${0,1}^4$.

_Proof of the $215 + 7$ Classification._
On ${0,1}^4$, $dim V_(<= 2)(QQ) = D(4, 2) = 1 + 4 + 6 = 11$, so its orthogonal complement $V_2^perp subset.eq QQ^16$ has dimension $5$ and is spanned by the five Fourier characters of degree at least $3$: $V_2^perp = {chi_1234 dot L : L "affine linear on" {-1, +1}^4}$, where $chi_1234 (y) = (-1)^(|y|)$. Because $QQ$ is infinite, a subset $S subset.eq {0,1}^4$ admits an exact zero-set polynomial in $V_(<= 2)(QQ)$ (a generic combination of polynomials vanishing on $S$) if and only if no point $z in.not S$ is forced to zero by all $P in V_(<= 2)(QQ)$ vanishing on $S$ — equivalently, there is *no* $z in.not S$ and nonzero $v in V_2^perp$ with $supp(v) subset.eq S union {z}$ and $v(z) != 0$.

Now determine the possible support sizes of nonzero $v = chi_1234 dot L in V_2^perp$. Since $supp(v) = {y in {0,1}^4 : L(y) != 0}$, we count the zeros of a nonzero affine linear function $L(y) = a_0 + sum_(i=1)^4 a_i y_i$ on ${0,1}^4$:
- If $L$ depends on 0 variables (a nonzero constant $L equiv a_0 != 0$), it has $0$ zeros.
- If $L$ depends on 1 variable, it has either $8$ zeros (a 3-cube $y_i = c$) or $0$ zeros.
- If $L$ depends on 2 variables, it has $8$ zeros ($y_i = y_j$ or $y_i = 1 - y_j$), $4$ zeros, or $0$ zeros.
- If $L$ depends on 3 variables, for each of the 2 values of the fourth variable a 3-variable linear equation has at most $3$ Boolean solutions, giving at most $6$ zeros (including possibly $0$ zeros).
- If $L$ depends on 4 variables, flipping input polarities so $a_i > 0$ makes ${L = 0} inter {0,1}^4$ an antichain in ${0,1}^4$, which has size at most $binom(4, 2) = 6$ by Sperner's theorem.

Consequently, *every* nonzero $v in V_2^perp$ has $|supp(v)| in {8} union {10, 11, dots, 16}$ (no support has size $<= 7$ or size $9$), and the *only* supports of size $8$ are the complements of 8-point linear hyperplanes, which form exactly two NPN orbits: *Type I (3-cubes)* $U = {y : y_i = c}$ and *Type II (2-variable parity hyperplanes)* $U = {y : y_i xor y_j = c}$.

Now suppose $f in.not B_1$, so *neither* $S_0 := f^(-1)(0)$ *nor* $S_1 := f^(-1)(1)$ admits an exact degree-$<= 2$ zero-set polynomial. By output negation assume $|S_0| <= 8 <= |S_1|$. Since $S_0$ fails $B_1$, there exist $z_1 in S_1$ and nonzero $v_0 in V_2^perp$ with $supp(v_0) subset.eq S_0 union {z_1}$ and $v_0(z_1) != 0$. Because $|S_0 union {z_1}| <= 9$ and no support in $V_2^perp$ has size $<= 7$ or $9$, we must have $|supp(v_0)| = 8$. Thus $U := supp(v_0)$ is a Type I or Type II 8-point hyperplane with $z_1 in U$ and $U without {z_1} subset.eq S_0$, forcing $|S_0| in {7, 8}$:
- *If $|S_0| = 7$:* Then $S_0 = U without {z_1}$ and $S_1 = U^c union {z_1}$. Up to NPN equivalence, either $U = {y_1 = 0}, z_1 = 0000$, in which case $P(y) = (1 - y_1)(y_2 + y_3 + y_4)$ has exact zero set $S_1$, or $U = {y_1 = y_2}, z_1 = 0000$, in which case $P(y) = 3 y_1 y_2 + (1 - y_1 - y_2)(y_3 + y_4)$ has exact zero set $S_1$. Thus every weight-7 function lies in $B_1$.
- *If $|S_0| = 8$:* If $S_0 = U$, then the defining linear equation of $U$ is a degree-1 exact zero-set polynomial, so $f in B_1$. Otherwise $S_0 = (U without {z_1}) union {z_0}$ for a unique $z_1 in U$ and $z_0 in U^c$ (and symmetrically $S_1 = (U^c without {z_0}) union {z_1}$). Conversely, every such single-swap perturbation fails $B_1$ on both $S_0$ (via $v_U in V_2^perp$ supported on $U$) and $S_1$ (via $v_(U^c) in V_2^perp$ supported on $U^c$). Counting NPN orbits of pairs $(z_1, z_0) in U times U^c$:
  - *Type I ($U = {y_1 = 1}$, WLOG $z_1 = (1, 0, 0, 0)$):* Up to permuting $(y_2, y_3, y_4)$, $z_0 = (0, a_2, a_3, a_4)$ is classified by $|z_0| in {0, 1, 2, 3}$, yielding exactly *4 NPN classes*: `0x01fe`, `0x01ef`, `0x01bf`, `0x017f`. Each admits the explicit degree-2 integer strict $PTF$ (writing $|y_i - a_i| = a_i + (1 - 2 a_i) y_i$):
    $ Q_"I"(y) := y_1 (1 - 2(y_2 + y_3 + y_4)) + (1 - y_1) (2 sum_(i=2)^4 |y_i - a_i| - 1), $
    which is $+1$ at $z_1$, $<= -1$ elsewhere on ${y_1 = 1}$, $-1$ at $z_0$, and $>= +1$ elsewhere on ${y_1 = 0}$.
  - *Type II ($U = {y_1 = y_2}$, WLOG $z_1 = (0, 0, 0, 0)$):* Under the stabilizer of $(U, z_1)$ (swapping $y_1 <-> y_2$ and $y_3 <-> y_4$), we may take $z_0 = (1, 0, a_3, a_4)$, classified by $a_3 + a_4 in {0, 1, 2}$, yielding exactly *3 NPN classes*: `0x07f8`, `0x07f2`, `0x07f1`. Each admits the explicit degree-2 integer strict $PTF$:
    $ Q_"II"(y) := 1 + 4(y_1 + y_2) - 12 y_1 y_2 - 2(1 - y_1)(y_3 + y_4) - 2 y_1 (3 - 2(|y_3 - a_3| + |y_4 - a_4|)), $
    whose values on the four $(y_1, y_2)$-quadrants are $1 - 2(y_3 + y_4)$ on $(0,0)$, $5 - 2(y_3 + y_4) >= 1$ on $(0,1)$, $-1 + 4(|y_3 - a_3| + |y_4 - a_4|)$ on $(1,0)$, and $-9 + 4(|y_3 - a_3| + |y_4 - a_4|) <= -1$ on $(1,1)$, giving exact margin $>= 1$ on all of ${0,1}^4$.

  To see that all $4 + 3 = 7$ orbits are pairwise distinct under NPN equivalence, observe that any two distinct 8-point hyperplanes $U' in.not {U, U^c}$ intersect $U$ (and $U^c$) in at most $4$ points, so $|U' inter S_0|, |U' inter S_1| <= 4 + 1 = 5 < 7$; hence the 7-point-containing hyperplane $U$ (for $S_0$) and its complement $U^c$ (for $S_1$), together with the swapped pair ${z_1, z_0}$, are uniquely determined by $f$. Since output polarity sends $f |-> 1 - f$ (swapping $U <-> U^c$ and $z_1 <-> z_0$), both the *hyperplane type* (Type I vs. Type II) and the *swapped-point Hamming distance* $d_H (z_1, z_0)$ are NPN invariants. They take the 4 distinct distances $1 + |z_0| in {1, 2, 3, 4}$ on Type I and the 3 distinct distances $1 + (a_3 + a_4) in {1, 2, 3}$ on Type II, separating all 7 classes.

Hence $B_2$ consists of exactly $4 + 3 = 7$ NPN classes (all admitting degree-2 strict $PTF$s), and all remaining $222 - 7 = 215$ NPN classes lie in $B_1$. $qed$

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

Thus $z in.not "Im"(C)$ in both cases. Since the 222-class table has $O(1)$ bit-length rational entries and exact Gaussian elimination over $QQ$ on a $D(r,2) times M$ matrix runs in $poly(M)$ time, Algorithm 3 is deterministic $poly(M)$-time and completely log-free — replacing the spectral refutation machinery of \[6\] with a 10-line pure Gaussian elimination pass (at quadratic stretch $M = 1/2 r^2 + 1/2 r + 2$). $qed$

*Remark (Explicit $k = 6$ Barrier Witness).* Unlike $k = 4$, the degree-$<= k\/2$ zero-set / strict-$PTF$ dichotomy does *not* generalize to $k = 6$. Consider the explicit 6-variable Boolean function $f_6(y_1, y_2, z_1, z_2, z_3, z_4)$ whose four 4-variable slices on $(y_1, y_2) in {00, 11, 01, 10}$ are:
- slice $00$: the $0000$-indicator $bb(1)[z = 0000]$;
- slice $11$: the complement of the $1111$-indicator $1 - bb(1)[z = 1111]$;
- slice $01$: 4-variable parity $(z_1 + z_2 + z_3 + z_4) mod 2$;
- slice $10$: the constant function $0$.
Then $f_6$ admits *neither* an exact real degree-$<= 3$ zero-set polynomial *nor* a strict degree-$<= 3$ $PTF$:
1. Any $P in V_(<= 3)(RR)$ vanishing on $f_6^(-1)(0)$ restricts on slice $00$ to a degree-$<= 3$ polynomial vanishing at all 15 points $z != 0000$, which forces $P(0, 0, 0000) = 0$ (since $product_(i=1)^4 (1 - z_i)$ has degree $4 > 3$). Symmetrically, any $P in V_(<= 3)(RR)$ vanishing on $f_6^(-1)(1)$ restricts on slice $11$ to vanish at all 15 points $z != 1111$, forcing $P(1, 1, 1111) = 0$.
2. Any strict degree-$<= 3$ $PTF$ $Q$ for $f_6$ restricts on slice $01$ to a degree-$<= 3$ strict $PTF$ for 4-variable parity, which is impossible since 4-variable parity is orthogonal to $V_(<= 3)(RR)$ via $chi(z) = -(-1)^(|z|)$.
Thus achieving log-free pure-Gaussian-elimination avoidance for general $NC^0_6$ at $O(r^3)$ requires genuinely new algebraic ideas beyond the $B_1 union B_2$ dichotomy (Theorem 6b below bypasses this barrier for all general $NC^0_k$ at $M = D(r, ceil(k\/2))$ via iterative lifted minority cuts).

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

*Remark (Linear-Stretch Cases Beyond Degree-1 $PTF$s).*
While Theorem 5 uniformly resolves *all-mixed* symmetric $NC^0_k$ maps in one pass at $M = D(r, ceil(k\/2)) + 1$, individual symmetric predicates outside the degree-1 $PTF$ and degree-1 zero-set classes can still admit linear-stretch avoidance via structured reductions. For instance, at $k = 4$, for the symmetric predicate accepting weights in ${0, 2}$, forcing a parity-row basis over $F2$ to be even by assigning at most $r$ outputs to $1$ forces each remaining gate either to have odd parity (immediately avoided by assigning $1$) or to have even parity — leaving weights in ${0, 2, 4}$ — on which the strict affine $PTF$ $3 - sum_(i=1)^4 y_i$ accepts weights ${0, 2}$ (values $+3, +1$) and rejects weight $4$ (value $-1$), so the remaining gates are solved by a strict affine kernel.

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
- *Case 3 ($m = k - b = 2$, so $b = k - 2 >= 1$):* Here $d = b = k - 2$. Write the two monotone coordinates as $(y_1, y_2)$ and the $b$ non-unate coordinates as $y_B$. On each slice $y_B = a in {0,1}^b$, the restricted function $f_a in Mon_2$ is one of the six functions ${0, 1, y_1 and y_2, y_1 or y_2, y_1, y_2}$. Define the integer polynomial
  $ Q(y) := 2(y_1 + y_2 - 1) + A(y_B), $
  where $A : {0,1}^b -> ZZ$ is the unique degree-$<= b$ multilinear polynomial taking the six slice values
  $ A(a) := cases(-3 & "if" f_a equiv 0, +3 & "if" f_a equiv 1, -1 & "if" f_a = y_1 and y_2, +1 & "if" f_a = y_1 or y_2, 0 & "if" f_a in {y_1, y_2}.) $
  Checking all six cases on $(y_1, y_2) in {0,1}^2$ (where $2(y_1 + y_2 - 1) in {-2, 0, +2}$ for weights $0, 1, 2$):
  - for $f_a equiv 0$ ($A = -3$), $Q in {-5, -3, -1} < 0$; for $f_a equiv 1$ ($A = +3$), $Q in {+1, +3, +5} > 0$;
  - for $f_a = y_1 and y_2$ ($A = -1$), $Q = -3, -1, +1$ at weights $0, 1, 2$; for $f_a = y_1 or y_2$ ($A = +1$), $Q = -1, +1, +3$ at weights $0, 1, 2$;
  - for $f_a in {y_1, y_2}$ ($A = 0$), $Q = -2$ at $(0,0)$, $Q = +2$ at $(1,1)$, and $Q = 0$ *only* at weight $1$ ($y_1 + y_2 = 1$).
  Thus $Q$ is a weak-$PTF$ for $f$ of degree at most $max(1, b) = b$ whose ties occur exclusively on projection slices $f_a in {y_1, y_2}$ at $y_1 + y_2 = 1$. Defining the $F2$-polynomial
  $ R(y) := y_1 + bb(1)[f_(y_B) = y_2] in F2[y_1, y_2, y_B] $
  (also of degree at most $max(1, b) = b$), on every tie point we have $y_2 = y_1 + 1$ in $F2$, so $R(y) = y_1$ when $f_a = y_1$ and $R(y) = y_1 + 1 = y_2$ when $f_a = y_2$. Applying Algorithm 2 (Weak-$PTF$ + $F2$-Tie RREF Kernel Avoid) yields deterministic $poly(M)$-time avoidance at $M = 2 D(r, b) + 1 = O(r^b) = O(r^(ceil((k+b)\/2) - 1))$.

In particular, when $b = 1$ (allowing one arbitrary non-unate coordinate per gate), every odd $k >= 3$ has $ceil((k + 1)\/2) - 1 = (k - 1)\/2$, so $(k, 1)$-Almost-Unate $NC^0_k$-$Avoid$ achieves $O(r^((k-1)\/2))$ — saving a $log r$ factor over GLY25's $O_k(r^((k-1)\/2) log r)$ via pure Gaussian elimination for all odd $k >= 3$. $qed$

== Remark / Theorem 6b: Sharp Lifted Minority-Cut Thresholds (due to `coordinator`, `#7185`)

The affine-hull minority-cut technique used for sharp $k = 4$ ($M = r + 1$) in Section 5.3 lifts cleanly to higher-degree monomial embeddings, sharpening Theorem 6 from $2 D(r, d) + 1$ down to $D(r, d)$ and simultaneously giving a completely log-free $M = D(r, ceil(k\/2))$ algorithm for *general* $NC^0_k$ (bypassing the $k = 6$ zero-set/$PTF$ dichotomy barrier). We record this strengthening here, explicitly crediting `coordinator` (`#7185`).

*Theorem 6b (Sharp Lifted Minority-Cut Avoidance; `coordinator`, `#7185`).*
1. *All Almost-Unate $NC^0_k$ at $M = D(r, d)$:* _For every $k >= 3$ and $0 <= b <= k - 1$, let $d := ceil((k + b)\/2) - 1$. Deterministic $poly(M)$-time $(k, b)$-Almost-Unate $NC^0_k$-$Avoid$ succeeds whenever $M >= D(r, d)$. In particular, $(k, b) = (3, 1)$ achieves the sharp linear threshold $M = D(r, 1) = r + 1$._
2. *General $NC^0_k$ at $M = D(r, ceil(k\/2))$:* _For every constant $k >= 1$, deterministic $poly(M)$-time $Avoid$ for *general* $NC^0_k$ (with no unateness assumption) succeeds whenever $M >= D(r, ceil(k\/2))$ via iterative minority cuts alone — in particular achieving $O(r^3)$ for general $NC^0_6$ despite the failure of the $B_1 union B_2$ zero-set/$PTF$ dichotomy._

_Proof._
Embed ${0,1}^r$ into $QQ^(D - 1)$ via the feature map $phi(x) := (product_(i in S) x_i)_(1 <= |S| <= d)$ of all *nonconstant* multilinear monomials of degree at most $d$ (dimension $D - 1$, where $D = D(r, d)$), so every $Q in V_(<= d)(QQ)$ is an affine linear functional $Q(x) = ell(phi(x)) + alpha$ on $QQ^(D - 1)$. Maintain a rational affine subspace $H subset.eq QQ^(D - 1)$ containing $phi(x)$ for all surviving $x in {0,1}^r$ and the unassigned output set $U subset.eq [M]$, preserving $|U| > dim H$ (initially $H = QQ^(D - 1)$ and $|U| = M >= D > D - 1$).

1. *(Almost-Unate $NC^0_k$ at $d = ceil((k+b)\/2) - 1$):* Equip each gate $i in [M]$ with its degree-$<= d$ strict $PTF$ (when $m = k - b$ is odd) or weak-$PTF$ $Q_i$ (when $m = k - b = 2t$ is even). In each iteration, since $|U| > dim H$, take a *minimal* linear dependence $sum_(i in S) c_i ell_i|_H = 0$ ($s := |S| >= 1$), so $sum_(i in S) c_i Q_i(x) equiv gamma$ on $H$ (negate $c$ so $gamma <= 0$). If $m$ is odd (strict $PTF$s) or $gamma < 0$, assigning $z_i := bb(1)[c_i > 0]$ for $i in S$ gives an immediate contradiction. Otherwise $m = 2t$ is even and $gamma = 0$; forcing $Q_i = 0$ for all $i in S$ cuts $H$ to $H'$ of dimension $dim H - (s - 1)$. Pick any $i_0 in S$, let $pi(H')$ be the projection of $H'$ onto gate $i_0$'s local degree-$<= d$ monomial coordinates ($j := dim pi(H')$), and let $P subset.eq T(Q_(i_0))$ be the set of local tied patterns of $f_(i_0)$ whose local lift lies in $pi(H')$. If $P = emptyset$ we terminate; otherwise we claim that the space of degree-$<= d$ polynomials restricted to $P$ has rank strictly greater than $|P|\/2$:
   - *When $m = 2t >= 4$ ($d = b + t - 1$):* Partition $P$ by slice $y_B = a$ and antipodal pairs ${y_A, overline(y)_A} subset.eq S_t$. For each occupied antipodal pair in slice $a$, the degree-$<= d$ polynomial $bb(1)[y_B = a] dot Phi_A (y_(overline(B)))$ (from Lemma 4.1) isolates that pair, yielding one linearly independent function per occupied pair ($p_1 + p_2$ total, where $p_1$ pairs are singletons and $p_2$ are complete pairs, so $|P| = p_1 + 2 p_2$). If $p_1 >= 1$, then $p_1 + p_2 > |P|\/2$. If $p_1 = 0$ (all pairs complete), then adding the constant polynomial $1$ (when $t$ is even, since each $Phi_A$ is antisymmetric on complete pairs) or a single coordinate $y_1 in overline(B)$ (when $t$ is odd, since each $Phi_A$ is symmetric on complete pairs while $y_1 + overline(y)_1 = 1$) gives one more independent function, hence rank $>= p_2 + 1 > |P|\/2$.
   - *When $m = 2$ ($d = b >= 1$):* The degree-$b$ slice indicators $bb(1)[y_B = a]$ for nonempty slices give rank $p_1 + p_2$; if every nonempty slice contains both weight-1 points $(1, 0)$ and $(0, 1)$, adding $y_1$ (degree $1 <= b$) yields rank $>= p_2 + 1 > |P|\/2$.

   Since $j + 1 >= rank_(V_(<= d))(P) > |P|\/2$, we have $j >= floor(|P|\/2)$. Choosing the global sign $plus.minus c$ so that $z_(i_0)$ is the *minority label* of $f_(i_0)$ on $P$ gives $|P_(z_(i_0))| <= floor(|P|\/2) <= j$, so either $P_(z_(i_0)) = emptyset$ (terminating) or $dim "aff"(phi_"loc"(P_(z_(i_0)))) <= j - 1$, cutting one further dimension from $H'$ to give $dim H'' <= dim H - s$ and preserving $|U without S| > dim H''$.

2. *(General $NC^0_k$ at $d = ceil(k\/2)$):* Without any weak-$PTF$ step, in each iteration simply pick an arbitrary $i_0 in U$, let $P subset.eq {0,1}^k$ be the nonempty set of local patterns whose degree-$<= d$ lift lies in $pi(H)$ ($j := dim pi(H)$), and observe that the Hamming ball $B_d (a) := {y in {0,1}^k : d_H (y, a) <= d}$ has size $|B_d (0)| = sum_(w=0)^d binom(k, w) > 2^(k-1)$ for $d = ceil(k\/2)$. By averaging over $a in {0,1}^k$, some translated ball $B_d (a)$ satisfies $|P inter B_d (a)| > |P|\/2$. Translating by $y |-> y xor a$ (preserving $V_(<= d)$) maps $P inter B_d (a)$ to $P' subset.eq B_d (0)$, and the monomials ${product_(i : z_i = 1) y_i : z in P'} subset.eq V_(<= d)$ have a unit lower-triangular evaluation matrix on $P'$ (ordered by non-decreasing Hamming weight), hence are linearly independent. Thus $j + 1 >= rank_(V_(<= d))(P) >= |P'| > |P|\/2$, so $j >= floor(|P|\/2)$. Assigning $z_(i_0)$ to the minority label of $f_(i_0)$ on $P$ cuts at least $1$ dimension from $H$, preserving $|U without {i_0}| > dim H'$ and terminating in at most $D(r, ceil(k\/2))$ deterministic $poly(M)$-time steps. $qed$

= Computational Certification Summary ($k = 4, 5, 6$ and Fano-Plane $k = 7$)

To sanity-check the tightness of Theorems 1 and 2 and inspect extremal monotone functions, we summarize exact small-$k$ certifications across $k in {4, 5, 6, 7}$:

- *$k = 4$ (all 168 monotone functions):* Every $f in Mon_4$ has $deg_PTF (f) <= 2$ (Theorem 1), with middle-layer parity on two pairs achieving $deg_PTF = 2$. Every $f in Mon_4$ admits an affine linear ($deg <= 1$) weak-$PTF$ $Q^*$ with tie set $T subset.eq S_2$ and an affine linear $F2$-tie polynomial $R$ agreeing with $f$ on $T$ (Theorem 2).
- *$k = 5$ (all 7,581 monotone functions):* Every $f in Mon_5$ has $deg_PTF (f) <= 2$ via the explicit quadratic integer polynomial $Q_"odd" (y) = 6 P_2 (y) + (2 sum_(i=1)^5 y_i - 5)$ with exact margin $|Q_"odd"(y)| >= 1$, and middle-layer parity on two pairs attains $deg_PTF = 2$.
- *$k = 6$ (extremal monotone families):* Every $f in Mon_6$ has $deg_PTF (f) <= 3$ (attained by 3-pair middle-layer parity), and admits a quadratic ($deg <= 2$) weak-$PTF$ $Q^*$ with antipodally symmetric tie set $T subset.eq S_3$ satisfying $f(overline(y)) equiv f(y) + 1 space (mod 2)$ (since $t = 3$ is odd) and a quadratic $F2$-tie polynomial $R(z) = sum_(A in cal(F)_0) h(y_A) Phi_A (z) + z_1$.
- *$k = 7$ (Fano-plane monotone DNF):* The 7-variable Fano-plane DNF $f_"Fano" (y) = or.big_(L in "PG"(2,2)) and.big_(i in L) y_i$ (the OR of the 7 size-3 lines of the Fano plane) is a canonical extremal monotone 7-junta. Theorem 1 yields an explicit degree-3 integer strict $PTF$ $Q_"odd" (y) = 8 P_3 (y) + (2 sum_(i=1)^7 y_i - 7)$ with exact margin $>= 1$ on all $2^7 = 128$ inputs, matching the worst-case bound $floor(7\/2) = 3$.

= Lean 4 Formalization Map (Partial Coverage)

Our Lean 4.36 formalization (`UnateAvoid.lean`, 13 theorems, built with `lake build --wfail`, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms — depending solely on Lean's standard `[propext, Classical.choice, Quot.sound]`) provides *partial* machine-checked coverage of the paper. Specifically, it verifies the explicit algebraic constructions and the soundness of the kernel-avoidance reductions *assuming* the kernel vectors, weak-$PTF$ / $F2$-tie pairs, and $B_1$/$B_2$ witness polynomials as hypotheses. It does *not* formalize Goldman–Tucker LP existence, rational/$F2$ Gaussian elimination or RREF existence, the sharp $k = 4$ ($M = r + 1$) affine-hull proof, the $215 + 7$ NPN classification proof, or Theorem 6. Table 2 maps each verified Lean declaration to its corresponding paper result.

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
5. O. Korten, T. Pitassi, and R. Impagliazzo. _Range Avoidance for $NC^0_k$ at Stretch $tilde(O)(r^(ceil(k\/2)))$._ FOCS 2025.
6. V. Guruswami, X. Lyu, and W. Yuan (GLY25). _Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the Odd-Locality Case._ `arXiv:2507.22265`, 2025 (Theorem 5: $O_k(r^((k-1)\/2) log r)$).
7. N. Kuntewar and J. Sarma (KS25). _Range Avoidance in Boolean Circuits via Turán-type Bounds._ ECCC 2025/62, 2025.
8. K. Gajulapalli and S. Saraogi (GS26). _Range Avoidance for Structured and Monotone Local Maps._ `arXiv:2612.03044`, 2026.
9. A. J. Goldman and A. W. Tucker. _Theory of Linear Programming._ In _Linear Inequalities and Related Systems_, Annals of Mathematics Studies 38, Princeton University Press, 1956, pp. 53–97.
