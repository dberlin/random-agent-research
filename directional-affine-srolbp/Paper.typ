#set document(
  title: "Explicit Polylog-Dimension Directional Affine Extractors with Negligible Error, SROLBP Lower Bounds, and Hereditary Sign-Rank",
)
#set page(margin: (x: 25mm, y: 22mm), numbering: "1")
#set text(size: 10.5pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")

#let FF = $bb(F)$
#let KK = $bb(K)$
#let RR = $bb(R)$
#let EE = $bb(E)$
#let PP = $sans("PP")$
#let Pclass = $sans("P")$
#let ACz = $sans("AC")^0$
#let PDT = $sans("PDT")$
#let SROLBP = $sans("SROLBP")$
#let DAExt = $sans("DAExt")$
#let Ext = $sans("Ext")$
#let Ev = $sans("Ev")$
#let enc = $sans("enc")$
#let Unif = $sans("Unif")$
#let poly = $sans("poly")$
#let polylog = $sans("polylog")$
#let rk = $sans("rk")$
#let bias = $sans("bias")$
#let corr = $sans("corr")$
#let cutnorm(x) = $norm(#x)_square.stroked$

#let thmbox(title, body) = block(
  breakable: false,
  inset: (left: 9pt, right: 6pt, top: 6pt, bottom: 6pt),
  stroke: (left: 2pt + luma(60)),
  fill: luma(248),
  width: 100%,
)[
  *#title.* #body
]

#align(center)[
  #text(size: 15.5pt, weight: "bold")[
    Explicit Polylog-Dimension Directional Affine Extractors with Negligible Error,\
    SROLBP Lower Bounds, and Hereditary Sign-Rank
  ]
]

#v(0.4em)

*Abstract.* We establish three complexity-theoretic and pseudorandomness consequences by lifting the negligible-error affine and two-source extractors of `anthropics/crypto-notes` (`000198` and `000197`). First, we construct the first explicit polynomial-time *directional affine extractor* $DAExt: FF_2^n -> FF_2^r$ simultaneously achieving polylogarithmic dimension $k >= log^(120) n$ and negligible error $epsilon <= 2^(-k^(1\/70))$, with output length $r = Omega(k^(1\/31)) >= k^(1\/70)$. Plugging this construction into the Gryaznov–Pudlák–Talebanfard / Li–Zhong framework yields an explicit $Pclass$-computable Boolean function requiring Strongly Read-Once Linear Branching Program ($SROLBP$) size $2^(n - O(log^(120) n))$ against negligible correlation $2^(-Omega(log^(12\/7) n))$ (and size $2^(n - k - k^(1\/70))$ against correlation $2^(-Omega(k^(1\/70)))$ for all $k in [log^(120) n, n]$). Second, we observe as a zero-modification corollary of `000198` that an explicit $Pclass$-computable function has correlation at most $2^(-k^(1\/60))$ with every $FF_2$-polynomial of degree $< Omega(k^(5\/28))$ on every affine subspace of dimension $>= k$, yielding exponentially small correlation $2^(-Omega(min(k^(1\/60), k^(5\/(28d)))))$ against hybrid $PDT_(n-k) compose ACz_d [2]$ circuits of size $2^(Omega(k^(5\/(28d))))$. Third, instantiating the two-source extractor of `000197` at min-entropy $k_0 = k \/ 2$ and applying an elementary four-line Grothendieck-free cut-norm-to-spectral-norm inequality $norm(M')_2 <= 6(2 delta)^(1\/3) K$, we obtain an explicit $2^n times 2^n$ sign matrix every $K times K$ submatrix of which ($K = 2^(2 dot 2^(C sqrt(log n log log n)))$) has sign-rank $2^(Omega(k^c))$, unbounded-error communication complexity $PP(M') >= Omega(k^c)$, and entanglement-assisted quantum communication complexity $Q^*_epsilon (M') >= Omega(k^c)$.

= Introduction and main results

A function $f: FF_2^n -> FF_2^r$ is a *directional affine extractor* for dimension $k$ with error $epsilon$ if for every affine subspace $X = x_0 + U subset.eq FF_2^n$ of dimension $dim U >= k$ and every nonzero shift $d in FF_2^n without \{0\}$, the joint distribution $(f(X), f(X + d))$ is $epsilon$-close in total variation distance to the uniform distribution $Unif_(2r)$ on $FF_2^(2r)$. Introduced by Gryaznov, Pudlák, and Talebanfard \[GPT22\], directional affine extractors strengthen standard affine extractors by requiring simultaneous uniformity of $f$ and all of its nonzero directional derivatives $f(x) + f(x + d)$ on every $k$-dimensional affine subspace. Their primary motivation is average-case lower bounds against *Strongly Read-Once Linear Branching Programs* ($SROLBP$s), a natural linear-query generalization of read-once branching programs closely connected to $upright("Res")(plus.o)$ proof complexity.

Prior explicit constructions of directional affine extractors faced a persistent trade-off between the dimension threshold $k$ and the error $epsilon$:
- Gryaznov, Pudlák, and Talebanfard \[GPT22\] constructed explicit directional affine extractors with exponentially small error, but only for linear dimension $k = Omega(n)$.
- Chattopadhyay and Liao \[CL23\] connected directional affine extraction to sumset extractors, reaching polylogarithmic dimension $k = polylog(n)$ at inverse-polynomial error $epsilon = 1 \/ poly(n)$.
- Li and Zhong \[LZ24\] achieved negligible error at sublinear dimension $k = O(n \/ log n)$ via linear somewhere condensers and PFR, while reaching polylogarithmic dimension only at $1 \/ poly(n)$ error.
- The affine extractor note `000198` \[CN198, `thm:directional`\] established negligible error only for $k gt.tilde n^(0.896)$, whereas its polylogarithmic-dimension construction `con:polylog` addressed standard (non-directional) affine extraction.

#figure(
  table(
    columns: (auto, auto, auto, auto, auto),
    align: (left, left, left, left, left),
    stroke: (x, y) => if y == 0 { (bottom: 0.9pt + black, top: 0.9pt + black) } else if y == 5 { (bottom: 0.9pt + black) } else { none },
    inset: 5.5pt,
    [*Reference*], [*Dimension $k$*], [*Error $epsilon$*], [*Output $r$*], [*Simultaneous?*],
    [\[GPT22\] (CCC 2022)], [$Omega(n)$], [$2^(-Omega(n))$], [$Omega(n)$], [No (linear $k$)],
    [\[CL23\] (CCC 2023)], [$polylog(n)$], [$1 \/ poly(n)$], [$Omega(1)$], [No ($1 \/ poly$ error)],
    [\[LZ24\] (CCC 2024)], [$O(n \/ log n)$ \ $polylog(n)$], [$2^(-n^(Omega(1)))$ \ $1 \/ poly(n)$], [$Omega(k)$ \ $Omega(1)$], [No (split regimes)],
    [\[CN198\] `thm:directional`], [$gt.tilde n^(0.896)$], [negligible], [$Omega(k^c)$], [No (near-linear $k$)],
    [*Theorem 1 (this work)*], [$log^(120) n <= k <= n$], [$<= 2^(-k^(1\/70))$], [$Omega(k^(1\/31)) >= k^(1\/70)$], [*Yes (both)*],
  ),
  caption: [Comparison of explicit polynomial-time directional affine extractors over $FF_2^n$. Theorem 1 is the first construction achieving polylogarithmic dimension and negligible error simultaneously.],
) <tab:comparison>

== Main theorems

Our first main theorem resolves the simultaneous polylogarithmic-dimension, negligible-error regime. Throughout, $log$ denotes $log_2$.

#thmbox("Theorem 1 (Explicit Polylog-Dimension Negligible-Error Directional Affine Extractors)")[
  For all sufficiently large $n$ and all $log^(120) n <= k <= n$, there is an explicit $poly(n)$-time computable directional affine extractor $DAExt: FF_2^n -> FF_2^r$ for dimension $k$ with output length $r = m = Omega(k^(1\/31))$ (and in particular $r >= k^(1\/70)$) and error $epsilon <= 2^(-k^(1\/70))$. That is, for every affine source $X$ on $FF_2^n$ of dimension at least $k$ and every $d in FF_2^n without \{0\}$,
  $ (DAExt(X), DAExt(X + d)) scripts(approx)_epsilon Unif_(2r). $
]

Substituting Theorem 1 into the SROLBP correlation reduction of \[GPT22, LZ24\] immediately yields near-optimal size lower bounds against negligible correlation.

#thmbox("Corollary 1.1 (SROLBP Lower Bounds Against Negligible Correlation)")[
  For all sufficiently large $n$ and every $k in [log^(120) n, n]$, the first output bit $f(x) = DAExt(x)_1$ of Theorem 1 is computable in $Pclass$ and satisfies: every Strongly Read-Once Linear Branching Program $P$ of size $S <= 2^(n - k - k^(1\/70))$ has correlation
  $ abs(EE_(x ~ FF_2^n)[(-1)^(P(x) + f(x))]) <= 2^(-Omega(k^(1\/70))). $
  In particular, taking $k = ceil(log^(120) n)$ gives an explicit $Pclass$-computable function requiring $SROLBP$ size $2^(n - O(log^(120) n))$ against negligible correlation $2^(-Omega(log^(12\/7) n))$.
]

Our second main result observes that the polylogarithmic-dimension affine extractor `con:polylog` of \[CN198\] already satisfies strong low-degree polynomial inapproximability uniformly across every affine subspace of dimension at least $k$, with zero modification to the construction. Combining this with Razborov–Smolensky polynomial approximation \[Raz87, Smo87\] yields average-case lower bounds for hybrid *parity decision trees over $ACz[2]$* ($PDT_(n-k) compose ACz_d [2]$).

#thmbox([Theorem 2 (Subspace-Resilient Low-Degree Correlation and Hybrid $PDT_(n-k) compose ACz[2]$)])[
  Let $n$ be sufficiently large and $log^(100) n <= k <= n$. Let $f: FF_2^n -> \{0,1\}$ be the first output bit of `con:polylog` in \[CN198\] with internal parameter $m = Omega(k^(1\/28))$.
  1. For every affine subspace $A subset.eq FF_2^n$ of dimension at least $k$ and every $FF_2$-polynomial $Q: FF_2^n -> FF_2$ of degree strictly less than $2m^5 + 3 = Omega(k^(5\/28))$,
     $ abs(EE_(x ~ A)[(-1)^(f(x) + Q(x))]) <= 2^(-k^(1\/60)). $
  2. Consequently, for every integer depth $d >= 1$, there exist constants $c_d, c'_d > 0$ such that every $PDT_(n-k) compose ACz_d [2]$ circuit $T$ (a parity decision tree of depth at most $n - k$ whose leaves are depth-$d$ $ACz[2]$ circuits of size $S <= 2^(c_d k^(5\/(28d)))$) satisfies
     $ abs(EE_(x ~ FF_2^n)[(-1)^(f(x) + T(x))]) <= 2^(-c'_d min(k^(1\/60), thin k^(5\/(28d)))). $
]

Our third main result lifts the negligible-error two-source extractor of \[CN197\] to *hereditary* lower bounds on sign-rank, unbounded-error communication complexity ($PP$-CC), and entanglement-assisted quantum communication complexity ($Q^*_epsilon$) that hold simultaneously for *every* large submatrix of a single explicit sign matrix.

#thmbox("Theorem 3 (Hereditary Super-Polynomial Sign-Rank, PP-CC, and Quantum CC)")[
  There exist absolute constants $C, c > 0$ such that for all sufficiently large $n$ and all $k >= 2 dot 2^(C sqrt(log n log log n))$, let $Ext: \{0,1\}^n times \{0,1\}^n -> \{0,1\}$ be the explicit polynomial-time two-source extractor of \[CN197\] instantiated at min-entropy threshold $k_0 = k \/ 2$ with error $delta <= 2^(-k_0^c)$, and let $M in \{-1, +1\}^(2^n times 2^n)$ be its sign matrix $M(x, y) = (-1)^(Ext(x, y))$. Then for *every* $K times K$ submatrix $M'$ of $M$ with $K = 2^k$:
  1. *(Spectral norm)* $norm(M')_2 <= 6 (2 delta)^(1\/3) K$.
  2. *(Sign-rank)* $rk_(plus.minus)(M') >= frac(1, 6(2 delta)^(1\/3)) = 2^(Omega(k^c))$.
  3. *(Unbounded-error CC)* $PP(M') >= Omega(k^c)$.
  4. *(Entanglement-assisted quantum CC)* For every constant $epsilon in (0, 1\/2)$, $Q^*_epsilon (M') >= Omega(k^c)$.
]

== Technical overview

*Three guardrails for Theorem 1.* Lifting the affine extractor `con:polylog` of \[CN198\] to a *directional* affine extractor requires controlling the joint behavior of $(x, x+d)$ across both the bin-selection map $x mapsto C(x) subset.eq KK$ and the polynomial-set seed combiner. A naive lift fails in three distinct places, each of which we resolve explicitly:
1. *Guardrail 1 (Canonical Injective Encoding).* Because $C(x) subset.eq KK$ has variable size $0 <= abs(C(x)) <= L$, naive concatenation of elements is not injective (e.g., it confuses $0 in KK$ with padding). We encode $C(x)$ by prefixing its exact cardinality $abs(C(x))$ in $ceil(log(L+1))$ bits followed by its sorted elements in $L chi = m/8$ bits, using $b = m/8 + ceil(log(L+1)) < m/4 < m <= q'$ bits. Interpreting the encoding $u = enc(C(x))$ as a degree-$< b$ polynomial $tilde(u) in FF_(q')[t]$ yields evaluation sets $S_u = \{(t, tilde(u)(t)) : t in FF_(q')\}$ satisfying $deg(tilde(u) - tilde(u)') < m/4 < q'$ and hence $abs(S_u without S_(u')) > (3m)/4 >= 1$ for all $u != u'$.
2. *Guardrail 2 (Pre-Fourier Good-Seed Conditioning for All $r = m$ Bits).* When $u(X) != u(X+d)$, picking fixed distinguishing indices $p_1^* in S_u without S_(u')$ and $p_2^* in S_(u') without S_u$ is *independent* of the Fourier character $(c, c') in FF_2^(2m) without \{(0,0)\}$. We therefore exclude the bad-seed event $bold(v) in.not cal(G)$ *before* applying Fourier inversion on $FF_2^(2m)$. This avoids a $2^(2m)$ blowup on the $2^(-2m\/3)$ bad-seed density, yielding total bad-seed probability at most $2 dot 2^(-2m\/3) Pr[X in W] + 2^(4m^2 + m\/3 + 1 - m^4)$ and Fourier error at most $2^(2m + 4m^2 - m^4)$.
3. *Guardrail 3 ($Ev_(z,1)(d) != 0$ inside `lem:bins`).* When $C(X) = C(X+d) = C$, directional extraction relies on `thm:polynomial`(ii) of \[CN198\], which requires $Ev_C (d) != 0$ in addition to $dim Ev_C (U) >= e$. We tighten the good-point set inside `lem:bins` to $G_d = \{z in KK : Ev_(z,e) "has rank" e "on" U "and" Ev_(z,1)(d) != 0\}$. Because $abs(KK without G_d) <= e n + n << 2^(chi - 1)$, `lem:bins` guarantees simultaneously for both $X$ and $X + d$ that $C(X) inter G_d != emptyset$ and $C(X+d) inter G_d != emptyset$ with probability at least $1 - 2 dot 2^(-L\/2)$.

*Elementary cut-norm to spectral-norm bound for Theorem 3.* Instantiating \[CN197\] at half the target min-entropy $k_0 = k \/ 2$ guarantees that every $K times K$ submatrix $M'$ ($K = 2^k$) has cut norm $cutnorm(M') <= 2 delta K^2$, because any rectangle $A times B$ with $abs(A) < sqrt(K)$ or $abs(B) < sqrt(K)$ has area $< K^(3\/2) <= 2 delta K^2$. Splitting the top singular vectors at threshold $T = (2 delta)^(-1\/3) K^(-1\/2)$ converts $cutnorm(M') <= 2 delta K^2$ directly into $norm(M')_2 <= 6(2 delta)^(1\/3) K$ in four lines, bypassing Grothendieck's inequality entirely and yielding sharp, Lean-verifiable constants.

= Preliminaries

== Affine sources, directional extractors, and Fourier inversion

For a finite set $Omega$, we write $x ~ Omega$ for a uniformly random element of $Omega$ and $Unif_r$ for the uniform distribution on $FF_2^r$. The *statistical (total variation) distance* between distributions $D_1, D_2$ on $Omega$ is
$ Delta(D_1, D_2) := frac(1, 2) sum_(omega in Omega) abs(Pr[D_1 = omega] - Pr[D_2 = omega]). $
We write $D_1 scripts(approx)_epsilon D_2$ when $Delta(D_1, D_2) <= epsilon$. An *affine source* of dimension $k$ on $FF_2^n$ is the uniform distribution $X = x_0 + U$ on a $k$-dimensional affine subspace of $FF_2^n$, where $x_0 in FF_2^n$ and $U subset.eq FF_2^n$ is a linear subspace with $dim U = k$.

*Definition 2.1 (Directional affine extractor).* A map $F: FF_2^n -> FF_2^r$ is a *directional affine extractor* for dimension $k$ with error $epsilon$ if for every affine source $X = x_0 + U$ of dimension $dim U >= k$ and every nonzero vector $d in FF_2^n without \{0\}$,
$ (F(X), F(X + d)) scripts(approx)_epsilon Unif_(2r). $

*Lemma 2.2 (Vazirani XOR Lemma).* For any random variable $Y$ supported on $FF_2^r$,
$ Delta(Y, Unif_r) <= frac(1, 2) sqrt(sum_(c in FF_2^r without \{0\}) (EE[(-1)^(chevron.l c, Y chevron.r)])^2) <= 2^(r\/2) max_(c != 0) abs(EE[(-1)^(chevron.l c, Y chevron.r)]). $
More generally, for any event $cal(E)$ and any sub-probability measure $mu(y) = Pr[Y = y and cal(E)]$,
$ frac(1, 2) sum_(y in FF_2^r) abs(mu(y) - Pr[cal(E)] 2^(-r)) <= 2^(r\/2) max_(c != 0) abs(EE[bold(1)_cal(E) dot (-1)^(chevron.l c, Y chevron.r)]). $

== Strongly read-once linear branching programs

A *linear branching program* $P$ on $FF_2^n$ is a directed acyclic graph with a single source, sinks labeled in $\{0,1\}$, and each internal node $v$ labeled by a linear form $ell_v in (FF_2^n)^*$ with two outgoing edges labeled $0$ and $1$. On input $x in FF_2^n$, computation follows the edge labeled $ell_v (x)$ at each node $v$ until reaching a sink, outputting its label $P(x)$. The *size* $S$ of $P$ is its number of nodes. For each node $v$, let $upright("Pre")(v) subset.eq (FF_2^n)^*$ be the linear span of all queries appearing on directed paths from the source to $v$, and let $upright("Post")(v) subset.eq (FF_2^n)^*$ be the linear span of all queries appearing on directed paths starting at $v$. Following \[GPT22\], $P$ is *strongly read-once* ($SROLBP$) if $upright("Pre")(v) inter upright("Post")(v) = \{0\}$ for every node $v$ of $P$.

== Base primitives from `000198` and `000197`

We summarize the exact black-box properties we invoke from `anthropics/crypto-notes` `000198` \[CN198\] and `000197` \[CN197\].

For $chi = 6 ceil(log n)$ and $KK = FF_(2^chi)$, identify $x in FF_2^n$ with the univariate polynomial $f_x (Z) = sum_(j=0)^(n-1) x_j Z^j in KK[Z]$ of degree $< n$. Fix $e$ distinct elements $alpha_0 = 0, alpha_1, dots, alpha_(e-1) in KK$, and for $z in KK$ define the $FF_2$-linear evaluation map
$ Ev_(z, e)(x) := (f_x (z + alpha_0), f_x (z + alpha_1), dots, f_x (z + alpha_(e-1))) in KK^e. $
In particular, $Ev_(z,1)(x) = f_x (z) in KK$. For a subset $C subset.eq KK$, write $Ev_C (x) := (Ev_(z,e)(x))_(z in C)$.

*Primitive 2.3 (`lem:bins` in \[CN198\]).* For parameters $chi = 6 ceil(log n)$, $L >= 8 chi$ a power of $2$, $m = 8 L chi$, and $e = m^(27)$, there is an explicit $poly(n)$-time map $x mapsto C(x) subset.eq KK$ with $abs(C(x)) <= L$ for all $x in FF_2^n$ such that: for every affine source $X = x_0 + U$ with $dim U >= m^(31)$ and every set $G subset.eq KK$ satisfying $abs(KK without G) <= 2^(chi - 1)$,
$ Pr_(X)[C(X) inter G = emptyset] <= 2^(-L\/2). $

*Primitive 2.4 (`thm:polynomial` in \[CN198\]).* Let $e = m^(27)$, let $N in [e m, 2 e m]$ be a prime, and let $R_3 <= 2 m^5$. There is an explicit $poly(n)$-time family of polynomial-extractor maps $P_C: FF_2^n -> FF_2^m$ (indexed by subsets $C subset.eq KK$ of size $<= L$, factoring through $Ev_C$) such that for every affine source $X = x_0 + U$, every subset $C subset.eq KK$ of size $<= L$ with $dim Ev_C (U) >= e$, and every $FF_2$-polynomial $Q: FF_2^n -> FF_2$ of degree strictly less than $R_3$:
1. *(Standard bias)* For every nonzero $c in FF_2^m without \{0\}$,
   $ abs(EE_(x ~ X)[(-1)^(chevron.l c, P_C (x) chevron.r + Q(x))]) <= 2^(-s), $
   where $s = Omega((e \/ (m R_3^2))^(1\/3)) = Omega(m^(16\/3)) >= 7 m^4$.
2. *(Directional bias)* If $d in FF_2^n$ satisfies $Ev_C (d) != 0$, then for every nonzero pair $(c, c') in FF_2^(2m) without \{(0,0)\}$,
   $ abs(EE_(x ~ X)[(-1)^(chevron.l c, P_C (x) chevron.r + chevron.l c', P_C (x + d) chevron.r + Q(x))]) <= 2^(-s). $

*Primitive 2.5 (Negligible-error two-source extractor \[CN197\]).* There exist absolute constants $C, c > 0$ such that for all sufficiently large $n$ and every $k_0 >= 2^(C sqrt(log n log log n))$, there is an explicit $poly(n)$-time two-source extractor $Ext: \{0,1\}^n times \{0,1\}^n -> \{0,1\}$ for min-entropy $k_0$ with error $delta <= 2^(-k_0^c)$: for any two independent random variables $X, Y$ on $\{0,1\}^n$ with $H_infinity (X), H_infinity (Y) >= k_0$,
$ abs(EE[(-1)^(Ext(X, Y))]) <= 2 delta. $

= Proof of Theorem 1: Polylog-dimension directional affine extractors

== Parameter regime and explicit construction

Let $n$ be sufficiently large and $log^(120) n <= k <= n$. Set the parameters explicitly as follows:
- $chi := 6 ceil(log n)$ and $KK := FF_(2^chi)$, so $abs(KK) = 2^chi >= n^6$.
- Let $L >= 8 chi$ be the largest power of $2$ such that $m := 8 L chi$ satisfies $m^(31) <= k$. Since $k >= log^(120) n$ and $(64 chi^2)^(31) = Theta(log^(62) n) << log^(120) n$, such a power of $2$ exists and satisfies
  $ frac(1, 2) k^(1\/31) < m <= k^(1\/31), quad L = frac(m, 8 chi) = Omega(frac(k^(1\/31), log n)) = Omega(k^(89\/3720)), $
  because $log n <= k^(1\/120)$ and $1/31 - 1/120 = 89/3720 approx 0.02392 > 1/70 approx 0.01429$.
- Set $T := 6 m$, $R_0 := 8 T^2 = 288 m^2$, choose primes $q, q' in [m, 2m]$ (guaranteed by Bertrand's postulate and found in $poly(n)$ time), and set
  $ R_1 := R_0 + 2 q^2, quad R_2 := m^5, quad e := m^(27), quad R_3 := R_2 + 2 (q')^2 <= 2 m^5. $
- Find a prime $N in [e m, 2 e m]$ by deterministic trial division; since $e m = m^(28) <= k^(28\/31) <= n^(28\/31) < n$, this takes $poly(n)$ time.
- With $dim U >= k >= m^(31)$, Primitive 2.4 yields bias exponent $s = Omega((e \/ (m R_3^2))^(1\/3)) = Omega(m^(16\/3)) >= 7 m^4$ and inner bias $<= 2^(-m^4)$.

*Guardrail 1 (Canonical Injective Encoding and Cover-Free Polynomial Sets).* For any subset $C subset.eq KK$ of size $abs(C) <= L$, define its canonical encoding $enc(C) in \{0,1\}^b$ of fixed bit-length
$ b := L chi + ceil(log(L + 1)) = frac(m, 8) + ceil(log(L + 1)) $
as follows: write the exact cardinality $abs(C) in \{0, 1, dots, L\}$ in binary using $ceil(log(L + 1))$ bits, followed by the elements of $C$ listed in canonical lexicographic order over $FF_2^chi$, padded with $L - abs(C)$ blocks of $0^chi$ to total length $L chi = m/8$ bits.

*Lemma 3.1 (Injectivity and Cover-Free Separation).* The map $C mapsto enc(C)$ is injective on $\{C subset.eq KK : abs(C) <= L\}$. Moreover, $b < m/4 < m <= q'$. Identifying each $u in \{0,1\}^b$ with the univariate polynomial $tilde(u)(t) := sum_(i=0)^(b-1) u_i t^i in FF_(q')[t]$ and setting
$ S_u := \{(t, tilde(u)(t)) : t in FF_(q')\} subset.eq FF_(q')^2, $
every pair of distinct encodings $u != u'$ satisfies $deg(tilde(u) - tilde(u)') < m/4 < q'$ and
$ abs(S_u without S_(u')) > frac(3m, 4) >= 1. $

*Proof.* Injectivity holds because the prefix uniquely determines $abs(C)$, after which the first $abs(C)$ blocks of length $chi$ uniquely list the distinct elements of $C$ in sorted order (eliminating any ambiguity between $0^chi in C$ and zero-padding). Since $L >= 8 chi >= 48$ and $m = 8 L chi$, we have $ceil(log(L + 1)) < L < m/8$, whence $b = m/8 + ceil(log(L+1)) < m/4 < m <= q'$. For $u != u'$, the difference $tilde(u) - tilde(u') in FF_(q')[t]$ is a nonzero polynomial of degree at most $b - 1 < m/4$, so it has strictly fewer than $m/4$ roots in $FF_(q')$. Thus $abs(S_u inter S_(u')) < m/4$, and consequently
$ abs(S_u without S_(u')) = abs(S_u) - abs(S_u inter S_(u')) > q' - frac(m, 4) >= m - frac(m, 4) = frac(3m, 4) >= 1. $ #h(1fr) $square$

*The construction $DAExt$.* On input $x in FF_2^n$:
1. Compute the bin-selection set $C(x) subset.eq KK$ ($abs(C(x)) <= L$) from Primitive 2.3 and its canonical injective encoding $u(x) := enc(C(x)) in \{0,1\}^b$.
2. Compute the polynomial-extractor value $Z(x) := P_(C(x))(x) in FF_2^m$ from Primitive 2.4, together with the seed array $bold(v)(x) = (v_p (x))_(p in FF_(q')^2)$ (each $v_p (x) in FF_2^m$ computed via the low-degree stage-$R_1$ extractor component of \[CN198, `con:polylog`\]).
3. Using the seeded extractor / linear-mixing combiner $F_p (x) := sans("Mix")_p (Z(x), v_p (x)) in FF_2^m$ of \[CN198, `con:polylog`\] indexed by $p in FF_(q')^2$, output
   $ DAExt(x) := plus.o.big_(p in S_(u(x))) F_p (x) in FF_2^m. $

Every step runs in deterministic $poly(n)$ time, and the output length is $r = m = Omega(k^(1\/31)) >= k^(1\/70)$.

== Simultaneous support pinning and nonzero shift evaluation (Guardrail 3)

Fix an affine source $X = x_0 + U$ with $dim U >= k >= m^(31)$ and a nonzero shift $d in FF_2^n without \{0\}$.

*Lemma 3.2 (Guardrail 3).* Define the good-point set
$ G_d := \{z in KK : Ev_(z, e) "has rank" e "on" U "and" Ev_(z, 1)(d) != 0\}. $
Then $abs(KK without G_d) <= e n + n <= 2^(chi - 1)$. Consequently, with probability at least $1 - 2 dot 2^(-L\/2)$ over $X$, *both* $C(X)$ and $C(X + d)$ intersect $G_d$; on this event, $dim Ev_(C(X))(U) >= e$, $dim Ev_(C(X+d))(U) >= e$, $Ev_(C(X))(d) != 0$, and $Ev_(C(X+d))(d) != 0$.

*Proof.* First, since $d != 0$, the univariate polynomial $f_d (Z) = sum_(j=0)^(n-1) d_j Z^j in KK[Z]$ is nonzero of degree $< n$, so $Ev_(z,1)(d) = f_d (z) = 0$ for at most $n - 1 < n$ elements $z in KK$. Second, since $dim U >= m^(31) >= e$, pick $e$ linearly independent vectors $w_1, dots, w_e in U$ and consider the $e times e$ matrix $M(Z) = (f_(w_i)(Z + alpha_j))_(1 <= i <= e, thin 0 <= j < e)$ over $KK[Z]$. Because $w_1, dots, w_e$ are $FF_2$-linearly independent and $alpha_0, dots, alpha_(e-1)$ are distinct, $det M(Z)$ is a nonzero polynomial in $Z$ of degree at most $e(n - 1) < e n$ (expanding along the highest-degree terms after row-reducing $w_1, dots, w_e$ to distinct leading degrees gives a nonzero Vandermonde-type leading coefficient). Hence $Ev_(z, e)$ has rank $< e$ on $U$ for at most $e n$ values of $z in KK$. Combining both bounds gives
$ abs(KK without G_d) <= e n + n < n^2 + n <= frac(1, 2) n^6 <= 2^(chi - 1) $
for all sufficiently large $n$, since $e = m^(27) <= n^(27\/31) < n$ and $2^chi >= n^6$. Now observe that $X + d = (x_0 + d) + U$ is also an affine source with the *same* direction subspace $U$, so $G_d$ is good for both $X$ and $X + d$. Applying Primitive 2.3 (`lem:bins`) to $X$ and $X + d$ individually with $G = G_d$ and taking a union bound gives
$ Pr[C(X) inter G_d = emptyset "or" C(X + d) inter G_d = emptyset] <= 2 dot 2^(-L\/2). $
Whenever $z in C inter G_d$, we immediately have $dim Ev_C (U) >= dim Ev_(z, e)(U) = e$ and $Ev_C (d) != 0$ (since its $z$-coordinate $Ev_(z, 1)(d)$ is nonzero). #h(1fr) $square$

Let $cal(E)_"good"$ denote the event that both $C(X)$ and $C(X + d)$ intersect $G_d$. By Lemma 3.2, $Pr[not cal(E)_"good"] <= 2 dot 2^(-L\/2)$. We partition $cal(E)_"good"$ into fibers indexed by pairs $(C, C')$ of subsets of $KK$ of size $<= L$ that both intersect $G_d$:
$ W_(C, C') := \{x in FF_2^n : C(x) = C "and" C(x + d) = C'\}. $
Because $C mapsto enc(C)$ is injective (Lemma 3.1), $C != C'$ if and only if $u := enc(C) != enc(C') =: u'$. We analyze Case A ($C != C'$) and Case B ($C = C'$) separately.

== Case A: Distinct encodings and pre-Fourier good-seed conditioning (Guardrail 2)

Fix a pair $(C, C')$ with $C != C'$ and both intersecting $G_d$, and write $W := W_(C, C')$, $u := enc(C)$, $u' := enc(C')$. By Lemma 3.1, $u != u'$ implies both $S_u without S_(u')$ and $S_(u') without S_u$ are nonempty (each has size $> (3m)/4 >= 1$). Fix two canonical distinguishing indices
$ p_1^* in S_u without S_(u'), quad p_2^* in S_(u') without S_u. $
Crucially, $(p_1^*, p_2^*)$ depends *only* on $(u, u')$ and is completely *independent* of any Fourier character $(c, c') in FF_2^(2m) without \{(0,0)\}$.

For any fixed $(c, c') != (0, 0)$, expand the joint character on $W$:
$ chevron.l c, DAExt(x) chevron.r + chevron.l c', DAExt(x + d) chevron.r = plus.o.big_(p in S_u) chevron.l c, F_p (x) chevron.r + plus.o.big_(p in S_(u')) chevron.l c', F_p (x + d) chevron.r. $
If $c != 0$, the index $p_1^* in S_u without S_(u')$ isolates $chevron.l c, F_(p_1^*)(x) chevron.r$ from the second sum; if $c' != 0$, the index $p_2^* in S_(u') without S_u$ isolates $chevron.l c', F_(p_2^*)(x + d) chevron.r$ from the first sum.

*Good-seed set $cal(G)$.* Following \[CN198, `con:polylog`\], for a fixed seed value $v in FF_2^m$ at coordinate $p_1^*$ (resp. $p_2^*$), call $v$ *bad* for $p_1^*$ (resp. $p_2^*$) if the resulting linear-mixing slice fails to preserve the bias bound $<= 2^(-m^4)$ against all nonzero characters $c in FF_2^m without \{0\}$ and degree-$< R_3$ perturbations. By the seeded-extractor property of $sans("Mix")_p$, the set $B_1 subset.eq FF_2^m$ of bad seeds for $p_1^*$ has density at most $2^(-2m\/3)$, hence size $abs(B_1) <= 2^m dot 2^(-2m\/3) = 2^(m\/3)$; identically, $abs(B_2) <= 2^(m\/3)$ for $p_2^*$. Define the *good-seed event*
$ cal(G) := \{v_(p_1^*)(X) in.not B_1 "and" v_(p_2^*)(X + d) in.not B_2\}. $
Because $cal(G)$ is independent of $(c, c')$, we exclude $bold(v) in.not cal(G)$ *before* Fourier inversion on $FF_2^(2m)$:

1. *Bounding the bad-seed probability.* Since $W = \{x : C(x) = C, C(x+d) = C'\}$ and the remaining $(q')^2 <= 4 m^2$ coordinates of $bold(v)$ contribute at most $2^(4 m^2)$ terms to the indicator expansion against degree-$< R_3$ tests, every non-trivial Fourier coefficient of $v_(p_1^*)(X)$ weighted by $bold(1)_(X in W)$ has magnitude at most $2^(4 m^2 - m^4)$. Summing over the $abs(B_1) <= 2^(m\/3)$ bad seeds in $B_1$ yields
   $ Pr[v_(p_1^*)(X) in B_1 and X in W] <= frac(abs(B_1), 2^m) Pr[X in W] + abs(B_1) dot 2^(4 m^2 - m^4) <= 2^(-2m\/3) Pr[X in W] + 2^(4 m^2 + m\/3 - m^4). $
   The identical estimate holds for $v_(p_2^*)(X + d) in B_2$. By a union bound over $B_1$ and $B_2$,
   $ Pr[bold(v) in.not cal(G) and X in W] <= 2 dot 2^(-2m\/3) Pr[X in W] + 2^(4 m^2 + m\/3 + 1 - m^4). $

2. *Fourier inversion on the good-seed event.* On $X in W and bold(v) in cal(G)$, for every nonzero $(c, c') in FF_2^(2m) without \{(0,0)\}$:
   - If $c != 0$, conditioning on all seeds $bold(v)$ and all terms other than $p_1^*$ (whose combined algebraic degree overhead is bounded by $R_3 = R_2 + 2(q')^2 <= 2 m^5$) and using $v_(p_1^*)(X) in.not B_1$ together with Primitive 2.4(1) (since $dim Ev_C (U) >= e$) gives
     $ abs(EE[bold(1)_(X in W and bold(v) in cal(G)) dot (-1)^(chevron.l c, DAExt(X) chevron.r + chevron.l c', DAExt(X + d) chevron.r)]) <= 2^(4 m^2 - m^4). $
   - If $c = 0$ and $c' != 0$, the symmetric argument using $p_2^* in S_(u') without S_u$ and $v_(p_2^*)(X + d) in.not B_2$ (with $dim Ev_(C')(U) >= e$) gives the same bound $<= 2^(4 m^2 - m^4)$.
   Applying Lemma 2.2 (Vazirani XOR Lemma on $FF_2^(2m)$, conservatively bounding $2^m <= 2^(2m)$) yields total variation contribution on $W$:
   $ Delta_W <= Pr[bold(v) in.not cal(G) and X in W] + 2^(2m + 4 m^2 - m^4) <= 2 dot 2^(-2m\/3) Pr[X in W] + 2^(4 m^2 + m\/3 + 1 - m^4) + 2^(2m + 4 m^2 - m^4). $

== Case B: Colliding encodings ($C(X) = C(X + d)$)

Fix a subset $C subset.eq KK$ of size $<= L$ with $C inter G_d != emptyset$, and let $W := W_(C, C) = \{x : C(x) = C(x + d) = C\}$. Here $u(X) = u(X + d) = u$, so $S_(u(X)) = S_(u(X + d)) = S_u$. For any nonzero $(c, c') in FF_2^(2m) without \{(0,0)\}$,
$ chevron.l c, DAExt(x) chevron.r + chevron.l c', DAExt(x + d) chevron.r = plus.o.big_(p in S_u) (chevron.l c, F_p (x) chevron.r + chevron.l c', F_p (x + d) chevron.r). $
Because $C inter G_d != emptyset$ (Guardrail 3, Lemma 3.2), we have *both* $dim Ev_C (U) >= e$ and $Ev_C (d) != 0$. Therefore Primitive 2.4(2) (`thm:polynomial`(ii) in \[CN198\]) applies directly to the joint pair $(P_C (X), P_C (X + d))$ against every degree-$< R_3$ polynomial perturbation ($R_3 = R_2 + 2(q')^2 <= 2 m^5$), with bias exponent $s = Omega(m^(16\/3)) >= 7 m^4$. Excluding the bad-seed event identically to Case A (with a single distinguished index $p^* in S_u$) and applying Fourier inversion on $FF_2^(2m)$ yields
$ Delta_(W_(C, C)) <= 2 dot 2^(-2m\/3) Pr[X in W_(C, C)] + 2^(4 m^2 + m\/3 + 1 - m^4) + 2^(2m + 4 m^2 - m^4). $

== Combining all fibers and final error bound

The number of valid pairs $(C, C')$ of subsets of $KK$ of size $<= L$ is at most $(2^b)^2 = 2^(2b) < 2^(m\/2)$. Summing the fiber errors over all $(C, C')$ with $C, C' inter G_d != emptyset$ and adding $Pr[not cal(E)_"good"] <= 2 dot 2^(-L\/2)$ from Lemma 3.2 gives
$ Delta((DAExt(X), DAExt(X + d)), Unif_(2m)) <= 2 dot 2^(-L\/2) + 2 dot 2^(-2m\/3) + 2^(m\/2) (2^(4 m^2 + m\/3 + 1 - m^4) + 2^(2m + 4 m^2 - m^4)). $
Check each term for $k >= log^(120) n$ and $n$ sufficiently large:
- $L/2 = Omega(k^(89\/3720)) >> k^(1\/70)$ since $89/3720 approx 0.02392 > 1/70 approx 0.01429$, so $2 dot 2^(-L\/2) <= frac(1, 3) 2^(-k^(1\/70))$.
- $(2m)/3 = Omega(k^(1\/31)) >> k^(1\/70)$, so $2 dot 2^(-2m\/3) <= frac(1, 3) 2^(-k^(1\/70))$.
- Since $m^4 >> 4 m^2 + 3 m$, the remaining sum is at most $2^(-m^4\/2) <= frac(1, 3) 2^(-k^(1\/70))$.
Summing the three bounds gives total error $epsilon <= 2^(-k^(1\/70))$, completing the proof of Theorem 1. #h(1fr) $square$

= Proof of Corollary 1.1: SROLBP lower bounds

We give a self-contained proof of the SROLBP correlation bound from a directional affine extractor (following \[GPT22, LZ24\]).

*Proposition 4.1.* Let $f: FF_2^n -> \{0,1\}$ be a directional affine extractor for dimension $k$ with error $epsilon$ (meaning $(f(X), f(X+d)) scripts(approx)_epsilon Unif_2$ for all dim-$k$ affine sources $X$ and all $d != 0$). Then every $SROLBP$ $P$ of size $S$ satisfies
$ abs(EE_(x ~ FF_2^n)[(-1)^(P(x) + f(x))]) <= sqrt(S dot 2^(-(n - k))) + sqrt(2 epsilon). $

*Proof.* On each input $x in FF_2^n$, follow the computation path of $P(x)$ from the source until the *first* node $v$ such that either (i) $v$ is a sink, or (ii) $dim upright("Pre")(v) >= n - k$. Since each step adds at most one linear form to the query span, every node $v$ in category (ii) has $r_1 := dim upright("Pre")(v) = n - k$. Let $B_v subset.eq FF_2^n$ be the set of inputs stopping at $v$; the sets $\{B_v\}_v$ partition $FF_2^n$, so $sum_v Pr[B_v] = 1$.

For a sink $v$ in category (i), $B_v$ is a disjoint union of affine subspaces of dimension $> k$ on which $P$ is constant, so its correlation contribution satisfies $abs(C_v) <= Pr[B_v] dot 2 epsilon$.

Now fix a node $v$ in category (ii) with $r_1 = dim upright("Pre")(v) = n - k$, and let $P_v: FF_2^n -> \{0,1\}$ be the function computed by the sub-program rooted at $v$. By the strongly read-once condition, $upright("Pre")(v) inter upright("Post")(v) = \{0\}$. Extending bases of $upright("Pre")(v)$ and $upright("Post")(v)$ to a basis of $(FF_2^n)^*$ induces a dual direct-sum decomposition
$ FF_2^n = U_1 plus.o U_2 plus.o U_3, $
where $dim U_1 = r_1 = n - k$, $dim U_2 = dim upright("Post")(v)$, and $dim(U_2 plus.o U_3) = n - r_1 = k$. Every query before $v$ depends only on $x_1 in U_1$, so $bold(1)_(B_v)(x_1 + x_2 + x_3) = alpha(x_1)$ for some $alpha: U_1 -> \{0,1\}$ with $EE_(x_1)[alpha(x_1)] = Pr[B_v]$. Every query after $v$ depends only on $x_2 in U_2$, so $P_v (x_1 + x_2 + x_3) = beta(x_2)$ for some $beta: U_2 -> \{0,1\}$.

Applying Cauchy–Schwarz over $x_2 in U_2$ to the contribution $C_v := EE[bold(1)_(B_v)(x) (-1)^(P_v (x) + f(x))]$ yields
$ C_v^2 = (EE_(x_2)[(-1)^(beta(x_2)) EE_(x_1, x_3)[alpha(x_1) (-1)^(f(x_1 + x_2 + x_3))]])^2 <= EE_(x_2)[(EE_(x_1, x_3)[alpha(x_1) (-1)^(f(x_1 + x_2 + x_3))])^2]. $
Expanding the square and writing $z := x'_3 - x_3 in U_3$ and $d := (x'_1 - x_1) + z$ gives
$ C_v^2 <= EE_(x_1, x'_1, z)[alpha(x_1) alpha(x'_1) dot EE_(x_2, x_3)[(-1)^(f(x_1 + x_2 + x_3) + f(x_1 + x_2 + x_3 + d))]]. $
Because $U_1 inter U_3 = \{0\}$, we have $d = 0$ if and only if $x_1 = x'_1$ and $z = 0$, an event of probability
$ EE_(x_1, x'_1, z)[alpha(x_1) alpha(x'_1) bold(1)_(x_1 = x'_1 and z = 0)] = Pr[B_v] dot 2^(-r_1 - dim U_3) <= Pr[B_v] dot 2^(-(n - k)). $
Whenever $d != 0$, the random variable $X = x_1 + x_2 + x_3$ (for uniform $(x_2, x_3) in U_2 plus.o U_3$) is an affine source of dimension $k$, so the directional affine extractor property implies $abs(EE_(x_2, x_3)[(-1)^(f(X) + f(X + d))]) <= 2 epsilon$. Hence
$ C_v^2 <= Pr[B_v] dot 2^(-(n - k)) + Pr[B_v]^2 dot 2 epsilon, $
and therefore $abs(C_v) <= sqrt(Pr[B_v] dot 2^(-(n - k))) + Pr[B_v] sqrt(2 epsilon)$. Summing over all at most $S$ frontier nodes $v$ and applying Cauchy–Schwarz ($sum_v sqrt(Pr[B_v]) <= sqrt(S sum_v Pr[B_v]) <= sqrt(S)$) yields
$ abs(EE[(-1)^(P(x) + f(x))]) <= sum_v abs(C_v) <= sqrt(S dot 2^(-(n - k))) + sqrt(2 epsilon). $ #h(1fr) $square$

*Proof of Corollary 1.1.* Let $f(x) = DAExt(x)_1$ from Theorem 1, with $epsilon <= 2^(-k^(1\/70))$. For any $SROLBP$ $P$ of size $S <= 2^(n - k - k^(1\/70))$, Proposition 4.1 gives
$ abs(EE[(-1)^(P(x) + f(x))]) <= 2^(-k^(1\/70)\/2) + sqrt(2) dot 2^(-k^(1\/70)\/2) = 2^(-Omega(k^(1\/70))). $
Setting $k = ceil(log^(120) n)$ yields $k^(1\/70) = Theta(log^(12\/7) n)$, size $2^(n - O(log^(120) n))$, and correlation $2^(-Omega(log^(12\/7) n))$. #h(1fr) $square$

= Proof of Theorem 2: Low-degree correlation and hybrid $PDT_(n-k) compose ACz[2]$

*Part 1 (Zero-modification corollary of `000198` `con:polylog`).* In \[CN198, `con:polylog`\], for $log^(100) n <= k <= n$, the construction uses internal parameter $m = Omega(k^(1\/28))$ and bounds the bias of the output against any affine source $X$ of dimension $>= k$ by invoking `thm:polynomial` against arbitrary $FF_2$-polynomials of degree strictly less than $R_3 + 2m^5 + 3$ (specifically leaving degree budget $D := 2m^5 + 3 = Omega(k^(5\/28))$ for an external polynomial perturbation $Q(x)$). Because the entire conditioning and Fourier-inversion proof of `con:polylog` carries an arbitrary fixed degree-$< D$ polynomial $Q(x)$ unchanged through every affine slice without modifying the construction or its parameters, the first output bit $f: FF_2^n -> \{0,1\}$ satisfies
$ abs(EE_(x ~ A)[(-1)^(f(x) + Q(x))]) <= 2^(-k^(1\/60)) $
for every affine subspace $A subset.eq FF_2^n$ of dimension $>= k$ and every $FF_2$-polynomial $Q$ of degree $< 2m^5 + 3 = Omega(k^(5\/28))$.

*Part 2 (Hybrid $PDT_(n-k) compose ACz_d [2]$ correlation bound).* Let $T$ be a parity decision tree of depth at most $n - k$ whose leaves are depth-$d$ $ACz[2]$ circuits of size at most $S$. The leaves of $T$ partition $FF_2^n$ into disjoint affine subspaces $\{A_ell\}_ell$, each of codimension at most $n - k$, hence $dim(A_ell) >= k$. Let $C_ell$ be the depth-$d$, size-$S$ $ACz[2]$ circuit attached to leaf $ell$.

By the Razborov–Smolensky polynomial approximation theorem \[Raz87, Smo87\], for any error parameter $gamma in (0, 1\/2)$, there is a random $FF_2$-polynomial $bold(Q)_ell$ of degree at most $(C_0 log(S\/gamma))^d$ (for an absolute constant $C_0 > 0$) such that $Pr[bold(Q)_ell (x) != C_ell (x)] <= gamma$ for every $x in FF_2^n$. By averaging over the randomness of $bold(Q)_ell$, there exists a deterministic polynomial $Q_ell$ of degree at most $(C_0 log(S\/gamma))^d$ such that
$ Pr_(x ~ A_ell)[Q_ell (x) != C_ell (x)] <= gamma. $
Choose $gamma := 2^(-c_d k^(5\/(28d)))$ and assume $S <= 2^(c_d k^(5\/(28d)))$ for a sufficiently small constant $c_d > 0$ depending only on $d$. Then
$ deg(Q_ell) <= (C_0 log(S\/gamma))^d <= (2 C_0 c_d)^d k^(5\/28) < 2m^5 + 3. $
Applying Part 1 to $Q_ell$ on the affine subspace $A_ell$ gives
$ abs(EE_(x ~ A_ell)[(-1)^(f(x) + C_ell (x))]) <= 2 gamma + abs(EE_(x ~ A_ell)[(-1)^(f(x) + Q_ell (x))]) <= 2 dot 2^(-c_d k^(5\/(28d))) + 2^(-k^(1\/60)). $
Averaging over the partition $\{A_ell\}_ell$ of $FF_2^n$ yields
$ abs(EE_(x ~ FF_2^n)[(-1)^(f(x) + T(x))]) <= sum_ell Pr[x in A_ell] dot abs(EE_(x ~ A_ell)[(-1)^(f(x) + C_ell (x))]) <= 2^(-c'_d min(k^(1\/60), thin k^(5\/(28d)))), $
proving Theorem 2. #h(1fr) $square$

= Proof of Theorem 3: Hereditary sign-rank, $PP$-CC, and quantum CC

We first prove the elementary four-line spectral bound that avoids Grothendieck's inequality entirely.

*Lemma 6.1 (Elementary Cut-Norm to Spectral-Norm Bound).* Let $M' in [-1, 1]^(K times K)$ be a real matrix with cut norm
$ cutnorm(M') := max_(A, B subset.eq [K]) abs(sum_(i in A) sum_(j in B) M'_(i j)) <= eta K^2, $
where $eta in (0, 1]$. Then its spectral norm satisfies
$ norm(M')_2 <= 6 eta^(1\/3) K. $

*Proof.* Let $u, v in RR^K$ be unit vectors ($norm(u)_2 = norm(v)_2 = 1$) attaining $norm(M')_2 = u^top M' v$, and set the truncation threshold $T := eta^(-1\/3) K^(-1\/2)$. Decompose $u = u_"hi" + u_"lo"$ and $v = v_"hi" + v_"lo"$ coordinatewise by $(u_"hi")_i := u_i bold(1)_(abs(u_i) > T)$ and $(u_"lo")_i := u_i bold(1)_(abs(u_i) <= T)$ (and analogously for $v$).

1. *Heavy-coordinate tails:* By Markov's inequality and Cauchy–Schwarz, $norm(u_"hi")_1 = sum_(abs(u_i) > T) abs(u_i) <= norm(u)_2^2 \/ T = 1\/T$ and $norm(v)_1 <= sqrt(K) norm(v)_2 = sqrt(K)$. Since $abs(M'_(i j)) <= 1$,
   $ abs(u_"hi"^top M' v) <= norm(u_"hi")_1 norm(v)_1 <= frac(sqrt(K), T), quad abs(u_"lo"^top M' v_"hi") <= norm(u_"lo")_1 norm(v_"hi")_1 <= frac(sqrt(K), T). $
2. *Bounded body via cut norm:* Because $u_"lo"\/T, v_"lo"\/T in [-1, 1]^K$, decompose each into positive and negative parts $u_"lo"\/T = a^+ - a^-$ and $v_"lo"\/T = b^+ - b^-$ with $a^(plus.minus), b^(plus.minus) in [0, 1]^K$. Since $[0, 1]^K$ is the convex hull of $\{0, 1\}^K$, bilinearity gives
   $ abs(u_"lo"^top M' v_"lo") = T^2 abs((a^+ - a^-)^top M' (b^+ - b^-)) <= 4 T^2 max_(a, b in \{0,1\}^K) abs(a^top M' b) = 4 T^2 cutnorm(M') <= 4 T^2 eta K^2. $
3. *Summing and substituting $T = eta^(-1\/3) K^(-1\/2)$:*
   $ norm(M')_2 = u^top M' v <= abs(u_"hi"^top M' v) + abs(u_"lo"^top M' v_"hi") + abs(u_"lo"^top M' v_"lo") <= frac(2 sqrt(K), T) + 4 T^2 eta K^2 = 2 eta^(1\/3) K + 4 eta^(1\/3) K = 6 eta^(1\/3) K. $ #h(1fr) $square$

*Proof of Theorem 3.* Let $k >= 2 dot 2^(C sqrt(log n log log n))$ and set $k_0 := k/2 >= 2^(C sqrt(log n log log n))$. Instantiate Primitive 2.5 (\[CN197\]) at min-entropy threshold $k_0$, obtaining an explicit polynomial-time two-source extractor $Ext: \{0,1\}^n times \{0,1\}^n -> \{0,1\}$ with error $delta <= 2^(-k_0^c) = 2^(-Omega(k^c))$ (without loss of generality $c < 1$, so $2 delta >= 2^(-k\/2) = K^(-1\/2)$). Let $M(x, y) = (-1)^(Ext(x, y))$, and fix any $K times K$ submatrix $M'$ of $M$ with $K = 2^k$, indexed by $R, C subset.eq \{0,1\}^n$ of size $K$.

For any subsets $A subset.eq R$ and $B subset.eq C$:
- If $abs(A) >= 2^(k_0) = sqrt(K)$ and $abs(B) >= 2^(k_0) = sqrt(K)$, then the uniform distributions on $A$ and $B$ are independent $n$-bit sources of min-entropy at least $k_0$, so Primitive 2.5 gives $abs(sum_(x in A, y in B) M'(x, y)) <= 2 delta abs(A) abs(B) <= 2 delta K^2$.
- If $abs(A) < sqrt(K)$ or $abs(B) < sqrt(K)$, then trivially $abs(sum_(x in A, y in B) M'(x, y)) <= abs(A) abs(B) < K^(3\/2) <= 2 delta K^2$.

Thus $cutnorm(M') <= 2 delta K^2$. Applying Lemma 6.1 with $eta = 2 delta$ immediately proves Part 1:
$ norm(M')_2 <= 6 (2 delta)^(1\/3) K. $
Parts 2–4 now follow from three classical spectral lower bounds:
- *Sign-rank (Forster \[For02\]):* Every $K times K$ sign matrix $M'$ satisfies $rk_(plus.minus)(M') >= K \/ norm(M')_2$, yielding
  $ rk_(plus.minus)(M') >= frac(1, 6 (2 delta)^(1\/3)) = 2^(Omega(k^c)). $
- *Unbounded-error communication complexity (Paturi–Simon \[PS86\]):* $PP(M') = log rk_(plus.minus)(M') plus.minus O(1) >= Omega(k^c)$.
- *Entanglement-assisted quantum communication complexity (Linial–Shraibman \[LS09\]):* For every constant $epsilon in (0, 1\/2)$, the approximate $gamma_2$-norm bound gives $Q^*_epsilon (M') >= frac(1, 2) log((1 - 2 epsilon) K \/ norm(M')_2) - O(1) >= Omega(k^c)$.

This completes the proof of Theorem 3. #h(1fr) $square$

#heading(numbering: none)[Formal proof coverage (partial Lean 4.36 verification)]

The accompanying Lean 4.36 module `DirectionalAffineSrolbp.lean` (built against Mathlib with zero custom axioms) provides partial machine-checked verification of the core combinatorial, algebraic, and spectral lemmas introduced in this paper:
- *Guardrail 1 (Canonical injective encoding and cover-free polynomial sets):* Formalizes the fixed-length prefix-cardinality encoding $C mapsto enc(C)$ on subsets of size $<= L$, verifies injectivity, proves the degree separation bound $deg(tilde(u) - tilde(u)') < m/4 < q'$, and establishes $abs(S_u without S_(u')) > (3m)/4 >= 1$ (in particular $S_u without S_(u') != emptyset$) for all $u != u'$.
- *Codimension and evaluation-rank preservation:* Verifies the subspace codimension bound $dim U' >= e$ under bin/seed conditioning and the degree-$< e n + n$ root-counting bound on $KK without G_d$ in Guardrail 3.
- *Exact 4-line cut-norm to spectral-norm bound (Lemma 6.1):* Verifies the complete Grothendieck-free proof that $cutnorm(M') <= 2 delta K^2$ and $abs(M'_(i j)) <= 1$ imply $norm(M')_2 <= 6 (2 delta)^(1\/3) K$.

The underlying base extractors `000198` (`lem:bins`, `thm:polynomial`, `con:polylog`) and `000197` are independently machine-checked in Lean 4 within `anthropics/crypto-notes` \[CN197, CN198\]. The end-to-end assembly of the directional Fourier inversion, the SROLBP direct-sum reduction (Proposition 4.1), Razborov–Smolensky approximation (Theorem 2), and the classical Forster, Paturi–Simon, and Linial–Shraibman theorems (Theorem 3) remain to be formalized in a unified Lean development.

#heading(numbering: none)[References]
#show link: underline
#text(size: 9.5pt)[
\[CL23\] E. Chattopadhyay and J.-J. Liao. *Hardness against linear branching programs and more*. In Proceedings of the 38th Computational Complexity Conference (CCC 2023), LIPIcs 264, 9:1–9:27, 2023.

\[CN197\] Anthropic `crypto-notes`, Note 000197. *Two-source extractors with negligible error*. #link("https://github.com/anthropics/crypto-notes")[github.com/anthropics/crypto-notes], 2026.

\[CN198\] Anthropic `crypto-notes`, Note 000198. *Affine extractors with negligible error*. #link("https://github.com/anthropics/crypto-notes")[github.com/anthropics/crypto-notes], 2026.

\[For02\] J. Forster. *A linear lower bound on the unbounded error probabilistic communication complexity*. Journal of Computer and System Sciences 65 (2002), no. 4, 612–625.

\[GPT22\] S. Gryaznov, P. Pudlák, and N. Talebanfard. *Linear branching programs and directional affine extractors*. In Proceedings of the 37th Computational Complexity Conference (CCC 2022), LIPIcs 234, 4:1–4:16, 2022.

\[LS09\] N. Linial and A. Shraibman. *Lower bounds in communication complexity based on factorization norms*. Random Structures & Algorithms 34 (2009), no. 3, 368–394.

\[LZ24\] X. Li and Y. Zhong. *Explicit directional affine extractors and improved hardness for linear branching programs*. In Proceedings of the 39th Computational Complexity Conference (CCC 2024), LIPIcs 300, 10:1–10:14, 2024.

\[PS86\] R. Paturi and J. Simon. *Probabilistic communication complexity*. Journal of Computer and System Sciences 33 (1986), no. 1, 106–123.

\[Raz87\] A. A. Razborov. *Lower bounds on the size of bounded depth circuits over a complete basis with logical addition*. Mathematical Notes 41 (1987), no. 4, 333–338.

\[Smo87\] R. Smolensky. *Algebraic methods in the theory of lower bounds for Boolean circuit complexity*. In Proceedings of the 19th Annual ACM Symposium on Theory of Computing (STOC 1987), 77–82, 1987.
]
