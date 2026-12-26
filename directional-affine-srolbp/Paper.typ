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

*Abstract.* We establish three complexity-theoretic and pseudorandomness consequences by lifting the negligible-error affine and two-source extractors of `anthropics/crypto-notes` (`000198` and `000197`). First, we construct the first explicit polynomial-time *directional affine extractor* $DAExt: FF_2^n -> FF_2^r$ simultaneously achieving polylogarithmic dimension $k >= log^(120) n$ and negligible error $epsilon <= 2^(-k^(1\/70))$, with output length $r = Omega(k^(1\/31)) >= k^(1\/70)$. Plugging this construction into the Gryaznov–Pudlák–Talebanfard / Li–Zhong framework yields an explicit $Pclass$-computable Boolean function requiring Strongly Read-Once Linear Branching Program ($SROLBP$) size $2^(n - O(log^(120) n))$ against negligible correlation $2^(-Omega(log^(12\/7) n))$ (and size $2^(n - k - k^(1\/70))$ against correlation $2^(-Omega(k^(1\/70)))$ for all $k in [log^(120) n, n]$). Second, we observe as a zero-modification corollary of `000198` that an explicit $Pclass$-computable function has correlation at most $2^(-k^(1\/60))$ with every $FF_2$-polynomial of degree $< 2m^5 + 3 = Omega(k^(5\/28))$ on every affine subspace of dimension $>= k$, yielding exponentially small correlation $2^(-Omega(min(k^(1\/60), k^(5\/(28d)))))$ against hybrid $PDT_(n-k) compose ACz_d [2]$ circuits of size $2^(Omega(k^(5\/(28d))))$. Third, instantiating the two-source extractor of `000197` at min-entropy $k_0 = k \/ 2$ (for $2 dot 2^(C sqrt(log n log log n)) <= k <= n$) and applying an elementary four-line Grothendieck-free cut-norm-to-spectral-norm inequality $norm(M')_2 <= 6(2 delta)^(1\/3) K$, we obtain an explicit $2^n times 2^n$ sign matrix every $K times K$ submatrix of which ($K = 2^k$) has sign-rank $2^(Omega(k^c))$, unbounded-error communication complexity $PP(M') >= Omega(k^c)$, and entanglement-assisted quantum communication complexity $Q^*_epsilon (M') >= Omega(k^c)$.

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
  Let $f: FF_2^n -> \{0,1\}$ be the first output bit of `con:polylog` in \[CN198\] with internal parameter $m = Omega(k^(1\/28))$.
  1. For all sufficiently large $n$ and all $log^(100) n <= k <= n$, for every affine subspace $A subset.eq FF_2^n$ of dimension at least $k$ and every $FF_2$-polynomial $Q: FF_2^n -> FF_2$ of degree strictly less than $2m^5 + 3 = Omega(k^(5\/28))$,
     $ abs(EE_(x ~ A)[(-1)^(f(x) + Q(x))]) <= 2^(-k^(1\/60)). $
  2. Consequently, for every integer depth $d >= 1$, there exist an integer $n_0(d) >= 1$ and constants $c_d, c'_d > 0$ (depending only on $d$) such that for all $n >= n_0(d)$ and all $log^(100) n <= k <= n$, every $PDT_(n-k) compose ACz_d [2]$ circuit $T$ (a parity decision tree of depth at most $n - k$ whose leaves are depth-$d$ $ACz[2]$ circuits of size $S <= 2^(c_d k^(5\/(28d)))$) satisfies
     $ abs(EE_(x ~ FF_2^n)[(-1)^(f(x) + T(x))]) <= 2^(-c'_d min(k^(1\/60), thin k^(5\/(28d)))). $
]

Our third main result lifts the negligible-error two-source extractor of \[CN197\] to *hereditary* lower bounds on sign-rank, unbounded-error communication complexity ($PP$-CC), and entanglement-assisted quantum communication complexity ($Q^*_epsilon$) that hold simultaneously for *every* large submatrix of a single explicit sign matrix.

#thmbox("Theorem 3 (Hereditary Super-Polynomial Sign-Rank, PP-CC, and Quantum CC)")[
  There exist absolute constants $C > 0$ and $c in (0, 1)$ such that for all sufficiently large $n$ and all $2 dot 2^(C sqrt(log n log log n)) <= k <= n$, let $Ext: \{0,1\}^n times \{0,1\}^n -> \{0,1\}$ be the explicit polynomial-time two-source extractor of \[CN197\] instantiated at min-entropy threshold $k_0 = k \/ 2$ with error at most $delta := 2^(-k_0^c)$, and let $M in \{-1, +1\}^(2^n times 2^n)$ be its sign matrix $M(x, y) = (-1)^(Ext(x, y))$. Then for *every* $K times K$ submatrix $M'$ of $M$ with $K = 2^k$:
  1. *(Spectral norm)* $norm(M')_2 <= 6 (2 delta)^(1\/3) K$.
  2. *(Sign-rank)* $rk_(plus.minus)(M') >= frac(1, 6(2 delta)^(1\/3)) = 2^(Omega(k^c))$.
  3. *(Unbounded-error CC)* $PP(M') >= Omega(k^c)$.
  4. *(Entanglement-assisted quantum CC)* For every constant $epsilon in (0, 1\/2)$, $Q^*_epsilon (M') >= Omega(k^c)$.
]

== Technical overview

*Three guardrails for Theorem 1.* Lifting the affine extractor `con:polylog` of \[CN198\] to a *directional* affine extractor requires controlling the joint behavior of $(x, x+d)$ across both the bin-selection map $x mapsto C(x) subset.eq KK$ and two additional reversed-degree extraction rounds (Rounds 3 and 4). A naive lift fails in three distinct places, each of which we resolve explicitly:
1. *Guardrail 1 (Canonical Injective Encoding).* Because $C(x) subset.eq KK$ has variable size $0 <= abs(C(x)) <= L$, naive concatenation of elements is not injective (e.g., it confuses $0 in KK$ with padding). We encode $C(x)$ by prefixing its exact cardinality $abs(C(x))$ in $ceil(log(L+1))$ bits followed by its sorted elements in $L chi = m/8$ bits, using $b = m/8 + ceil(log(L+1)) < m/4 < m <= q'$ bits. Interpreting $u = enc(C(x))$ as a degree-$< b$ polynomial $tilde(u) in FF_(q')[t]$ yields evaluation sets $S_u = \{a q' + (tilde(u)(a) mod q') : 0 <= a < q'\} subset.eq [0, (q')^2)$ of size $abs(S_u) = q' <= 2m$ satisfying $deg(tilde(u) - tilde(u)') < m/4 < q'$ and hence $abs(S_u without S_(u')) > (3m)/4 >= 1$ for all $u != u'$.
2. *Guardrail 2 (Reversed-Degree Rounds 3–4 and Pre-Fourier Good-Seed Conditioning).* On top of the low-degree bin-selection partition `lem:choice` of \[CN198\] (degree $<= m^5$), we run two reversed-degree rounds: Round 3 extracts $q' <= 2m$ ascending-degree $m$-bit seeds $v_p (x) = B_(R_2 + p)(C(x), x)$ for $p in S_(u(x))$ (totaling at most $2 q' m <= 4 m^2$ seed bits for a pair $(x, x+d)$), and Round 4 outputs $DAExt(x) = plus.o.big_(p in S_(u(x))) B_(R_3 - p)(v_p (x), x)$ in descending degree order. When $u != u'$ (Case A), fixed distinguishing indices $p_1^* in S_u without S_(u')$ and $p_2^* in S_(u') without S_u$ are *independent* of the Fourier character $(c, c') in FF_2^(2m) without \{(0,0)\}$; higher-degree Round-4 terms ($p < p_i^*$) are frozen via the common kernel $U'_i$ of their seed maps, while reversed Round-3 degrees ensure the private seed $v_(p_i^*)$ is almost always good for $U'_i$. When $u = u'$ (Case B), the highest-degree Round-4 index $p_min = min S_u$ has no higher-degree Round-4 terms, and `thm:polynomial`(ii) yields joint uniformity of $(v_(p_min)(X), v_(p_min)(X+d))$, allowing us to freeze the competing $p_min$-term via $U inter ker(Ev_(v'_(p_min)))$. Excluding the bad-seed event *before* Fourier inversion on $FF_2^(2m)$ avoids a $2^(2m)$ blowup on the $2^(-2m\/3)$ bad-seed density.
3. *Guardrail 3 (Folded Reed–Solomon Wronskian and $Ev_(z,1)(d) != 0$ inside `lem:bins`).* Following \[CN198\], we use the *multiplicative* folded Reed–Solomon evaluation map $Ev_(z, e)(x) = (f_x (z), f_x (theta z), dots, f_x (theta^(e-1) z))$ with a generator $theta$ of $KK^times$, whose folded Wronskian $W(Z) = det(f_(w_a)(theta^b Z))$ has a nonzero Vandermonde leading coefficient in characteristic $2$. We tighten the good-point set inside `lem:bins` to $G_d = \{z in KK : Ev_(z, e) "has rank" e "on" U "and" f_d (z) != 0\}$. Because $abs(KK without G_d) <= e n + n < 2^(chi - 1)$, `lem:bins` guarantees simultaneously for both $X$ and $X + d$ that $C(X) inter G_d != emptyset$ and $C(X+d) inter G_d != emptyset$ with probability at least $1 - 2^(-L\/2)$.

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

For $chi = 6 ceil(log n)$ and $KK = FF_(2^chi)$, fix a generator $theta$ of the multiplicative group $KK^times$ (found by deterministic search in $poly(n)$ time). Identify each $x in FF_2^n$ with the univariate polynomial $f_x (Z) = sum_(j=0)^(n-1) x_j Z^j in KK[Z]$ of degree $< n$. For $z in KK$ and $e >= 1$, define the $FF_2$-linear *folded Reed–Solomon* evaluation map
$ Ev_(z, e)(x) := (f_x (z), f_x (theta z), dots, f_x (theta^(e-1) z)) in KK^e tilde.equiv FF_2^(e chi). $
Following \[CN198, `def:seed`\], for parameters $L >= 8 chi$ a power of $2$, $m = 8 L chi$, $e = m^(27)$, $T = 6 m$, $R_0 = 8 T^2 = 288 m^2$, and $N$ the least prime in $[e m, 2 e m]$: a *seed* is a list $zeta$ of at most $8 L$ elements of $KK$ (in particular, a single element of $KK$, a subset $C subset.eq KK$ of size $<= L$ in canonical order, or an $m$-bit string $v in FF_2^m$ split into $8 L$ blocks of $chi$ bits). The linear map $Ev_zeta : FF_2^n -> FF_2^N$ concatenates $Ev_(z, e)$ over the entries $z$ of $zeta$, padded with zeros (note $8 L e chi = e m <= N$). A seed $zeta$ is *good* for a subspace $U subset.eq FF_2^n$ if $rk(Ev_zeta |_U) >= e$; in particular, any seed containing a good element $z in KK$ is good. For any $R in [R_0, 2 m^5]$, let $B_R (zeta, x) in FF_2^m$ consist of the first $m$ coordinates of $P_(N, T, R)(Ev_zeta (x))$, where $P_(N, T, R): FF_(2^N) -> FF_(2^N)$ is the explicit $poly(N)$-time polynomial map of \[CN198, `con:polynomial`\]. For fixed $zeta$, the map $x mapsto B_R (zeta, x)$ has algebraic degree at most $2 R + 3$ over $FF_2$.

*Primitive 2.3 (Lossless rank condenser, `lem:lossless` in \[CN198\]).* For every subspace $U subset.eq FF_2^n$ of dimension at least $e$ (with $n <= 2^chi - 1$), $Ev_(z, e)$ has rank $e$ on $U$ for all but at most $e n$ elements $z in KK$. Consequently, if $e n <= 2^(chi\/3)$, at most $(2^(chi\/3))^(8 L) = 2^(m\/3)$ strings $v in FF_2^m$ fail to be good for $U$.

*Primitive 2.4 (Seeded low-degree indifference and directional derivative, `thm:polynomial` & `lem:seeded` in \[CN198\]).* With $e = m^(27)$, $T = 6 m$, $N in [e m, 2 e m]$ prime, and $R_0 <= R <= 2 m^5$, the bias exponent of \[CN198, `thm:polynomial`\] satisfies $s = floor(N \/ (3 T (R + 12) ell(R))) = Omega(m^(28 - 68\/3)) = Omega(m^(16\/3)) >= 7 m^4$ for large $n$, so $0.9^s <= 2^(-m^4)$. Let $X = x_0 + U$ be an affine source, let $zeta$ be a seed that is good for a subspace $U' subset.eq U$, and let $W subset.eq FF_2^n$ be the set of common zeros of a family of $FF_2$-polynomials.
1. *(Standard bias, `lem:seeded`(i)).* If every equation defining $W$ has degree $< 2 R + 3$ and $h: FF_2^n -> FF_2$ has degree $< 2 R + 3$ on every coset of $U'$, then for every nonzero $c in FF_2^m without \{0\}$,
   $ abs(EE[bold(1)_W (X) dot (-1)^(chevron.l c, B_R (zeta, X) chevron.r + h(X))]) <= 2^(-m^4). $
2. *(Seeded uniformity, `lem:seeded`(ii)).* Under the same degree bound $< 2 R + 3$ on $W$, for every $v in FF_2^m$,
   $ abs(Pr[X in W and B_R (zeta, X) = v] - 2^(-m) Pr[X in W]) <= 2^(-m^4). $
3. *(Directional pair uniformity, from `thm:polynomial`(i)–(ii)).* If additionally $d in FF_2^n$ satisfies $Ev_zeta (d) != 0$ and every equation defining $W$ has degree $< 2 R + 2$, then for every nonzero $(a, a') in FF_2^(2m) without \{(0, 0)\}$,
   $ abs(EE[bold(1)_W (X) dot (-1)^(chevron.l a, B_R (zeta, X) chevron.r + chevron.l a', B_R (zeta, X + d) chevron.r)]) <= 2^(-m^4), $
   and hence by Fourier inversion on $FF_2^(2m)$, for every $(v, v') in FF_2^m times FF_2^m$,
   $ abs(Pr[X in W and (B_R (zeta, X), B_R (zeta, X + d)) = (v, v')] - 2^(-2m) Pr[X in W]) <= 2^(-m^4). $

*Proof of (3) from \[CN198, `thm:polynomial`\].* Expand $bold(1)_W$ as the average of $(-1)^(h')$ over linear combinations $h'$ of the equations defining $W$ (each of degree $< 2R + 2$). Let $U_0 subset.eq U'$ be an $e$-dimensional subspace on which $Ev_zeta$ is injective (note $e >= 3 N \/ T$ since $N <= 2 e m$ and $T = 6 m$). On each coset of $U_0$, $x$ is an affine function of $y = Ev_zeta (x) in FF_2^N$, so $h'(x)$ is a polynomial of degree $< 2R + 2$ in $y$, while $Ev_zeta (x + d) = y + tilde(d)$ with $tilde(d) := Ev_zeta (d) != 0$. Writing $chevron.l a, B_R (zeta, x) chevron.r + chevron.l a', B_R (zeta, x + d) chevron.r = chevron.l a + a', B_R (zeta, x) chevron.r + upright("Der")_(tilde(d)) chevron.l a', B_R (zeta, x) chevron.r$, the bias on each coset is bounded by $0.9^s <= 2^(-m^4)$ via `thm:polynomial`(i) if $a != a'$ (since $deg(upright("Der")_(tilde(d)) chevron.l a', B_R chevron.r + h') <= 2 R + 2 < 2 R + 3$), and by $0.8^s <= 2^(-m^4)$ via `thm:polynomial`(ii) if $a = a' != 0$ (since $deg(h') < 2 R + 2$). Averaging over cosets and applying Fourier inversion gives (3). #h(1fr) $square$

*Primitive 2.5 (Bin selection and low-degree partition, `lem:bins` & `lem:choice` in \[CN198\]).* Instantiating Steps 1–3 of \[CN198, `con:polylog`\] with our parameters $e = m^(27)$, $N in [e m, 2 e m]$, $q in [m, 2m]$ prime, and $R_1 = R_0 + 2 q^2$ defines an explicit $poly(n)$-time bin-selection map $x mapsto C(x) subset.eq KK$ with $abs(C(x)) <= L$ for all $x in FF_2^n$ such that, for every affine source $X = x_0 + U$ with $dim U >= m^(31)$:
1. *(`lem:bins`).* For any subset $G subset.eq KK$ of size $abs(G) >= 2^(chi - 1)$ consisting of elements good for $U$,
   $ Pr[C(X) inter G = emptyset] <= 2^(-L\/2 - 1). $
   (In `lem:labels`, the $<= 2 L q <= m^2$ seeds have $<= m^3 \/ 4$ bits and codimension $<= 2 L q N <= m^3 e$, leaving dimension $>= m^(31) - m^3 e >= e$ and bias $<= 2^(-m^4)$.)
2. *(`lem:choice`).* For any fixed $d in FF_2^n$, there exists a partition $cal(P)$ of $FF_2^n$ into at most $2^(m\/4)$ sets $Z$, each equipped with a fixed bin $C_Z subset.eq KK$ of size $<= L$, such that: (a) every $Z in cal(P)$ is the common zero set of a family of $FF_2$-polynomials of degree at most $m^5$; and (b) with probability at least $1 - 2 dot 2^(-3m\/4)$ over $x ~ X$, *both* $C_(Z(x)) = C(x)$ and $C_(Z(x + d)) = C(x + d)$, where $Z(y) in cal(P)$ denotes the unique part containing $y$.
   (The proof of `lem:choice` in \[CN198\] chooses random hash tags $r_z in FF_2^m$; for each fixed $x$, failure at $x$ has probability $<= 2^(-3m\/4)$ and failure at $x + d$ has probability $<= 2^(-3m\/4)$, so a union bound and averaging fix a single partition $cal(P)$ succeeding on both $x$ and $x + d$ except with probability $2 dot 2^(-3m\/4)$.)

*Primitive 2.6 (Negligible-error two-source extractor \[CN197\]).* There exist absolute constants $C > 0$ and $c in (0, 1)$ such that for all sufficiently large $n$ and every $k_0 >= 2^(C sqrt(log n log log n))$ (with $k_0 <= n$), there is an explicit $poly(n)$-time two-source extractor $Ext: \{0,1\}^n times \{0,1\}^n -> \{0,1\}$ for min-entropy $k_0$ with error at most $delta := 2^(-k_0^c)$: for any two independent random variables $X, Y$ on $\{0,1\}^n$ with $H_infinity (X), H_infinity (Y) >= k_0$,
$ abs(EE[(-1)^(Ext(X, Y))]) <= 2 delta. $

= Proof of Theorem 1: Polylog-dimension directional affine extractors

== Parameter regime and explicit 4-round construction

Let $n$ be sufficiently large and $log^(120) n <= k <= n$. Set the parameters explicitly as follows:
- $chi := 6 ceil(log n)$ and $KK := FF_(2^chi)$, so $abs(KK) = 2^chi >= n^6$, with a fixed generator $theta$ of $KK^times$.
- Let $L >= 8 chi$ be the largest power of $2$ such that $m := 8 L chi$ satisfies $m^(31) <= k$. Since $k >= log^(120) n$ and $(64 chi^2)^(31) = Theta(log^(62) n) << log^(120) n$, such a power of $2$ exists and satisfies
  $ frac(1, 2) k^(1\/31) < m <= k^(1\/31), quad L = frac(m, 8 chi) = Omega(frac(k^(1\/31), log n)) = Omega(k^(89\/3720)), $
  because $log n <= k^(1\/120)$ and $1/31 - 1/120 = 89/3720 approx 0.02392 > 1/70 approx 0.01429$.
- Set $T := 6 m$, $R_0 := 8 T^2 = 288 m^2$, choose primes $q, q' in [m, 2m]$ (guaranteed by Bertrand's postulate and found in $poly(n)$ time), and set
  $ R_1 := R_0 + 2 q^2, quad R_2 := m^5, quad e := m^(27), quad R_3 := R_2 + 2 (q')^2 <= 2 m^5. $
- Find the least prime $N in [e m, 2 e m]$ by deterministic trial division; since $e m = m^(28) <= k^(28\/31) <= n^(28\/31) < n$, this takes $poly(n)$ time.
- Notice that $e n = m^(27) n <= n^(27\/31 + 1) < n^2 <= 2^(chi\/3)$, so by Primitive 2.3 at most $2^(m\/3)$ strings $v in FF_2^m$ fail to be good for any subspace $U' subset.eq FF_2^n$ of dimension $>= e$. Moreover, for every $R in [R_0, R_3]$, Primitive 2.4 yields bias $<= 2^(-m^4)$.

*Guardrail 1 (Canonical Injective Encoding and Cover-Free Polynomial Sets).* For any subset $C subset.eq KK$ of size $abs(C) <= L$, define its canonical encoding $enc(C) in \{0,1\}^b$ of fixed bit-length
$ b := L chi + ceil(log(L + 1)) = frac(m, 8) + ceil(log(L + 1)) $
as follows: write the exact cardinality $abs(C) in \{0, 1, dots, L\}$ in binary using $ceil(log(L + 1))$ bits, followed by the elements of $C$ listed in canonical lexicographic order over $FF_2^chi$, padded with $L - abs(C)$ blocks of $0^chi$ to total length $L chi = m/8$ bits.

*Lemma 3.1 (Injectivity and Cover-Free Separation).* The map $C mapsto enc(C)$ is injective on $\{C subset.eq KK : abs(C) <= L\}$. Moreover, $b < m/4 < m <= q'$. Identifying each $u in \{0,1\}^b$ with the integer polynomial $tilde(u)(t) := sum_(i=0)^(b-1) u_i t^i$ (reduced modulo $q'$ as a polynomial in $FF_(q')[t]$) and setting
$ S_u := \{a q' + (tilde(u)(a) mod q') : 0 <= a < q'\} subset.eq [0, (q')^2), $
we have $abs(S_u) = q' <= 2 m$, and every pair of distinct encodings $u != u'$ satisfies $deg(tilde(u) - tilde(u)') < m/4 < q'$ and
$ abs(S_u without S_(u')) > frac(3m, 4) >= 1. $

*Proof.* Injectivity holds because the prefix uniquely determines $abs(C)$, after which the first $abs(C)$ blocks of length $chi$ uniquely list the distinct elements of $C$ in sorted order (eliminating any ambiguity between $0^chi in C$ and zero-padding). Since $L >= 8 chi >= 48$ and $m = 8 L chi$, we have $ceil(log(L + 1)) < L < m/8$, whence $b = m/8 + ceil(log(L+1)) < m/4 < m <= q'$. For $u != u'$, the difference $tilde(u) - tilde(u') in FF_(q')[t]$ is a nonzero polynomial of degree at most $b - 1 < m/4$, so it has strictly fewer than $m/4$ roots in $FF_(q')$. Because $a mapsto a q' + (tilde(u)(a) mod q')$ is injective on $\{0, dots, q' - 1\}$, we have $abs(S_u) = q'$ and $abs(S_u inter S_(u')) < m/4$, whence
$ abs(S_u without S_(u')) = abs(S_u) - abs(S_u inter S_(u')) > q' - frac(m, 4) >= m - frac(m, 4) = frac(3m, 4) >= 1. $ #h(1fr) $square$

*The 4-round construction $DAExt$.* On input $x in FF_2^n$:
1. *(Rounds 1 & 2: Bin selection).* Run Steps 1–3 of \[CN198, `con:polylog`\] (Primitive 2.5) with parameters $e = m^(27)$, $N in [e m, 2 e m]$, $q in [m, 2m]$, and $R_1 = R_0 + 2 q^2$ to obtain the winning bin $C(x) subset.eq KK$ of size $abs(C(x)) <= L$, and compute its canonical injective encoding $u(x) := enc(C(x)) in \{0,1\}^b$ and index set $S_(u(x)) subset.eq [0, (q')^2)$ of size $q' <= 2 m$.
2. *(Round 3: Ascending-degree seeds).* For each $p in S_(u(x))$, compute the $m$-bit seed (viewed as a list of $8 L$ elements of $KK$)
   $ v_p (x) := B_(R_2 + p)(C(x), x) in FF_2^m. $
3. *(Round 4: Descending-degree output combiner).* Output
   $ DAExt(x) := plus.o.big_(p in S_(u(x))) B_(R_3 - p)(v_p (x), x) in FF_2^m. $

Notice the *strict degree-ladder separation*: for all $p, p' in [0, (q')^2)$,
$ m^5 < 2(R_2 + p) + 2 < 2(R_2 + p) + 3 < 2(R_3 - p') + 2 < 2(R_3 - p') + 3, $
with Round-3 degrees *ascending* in $p$ and Round-4 degrees *descending* in $p$ (so $p < p^* => 2(R_2 + p) + 3 < 2(R_2 + p^*) + 3$, while $p > p^* => 2(R_3 - p) + 3 < 2(R_3 - p^*) + 3$). Every step runs in deterministic $poly(n)$ time (at most $O(q 2^chi) + 2 q' = O(n^7)$ evaluations of $B_R$), and the output length is $r = m = Omega(k^(1\/31)) >= k^(1\/70)$.

== Simultaneous support pinning, folded Wronskian, and low-degree fibers (Guardrail 3)

Fix an affine source $X = x_0 + U$ with $dim U >= k >= m^(31)$ and a nonzero shift $d in FF_2^n without \{0\}$.

*Lemma 3.2 (Guardrail 3: Folded Reed–Solomon Wronskian and Nonzero Shift Evaluation).* Define the good-point set
$ G_d := \{z in KK : Ev_(z, e) "has rank" e "on" U "and" f_d (z) != 0\}. $
Then $abs(KK without G_d) <= e n + n < 2^(chi - 1)$. Consequently, with probability at least $1 - 2^(-L\/2)$ over $X$, *both* $C(X)$ and $C(X + d)$ intersect $G_d$; whenever $C inter G_d != emptyset$, the seed $C$ is good for $U$ ($rk(Ev_C |_U) >= e$) and satisfies $Ev_C (d) != 0$.

*Proof.* First, since $d != 0$, the polynomial $f_d (Z) = sum_(j=0)^(n-1) d_j Z^j in KK[Z]$ is nonzero of degree $< n$, so $f_d (z) = 0$ for at most $n - 1 < n$ elements $z in KK$. Second, since $dim U >= m^(31) >= e$, choose $e$ linearly independent vectors $w_1, dots, w_e in U$ and row-reduce them over $FF_2$ so that their polynomials $f_(w_1), dots, f_(w_e) in KK[Z]$ have strictly increasing degrees $0 <= d_1 < d_2 < dots < d_e < n$. Consider the folded Wronskian
$ W(Z) := det(f_(w_a)(theta^b Z))_(1 <= a <= e, thin 0 <= b < e) in KK[Z]. $
Its degree is at most $sum_(a=1)^e d_a < e n$. The coefficient of $Z^(d_1 + dots + d_e)$ in $W(Z)$ is the Vandermonde determinant
$ det((theta^(d_a))^b)_(1 <= a <= e, thin 0 <= b < e) = product_(1 <= a < a' <= e) (theta^(d_(a')) - theta^(d_a)), $
which is *nonzero* in $KK$ (even in characteristic $2$) because $theta$ has multiplicative order $2^chi - 1 >= n^6 - 1 > n > d_e$, so the elements $theta^(d_1), dots, theta^(d_e) in KK^times$ are pairwise distinct. Thus $W(Z)$ is a nonzero polynomial of degree $< e n$, hence vanishes at fewer than $e n$ elements of $KK$. Whenever $W(z) != 0$, $Ev_(z, e)$ is injective on $upright("span")\{w_1, dots, w_e\}$ and thus has rank $e$ on $U$. Combining both root bounds gives
$ abs(KK without G_d) <= e n + n < n^2 + n <= frac(1, 2) n^6 <= 2^(chi - 1) $
for all sufficiently large $n$, since $e = m^(27) <= n^(27\/31) < n$ and $2^chi >= n^6$. Hence $abs(G_d) >= 2^(chi - 1)$, and every element of $G_d$ is good for $U$. Because $X + d = (x_0 + d) + U$ has the *same* direction space $U$, applying Primitive 2.5(1) (`lem:bins`) to $X$ and to $X + d$ with a $2^(chi - 1)$-element subset $G subset.eq G_d$ and taking a union bound gives
$ Pr[C(X) inter G_d = emptyset "or" C(X + d) inter G_d = emptyset] <= 2 dot 2^(-L\/2 - 1) = 2^(-L\/2). $
Finally, if $z in C inter G_d$, then $rk(Ev_C |_U) >= rk(Ev_(z, e) |_U) = e$ and the $z$-block of $Ev_C (d)$ has first entry $f_d (z) != 0$, so $Ev_C (d) != 0$. #h(1fr) $square$

*Low-degree fiber decomposition via `lem:choice`.* Apply Primitive 2.5(2) to $X$ and $d$, obtaining a partition $cal(P)$ of $FF_2^n$ into at most $2^(m\/4)$ sets $Z$ (each defined as the common zero set of polynomials of degree $<= m^5$) with assigned bins $C_Z subset.eq KK$ ($abs(C_Z) <= L$) such that $C_(Z(X)) = C(X)$ and $C_(Z(X + d)) = C(X + d)$ simultaneously except with probability $2 dot 2^(-3m\/4)$. Define the surrogate outputs on $x in FF_2^n$ by replacing $C(x), C(x + d)$ with $C_(Z(x)), C_(Z(x + d))$:
$ Y_1 (x) := plus.o.big_(p in S_(enc(C_(Z(x))))) B_(R_3 - p)(B_(R_2 + p)(C_(Z(x)), x), x), quad Y_2 (x) := plus.o.big_(p in S_(enc(C_(Z(x + d))))) B_(R_3 - p)(B_(R_2 + p)(C_(Z(x + d)), x + d), x + d). $
Then $(Y_1 (X), Y_2 (X)) = (DAExt(X), DAExt(X + d))$ except with probability at most $2 dot 2^(-3m\/4)$.

Call a pair $(Z, Z') in cal(P) times cal(P)$ *good* if both $C_Z inter G_d != emptyset$ and $C_(Z') inter G_d != emptyset$, and define its *fiber*
$ W_(Z, Z') := Z inter (Z' + d) = \{x in FF_2^n : x in Z "and" x + d in Z'\}. $
Crucially, because $Z$ and $Z'$ are common zero sets of polynomials of degree $<= m^5$ (and shifting by $d$ preserves degree), *every fiber $W_(Z, Z')$ is the common zero set of a family of $FF_2$-polynomials of degree at most $m^5$*. The number of pairs $(Z, Z') in cal(P) times cal(P)$ is at most $(2^(m\/4))^2 = 2^(m\/2)$, and by Lemma 3.2 and Primitive 2.5(2),
$ Pr[(Z(X), Z(X + d)) "is not good"] <= 2^(-L\/2) + 2 dot 2^(-3m\/4). $
For each good pair $(Z, Z')$, write $C := C_Z$, $C' := C_(Z')$, $u := enc(C)$, $u' := enc(C')$, and $W := W_(Z, Z')$. By Lemma 3.1, $C != C'$ iff $u != u'$. We bound the statistical-distance contribution $Delta_W$ of $(Y_1 (X), Y_2 (X))$ restricted to $X in W$ in Case A ($C != C'$) and Case B ($C = C'$).

== Case A: Distinct encodings ($C != C'$) and pre-Fourier good-seed conditioning

Fix a good pair $(Z, Z')$ with $C != C'$, so $u != u'$. By Lemma 3.1, both $S_u without S_(u')$ and $S_(u') without S_u$ are nonempty; fix canonical distinguishing indices
$ p_1^* in S_u without S_(u'), quad p_2^* in S_(u') without S_u, $
which depend *only* on $(u, u')$ and are completely *independent* of any Fourier character $(c, c') in FF_2^(2m) without \{(0, 0)\}$. On $x in W$, write the Round-3 seeds as $v_p (x) := B_(R_2 + p)(C, x)$ for $p in S_u$ and $v'_p (x) := B_(R_2 + p)(C', x + d)$ for $p in S_(u')$, and collect all of them into the seed tuple
$ bold(v)(x) := ((v_p (x))_(p in S_u), (v'_p (x))_(p in S_(u'))). $
Because $abs(S_u) = abs(S_(u')) = q' <= 2 m$, the tuple $bold(v)(x)$ consists of exactly $2 q' <= 4 m$ seeds of $m$ bits each, i.e., at most $2 q' m <= 4 m^2$ bits in total (so $bold(v)(x)$ takes at most $2^(4 m^2)$ distinct values).

*Freezing higher-degree Round-4 terms.* Given any fixed seed tuple $bold(v) = ((v_p)_(p in S_u), (v'_p)_(p in S_(u')))$, define two subspaces of $U$:
$ U'_1 (bold(v)) := U inter inter.big_(p in S_u, thin p < p_1^*) ker(Ev_(v_p)) inter inter.big_(p in S_(u'), thin p < p_1^*) ker(Ev_(v'_p)), $
$ U'_2 (bold(v)) := U inter inter.big_(p in S_u, thin p < p_2^*) ker(Ev_(v_p)) inter inter.big_(p in S_(u'), thin p < p_2^*) ker(Ev_(v'_p)). $
Each map $Ev_zeta : FF_2^n -> FF_2^N$ has rank at most $N <= 2 e m$, and there are fewer than $2 q' <= 4 m$ maps in each intersection, so for both $i in \{1, 2\}$,
$ dim U'_i (bold(v)) >= dim U - 4 m dot (2 e m) >= m^(31) - 8 m^2 e = (m^4 - 8 m^2) e >= e. $
Observe that $U'_1 (bold(v))$ depends *only* on the prefix tuple $bold(v)_(< p_1^*)$ of seeds with index $p < p_1^*$, and on every coset of $U'_1 (bold(v))$, every Round-4 term $B_(R_3 - p)(v_p, x)$ ($p in S_u, p < p_1^*$) and $B_(R_3 - p)(v'_p, x + d)$ ($p in S_(u'), p < p_1^*$) is *constant* (since $Ev_(v'_p)(x + d) = Ev_(v'_p)(x) + Ev_(v'_p)(d)$ is constant on cosets of $ker(Ev_(v'_p))$). The symmetric statement holds for $U'_2 (bold(v))$.

*Pre-Fourier good-seed event $cal(G)$.* Define the good-seed event (a property of $bold(v)(X)$ alone, independent of $(c, c')$)
$ cal(G) := \{v_(p_1^*)(X) "is good for" U'_1 (bold(v)(X)) "and" v'_(p_2^*)(X) "is good for" U'_2 (bold(v)(X))\}. $
1. *Bounding the bad-seed probability.* Fix any prefix tuple $bold(v)_(< p_1^*)$ (at most $2^(4 m^2)$ choices), and let $W(bold(v)_(< p_1^*)) subset.eq W$ be the set of $x in W$ matching $bold(v)_(< p_1^*)$. Every equation defining $W(bold(v)_(< p_1^*))$ comes either from $W$ (degree $<= m^5$) or from a Round-3 seed $v_p (x) = v_p$ or $v'_p (x) = v'_p$ with $p < p_1^*$ (degree $<= 2(R_2 + p) + 3 < 2(R_2 + p_1^*) + 3$). Since $C$ is good for $U$, Primitive 2.4(2) applies to $v_(p_1^*)(X) = B_(R_2 + p_1^*)(C, X)$ on $W(bold(v)_(< p_1^*))$. Because $dim U'_1 >= e$, Primitive 2.3 shows that at most $2^(m\/3)$ strings $v in FF_2^m$ fail to be good for $U'_1$. Summing over all bad $v$ and all prefix tuples $bold(v)_(< p_1^*)$ gives
   $ Pr[X in W and v_(p_1^*)(X) "not good for" U'_1] <= 2^(-2m\/3) Pr[X in W] + 2^(4 m^2 + m\/3 - m^4). $
   Applying the identical argument to $v'_(p_2^*)(X) = B_(R_2 + p_2^*)(C', X + d)$ (using the shifted affine source $X' = X + d$, which has direction space $U$, and $C'$ good for $U$) and taking a union bound yields
   $ Pr[X in W and not cal(G)] <= 2 dot 2^(-2m\/3) Pr[X in W] + 2^(4 m^2 + m\/3 + 1 - m^4). $

2. *Fourier inversion on $W inter cal(G)$.* Fix any nonzero $(c, c') in FF_2^(2m) without \{(0, 0)\}$ and any fixed seed tuple $bold(v)$ satisfying $cal(G)$. Let $W(bold(v)) subset.eq W$ be the set of $x in W$ with $bold(v)(x) = bold(v)$. Every equation defining $W(bold(v))$ has degree at most $max(m^5, 2(R_2 + (q')^2 - 1) + 3) < 2(R_3 - p^*) + 3$ for every $p^* in [0, (q')^2)$.
   - If $c != 0$: on every coset of $U'_1 (bold(v))$, all Round-4 terms with $p < p_1^*$ are constant, the unique term with $p = p_1^*$ is $chevron.l c, B_(R_3 - p_1^*)(v_(p_1^*), x) chevron.r$ (since $p_1^* in.not S_(u')$), and all Round-4 terms with $p > p_1^*$ have degree $<= 2(R_3 - p) + 3 < 2(R_3 - p_1^*) + 3$. Since $v_(p_1^*)$ is good for $U'_1 (bold(v))$, Primitive 2.4(1) gives
     $ abs(EE[bold(1)_(W(bold(v)))(X) dot (-1)^(chevron.l c, Y_1 (X) chevron.r + chevron.l c', Y_2 (X) chevron.r)]) <= 2^(-m^4). $
   - If $c = 0$ and $c' != 0$: the symmetric argument on $U'_2 (bold(v))$ with $p_2^* in S_(u') without S_u$ and $X' = X + d$ gives the exact same bound $<= 2^(-m^4)$.
   Summing over all at most $2^(4 m^2)$ tuples $bold(v)$ in $cal(G)$ yields
   $ abs(EE[bold(1)_(W inter cal(G))(X) dot (-1)^(chevron.l c, Y_1 (X) chevron.r + chevron.l c', Y_2 (X) chevron.r)]) <= 2^(4 m^2 - m^4). $
   Applying Lemma 2.2 (Vazirani XOR Lemma on $FF_2^(2m)$, factor $2^m$) yields total variation contribution on $W$:
   $ Delta_W <= Pr[X in W and not cal(G)] + 2^(m + 4 m^2 - m^4) <= 2 dot 2^(-2m\/3) Pr[X in W] + 2^(4 m^2 + m\/3 + 1 - m^4) + 2^(m + 4 m^2 - m^4). $

== Case B: Colliding encodings ($C = C'$)

Fix a good pair $(Z, Z')$ with $C = C'$ (so $u = u'$ and $S_u = S_(u')$). Let $p_min := min S_u$ be the *minimum* index in $S_u$, which corresponds to the *highest* Round-4 degree $2(R_3 - p_min) + 3$; there are no Round-4 terms in $S_u$ with $p < p_min$. On $x in W$, write $v_p (x) := B_(R_2 + p)(C, x)$ and $v'_p (x) := B_(R_2 + p)(C, x + d)$ for $p in S_u$, forming a seed tuple $bold(v)(x)$ of $2 q' m <= 4 m^2$ bits.

*Joint uniformity of $(v_(p_min)(X), v'_(p_min)(X))$ and bad-pair set $B_"pair"$.* Because $C inter G_d != emptyset$, we have *both* $rk(Ev_C |_U) >= e$ and $Ev_C (d) != 0$. Moreover, every equation defining $W = Z inter (Z' + d)$ has degree $<= m^5 < 2(R_2 + p_min) + 2$. Applying Primitive 2.4(3) (`thm:polynomial`(i)–(ii)) at $R = R_2 + p_min$ gives, for every pair $(v, v') in FF_2^m times FF_2^m$,
$ abs(Pr[X in W and (v_(p_min)(X), v'_(p_min)(X)) = (v, v')] - 2^(-2m) Pr[X in W]) <= 2^(-m^4). $
Define the bad-pair set
$ B_"pair" := \{(v, v') in FF_2^m times FF_2^m : v "is not good for" U inter ker(Ev_(v')) "or" v' "is not good for" U inter ker(Ev_v)\}. $
For every fixed $v' in FF_2^m$, the subspace $U inter ker(Ev_(v'))$ has dimension at least $dim U - N >= m^(31) - 2 e m >= e$, so by Primitive 2.3 at most $2^(m\/3)$ strings $v in FF_2^m$ fail to be good for $U inter ker(Ev_(v'))$ (note this automatically excludes $v = v'$, since $Ev_(v')$ vanishes on $ker(Ev_(v'))$). Symmetrically, for each fixed $v$, at most $2^(m\/3)$ strings $v'$ fail to be good for $U inter ker(Ev_v)$. Hence $abs(B_"pair") <= 2 dot 2^m dot 2^(m\/3) = 2^(4m\/3 + 1)$.

Define the good-seed event $cal(G)_B := \{(v_(p_min)(X), v'_(p_min)(X)) in.not B_"pair"\}$, which is independent of $(c, c')$. Summing the joint-uniformity bound over $(v, v') in B_"pair"$ gives
$ Pr[X in W and not cal(G)_B] <= frac(abs(B_"pair"), 2^(2m)) Pr[X in W] + abs(B_"pair") dot 2^(-m^4) <= 2 dot 2^(-2m\/3) Pr[X in W] + 2^(4m\/3 + 1 - m^4). $

*Fourier inversion on $W inter cal(G)_B$.* Fix any nonzero $(c, c') in FF_2^(2m) without \{(0, 0)\}$ and any fixed seed tuple $bold(v)$ with $(v_(p_min), v'_(p_min)) in.not B_"pair"$. Every equation defining $W(bold(v)) subset.eq W$ has degree at most $max(m^5, 2(R_2 + (q')^2 - 1) + 3) < 2(R_3 - p_min) + 3$.
- If $c != 0$: work on the subspace $U'' := U inter ker(Ev_(v'_(p_min)))$. Since $(v_(p_min), v'_(p_min)) in.not B_"pair"$, the seed $v_(p_min)$ is good for $U''$. On every coset of $U''$, the competing $p_min$-term $chevron.l c', B_(R_3 - p_min)(v'_(p_min), x + d) chevron.r$ is *constant* (degree $0$), while every remaining Round-4 term has index $p > p_min$ and hence degree $<= 2(R_3 - p) + 3 < 2(R_3 - p_min) + 3$. Primitive 2.4(1) therefore gives
  $ abs(EE[bold(1)_(W(bold(v)))(X) dot (-1)^(chevron.l c, Y_1 (X) chevron.r + chevron.l c', Y_2 (X) chevron.r)]) <= 2^(-m^4). $
- If $c = 0$ and $c' != 0$: working symmetrically on $U''' := U inter ker(Ev_(v_(p_min)))$ with $X' = X + d$ and $v'_(p_min)$ good for $U'''$ gives the same bound $<= 2^(-m^4)$.

Summing over all at most $2^(4 m^2)$ tuples $bold(v)$ in $cal(G)_B$ and applying Lemma 2.2 on $FF_2^(2m)$ yields
$ Delta_W <= 2 dot 2^(-2m\/3) Pr[X in W] + 2^(4m\/3 + 1 - m^4) + 2^(m + 4 m^2 - m^4). $

== Combining all fibers and final error bound

Summing the fiber errors over all at most $2^(m\/2)$ good pairs $(Z, Z') in cal(P) times cal(P)$ (using $sum_((Z, Z') "good") Pr[X in W_(Z, Z')] <= 1$), adding the surrogate error $2 dot 2^(-3m\/4)$ and the non-good-pair probability $2^(-L\/2) + 2 dot 2^(-3m\/4)$ gives
$ Delta((DAExt(X), DAExt(X + d)), Unif_(2m)) <= 2^(-L\/2) + 4 dot 2^(-3m\/4) + 2 dot 2^(-2m\/3) + 2^(m\/2) (2^(4 m^2 + m\/3 + 1 - m^4) + 2^(m + 4 m^2 - m^4)) $
(noting $4m/3 + 1 <= 4 m^2 + m/3 + 1$). Check each term for $k >= log^(120) n$ and $n$ sufficiently large:
- $L/2 = Omega(k^(89\/3720)) >> k^(1\/70)$ since $89/3720 approx 0.02392 > 1/70 approx 0.01429$, so $2^(-L\/2) <= frac(1, 3) 2^(-k^(1\/70))$.
- $(2m)/3 = Omega(k^(1\/31)) >> k^(1\/70)$ and $3m/4 > 2m/3$, so $4 dot 2^(-3m\/4) + 2 dot 2^(-2m\/3) <= frac(1, 3) 2^(-k^(1\/70))$.
- Since $m^4 / 2 > 2 m + 4 m^2$ for $m >= 20$, the final sum is at most $2^(-m^4\/2) <= frac(1, 3) 2^(-k^(1\/70))$.
Summing the three bounds gives total error $epsilon <= 2^(-k^(1\/70))$, completing the proof of Theorem 1. #h(1fr) $square$

= Proof of Corollary 1.1: SROLBP lower bounds

We give a self-contained proof of the SROLBP correlation bound from a directional affine extractor (following \[GPT22, LZ24\]), cutting on *frontier edges* so that $dim upright("Pre")$ cannot overshoot $n - k$ in a DAG.

*Proposition 4.1.* Let $f: FF_2^n -> \{0,1\}$ be a directional affine extractor for dimension $k$ with error $epsilon$ (meaning $(f(X), f(X+d)) scripts(approx)_epsilon Unif_2$ for all dim-$k$ affine sources $X$ and all $d != 0$). Then every $SROLBP$ $P$ of size $S$ satisfies
$ abs(EE_(x ~ FF_2^n)[(-1)^(P(x) + f(x))]) <= sqrt(2 S dot 2^(-(n - k))) + sqrt(2 epsilon). $

*Proof.* We may assume $k < n$ and $2 epsilon <= 1$ (otherwise the right-hand side is at least $1$ and the bound is trivial). At the source $s$ of $P$, $upright("Pre")(s) = \{0\}$, so $dim upright("Pre")(s) = 0 < n - k$. On each input $x in FF_2^n$, follow the computation path of $P(x)$ from $s$ until the *first* node $v$ such that either (i) $v$ is a sink with $dim upright("Pre")(v) < n - k$, or (ii) $dim upright("Pre")(v) >= n - k$. In case (ii), let $e = (u, v)$ be the incoming edge by which $x$ enters $v$; then $dim upright("Pre")(u) < n - k <= dim upright("Pre")(v)$. Let $B_v subset.eq FF_2^n$ be the set of inputs stopping at a category-(i) sink $v$, and let $B_e subset.eq FF_2^n$ be the set of inputs entering category (ii) through the frontier edge $e = (u, v)$. The sets $\{B_v\}_v union \{B_e\}_e$ partition $FF_2^n$, so $sum_v Pr[B_v] + sum_e Pr[B_e] = 1$. Since each internal node has out-degree $2$, there are at most $2 S$ frontier edges $e$.

For a category-(i) sink $v$, membership in $B_v$ depends only on queries in $upright("Pre")(v)$, so $B_v$ is a disjoint union of cosets of $upright("Pre")(v)^perp$, each an affine subspace of dimension $n - dim upright("Pre")(v) > k$ (in particular $>= k$) on which $P$ is constant. Since the marginal $f(X)$ is $epsilon$-close to $Unif_1$ on every dim-$k$ affine subspace, its correlation contribution satisfies $abs(C_v) <= Pr[B_v] dot 2 epsilon <= Pr[B_v] sqrt(2 epsilon)$.

Now fix a frontier edge $e = (u, v)$ with $dim upright("Pre")(u) < n - k <= dim upright("Pre")(v)$, and let $H_e := upright("Pre")(u) + upright("span")\{ell_u\}$. Then $H_e subset.eq upright("Pre")(v)$ and
$ dim H_e <= dim upright("Pre")(u) + 1 <= n - k <= dim upright("Pre")(v). $
Choose any subspace $tilde(H)_e$ satisfying $H_e subset.eq tilde(H)_e subset.eq upright("Pre")(v)$ and $dim tilde(H)_e = n - k$. By the strongly read-once condition at $v$, $upright("Pre")(v) inter upright("Post")(v) = \{0\}$, hence $tilde(H)_e inter upright("Post")(v) = \{0\}$. Extending bases of $tilde(H)_e$ and $upright("Post")(v)$ to a basis of $(FF_2^n)^*$ induces a dual direct-sum decomposition
$ FF_2^n = U_1 plus.o U_2 plus.o U_3, $
where $dim U_1 = dim tilde(H)_e = n - k$, $dim U_2 = dim upright("Post")(v)$, and $dim(U_2 plus.o U_3) = k$. Every query determining $B_e$ lies in $H_e subset.eq tilde(H)_e$ and hence depends only on $x_1 in U_1$, so $bold(1)_(B_e)(x_1 + x_2 + x_3) = alpha(x_1)$ for some $alpha: U_1 -> \{0,1\}$ with $EE_(x_1)[alpha(x_1)] = Pr[B_e]$. Every query in the sub-program $P_v$ rooted at $v$ lies in $upright("Post")(v)$ and hence depends only on $x_2 in U_2$, so $P_v (x_1 + x_2 + x_3) = beta(x_2)$ for some $beta: U_2 -> \{0,1\}$.

Applying Cauchy–Schwarz over $x_2 in U_2$ to the contribution $C_e := EE[bold(1)_(B_e)(x) (-1)^(P_v (x) + f(x))]$ yields
$ C_e^2 = (EE_(x_2)[(-1)^(beta(x_2)) EE_(x_1, x_3)[alpha(x_1) (-1)^(f(x_1 + x_2 + x_3))]])^2 <= EE_(x_2)[(EE_(x_1, x_3)[alpha(x_1) (-1)^(f(x_1 + x_2 + x_3))])^2]. $
Expanding the square and writing $z := x'_3 - x_3 in U_3$ and $d := (x'_1 - x_1) + z$ gives
$ C_e^2 <= EE_(x_1, x'_1, z)[alpha(x_1) alpha(x'_1) dot EE_(x_2, x_3)[(-1)^(f(x_1 + x_2 + x_3) + f(x_1 + x_2 + x_3 + d))]]. $
Because $U_1 inter U_3 = \{0\}$, we have $d = 0$ iff $x_1 = x'_1$ and $z = 0$, an event of probability
$ EE_(x_1, x'_1, z)[alpha(x_1) alpha(x'_1) bold(1)_(x_1 = x'_1 and z = 0)] = Pr[B_e] dot 2^(-(n - k) - dim U_3) <= Pr[B_e] dot 2^(-(n - k)). $
Whenever $d != 0$, $X = x_1 + x_2 + x_3$ (for uniform $(x_2, x_3) in U_2 plus.o U_3$) is an affine source of dimension $k$, so the directional affine extractor property implies $abs(EE_(x_2, x_3)[(-1)^(f(X) + f(X + d))]) <= 2 epsilon$. Hence
$ C_e^2 <= Pr[B_e] dot 2^(-(n - k)) + Pr[B_e]^2 dot 2 epsilon, $
and therefore $abs(C_e) <= sqrt(Pr[B_e] dot 2^(-(n - k))) + Pr[B_e] sqrt(2 epsilon)$. Summing over all category-(i) sinks $v$ and all at most $2 S$ frontier edges $e$, and applying Cauchy–Schwarz ($sum_e sqrt(Pr[B_e]) <= sqrt(2 S sum_e Pr[B_e]) <= sqrt(2 S)$), yields
$ abs(EE[(-1)^(P(x) + f(x))]) <= sum_v abs(C_v) + sum_e abs(C_e) <= sqrt(2 S dot 2^(-(n - k))) + sqrt(2 epsilon). $ #h(1fr) $square$

*Proof of Corollary 1.1.* Let $f(x) = DAExt(x)_1$ from Theorem 1, with $epsilon <= 2^(-k^(1\/70))$. For any $SROLBP$ $P$ of size $S <= 2^(n - k - k^(1\/70))$, Proposition 4.1 gives
$ abs(EE[(-1)^(P(x) + f(x))]) <= sqrt(2) dot 2^(-k^(1\/70)\/2) + sqrt(2) dot 2^(-k^(1\/70)\/2) = 2 sqrt(2) dot 2^(-k^(1\/70)\/2) = 2^(-Omega(k^(1\/70))). $
Setting $k = ceil(log^(120) n)$ yields $k^(1\/70) = Theta(log^(12\/7) n)$, size $2^(n - O(log^(120) n))$, and correlation $2^(-Omega(log^(12\/7) n))$. #h(1fr) $square$

= Proof of Theorem 2: Low-degree correlation and hybrid $PDT_(n-k) compose ACz[2]$

*Part 1 (Zero-modification corollary of `000198` `con:polylog`).* In \[CN198, `con:polylog`\], for $log^(100) n <= k <= n$, the construction uses internal parameter $m = Omega(k^(1\/28))$ and outputs $B_(m^5)(C(x), x)$, which is analyzed via `lem:choice` (partitioning $FF_2^n$ into at most $2^(m\/4)$ sets $Z$ defined by equations of degree $<= m^5$) and `lem:seeded`(i) at degree parameter $R = m^5$, which tolerates any $FF_2$-polynomial perturbation of degree strictly less than $2 m^5 + 3 = Omega(k^(5\/28))$ on every affine subspace of dimension $>= k$. Because carrying a fixed external polynomial $Q(x)$ of degree $< 2 m^5 + 3$ through `lem:seeded`(i) requires zero modification to the construction or its parameters, the first output bit $f: FF_2^n -> \{0,1\}$ satisfies
$ abs(EE_(x ~ A)[(-1)^(f(x) + Q(x))]) <= 2^(-k^(1\/60)) $
for every affine subspace $A subset.eq FF_2^n$ of dimension $>= k$ and every $FF_2$-polynomial $Q$ of degree $< 2m^5 + 3 = Omega(k^(5\/28))$.

*Part 2 (Hybrid $PDT_(n-k) compose ACz_d [2]$ correlation bound).* Fix an integer depth $d >= 1$, and let $n >= n_0(d)$ be sufficiently large (depending on $d$) so that $k >= log^(100) n$ satisfies $c_d k^(5\/(28d)) >= 2$ for the constant $c_d > 0$ chosen below. Let $T$ be a parity decision tree of depth at most $n - k$ whose leaves are depth-$d$ $ACz[2]$ circuits of size at most $S$. The leaves of $T$ partition $FF_2^n$ into disjoint affine subspaces $\{A_ell\}_ell$, each of codimension at most $n - k$, hence $dim(A_ell) >= k$. Let $C_ell$ be the depth-$d$, size-$S$ $ACz[2]$ circuit attached to leaf $ell$.

By the Razborov–Smolensky polynomial approximation theorem \[Raz87, Smo87\], for any error parameter $gamma in (0, 1\/2)$, there is a random $FF_2$-polynomial $bold(Q)_ell$ of degree at most $(C_0 log(S\/gamma))^d$ (for an absolute constant $C_0 > 0$) such that $Pr[bold(Q)_ell (x) != C_ell (x)] <= gamma$ for every $x in FF_2^n$. By averaging over the randomness of $bold(Q)_ell$, there exists a deterministic polynomial $Q_ell$ of degree at most $(C_0 log(S\/gamma))^d$ such that
$ Pr_(x ~ A_ell)[Q_ell (x) != C_ell (x)] <= gamma. $
Choose $gamma := 2^(-c_d k^(5\/(28d))) < 1/2$ and assume $S <= 2^(c_d k^(5\/(28d)))$ for a sufficiently small constant $c_d > 0$ depending only on $d$. Then
$ deg(Q_ell) <= (C_0 log(S\/gamma))^d <= (2 C_0 c_d)^d k^(5\/28) < 2m^5 + 3. $
Applying Part 1 to $Q_ell$ on the affine subspace $A_ell$ gives
$ abs(EE_(x ~ A_ell)[(-1)^(f(x) + C_ell (x))]) <= 2 gamma + abs(EE_(x ~ A_ell)[(-1)^(f(x) + Q_ell (x))]) <= 2 dot 2^(-c_d k^(5\/(28d))) + 2^(-k^(1\/60)). $
Averaging over the partition $\{A_ell\}_ell$ of $FF_2^n$ and choosing $c'_d > 0$ sufficiently small (using $n >= n_0(d)$ to absorb the factor of $3$) yields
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

*Proof of Theorem 3.* Let $2 dot 2^(C sqrt(log n log log n)) <= k <= n$ and set $k_0 := k/2 >= 2^(C sqrt(log n log log n))$ (note $k_0 <= n/2 <= n$). Instantiate Primitive 2.6 (\[CN197\]) at min-entropy threshold $k_0$, obtaining an explicit polynomial-time two-source extractor $Ext: \{0,1\}^n times \{0,1\}^n -> \{0,1\}$ with error at most $delta := 2^(-k_0^c) = 2^(-Omega(k^c))$, where $c in (0, 1)$. Because $k_0^c <= k_0 = k/2$, we have $K^(-1\/2) = 2^(-k\/2) <= 2^(-k_0^c) < 2 delta$. Let $M(x, y) = (-1)^(Ext(x, y))$, and fix any $K times K$ submatrix $M'$ of $M$ with $K = 2^k$, indexed by $R, C subset.eq \{0,1\}^n$ of size $K$.

For any subsets $A subset.eq R$ and $B subset.eq C$:
- If $abs(A) >= 2^(k_0) = sqrt(K)$ and $abs(B) >= 2^(k_0) = sqrt(K)$, then the uniform distributions on $A$ and $B$ are independent $n$-bit sources of min-entropy at least $k_0$, so Primitive 2.6 gives $abs(sum_(x in A, y in B) M'(x, y)) <= 2 delta abs(A) abs(B) <= 2 delta K^2$.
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

The accompanying Lean 4.36 module `DirectionalAffineSrolbp.lean` (built against Mathlib with `warningAsError = true`, zero `sorry`, and standard axioms only) provides machine-checked verification of the following core algebraic, combinatorial, arithmetic, and spectral lemmas used in this paper:
- *Cover-free polynomial separation (`cover_free_poly_diff_card`, `cover_free_poly_diff_nonempty`, `cover_free_size_ge_one`):* Verifies that over any finite field $FF$, distinct polynomials of degree $< d <= abs(FF)$ disagree on strictly more than $abs(FF) - d$ points, yielding $abs(S_u without S_(u')) >= 3m/4 >= 1$ for $q' >= m >= 4$.
- *Guardrail 3 root-counting bound (`guardrail3_bad_points_bound`):* Verifies that for any nonzero polynomials $W, f_d in KK[Z]$ of degrees $< e n$ and $< n$, at most $e n + n$ elements of $KK$ are roots of $W$ or $f_d$.
- *Reversed-degree ladder, codimension survival, and error-exponent arithmetic (`round3_lt_round4_degree`, `round4_desc_lt_pstar`, `caseB_degree_separation`, `caseA_subspace_dim_ge_e`, `caseB_subspace_dim_ge_e`, `t_threshold_bound`, `polylog_dim_error_bound`, `round4_fourier_bias_le`, `exponent_gap_check`):* Verifies the strict degree inequalities of Rounds 3–4, subspace dimension survival $>= e$ after subtracting $4 m (2 e m)$ (Case A) or $2 e m$ (Case B) from $m^(31)$, the threshold $3 N <= 6 m e$, the pre-Fourier exponent $2 m + 4 m^2 < m^4 / 2$, and $1/31 - 1/120 > 1/70$.
- *Complete Grothendieck-free cut-norm to spectral-norm bound and sign-rank arithmetic (`cut_norm_to_infty_one_norm`, `cut_norm_truncation_split`, `cut_norm_to_spectral_norm`, `forster_sign_rank_lower`, `min_entropy_shift_check`):* Verifies the complete proof of Lemma 6.1 directly from the $\{0, 1\}$-subset cut-norm bound $cutnorm(M') <= 2 delta K^2$ (via the $4$-way sign decomposition and $[0, 1]^K -> \{0, 1\}^K$ extremum step, giving $infinity -> 1$ norm $<= 8 delta K^2$) to $abs(x^top M' y) <= 6 (2 delta)^(1\/3) K$, together with the Forster sign-rank division and min-entropy shift inequality.

The underlying base extractors `000198` (`lem:bins`, `thm:polynomial`, `con:polylog`) and `000197` are independently machine-checked in Lean 4 within `anthropics/crypto-notes` \[CN197, CN198\]. The bit-level prefix encoding $C mapsto enc(C)$, the folded Wronskian non-vanishing, the end-to-end assembly of the directional Fourier inversion, the SROLBP frontier-edge reduction (Proposition 4.1), Razborov–Smolensky approximation (Theorem 2), and the classical Forster, Paturi–Simon, and Linial–Shraibman theorems (Theorem 3) are proved mathematically in Sections 3–6 and remain to be unified in Lean.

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
