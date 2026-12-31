#let author = "Daniel Berlin"
#let title = "An exp(Omega(N^(1/4) / sqrt(ln N))) Monotone Real Circuit Lower Bound in P via Monotonized Sudan List-Decoding"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.78in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let FF = $bb(F)$
#let F2 = $bb(F)_2$
#let FQ = $bb(F)_Q$
#let RR = $bb(R)$
#let NN = $bb(N)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let calA = $cal(A)$
#let calD = $cal(D)$
#let calF = $cal(F)$
#let calG = $cal(G)$
#let calL = $cal(L)$
#let calP = $cal(P)$
#let calR = $cal(R)$
#let calS = $cal(S)$
#let calU = $cal(U)$
#let calX = $cal(X)$
#let fGS = $f_"GS"$
#let gout = $g_"out"$
#let gtildeout = $tilde(g)_"out"$
#let Hold = $H_"old"$
#let Hnew = $H_"new"$
#let Mmax = $M_"max"$
#let deg = $op("deg")$
#let graph = $op("graph")$
#let poly = $op("poly")$
#let supp = $op("supp")$
#let ev = $op("ev")$
#let Pclass = $sans("P")$
#let NPclass = $sans("NP")$
#let AC0 = $sans("AC")^0$

#align(center)[
  #text(size: 14.0pt, weight: "bold", hyphenate: false)[
    An $exp(Omega(N^(1\/4) \/ sqrt(ln N)))$ Monotone Real Circuit Lower Bound in $Pclass$ \
    via Monotonized Sudan List-Decoding
  ]

  #v(0.35em)
  #author#footnote[The monotone circuit bounds are formalized in Lean assuming the robust sunflower theorem. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/monotone-p-sudan-rs")[github.com/dberlin/random-agent-research/tree/main/monotone-p-sudan-rs].] \
  27 December 2026
]

#v(0.45em)

*Abstract.* Without a density threshold, deciding whether a subset $S_x subset.eq FQ times FQ$ contains the graph of a low-degree univariate polynomial over $FQ$ is Andreev's (1985) polynomial function, for which Alon and Boppana (1987) proved an $exp(Omega(N^(1\/4 - o(1))))$ monotone Boolean circuit lower bound in $NPclass$. We show that adjoining a simple cardinality threshold—accepting $x in {0, 1}^N$ iff either $|S_x| > Mmax := floor(Q^2 \/ (3 d))$ or $S_x subset.eq FQ times FQ$ contains the graph of a polynomial $P in FQ[X]$ of degree at most $d = Theta(sqrt(Q \/ ln Q))$ (with $Q = 2^(floor((1\/2) log_2 N))$)—places this monotone function $fGS : {0, 1}^N -> {0, 1}$ in deterministic polynomial time ($Pclass$) while proving an $exp(Omega(N^(1\/4) \/ sqrt(ln N)))$ lower bound not only for monotone Boolean circuits, but for *arbitrary monotone real circuits* (Pudlák 1997, where every fan-in-$2$ gate computes an arbitrary coordinatewise non-decreasing function $phi : RR^2 -> RR$), and in fact even for *randomized* constant-error monotone real circuits against the sparse $p$-biased NO-distribution ($p = 1\/(6 d)$). Monotonicity is immediate, while deterministic $poly(N)$-time decidability follows from Sudan's ($r = 1$) bivariate interpolation algorithm combined with a characteristic-$2$-safe Roth–Ruckenstein root-finding procedure using brute-force univariate root search over $FQ$. For the lower bound, we give a self-contained real-valued robust-sunflower approximation argument—acknowledging prior work of Mohamed (2026), who transferred the Rao / Bell–Chueluecha–Warnke / Cavalar–Kumar–Rossman robust-sunflower method to monotone real gates on the unthresholded $NPclass$ Reed–Solomon graph function, and earlier real-valued sunflower/limit criteria of Pudlák (1997), Haken–Cook (1999), and Jukna (1999)—paired with a zero-$p^k$-loss output-gate dichotomy that handles sparse NO-distributions and randomized monotone real circuits simultaneously. Relative to published monotone Boolean and monotone real circuit lower bounds in $Pclass$—notably Tardos (1988) and Pudlák (1997) at $exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$, Garg–Göös–Kamath–Sokolov (2018/2020) at $exp(N^epsilon)$ for a small unspecified $epsilon > 0$, and Cavalar–Göös–Riazanov–Sofronova–Sokolov (2025/2026) at $exp(Omega(N^(1\/6 - o(1))))$ for Bipartite Perfect Matching—this raises the explicit exponent in $Pclass$ from $1\/6$ to $1\/4$. As an immediate proof-complexity application, combining $fGS in Pclass$ with a $y <= x <= z$ Tseitin monotonicity encoding and Pudlák's monotone feasible interpolation yields an explicit $poly(N)$-size unsatisfiable CNF requiring Cutting Planes refutation length $exp(Omega(N^(1\/4) \/ sqrt(ln N)))$ in its $N$ shared variables (and $exp(Omega(M^(Omega(1))))$ in total CNF size $M$). Finally, we prove three sharpness barriers showing why folded Reed–Solomon codes (exponent $s\/(s+1)^2$, uniquely maximized at $s = 1$) and one-point algebraic-geometry codes in the non-special Riemann–Roch regime hit the same $1\/4$ exponent ceiling, while the general robust-sunflower method caps at $exp(O(sqrt(N ln N)))$ even in $NPclass$.

= Introduction and main results

Understanding the maximal possible separation between polynomial-size general circuits (or deterministic polynomial time $Pclass$) and monotone circuits—both monotone Boolean circuits (built from fan-in-$2$ $and$ and $or$ gates) and *monotone real circuits* (introduced by Pudlák \[21\], where every fan-in-$2$ gate computes an arbitrary coordinatewise non-decreasing function $phi : RR^2 -> RR$)—is a central problem in circuit and proof complexity. In 1985, Razborov \[1, 2\] and Andreev \[3\] introduced the approximation method and established the first superpolynomial and exponential monotone Boolean circuit lower bounds: Razborov proved $N^(Omega(log N))$ for Clique (in $NPclass$) and for Bipartite Perfect Matching (in $Pclass$), while Andreev \[3\] introduced the polynomial-graph containment function over finite fields and proved an $exp(Omega(N^(1\/8 - epsilon)))$ lower bound in $NPclass$. Alon and Boppana \[4\] sharpened the Clique lower bound to $exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$ (on $N = binom(v, 2)$ edge variables) and strengthened the bound for Andreev's polynomial function in $NPclass$ to $exp(Omega(N^(1\/4 - o(1))))$. Tardos \[5\] transferred the Clique exponent to $Pclass$ via the Lovász $theta.alt$-function, achieving $exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$ in $Pclass$.

Pudlák \[21\] introduced monotone real circuits in order to prove exponential lower bounds on Cutting Planes refutations via monotone feasible interpolation, lifting the Clique–Coloring / Lovász $theta.alt$-sandwich bound of $exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$ to monotone real circuits; Haken and Cook \[22\] and Jukna \[23\] subsequently developed general real-valued bottleneck and limit criteria for monotone real circuits. In the Boolean setting, monotone lower bounds in $NPclass$ advanced substantially: Harnik and Raz \[6\] reached $exp(Omega((N \/ log N)^(1\/3)))$, and following the breakthrough on the sunflower conjecture by Alweiss, Lovett, Wu, and Zhang \[7\] (simplified by Rao \[8\] and sharpened by Bell, Chueluecha, and Warnke \[9\]), Cavalar, Kumar, and Rossman \[10\] combined robust sunflowers with the approximation method to obtain $exp(Omega(N^(1\/2 - o(1))))$ for an explicit function in $NPclass$. Recently, Mohamed \[25\] transferred the robust-sunflower approximation method of \[8, 9, 10\] to arbitrary constant-arity monotone real gates on the unthresholded $NPclass$ Reed–Solomon polynomial-graph function against a uniform NO-distribution, obtaining $exp(Omega(N^(1\/2) \/ ln N))$ for monotone real circuits in $NPclass$.

For functions in $Pclass$, however, published explicit exponents for both monotone Boolean and monotone real circuits have remained at or below $1\/6$: Garg, Göös, Kamath, and Sokolov \[11\] obtained $exp(N^epsilon)$ for a small unspecified constant $epsilon > 0$ for lifted $bb(Z)_2$-Tseitin / 3XOR-SAT (in $plus.o sans("L") subset.eq sans("NC")^2 subset.eq Pclass$) via Resolution-to-monotone-circuit lifting; Cavalar and Oliveira \[12\] established quasipolynomial separations against $AC0$ and exponential separations for $AC0[plus.o]$; and Cavalar, Göös, Riazanov, Sofronova, and Sokolov \[13\] resolved Razborov's forty-year open problem for Bipartite Perfect Matching on $n$-vertex graphs ($N = n^2$ input bits), proving $exp(Omega(n^(1\/3 - o(1)))) = exp(Omega(N^(1\/6 - o(1))))$. Table 1 summarizes these published milestones alongside the present result.

#block(breakable: false)[
#align(center)[
#set text(size: 7.8pt)
#set par(justify: false)
#table(
  columns: (1.42in, 0.50in, 0.72in, 1.38in, 1.38in, 1.10in),
  align: (left, center, center, left, left, left),
  stroke: 0.4pt,
  inset: 3.1pt,
  [*Reference*], [*Class*], [*Model*], [*Explicit function*], [*Circuit lower bound*], [*Core technique*],
  [Razborov (1985) \[2\]], [$Pclass$], [Boolean], [Perfect Matching ($N = n^2$)], [$N^(Omega(log N))$], [Approximation],
  [Andreev \[3\]; Alon–Boppana \[4\]], [$NPclass$], [Boolean], [Poly. graph $subset.eq FQ^2$ (unthresh.)], [$exp(Omega(N^(1\/4 - o(1))))$], [Classical sunflowers],
  [Tardos (1988) \[5\]], [$Pclass$], [Boolean], [Lovász $theta.alt$-sandwich ($N = binom(v, 2)$)], [$exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$], [Alon–Boppana + SDP],
  [Pudlák (1997) \[21\]], [$Pclass$], [Real], [Lovász $theta.alt$-sandwich ($N = binom(v, 2)$)], [$exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$], [Real approx. + SDP],
  [Harnik–Raz (2000) \[6\]], [$NPclass$], [Boolean], [Small-bias / RS-like witness], [$exp(Omega((N \/ log N)^(1\/3)))$], [Approximation],
  [GGKS (2018/2020) \[11\]], [$plus.o sans("L") subset.eq Pclass$], [Real], [Lifted $bb(Z)_2$-Tseitin / 3XOR-SAT], [$exp(N^epsilon)$ (small $epsilon > 0$)], [Resolution lifting],
  [CKR (2020/2022) \[10\]], [$NPclass$], [Boolean], [Harnik–Raz function], [$exp(Omega(N^(1\/2 - o(1))))$], [Robust sunflowers],
  [Cavalar–Oliveira (2023) \[12\]], [$AC0$], [Boolean], [Monotone CSP in $AC0$], [Quasipolynomial], [Monotone CSP lifting],
  [CGRSS (2025/2026) \[13\]], [$Pclass$], [Boolean], [Perfect Matching ($N = n^2$)], [$exp(Omega(N^(1\/6 - o(1))))$], [Matching sunflowers],
  [Mohamed (2026) \[25\]], [$NPclass$], [Real], [Poly. graph $subset.eq FQ^2$ (unthresh.)], [$exp(Omega(N^(1\/2) \/ ln N))$], [Real robust sunflowers],
  [*This work (Thms. 1–2)*], [$Pclass$], [Real (det. & rand.)], [Thresholded Sudan RS ($fGS$)], [$exp(Omega(N^(1\/4) \/ sqrt(ln N)))$], [Sudan ($r = 1$) + real robust sunflowers],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Published monotone Boolean and monotone real circuit lower bounds in $Pclass$ and $NPclass$ compared with Theorems 1–2 (all bounds expressed in the number of input bits $N$).]
]
]

*Scope and prior-art attribution.* Real-valued sunflower and limit criteria for monotone real circuits were introduced by Pudlák \[21\], Haken–Cook \[22\], and Jukna \[23\], and the transfer of the Rao / Bell–Chueluecha–Warnke / Cavalar–Kumar–Rossman robust-sunflower method \[8, 9, 10\] to arbitrary constant-arity monotone real gates on the unthresholded $NPclass$ Reed–Solomon polynomial-graph function (against a uniform NO-distribution) is due to Mohamed \[25\]. We claim *no novelty* for the $NPclass$ Reed–Solomon monotone real circuit bound or for the general transfer of robust sunflowers to monotone real gates. Our contribution is strictly scoped to:
1. Placing Andreev's (1985) polynomial-graph function \[3, 4\] into deterministic $Pclass$ by adjoining the cardinality threshold $|S_x| > Mmax$ and deciding the sparse regime via Sudan's ($r = 1$) list-decoding algorithm \[14\] paired with characteristic-$2$-safe Roth–Ruckenstein root-finding \[17\];
2. Proving the $exp(Omega(N^(1\/4) \/ sqrt(ln N)))$ lower bound for $fGS in Pclass$ in the *monotone real circuit* model—including *randomized* constant-error monotone real circuits—against the sparse $p$-biased NO-distribution $p = 1\/(6 d)$, using a zero-$p^k$-loss output-gate dichotomy; and
3. Deriving the resulting Cutting Planes refutation lower bound via Pudlák's monotone feasible interpolation \[21\] applied to an explicit $y <= x <= z$ Tseitin monotonicity encoding.

== Main theorems

Recall that a *monotone real circuit* \[21\] of size $S$ on $N$ Boolean inputs $x in {0, 1}^N$ is a directed acyclic graph whose source nodes are labeled by input variables $x_i$ ($i in [N]$) or real constants $c in RR$, and whose $S$ internal gates each have fan-in $2$ and compute an arbitrary coordinatewise non-decreasing function $phi_g : RR^2 -> RR$ (possibly discontinuous, negative, or unbounded). A monotone real circuit $C$ with output gate $g_"out"$ *computes* a Boolean function $f : {0, 1}^N -> {0, 1}$ at threshold $tau in RR$ (conventionally $tau = 1$ with $gout(x) >= 1$ on $f^(-1)(1)$ and $gout(x) <= 0$ on $f^(-1)(0)$) if $gout(x) >= tau$ whenever $f(x) = 1$ and $gout(x) < tau$ whenever $f(x) = 0$. Every monotone Boolean circuit of size $S$ is a special case ($phi = min$ for $and$, $phi = max$ for $or$, $tau = 1$).

*Theorem 1 (Worst-Case Monotone Real Circuit Lower Bound in $Pclass$).* _There exists an explicit family of monotone Boolean functions $fGS : {0, 1}^N -> {0, 1}$ computable in deterministic polynomial time ($Pclass$) such that for all sufficiently large $N$, every monotone real circuit computing $fGS$ (at any threshold $tau in RR$) has size at least_
$ S_0 = 1 / 10 dot 16^ell = exp(Omega((N^(1\/4)) / (sqrt(ln N)))). $
_In particular, the same lower bound holds for monotone Boolean circuits._

Because our zero-$p^k$-loss output-gate dichotomy bounds the gap $PP_X [C(X) >= tau] - PP_Y [C(Y) >= tau]$ uniformly for *every* monotone real circuit $C$ of size $S$ and *every* threshold $tau in RR$, averaging over any distribution $calR$ of pairs $(C, tau)$ immediately yields randomized and distributional average-case hardness against the sparse NO-distribution $Y tilde mu_p$ ($p = 1\/(6 d)$) and the balanced mixture $calD := (1\/2) X + (1\/2) Y$.

*Theorem 2 (Randomized and Distributional Average-Case Hardness for Monotone Real Circuits in $Pclass$).* _Let $fGS in Pclass$ be the explicit monotone function of Theorem 1, let $X$ and $Y tilde mu_p$ ($p = 1\/(6 d)$) be the YES- and NO-distributions of Section 4.1, and let $calD := (1\/2) X + (1\/2) Y$. Let $calR$ be any probability distribution over pairs $(C, tau)$ where $C$ is a monotone real circuit of size at most $S$ and $tau in RR$ is a threshold (defining a randomized monotone real circuit $bold(1)[C(x) >= tau]$)._
1. _(At the worst-case size threshold): For all sufficiently large $N$, if $S < S_0 = (1\/10) dot 16^ell = exp(Omega(N^(1\/4) \/ sqrt(ln N)))$, then_
   $ PP_((C, tau) tilde calR, space X) [C(X) >= tau] - PP_((C, tau) tilde calR, space Y) [C(Y) >= tau] <= 1 / 6. $
   _In particular, no randomized monotone real circuit of size $< S_0$ can compute $fGS$ with two-sided error $<= 1\/3$ (or even achieve advantage $> 1\/6$ between $X$ and $Y$), and its agreement with $fGS$ on $calD$ satisfies_
   $ PP_((C, tau) tilde calR, space Z tilde calD) [bold(1)[C(Z) >= tau] = fGS (Z)] <= 1 / 2 + 1 / 12 + o(1). $
2. _(Arbitrarily small advantage): For every $delta in [1\/(8 ell), 1\/2]$ and all sufficiently large $N$, setting $B := max(16, ceil(2\/delta))$ and $k := floor((16\/B) ell)$, every randomized monotone real circuit of size $S <= (delta\/2) B^k$ satisfies_
   $ PP_((C, tau) tilde calR, space Z tilde calD) [bold(1)[C(Z) >= tau] = fGS (Z)] <= 1 / 2 + delta. $
   _In particular, for every $delta in [1\/(4 ell), 1\/2]$ (including every constant $delta in (0, 1\/2]$ as well as vanishing $delta(N) -> 0$, e.g., $delta = (ln N)^(-1)$), the size threshold satisfies $(delta\/2) B^k = exp(Omega((delta ln(1\/delta) N^(1\/4)) \/ sqrt(ln N)))$._

Applying Pudlák's monotone feasible interpolation for Cutting Planes \[21\] to a $y <= x <= z$ Tseitin monotonicity encoding of a deterministic $poly(N)$-size circuit for $fGS$ yields an immediate proof-complexity corollary.

*Theorem 3 (Cutting Planes Refutation Lower Bound — Application).* _For all sufficiently large $N$, there exists an explicit $poly(N)$-time constructible unsatisfiable 3-CNF formula $Phi_N = A(x, y, w_A) and B(x, z, w_B)$ of total size $M = poly(N)$ over $N$ shared Boolean variables $x in {0, 1}^N$ (appearing only positively in $A$ and only negatively in $B$) and disjoint private variables $(y, w_A)$, $(z, w_B)$ such that every Cutting Planes refutation of $Phi_N$ has length at least_
$ exp(Omega((N^(1\/4)) / (sqrt(ln N)))) = exp(Omega(M^(Omega(1)))). $

_Remark on total formula size $M$._ We present Theorem 3 strictly as an immediate proof-complexity application of Theorem 1 rather than a record in total formula size $M$: stronger bounds in $M$ are known (for instance, $exp(Omega(M^(1\/8 - o(1))))$ via Pudlák \[21\] on Clique–Coloring, and $exp(Omega(M^(Omega(1))))$ via Hrubeš–Pudlák \[24\] and Garg–Göös–Kamath–Sokolov \[11\]).

Finally, it is natural to ask whether replacing Reed–Solomon codes by stronger list-decodable algebraic codes—such as Folded Reed–Solomon codes (Guruswami–Rudra \[15\]) or algebraic-geometry (AG) codes on Garcia–Stichtenoth towers \[16\]—can push the exponent in $Pclass$ past $1\/4$. Theorem 4 proves that both families encounter the exact same $1\/4$ barrier under this framework, and recalls the general $exp(O(sqrt(N ln N)))$ ceiling of the robust-sunflower method even in $NPclass$.

*Theorem 4 (Code-Based and Robust-Sunflower Sharpness Barriers).*
1. _(Folded Reed–Solomon barrier): For any fixed folding parameter $s >= 1$, in the $s$-folded Reed–Solomon instantiation (block length $m = (Q - 1)\/s$, alphabet $Sigma = FQ^s$, input length $N = m Q^s = Theta_s (Q^(s+1))$) with $2 ell <= m$ and count-guaranteed Guruswami–Rudra interpolation ($Mmax < U \/ binom(r+s, s+1)$), the interpolation-density and robust-sunflower constraints force $ell = O_s (N^(s\/(s+1)^2))$, whose exponent $g(s) = s\/(s+1)^2$ is uniquely maximized among integers $s >= 1$ at $s = 1$ ($g(1) = 1\/4$, whereas $g(s) <= 2\/9$ for all $s >= 2$)._
2. _(Algebraic-geometry code barrier): For any one-point AG code $C = ev(calL(a P_infinity))$ of block length $m$ over $FQ$ ($N = m Q$) on a smooth projective curve $calX \/ FQ$ of genus $g >= 0$ in the non-special Riemann–Roch regime $a >= 2 g - 1 + 2 ell$ (where the Goppa bound guarantees dual distance $> 2 ell$ and hence $2 ell$-wise independence), under the framework assumptions of count-guaranteed interpolation ($Mmax < U \/ binom(r+1, 2) = O(m^2 \/ min(a, m))$ for any multiplicity $r >= 1$), NO-distribution density $p N = O(Mmax)$, YES-error decay $kappa <= Q\/2$, and robust-sunflower scaling $C_0 ln(2 ell \/ epsilon)\/p <= kappa$ with $ln(2 ell \/ epsilon) = Omega(ell ln Q)$, the exact Hasse–Weil bound $m <= Q + 2 g sqrt(Q)$ forces $ell = O(1)$ when $a >= m$, $ell = O(N^(1\/4) \/ (ln N)^(3\/4))$ when $a < m$ and $m > 2 Q$, and $ell = O(N^(1\/4) \/ sqrt(ln N))$ when $a < m$ and $m <= 2 Q$, giving the global barrier $ell = O(N^(1\/4) \/ sqrt(ln N))$ (matching Reed–Solomon)._
3. _(General robust-sunflower ceiling): No monotone Boolean or monotone real circuit lower bound $S_0$ exceeding $exp(O(sqrt(N ln N)))$ can be obtained from a robust-sunflower approximation argument that rules out every monotone circuit of size $< S_0$ separating a YES-distribution $X$ (on $f^(-1)(1)$, with uniform single-coordinate bound $PP[i in X] <= q$ and hence $EE[|X|] <= q N$) from a $p$-biased NO-distribution $Y tilde mu_p$ on ${0, 1}^N$ (with $PP[f(Y) = 0] >= 3\/4$)—specifically, ruling out any monotone circuit of size $< S_0$ achieving $PP[C(X) = 1] >= 1\/2$ and $PP[C(Y) = 0] >= 3\/4$, not merely exact computation of $f$—under the parameter constraints $kappa q <= 1$, $C_0 ln(1\/epsilon)\/p <= kappa$, and $S_0 epsilon <= 1$, even when $f$ lies only in $NPclass$._

== Proof overview

The construction takes the Reed–Solomon codeword-containment problem on the grid $FQ times FQ$ ($N approx Q^2$) and *monotonizes* it via a cardinality threshold $Mmax = floor(Q^2 \/ (3 d))$:
- Above $Mmax$ points, $fGS$ unconditionally outputs $1$. This makes $fGS$ monotone and avoids the NP-hard regime of list-decoding dense received sets.
- At or below $Mmax$ points, the number of bivariate monomials $X^a Y^b$ of $(1, d)$-weighted degree $< Q$ exceeds $Q^2 \/ (2 d) > Mmax$, so Sudan's $r = 1$ interpolation \[14\] deterministically finds a nonzero $R(X, Y)$ vanishing on $S_x$. Every degree-$<= d$ polynomial $P$ with $graph(P) subset.eq S_x$ satisfies $(Y - P(X)) divides R(X, Y)$ and is recovered deterministically by Roth–Ruckenstein root-finding \[17\] using brute-force evaluation over all $Q <= sqrt(N)$ elements of $FQ$ at each recursion node.
- For the monotone real circuit lower bound, we approximate each gate by a *real $k$-DNF* $F(x) = max_(A in calP, space A subset.eq S_x) w_A$ with $emptyset in calP$. Arbitrary coordinatewise non-decreasing gates $phi : RR^2 -> RR$ commute *exactly* with real $k$-DNFs (Lemma 4.1), and single-petal min-weight robust-sunflower plucking followed by width-$k$ truncation preserves pointwise one-sided bounds while controlling the NO-error on $Y tilde mu_p$ ($p = 1\/(6 d)$) and the YES-error on $X = graph(P)$ (Lemma 4.2). At the output gate, for any threshold $tau in RR$, the Boolean $k$-DNF $B_tau (x) := bold(1)[gtildeout(x) >= tau]$ either satisfies $w_emptyset >= tau$ (so $B_tau equiv 1$ and $PP_Y [gout(Y) < tau]$ is bounded by the NO-error) or $w_emptyset < tau$ (so every active term has size $1 <= |A| <= k$ and $PP_X [gtildeout(X) >= tau] < 1\/(B - 1)$). This avoids any $p^k$ factor loss and directly yields both deterministic and randomized monotone real circuit lower bounds.

= Preliminaries: Finite-field construction and robust sunflowers

For every integer $N >= 1$, define
$ k_N := floor((1) / (2) log_2 N), quad Q := 2^(k_N), $
so that $Q <= sqrt(N) < 2 Q$ and hence $Q^2 <= N < 4 Q^2$ (with $k_N >= 1$ and $Q >= 2$ for all $N >= 4$). To ensure that $fGS$ is completely explicit and decidable in deterministic $poly(N)$ time (with no nonuniform advice), for $k_N >= 1$ we construct $FQ$ deterministically from $N$ as follows: enumerate all $2^(k_N) = Q <= sqrt(N)$ monic polynomials $P(theta) in F2[theta]$ of degree $k_N$ in lexicographic order of their coefficient vectors, and test each $P$ for irreducibility over $F2$ using Rabin's deterministic irreducibility test \[18\] (verifying $gcd(P(theta), theta^(2^(k_N)) - theta) = P(theta)$ and $gcd(P(theta), theta^(2^(k_N \/ q)) - theta) = 1$ for every prime divisor $q divides k_N$, computed via repeated squaring modulo $P(theta)$ in $poly(k_N) = poly(log N)$ time). Selecting the lexicographically first irreducible $P_(k_N)(theta)$ produces a canonical representation $FQ tilde.equiv F2[theta]\/(P_(k_N)(theta))$ in deterministic $O(Q dot poly(log Q)) = poly(N)$ time, with field arithmetic taking $poly(log Q)$ time per operation.

For $p in (0, 1)$, let $mu_p$ denote the $p$-biased product distribution on subsets of a finite ground set $U$, in which each element of $U$ is included independently with probability $p$. Recall that a family $calF$ of sets is *$r$-spread* if for every nonempty subset $T subset.eq U$, the link $calF_T := {A in calF : T subset.eq A}$ satisfies $|calF_T| <= |calF|\/r^(|T|)$. We invoke the published spread-lemma / robust-sunflower theorem of Rao \[8\] (following Alweiss–Lovett–Wu–Zhang \[7\]), Bell–Chueluecha–Warnke \[9\], and Cavalar–Kumar–Rossman \[10\].

*Lemma 2.1 (Robust Sunflower Lemma \[8, 9, 10\]).* _There exists a universal constant $C_0 > 1$ (any fixed valid integer constant from the spread-lemma proofs of \[8, 9\] may be hardwired once and for all) such that for every integer $j >= 1$, every $p in (0, 1)$, and every $epsilon in (0, 1\/2]$, every $j$-uniform family $calF$ of subsets of a finite ground set $U$ with_
$ |calF| > L_j := ((C_0 ln(j \/ epsilon)) / p)^j $
_contains a $(p, epsilon)$-robust sunflower $calS subset.eq calF$ with $|calS| >= 2$ and core $K := inter.big_(A in calS) A$ satisfying $|K| < j$ and_
$ PP_(Y tilde mu_p) [exists A in calS, space A without K subset.eq Y] >= 1 - epsilon. $

_Remark on $|calS| >= 2$ and $|K| < j$._ In the spread-lemma derivation \[8, 9\], setting $r := (C_0 ln(j\/epsilon))\/p > 1$ and taking a maximal subset $K subset.eq U$ with $|calF_K| >= |calF|\/r^(|K|)$, we cannot have $|K| = j$ because $|calF|\/r^j > 1$ while $|calF_K| <= 1$ for $|K| = j$. Hence $|K| < j$, the link $calS' := {A without K : A in calF_K}$ is $r$-spread with $|calS'| >= r^(j - |K|) > 1$ (so $|calS'| >= 2$), and $inter.big_(B in calS') B = emptyset$ (otherwise some element lies in all of $calS'$, contradicting $r$-spreadness for $r > 1$). Applying the spread lemma to $calS'$ gives $PP_(Y tilde mu_p)[exists B in calS', space B subset.eq Y] >= 1 - epsilon$, so $calS := calF_K$ has $|calS| >= 2$ and exact intersection $inter.big_(A in calS) A = K$ with $|K| < j$.

= Construction of $fGS$, monotonicity, and membership in $Pclass$

Identify the first $Q^2$ input coordinates of $x in {0, 1}^N$ with the grid $FQ times FQ$ (in the canonical lexicographic order of $FQ$). The remaining $N - Q^2$ coordinates are dummy variables; in any monotone real circuit they may be fixed to $0$ without increasing circuit size. Each input $x in {0, 1}^N$ defines the subset
$ S_x := {(alpha, beta) in FQ times FQ : x_(alpha, beta) = 1} subset.eq FQ times FQ. $
Fix once and for all a concrete universal integer constant $C_0 > 1$ valid for Lemma 2.1 (so $fGS$ is completely explicit with no unspecified parameters). For $N >= 4$ (so $k_N = log_2 Q = floor((1\/2) log_2 N) >= 1$), set the exact integer parameters
$ ell := floor(sqrt(Q / (384 C_0 k_N))), quad d := 2 ell, $
and for $N < 4$ (where $k_N = 0$), set $ell := 0$ and $d := 0$. Notice that $ell = floor(sqrt(floor(Q \/ (384 C_0 k_N))))$ is computable by exact integer arithmetic (integer division and integer square root) in $poly(log N)$ time, avoiding any floating-point approximation of $ln Q$; moreover, since $k_N = log_2 Q = (ln Q)\/(ln 2) > ln Q$, we have $ell^2 ln Q <= ell^2 k_N <= Q\/(384 C_0)$.

- *Small-$N$ guard:* Whenever $ell = 0$ or $d = 2 ell >= Q$, define $fGS (x) := 0$ identically (clearly monotone and computable in $O(1)$ time, avoiding any division by $d = 0$).
- *Main regime ($ell >= 1$ and $d = 2 ell < Q$):* This holds for all sufficiently large $N$ (in fact $Q >= 384 C_0 k_N ell^2$ already implies $d < Q\/2$ whenever $ell >= 1$). Set $Mmax := floor(Q^2 \/ (3 d))$ and define $fGS : {0, 1}^N -> {0, 1}$ by
  $ fGS (x) = 1 <==> (|S_x| > Mmax) or (exists P in FQ[X], space deg(P) <= d, space graph(P) subset.eq S_x), $
  where $graph(P) := {(alpha, P(alpha)) : alpha in FQ} subset.eq FQ times FQ$.

*Lemma 3.1 (Monotonicity).* _The function $fGS : {0, 1}^N -> {0, 1}$ is monotone._

_Proof._ If $ell = 0$ or $d >= Q$, then $fGS equiv 0$ is trivially monotone. Otherwise, if $x <= x'$ coordinatewise, then $S_x subset.eq S_(x')$. Hence $|S_x| > Mmax$ implies $|S_(x')| > Mmax$, and $graph(P) subset.eq S_x$ implies $graph(P) subset.eq S_(x')$. #h(1fr) $square$

*Lemma 3.2 (Deterministic Polynomial-Time Decidability).* _The family $fGS$ belongs to $Pclass$._

_Proof._ Given $x in {0, 1}^N$, first compute the exact integers $k_N, Q, ell, d$ in $poly(log N)$ time using integer arithmetic. If $ell = 0$ or $d >= Q$, output `0` in $O(1)$ time. Otherwise $ell >= 1$ and $1 <= d < Q$; compute $Mmax := floor(Q^2 \/ (3 d))$ by exact integer division, construct $FQ$ deterministically in $poly(N)$ time as in Section 2, and compute $|S_x|$.
1. *Dense branch:* If $|S_x| > Mmax$, output `1`.
2. *Sudan ($r = 1$) bivariate interpolation:* Otherwise $|S_x| <= Mmax <= Q^2 \/ (3 d)$. Set $t := floor((Q - 1)\/d)$. Writing $Q - 1 = t d + r_0$ with $0 <= r_0 <= d - 1$, we have $d t <= Q - 1 < Q$ and $d(t + 1) = Q - 1 - r_0 + d >= Q$, so $t + 1 >= Q\/d$. Consider the vector space of bivariate polynomials $R(X, Y) = sum_(a, b >= 0 \ a + d b < Q) c_(a, b) X^a Y^b in FQ[X, Y]$ of $(1, d)$-weighted degree strictly less than $Q$. The number of monomials $X^a Y^b$ with $a + d b < Q$ is
   $ U = sum_(b=0)^t (Q - d b) = (t + 1) / 2 (2 Q - d t) > (Q) / (2 d) dot Q = (Q^2) / (2 d) > Mmax >= |S_x|. $
   Therefore the homogeneous linear system $R(alpha, beta) = 0$ for all $(alpha, beta) in S_x$ in the $U$ unknowns ${c_(a, b)}$ has strictly more unknowns than equations, and hence admits a nonzero solution $R(X, Y) in FQ[X, Y]$ of $(1, d)$-weighted degree $< Q$ (in particular, $deg_Y (R) <= t$ and $deg_X (R) < Q$). We find a nonzero solution $R(X, Y)$ deterministically via Gaussian elimination over $FQ$ in $poly(U, log Q) = poly(Q) = poly(N)$ time.
3. *Divisibility of $R$ by $Y - P(X)$:* Let $P in FQ[X]$ be any polynomial with $deg(P) <= d$ and $graph(P) subset.eq S_x$. Every monomial $X^a Y^b$ appearing in $R$ satisfies $a + d b < Q$, so the univariate polynomial $R(X, P(X)) in FQ[X]$ has degree at most $max_(a + d b < Q) (a + b deg(P)) <= max_(a + d b < Q) (a + d b) < Q$. Since $R(alpha, P(alpha)) = 0$ for all $Q$ elements $alpha in FQ$, we must have $R(X, P(X)) equiv 0$ identically, and hence $(Y - P(X)) divides R(X, Y)$ in $FQ[X][Y]$.
4. *Characteristic-$2$-safe Roth–Ruckenstein root-finding:* We list all polynomials $P(X) = sum_(i=0)^d p_i X^i in FQ[X]$ of degree $<= d$ with $(Y - P(X)) divides R(X, Y)$ by depth-first search over $i = 0, 1, dots, d$, starting at the root node $v_0$ with $R_(v_0)(X, Y) := R(X, Y)$. At a node $v$ of depth $i in {0, dots, d}$ holding a nonzero polynomial $R_v (X, Y)$:
   - Let $m_v >= 0$ be the largest integer such that $X^(m_v) divides R_v (X, Y)$, and set $tilde(R)_v (X, Y) := R_v (X, Y) \/ X^(m_v)$, so that $tilde(R)_v (0, Y) equiv.not 0$.
   - Find all roots $p_i in FQ$ of the nonzero univariate polynomial $tilde(R)_v (0, Y)$ by *brute-force evaluation* over all $Q <= sqrt(N)$ elements of $FQ$.
   - For each root $p_i in FQ$: if $i = d$, record the candidate polynomial $P(X) = sum_(j=0)^d p_j X^j$; if $i < d$, form the child polynomial $R_(v, p_i)(X, Y_1) := tilde(R)_v (X, p_i + X Y_1)$ by direct polynomial substitution and expansion (avoiding Hasse derivatives or division by $j!$ in characteristic $2$), and recurse at depth $i + 1$.

   *Correctness:* If $(Y - P(X)) divides R(X, Y)$ with $P(X) = sum_(j=0)^d p_j X^j$, write $P_i (X) := sum_(j=i)^d p_j X^(j - i)$ so $P_i (X) = p_i + X P_(i+1)(X)$. By induction on $i$, $R_v (X, P_i (X)) equiv 0$ implies $tilde(R)_v (X, P_i (X)) equiv 0$, so $tilde(R)_v (0, p_i) = tilde(R)_v (0, P_i (0)) = 0$, ensuring $p_i$ is found and $R_(v, p_i)(X, P_(i+1)(X)) = tilde(R)_v (X, p_i + X P_(i+1)(X)) equiv 0$. Thus every root $P$ of degree $<= d$ is listed.

   *Polynomial running time:* Fix a node $v$ at depth $i < d$ and a root $p_i in FQ$ of $tilde(R)_v (0, Y)$ of multiplicity $mu >= 1$. Writing $tilde(R)_v (X, p_i + Y') = sum_(a >= 0) X^a g_a (Y')$, we have $g_0 (Y') = (Y')^mu h_0 (Y')$ with $h_0 (0) != 0$. Substituting $Y' = X Y_1$ gives
   $ R_(v, p_i)(X, Y_1) = X^mu Y_1^mu h_0 (X Y_1) + sum_(a >= 1) X^a g_a (X Y_1). $
   In this expansion, the monomial $X^mu Y_1^mu$ has nonzero coefficient $h_0 (0)$ (no term with $a >= 1$ can contribute $X^a (X Y_1)^b = X^mu Y_1^mu$ since $a + b = mu$ and $a >= 1$ force $b < mu$). Therefore the maximal power $X^(m')$ dividing $R_(v, p_i)(X, Y_1)$ satisfies $m' <= mu$. Moreover, every monomial $X^a (X Y_1)^b$ contributing to the $X^(m')$-slice $tilde(R)_(v, p_i)(0, Y_1)$ satisfies $a + b = m'$, hence $b <= m' <= mu$, which gives $deg_(Y_1)(tilde(R)_(v, p_i)(0, Y_1)) <= mu$. Summing over all distinct roots $p_i$ of $tilde(R)_v (0, Y)$ yields
   $ sum_(p_i) deg_(Y_1)(tilde(R)_(v, p_i)(0, Y_1)) <= sum_(p_i) mu(p_i) <= deg_Y (tilde(R)_v (0, Y)). $
   By induction on $i$, the sum of $deg_Y (tilde(R)_v (0, Y))$ across all nodes $v$ at any depth $i$ is at most $deg_Y (tilde(R)_(v_0)(0, Y)) <= deg_Y (R) <= t$. Consequently, each depth $i >= 1$ has at most $t$ nodes, so the entire recursion tree has at most $1 + d t <= Q$ nodes. At every step $deg_Y$ does not increase and $deg_X$ increases by at most $deg_Y <= t$, so every node polynomial has $deg_X < Q + d t < 2 Q$ and $deg_Y <= t$, hence $O(Q t) = O(Q^2)$ coefficients. Thus the root-finding phase lists at most $t <= Q$ candidate polynomials in deterministic $poly(Q) = poly(N)$ time. Finally, verify for each listed $P$ whether $graph(P) subset.eq S_x$, and output `1` iff some listed $P$ satisfies this check. #h(1fr) $square$

= Monotone real circuit lower bound (Proofs of Theorems 1 and 2)

Without loss of generality, fix all $N - Q^2$ dummy variables to $0$, so any monotone real circuit $C$ on ${0, 1}^N$ becomes a monotone real circuit on ${0, 1}^(Q^2)$ of no greater size.

== The YES- and NO-distributions

- *YES-distribution $X$:* Sample a polynomial $P in FQ[X]$ of degree $<= d$ uniformly at random (choosing its $d + 1$ coefficients independently and uniformly from $FQ$), and set $X := graph(P) subset.eq FQ times FQ$. By definition, $fGS (X) = 1$ with probability $1$. Moreover, for every subset $T subset.eq FQ times FQ$ of size $j <= d + 1$,
  $ PP[T subset.eq X] <= Q^(-j), $
  with equality if all $j$ points of $T$ have distinct first coordinates (since evaluating a uniform degree-$<= d$ polynomial at $j <= d + 1$ distinct points of $FQ$ yields a uniform tuple in $FQ^j$), and $PP[T subset.eq X] = 0$ otherwise (since $graph(P)$ has at most one point per first coordinate).

- *NO-distribution $Y tilde mu_p$:* Set $p := 1\/(6 d) = 1\/(12 ell)$, and form $Y subset.eq FQ times FQ$ by including each $(alpha, beta) in FQ times FQ$ independently with probability $p$.
  1. *Cardinality tail:* Since $Mmax = floor(Q^2 \/ (3 d))$, we have $mu := EE[|Y|] = p Q^2 = Q^2\/(6 d) in [Mmax \/ 2, (Mmax + 1)\/2)$. In particular, $Mmax + 1 > 2 mu$ (and $Mmax >= (3\/2) mu$ for all large $Q$). By the multiplicative Chernoff bound $PP[|Y| >= (1 + gamma) mu] <= exp(-gamma^2 mu \/ (2 + gamma))$ with $gamma = 1$,
     $ PP[|Y| > Mmax] = PP[|Y| >= Mmax + 1] <= exp(-(mu) / 3) = exp(-(Q^2) / (18 d)) = exp(-Omega(Q^(3\/2) sqrt(ln Q))) = o(1) $
     (and even $PP[|Y| >= Mmax] <= exp(-mu\/10) = o(1)$ using $gamma = 1\/2$).
  2. *Codeword containment tail:* By a union bound over all $Q^(d + 1)$ polynomials $P in FQ[X]$ of degree $<= d$,
     $ PP[exists P, space deg(P) <= d : graph(P) subset.eq Y] <= Q^(d + 1) p^Q = exp((2 ell + 1) ln Q - Q ln(12 ell)) = exp(-Omega(Q ln Q)) = o(1), $
     since $(2 ell + 1) ln Q = O(sqrt(Q ln Q)) = o(Q ln(12 ell))$.

  Setting $eta_Q := PP_(Y tilde mu_p)[fGS (Y) = 1]$, we have
  $ eta_Q <= exp(-(Q^2) / (18 d)) + exp((2 ell + 1) ln Q - Q ln(12 ell)) = exp(-Omega(Q ln Q)) = o(1), $
  and in particular $PP_(Y tilde mu_p)[fGS (Y) = 0] = 1 - eta_Q = 1 - o(1)$.

== Real $k$-DNFs, exact commutation, and real-valued robust-sunflower plucking

A real-valued function $F : {0, 1}^(Q^2) -> RR$ is a *real $k$-DNF* if there exist a finite support $calP subset.eq binom(FQ^2, <= k)$ containing $emptyset$ and real weights ${w_A in RR}_(A in calP)$ such that
$ F(x) = max_(A in calP \ A subset.eq S_x) w_A. $
(For any $calP$, write $calP^((j)) := {A in calP : |A| = j}$.)

*Lemma 4.1 (Exact Commutation with Arbitrary Monotone Real Gates).* _For any two real $k$-DNFs $F_1, F_2$ (with supports $calP_1, calP_2$ containing $emptyset$ and weights $w_A^((1)), w_B^((2))$) and *any* coordinatewise non-decreasing function $phi : RR^2 -> RR$ (possibly discontinuous, negative, or unbounded):_
$ phi(F_1 (x), F_2 (x)) = max_(K in calP \ K subset.eq S_x) w_K, $
_where $calP := {A union B : A in calP_1, space B in calP_2} subset.eq binom(FQ^2, <= 2 k)$ (containing $emptyset$, with $|calP| <= |calP_1| dot |calP_2|$) and $w_K := max_(A union B = K) phi(w_A^((1)), w_B^((2)))$._

_Proof._ Fix $x in {0, 1}^(Q^2)$. Since $emptyset in calP_1, calP_2$, the maxima $F_1 (x) = w_(A^*)^((1))$ and $F_2 (x) = w_(B^*)^((2))$ are attained at some $A^*, B^* subset.eq S_x$. Taking $K^* := A^* union B^* subset.eq S_x$ gives $max_(K subset.eq S_x) w_K >= w_(K^*) >= phi(F_1 (x), F_2 (x))$. Conversely, for any $K in calP$ with $K subset.eq S_x$ and any $A in calP_1, B in calP_2$ with $A union B = K$, we have $A, B subset.eq S_x$, so $w_A^((1)) <= F_1 (x)$ and $w_B^((2)) <= F_2 (x)$, whence $phi(w_A^((1)), w_B^((2))) <= phi(F_1 (x), F_2 (x))$ by monotonicity of $phi$. #h(1fr) $square$

Now fix $k >= 1$, $p in (0, 1)$, and $epsilon in (0, 1\/2]$. Recall $L_j := ((C_0 ln(j\/epsilon))\/p)^j$ from Lemma 2.1, and set $L_"tot" := 1 + sum_(j=1)^k L_j$.

*Lemma 4.2 (Real-Valued Plucking and Truncation).* _Given any real $2 k$-DNF $H_0 (x) = max_(K in calP_0, space K subset.eq S_x) w_K$ with $emptyset in calP_0$ and $|calP_0| <= L_"tot"^2$, there is a deterministic real $k$-DNF $tilde(H)$ with $emptyset in supp(tilde(H))$ and $|supp(tilde(H))^((j))| <= L_j$ for all $1 <= j <= k$ (hence $|supp(tilde(H))| <= L_"tot"$), obtained in two stages $H_0 -> H' -> tilde(H)$, such that:_
1. _$H'(x) >= H_0 (x)$ for all $x in {0, 1}^(Q^2)$, and $PP_(Y tilde mu_p)[H'(Y) > H_0 (Y)] <= 2 k L_"tot"^2 epsilon$._
2. _$tilde(H)(x) <= H'(x)$ for all $x in {0, 1}^(Q^2)$, and for any distribution $calU$ on ${0, 1}^(Q^2)$,_
   $ PP_(u tilde calU) [tilde(H)(u) < H'(u)] <= sum_(j = k + 1)^(2 k) L_j dot max_(|A| = j) PP_(u tilde calU) [A subset.eq S_u] =: delta_"yes". $

#pagebreak(weak: true)
_Proof._
1. *Single-petal min-weight plucking ($H_0 -> H'$):* Initialize $calP := calP_0$. While there exists $j in {1, dots, 2 k}$ with $|calP^((j))| > L_j$, apply Lemma 2.1 to obtain a $(p, epsilon)$-robust sunflower $calS subset.eq calP^((j))$ with $|calS| >= 2$ and core $K = inter.big_(A in calS) A$ ($|K| <= j - 1$). Pick a minimum-weight petal $A^* in arg min_(A in calS) w_A$ (with weight $w^* := w_(A^*)$), delete $A^*$ from $calP$, and update $w_K <- max(w_K, w^*)$ (inserting $K$ with weight $w^*$ if $K in.not calP$).
   - *Termination:* $|calP|$ never increases, $emptyset in calP$ is preserved, and the potential $Phi(calP) := sum_(A in calP) |A|$ decreases by at least $j - |K| >= 1$ at every step. Since $Phi(calP_0) <= 2 k |calP_0| <= 2 k L_"tot"^2$, plucking terminates in at most $2 k L_"tot"^2$ steps with a real $2 k$-DNF $H'$ satisfying $|supp(H')^((j))| <= L_j$ for all $1 <= j <= 2 k$.
   - *Pointwise upward monotonicity:* Fix any $x$. If $Hold(x) = w_B^("old")$ with $B != A^*$, then $B in calP_"new"$ and $w_B^("new") >= w_B^("old")$; if $B = A^*$, then $K subset.eq A^* subset.eq S_x$ and $w_K^("new") >= w^* = w_(A^*)^("old")$. Hence $Hnew(x) >= Hold(x)$ for all $x$.
   - *Single-step NO-error:* If $Hnew(Y) > Hold(Y)$, then necessarily $K subset.eq Y$ and $w_K^("new") = w^* > Hold(Y)$. Since $w_A^("old") >= w^*$ for every $A in calS$, no $A in calS$ can satisfy $A subset.eq Y$, i.e., $(A without K) subset.eq.not Y$ for all $A in calS$. Because $K$ is disjoint from $union.big_(A in calS)(A without K)$ and $Y tilde mu_p$ is a product measure,
     $ PP_(Y tilde mu_p)[Hnew(Y) > Hold(Y)] <= PP_Y [K subset.eq Y] dot PP_Y [forall A in calS, space (A without K) subset.eq.not Y] <= p^(|K|) epsilon <= epsilon. $
     A union bound over at most $2 k L_"tot"^2$ steps yields $PP_(Y tilde mu_p)[H'(Y) > H_0 (Y)] <= 2 k L_"tot"^2 epsilon$.
2. *Width-$k$ truncation ($H' -> tilde(H)$):* Delete all sets of size $> k$ from $supp(H')$. Then $emptyset in supp(tilde(H))$, $|supp(tilde(H))^((j))| <= L_j$ for all $1 <= j <= k$, $tilde(H)(x) <= H'(x)$ everywhere, and $tilde(H)(u) < H'(u)$ requires some deleted $A in supp(H')$ with $k + 1 <= |A| <= 2 k$ and $A subset.eq S_u$. A union bound over $|supp(H')^((j))| <= L_j$ gives part (2). #h(1fr) $square$

== Unified separation bound and zero-$p^k$-loss dichotomy (Proofs of Theorems 1 and 2)

To prove Theorems 1 and 2 simultaneously without modifying $fGS$, $X$, or $Y$, we state a single parameterized separation bound for an arbitrary base $B in [16, 16 ell]$.

*Lemma 4.3 (Unified Monotone Real Circuit Separation Bound).* _Let $Q$ be sufficiently large (so that $ell >= 1$ and $Q\/(16 ell) >= 2$), and let $B in [16, 16 ell]$. Set $k := floor((16\/B) ell)$. Then for every monotone real circuit $C$ on ${0, 1}^(Q^2)$ of size $S$ and every threshold $tau in RR$,_
$ PP_X [C(X) >= tau] - PP_(Y tilde mu_p) [C(Y) >= tau] <= 1 / (B - 1) + S B^(-k). $

_Proof._ Set $kappa := Q\/B$ and $epsilon := 1\/(8 k kappa^(2 k) B^k)$. Since $B <= 16 ell$, we have $1 <= k <= ell$ and $kappa = Q\/B >= Q\/(16 ell) >= 2$, whence $epsilon in (0, 1\/2]$.

*Step 1 (Non-circular parameter check).* For every $j in {1, dots, 2 k}$,
$ ln(j / epsilon) <= ln((2 k) / epsilon) = ln(16 k^2 kappa^(2 k) B^k) = 2 k ln Q - (k ln B - 2 ln(4 k)) <= 2 k ln Q, $
because $B >= 16$ and $k >= 1$ imply $k ln B - 2 ln(4 k) >= (k - 1) ln 16 - 2 ln k >= 0$ (equal to $0$ at $k = 1$, with positive derivative $ln 16 - 2\/k > 0$ for $k >= 1$). Recalling $p = 1\/(12 ell)$, $k_N = log_2 Q = (ln Q)\/(ln 2) > ln Q$, and $ell <= sqrt(Q\/(384 C_0 k_N))$ (so $ell^2 ln Q <= ell^2 k_N <= Q\/(384 C_0)$), we obtain
$ (C_0 ln(j \/ epsilon)) / p <= 24 C_0 ell k ln Q <= 24 C_0 ell ((16) / B ell) ln Q = (384 C_0 ell^2 ln Q) / B <= (384 C_0 ell^2 k_N) / B <= Q / B = kappa, $
and therefore $L_j <= kappa^j$ for all $1 <= j <= 2 k$. Since $kappa >= 2$, we have
$ L_"tot" = 1 + sum_(j=1)^k L_j <= 1 + sum_(j=1)^k kappa^j = (kappa^(k + 1) - 1) / (kappa - 1) <= 2 kappa^k, $
which yields the per-gate NO-error bound
$ 2 k L_"tot"^2 epsilon <= 2 k (4 kappa^(2 k)) dot 1 / (8 k kappa^(2 k) B^k) = B^(-k). $
On the YES-distribution $X$, since $2 k <= 2 ell = d < d + 1$, every set $A$ of size $j <= 2 k$ satisfies $PP_X [A subset.eq X] <= Q^(-j)$, so the per-gate YES-error bound is
$ delta_"yes" <= sum_(j = k + 1)^(2 k) L_j Q^(-j) <= sum_(j = k + 1)^(2 k) (kappa / Q)^j = sum_(j = k + 1)^(2 k) B^(-j) < (B^(-k - 1)) / (1 - 1\/B) = 1 / (B - 1) B^(-k). $

*Step 2 (Gate-by-gate approximation).* Induct on the gates $g$ of $C$ in topological order, maintaining for each gate $g$ a real $k$-DNF $tilde(g)$ with $emptyset in supp(tilde(g))$ and $|supp(tilde(g))^((j))| <= L_j$ for all $1 <= j <= k$ (hence $|supp(tilde(g))| <= L_"tot"$):
- *Base cases:* A constant $c in RR$ is exact with $calP = {emptyset}$, $w_emptyset = c$. An input variable $x_(alpha, beta)$ is exact with $calP = {emptyset, {(alpha, beta)}}$, $w_emptyset = 0$, $w_({(alpha, beta)}) = 1$ (valid since $L_1 = (C_0 ln(1\/epsilon))\/p > 1$).
- *Internal gate $g = phi_g (g_1, g_2)$:* By Lemma 4.1, $H_0 := phi_g (tilde(g)_1, tilde(g)_2)$ is an exact real $2 k$-DNF with $emptyset in supp(H_0)$ and $|supp(H_0)| <= L_"tot"^2$. Apply Lemma 4.2 to obtain $H'$ and $tilde(g) := tilde(H)$.

Let $g_"out"$ be the output gate of $C$. If $gtildeout(Y) > gout(Y)$, let $g$ be a first gate in topological order with $tilde(g)(Y) > g(Y)$; then $tilde(g)_i (Y) <= g_i (Y)$ for its inputs, so monotonicity of $phi_g$ gives $H_0 (Y) = phi_g (tilde(g)_1 (Y), tilde(g)_2 (Y)) <= phi_g (g_1 (Y), g_2 (Y)) = g(Y) < tilde(g)(Y) <= H'(Y)$, forcing $H'(Y) > H_0 (Y)$. By Lemma 4.2(1) and a union bound over all $S$ gates,
$ PP_(Y tilde mu_p)[gtildeout(Y) > gout(Y)] <= S dot 2 k L_"tot"^2 epsilon <= S B^(-k). $
Symmetrically, if $gtildeout(X) < gout(X)$, a first such gate $g$ satisfies $tilde(g)(X) < g(X) <= H_0 (X) <= H'(X)$, so Lemma 4.2(2) and a union bound over all $S$ gates give
$ PP_X [gtildeout(X) < gout(X)] <= S dot delta_"yes" <= S / (B - 1) B^(-k). $

*Step 3 (Zero-$p^k$-loss output-gate dichotomy).* Fix any threshold $tau in RR$, and consider the Boolean $k$-DNF $B_tau (x) := bold(1)[gtildeout(x) >= tau]$, where $w_emptyset$ denotes the weight of $emptyset in supp(tilde(g)_"out")$:
- *Case 1 ($w_emptyset >= tau$):* Then $gtildeout(v) >= w_emptyset >= tau$ for all $v$, so $B_tau equiv 1$. Consequently,
  $ PP_Y [gout(Y) < tau] <= PP_Y [gtildeout(Y) > gout(Y)] <= S B^(-k), $
  whence $PP_Y [gout(Y) >= tau] >= 1 - S B^(-k)$ and therefore
  $ PP_X [gout(X) >= tau] - PP_Y [gout(Y) >= tau] <= 1 - (1 - S B^(-k)) = S B^(-k). $
- *Case 2 ($w_emptyset < tau$):* Every $A in supp(tilde(g)_"out")$ with $w_A >= tau$ satisfies $1 <= |A| <= k$. By a union bound and $(d + 1)$-wise independence of $X$ ($k <= ell < d + 1$),
  $ PP_X [gtildeout(X) >= tau] <= sum_(j=1)^k L_j Q^(-j) <= sum_(j=1)^k B^(-j) < 1 / (B - 1). $
  Hence $PP_X [gout(X) >= tau] <= PP_X [gtildeout(X) >= tau] + PP_X [gtildeout(X) < gout(X)] <= 1\/(B - 1) + (S\/(B - 1)) B^(-k)$, and therefore
  $ PP_X [gout(X) >= tau] - PP_Y [gout(Y) >= tau] <= 1 / (B - 1) + S / (B - 1) B^(-k) <= 1 / (B - 1) + S B^(-k). $

Both cases yield $PP_X [C(X) >= tau] - PP_Y [C(Y) >= tau] <= 1\/(B - 1) + S B^(-k)$. #h(1fr) $square$

_Proof of Theorem 1._ Suppose a monotone real circuit $C$ of size $S < S_0 := (1\/10) dot 16^ell$ computes $fGS$ at threshold $tau in RR$. Then $PP_X [C(X) >= tau] = 1$ and $PP_Y [C(Y) >= tau] <= PP_Y [fGS (Y) = 1] = eta_Q = o(1)$. Applying Lemma 4.3 with $B = 16$ ($k = ell$) gives
$ 1 - eta_Q <= PP_X [C(X) >= tau] - PP_Y [C(Y) >= tau] <= 1 / 15 + S dot 16^(-ell) < 1 / 15 + 1 / 10 = 1 / 6, $
a contradiction for all sufficiently large $N$. Thus every monotone real circuit computing $fGS$ has size at least $S_0 = (1\/10) dot 16^ell = exp(Omega(sqrt(Q \/ k_N))) = exp(Omega(sqrt(Q \/ ln Q))) = exp(Omega(N^(1\/4) \/ sqrt(ln N)))$. #h(1fr) $square$

_Proof of Theorem 2._ For any distribution $calR$ over pairs $(C, tau)$ of monotone real circuits of size $<= S$ and thresholds $tau in RR$, averaging Lemma 4.3 over $(C, tau) tilde calR$ gives
$ PP_((C, tau) tilde calR, space X) [C(X) >= tau] - PP_((C, tau) tilde calR, space Y) [C(Y) >= tau] <= 1 / (B - 1) + S B^(-k). $
Moreover, on the balanced mixture $calD = (1\/2) X + (1\/2) Y$, since $fGS (X) = 1$ always and $PP_Y [fGS (Y) = 1] = eta_Q$,
$ PP_((C, tau), space Z tilde calD) [bold(1)[C(Z) >= tau] = fGS (Z)] <= 1 / 2 (1 + PP_((C, tau), X) [C(X) >= tau] - PP_((C, tau), Y) [C(Y) >= tau] + eta_Q). $
- For part (1), take $B = 16$ ($k = ell$) and $S < S_0 = (1\/10) dot 16^ell$: the $(X, Y)$-gap is at most $1\/15 + 1\/10 = 1\/6$, ruling out two-sided error $<= 1\/3$ (which requires gap $>= 1\/3 - eta_Q > 1\/6$), and the agreement on $calD$ is at most $1\/2 + 1\/12 + eta_Q\/2 = 1\/2 + 1\/12 + o(1)$.
- For part (2), let $delta in [1\/(8 ell), 1\/2]$, set $B := max(16, ceil(2\/delta))$ (so $16 <= B <= 16 ell$ for large $Q$), and assume $S <= (delta\/2) B^k$. Using $B >= 2\/delta$ and $delta <= 1\/2$,
  $ 1 / (B - 1) + S B^(-k) <= delta / (2 - delta) + delta / 2 <= 2 / 3 delta + 1 / 2 delta = 7 / 6 delta. $
  Thus the agreement on $calD$ is at most $1\/2 + (7\/12) delta + eta_Q\/2 < 1\/2 + delta$ for all sufficiently large $N$ (since $eta_Q = exp(-Omega(Q ln Q)) < (5\/6) delta$). Moreover, when $delta >= 1\/(4 ell)$, we have $B = max(16, ceil(2\/delta)) <= 8 ell$ (for large $Q$, since $16 <= 8 ell$ and $ceil(2\/delta) <= 8 ell$), hence $k = floor((16\/B) ell) >= 2$, $k - 1 >= k\/2 >= 4 ell \/ B$, and $delta\/2 >= 1\/B$ (for $delta <= 1\/8$, while for $delta > 1\/8$, $B = 16$ and $delta\/2 >= 1\/16 = 1\/B$). Therefore $(delta\/2) B^k >= B^(k - 1) >= B^(4 ell \/ B)$, and since $B <= 8\/delta$ and $ln B >= ln(2\/delta) >= ln(1\/delta)$, we obtain $(delta\/2) B^k = exp(Omega(delta ln(1\/delta) N^(1\/4) \/ sqrt(ln N)))$. #h(1fr) $square$

= Cutting Planes application (Proof of Theorem 3)

_Proof of Theorem 3._ By Lemma 3.2, $fGS in Pclass$ is computed by an explicit $poly(N)$-time constructible fan-in-$2$ Boolean circuit $C_f$ of size $poly(N)$ over ${and, or, not}$ on inputs $u in {0, 1}^N$. Introduce $N$ shared Boolean variables $x = (x_1, dots, x_N)$ and two disjoint tuples of private Boolean variables $(y, w_A)$ and $(z, w_B)$, where $y, z in {0, 1}^N$ are private input copies and $w_A, w_B$ are auxiliary Tseitin wire variables (one per gate of $C_f$). Define two $poly(N)$-size 3-CNFs:
- $A(x, y, w_A)$ consists of the standard Tseitin 3-CNF encoding of $C_f (y) = 1$ (using only $y$ and $w_A$), together with the $N$ monotonicity bridge clauses $(not y_i or x_i)$ for $i in [N]$. Every shared variable $x_i$ appears *only positively* in $A$.
- $B(x, z, w_B)$ consists of the standard Tseitin 3-CNF encoding of $C_f (z) = 0$ (using only $z$ and $w_B$), together with the $N$ monotonicity bridge clauses $(not x_i or z_i)$ for $i in [N]$. Every shared variable $x_i$ appears *only negatively* in $B$.

Set $Phi_N := A(x, y, w_A) and B(x, z, w_B)$, which has total size $M = poly(N)$.

1. *Unsatisfiability:* Suppose $(x, y, w_A, z, w_B)$ satisfies $Phi_N$. The Tseitin clauses force $fGS (y) = C_f (y) = 1$ and $fGS (z) = C_f (z) = 0$, while the bridge clauses force $y_i <= x_i <= z_i$ for all $i in [N]$, i.e., $y <= x <= z$ coordinatewise. By monotonicity of $fGS$ (Lemma 3.1), $1 = fGS (y) <= fGS (x) <= fGS (z) = 0$, a contradiction. Hence $Phi_N$ is unsatisfiable.
2. *Exact monotone interpolant characterization:* For any $x in {0, 1}^N$:
   - If $fGS (x) = 1$, setting $y := x$ and setting $w_A$ to the gate values of $C_f (x)$ satisfies $A(x, y, w_A)$.
   - If $fGS (x) = 0$, setting $z := x$ and setting $w_B$ to the gate values of $C_f (x)$ satisfies $B(x, z, w_B)$.
   Consequently, any monotone real interpolant $C(x)$ separating ${x : exists y, w_A, space A(x, y, w_A)}$ from ${x : exists z, w_B, space B(x, z, w_B)}$ computes $fGS (x)$ exactly.
3. *Lower bound via Pudlák's monotone feasible interpolation:* By Pudlák \[21, Theorem 5\], because $Phi_N = A(x, y, w_A) and B(x, z, w_B)$ is unsatisfiable and every shared variable $x_i$ appears only positively in $A$ (and only negatively in $B$), any Cutting Planes refutation of $Phi_N$ of length $L$ yields a monotone real circuit of size $O(L)$ computing a monotone interpolant—hence computing $fGS$. By Theorem 1, $L = exp(Omega(N^(1\/4) \/ sqrt(ln N))) = exp(Omega(M^(Omega(1))))$. #h(0.5em) #h(1fr) $square$

= Sharpness barriers for code-based extensions (Proof of Theorem 4)

We now prove the three parts of Theorem 4, showing why the $1\/4$ exponent is a natural structural fixed point for list-decodable algebraic codes under this framework, and why the general robust-sunflower method stops at $exp(O(sqrt(N ln N)))$ even in $NPclass$.

== Folded Reed–Solomon codes (Proof of Theorem 4(1))

Fix a folding parameter $s >= 1$, and consider an $s$-folded Reed–Solomon code over $FQ$ with block length $m = (Q - 1)\/s$ (or $Q\/s$), alphabet $Sigma = FQ^s$, and message space ${P in FQ[X] : deg(P) <= d}$. Each codeword is a graph of $m$ points in $[m] times FQ^s$, so the natural monotone incidence-grid encoding has input length
$ N = m dot |Sigma| = m Q^s = Theta_s (Q^(s + 1)). $
Assume the framework conditions for an integer parameter $ell >= 1$ with $2 ell <= m$:
- *YES-distribution constraint:* For a uniform degree-$<= d$ polynomial $P$, each folded symbol reveals $s$ distinct evaluations of $P$. Because $2 ell <= m$, requiring $X = graph_s (P)$ to satisfy $PP[T subset.eq X] <= |Sigma|^(-|T|) = Q^(-s |T|)$ on all sets $T$ of size $|T| <= 2 ell$ with distinct block indices forces $2 s ell$ distinct evaluations to be independent, so $d + 1 >= 2 s ell$, i.e., $d = Omega(s ell)$. Moreover, YES-error decay requires $kappa <= |Sigma|\/2 = Q^s \/ 2$.
- *Count-guaranteed interpolation and NO-density constraint:* In $(s + 1)$-variate Guruswami–Rudra interpolation \[15\] with multiplicity $r >= 1$, one interpolates a nonzero polynomial $R(X, Y_1, dots, Y_s)$ of $(1, d, dots, d)$-weighted degree $< r m$ vanishing with multiplicity $r$ at every point of $S_x subset.eq [m] times FQ^s$. Every exponent tuple $(i, j_1, dots, j_s)$ satisfies $0 <= i < r m$ and $0 <= j_t <= floor((r m - 1)\/d)$ for each $t in [s]$, so the number of available monomials is at most $U <= r m (1 + r m \/ d)^s$, while each point of $S_x$ imposes $binom(r + s, s + 1) >= r^(s + 1)\/(s + 1)!$ homogeneous linear equations. Under count-guaranteed interpolation ($Mmax < U \/ binom(r + s, s + 1)$) and NO-distribution density $p N = p m Q^s <= Mmax$:
  - If $d >= m$, then $U <= r m (1 + r)^s$ and $U \/ binom(r + s, s + 1) = O_s (m)$, so $p = O_s (Q^(-s))$ and $C_0 ln(2 ell \/ epsilon)\/p <= kappa <= Q^s\/2$ immediately gives $ell = O_s (1)$.
  - If $d < m$, then $1 + r m \/ d <= 2 r m \/ d$, so $Mmax < U \/ binom(r + s, s + 1) = O_s (m^(s + 1) \/ d^s)$ and therefore
    $ p = O_s (m^s / (d^s Q^s)) = O_s (1 / d^s). $
- *Robust-sunflower balance:* Because $ln(2 ell \/ epsilon) = Omega(ell ln kappa)$ and $C_0 ln(2 ell \/ epsilon)\/p <= kappa <= Q^s \/ 2$, substituting $p = O_s (d^(-s))$ and $d = Omega(s ell)$ (for $d < m$) yields
  $ ell^(s + 1) = O_s (Q^s) ==> ell = O_s (Q^(s \/ (s + 1))). $
  Since $Q = Theta_s (N^(1 \/ (s + 1)))$, we obtain
  $ ell = O_s (N^(s \/ (s + 1)^2)). $
  For every integer $s >= 1$, $(s + 1)^2 - 4 s = (s - 1)^2 >= 0$, with equality iff $s = 1$. Hence $g(s) := s\/(s + 1)^2$ achieves its unique maximum $g(1) = 1\/4$ at unfolded Reed–Solomon ($s = 1$), and $g(s) <= 2\/9$ for all $s >= 2$. #h(1fr) $square$

== Algebraic-geometry codes (Proof of Theorem 4(2))

Let $calX \/ FQ$ be a smooth projective curve of genus $g >= 0$ with $m + 1$ distinct $FQ$-rational points $P_infinity, P_1, dots, P_m in calX(FQ)$, and let $C = ev(calL(a P_infinity)) subset.eq FQ^m$ be the one-point AG code of block length $m$ over $FQ$ (so the incidence-grid input length is $N = m Q$). Assume the framework conditions for an integer parameter $ell >= 1$:
- *Non-special Riemann–Roch regime:* $a >= 2 g - 1 + 2 ell$ (where the Goppa bound \[19\] guarantees dual distance $d(C^perp) >= a - 2 g + 2 > 2 ell$ and hence exact $2 ell$-wise independence $PP[T subset.eq X] <= Q^(-|T|)$ for all $|T| <= 2 ell$ with distinct coordinate positions). Note that this always implies $a >= 2 ell - 1 >= ell$ (covering $g = 0$, where $a = 2 ell - 1$ or $2 ell$ recovers Reed–Solomon), and when $g >= 1$ it also implies $a > 2 g$.
- *Count-guaranteed interpolation and NO-density:* Set $a' := min(a, m)$. In Shokrollahi–Wasserman / Guruswami–Sudan interpolation \[20, 14\] with multiplicity $r >= 1$, one seeks a nonzero polynomial $R(Y) = sum_(b=0)^t f_b Y^b$ with $f_b in calL((r m - 1 - b a) P_infinity)$ vanishing with multiplicity $r$ on $S_x subset.eq [m] times FQ$, where $t = floor((r m - 1)\/a)$. Since $dim calL(D) <= deg(D) + 1$ for every effective divisor $D$, the number of unknowns is at most
  $ U = sum_(b=0)^t dim calL((r m - 1 - b a) P_infinity) <= r m (1 + (r m) / a) <= (2 r^2 m^2) / a', $
  while each point of $S_x$ imposes $binom(r + 1, 2) >= r^2 \/ 2$ homogeneous linear equations. Thus count-guaranteed interpolation forces $Mmax < U \/ binom(r + 1, 2) <= 4 m^2 \/ a'$, and NO-distribution density $p N = p m Q = O(Mmax)$ gives $p = O(m \/ (a' Q))$.
- *Robust-sunflower scaling:* Assuming YES-error decay $kappa <= Q\/2$ and the robust-sunflower condition $C_0 ln(2 ell \/ epsilon)\/p <= kappa$ with $ln(2 ell \/ epsilon) = Omega(ell ln Q)$, substituting $p = O(m \/ (a' Q))$ yields
  $ (a' Q dot ell ln Q) / m = O(Q) ==> a' dot ell ln Q = O(m). $
  If $a >= m$, then $a' = m$, which immediately forces $ell ln Q = O(1)$ (and hence $ell = O(1)$). Otherwise $a < m$, so $a' = a$ and $a dot ell ln Q = O(m)$.

Assuming $a < m$ (the only non-trivial case), we now apply the exact *Hasse–Weil bound* \[19\] $|calX(FQ)| <= Q + 1 + 2 g sqrt(Q)$, which—since $m + 1 <= |calX(FQ)|$—gives $m <= Q + 2 g sqrt(Q)$ uniformly for every curve of genus $g >= 0$ over every $FQ$:
- *Case A ($m > 2 Q$):* Hasse–Weil gives $2 g sqrt(Q) >= m - Q > m\/2$, so $g > m\/(4 sqrt(Q)) > 0$ and hence $a > 2 g > m\/(2 sqrt(Q))$, i.e., $a = Omega(m\/sqrt(Q))$. Substituting $a = Omega(m\/sqrt(Q))$ into $a dot ell ln Q = O(m)$ gives $ell = O(sqrt(Q)\/ln Q)$, while $a >= ell$ gives $ell = O(sqrt(m\/ln Q))$. If $Q < N^(1\/3)$, then $sqrt(Q) < N^(1\/6)$, so $ell = O(sqrt(Q)\/ln Q) = O(N^(1\/6)) = o(N^(1\/4)\/(ln N)^(3\/4))$. If $Q >= N^(1\/3)$, then $ln Q >= (1\/3) ln N = Theta(ln N)$, and taking the geometric mean gives
  $ ell = O(min(sqrt(m / (ln Q)), space sqrt(Q) / (ln Q))) <= O((m / (ln Q) dot Q / ((ln Q)^2))^(1\/4)) = O((N^(1\/4)) / ((ln N)^(3\/4))). $
- *Case B ($m <= 2 Q$):* Since $m <= 2 Q$ and $N = m Q$, we have both $m^2 <= 2 m Q = 2 N$ (so $m <= sqrt(2 N)$) and $2 Q^2 >= m Q = N$ (so $Q >= sqrt(N\/2)$ and $ln Q = Omega(ln N)$). Using $a >= 2 ell - 1 >= ell$ in $a dot ell ln Q = O(m)$ directly gives
  $ ell = O(sqrt(m / (ln Q))) = O(((2 N)^(1\/4)) / (sqrt(ln N))) = O((N^(1\/4)) / (sqrt(ln N))). $

Combining Cases A and B yields the global barrier $ell = O(N^(1\/4)\/sqrt(ln N))$, matching Reed–Solomon. #h(1fr) $square$

== General robust-sunflower ceiling (Proof of Theorem 4(3))

Suppose a robust-sunflower approximation argument rules out every monotone Boolean or monotone real circuit of size $< S_0$ that achieves $PP[C(X) = 1] >= 1\/2$ and $PP[C(Y) = 0] >= 3\/4$ for a YES-distribution $X$ (on $f^(-1)(1)$, with uniform single-coordinate bound $PP[i in X] <= q$ for all $i in [N]$ and hence $EE[|X|] <= q N$) and a $p$-biased NO-distribution $Y tilde mu_p$ on ${0, 1}^N$ (with $PP[f(Y) = 0] >= 3\/4$), under the parameter constraints $kappa q <= 1$, robust-sunflower threshold $C_0 ln(1\/epsilon)\/p <= kappa$, and NO-error budget $S_0 epsilon <= 1$. Let $m in {1, dots, N}$ be a median Hamming weight of $X$, so $PP[|X| <= m] >= 1\/2$ and $PP[|X| >= m] >= 1\/2$.

1. *Trivial DNF upper bound:* Consider the monotone Boolean DNF $D_m (z) := or.big_(x in supp(X), space |x| <= m) bold(1)[x subset.eq z]$ (which is in particular a monotone real circuit). Since $f$ is monotone and $f(x) = 1$ for every $x in supp(X)$, we have $D_m (z) <= f(z)$ pointwise, so $D_m (Y) = 0$ whenever $f(Y) = 0$ (hence $PP[D_m (Y) = 0] >= 3\/4$), while $PP[D_m (X) = 1] >= PP[|X| <= m] >= 1\/2$. The number of terms of $D_m$ is at most $sum_(j=0)^m binom(N, j) <= (e N \/ m)^m$ (for $m <= N\/2$; and at most $2^N$ in general), each of width $<= m$, so $D_m$ is computed by a monotone circuit of size at most $m (e N \/ m)^m = exp(O(m ln N))$. By the separation-exclusion hypothesis applied to $D_m$, we must have $S_0 <= exp(O(m ln N))$, i.e., $ln S_0 = O(m ln N)$.
2. *Sunflower threshold bound:* On the other hand, $m\/2 <= EE[|X|] = sum_(i=1)^N PP[i in X] <= N q$, so $q >= m\/(2 N)$ and hence $kappa <= 1\/q <= 2 N \/ m$. Combining $S_0 epsilon <= 1$ with $C_0 ln(1\/epsilon)\/p <= kappa$ gives
   $ ln S_0 <= ln(1 / epsilon) <= (p kappa) / C_0 <= (2 N) / (C_0 m). $

Balancing the two bounds gives
$ ln S_0 <= min(O(m ln N), space (2 N) / (C_0 m)) <= O(sqrt(N ln N)), $
and therefore $S_0 = exp(O(sqrt(N ln N)))$, matching the $exp(N^(1\/2 - o(1)))$ bounds of Cavalar–Kumar–Rossman \[10\] and Mohamed \[25\] in $NPclass$ up to logarithmic factors. #h(1fr) $square$

= References

#set text(size: 8.8pt)
#set par(leading: 0.41em)

\[1\] A. A. Razborov. _Lower bounds for the monotone complexity of some Boolean functions._ Dokl. Akad. Nauk SSSR 281(4), 1985, pp. 798–801 (English translation in Soviet Math. Dokl. 31, 1985, pp. 354–357). \
\[2\] A. A. Razborov. _Lower bounds on monotone complexity of the logical permanent._ Mat. Zametki 37(6), 1985, pp. 887–900 (English translation in Math. Notes 37, 1985, pp. 485–493). \
\[3\] A. E. Andreev. _On a method for obtaining lower bounds for the complexity of individual monotone functions._ Dokl. Akad. Nauk SSSR 282(5), 1985, pp. 1033–1037 (English translation in Soviet Math. Dokl. 31, 1985, pp. 530–534). \
\[4\] N. Alon and R. B. Boppana. _The monotone circuit complexity of Boolean functions._ Combinatorica 7(1), 1987, pp. 1–22. \
\[5\] É. Tardos. _The gap between monotone and non-monotone circuit complexity is exponential._ Combinatorica 8(1), 1988, pp. 141–142. \
\[6\] D. Harnik and R. Raz. _Higher lower bounds on monotone size._ Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC), 2000, pp. 378–387. \
\[7\] R. Alweiss, S. Lovett, K. Wu, and J. Zhang. _Improved bounds for the sunflower lemma._ Annals of Mathematics 194(3), 2021, pp. 795–815 (preliminary version in STOC 2020). \
\[8\] A. Rao. _Coding for sunflowers._ Discrete Analysis 2020:2, 8 pp. \
\[9\] T. Bell, S. Chueluecha, and L. Warnke. _Note on sunflowers._ Discrete Mathematics 344(7), 2021, 112367. \
\[10\] B. P. Cavalar, M. Kumar, and B. Rossman. _Monotone circuit lower bounds from robust sunflowers._ Algorithmica 84(12), 2022, pp. 3678–3705 (preliminary version in LATIN 2020). \
\[11\] A. Garg, M. Göös, P. Kamath, and D. Sokolov. _Monotone circuit lower bounds from resolution._ Theory of Computing 16(13), 2020, pp. 1–30 (preliminary version in STOC 2018). \
\[12\] B. P. Cavalar and I. C. Oliveira. _Constant-depth circuits vs. monotone circuits._ Proceedings of the 38th Computational Complexity Conference (CCC), 2023, pp. 29:1–29:37. \
\[13\] B. P. Cavalar, M. Göös, A. Riazanov, A. Sofronova, and D. Sokolov. _Monotone circuit complexity of matching._ arXiv:2507.16105, 2025 (and ECCC TR25-102 / STOC 2026). \
\[14\] M. Sudan. _Decoding of Reed Solomon codes beyond the error-correction bound._ Journal of Complexity 13(1), 1997, pp. 180–193. \
\[15\] V. Guruswami and A. Rudra. _Explicit codes achieving list decoding capacity: Error-correction with optimal redundancy._ IEEE Transactions on Information Theory 54(1), 2008, pp. 135–150. \
\[16\] A. Garcia and H. Stichtenoth. _A tower of Artin–Schreier extensions of function fields attaining the Drinfeld–Vlăduț bound._ Inventiones Mathematicae 121(1), 1995, pp. 211–222. \
\[17\] R. M. Roth and G. Ruckenstein. _Efficient decoding of Reed–Solomon codes beyond half the minimum distance._ IEEE Transactions on Information Theory 46(1), 2000, pp. 246–257. \
\[18\] M. O. Rabin. _Probabilistic algorithms in finite fields._ SIAM Journal on Computing 9(2), 1980, pp. 273–280. \
\[19\] H. Stichtenoth. _Algebraic Function Fields and Codes._ 2nd edition, Graduate Texts in Mathematics 254, Springer, 2009. \
\[20\] M. A. Shokrollahi and H. Wasserman. _List decoding of algebraic-geometric codes._ IEEE Transactions on Information Theory 45(2), 1999, pp. 432–437. \
\[21\] P. Pudlák. _Lower bounds for resolution and cutting plane proofs and monotone computations._ Journal of Symbolic Logic 62(3), 1997, pp. 981–998. \
\[22\] A. Haken and S. A. Cook. _An exponential lower bound for the size of monotone real circuits._ Journal of Symbolic Logic 64(1), 1999, pp. 409–416. \
\[23\] S. Jukna. _Combinatorics of monotone computations._ Combinatorica 19(1), 1999, pp. 65–85. \
\[24\] P. Hrubeš and P. Pudlák. _Random formulas, monotone circuits, and interpolation._ Proceedings of the 58th Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2017, pp. 121–131. \
\[25\] S. Mohamed. _Monotone Real Circuits and SAT / Robust Sunflowers._ Version 3, December 22, 2026, DOI: 10.5281/zenodo.25545127, #link("https://github.com/Ruwad-io/paper-monotone-real-sat")[github.com/Ruwad-io/paper-monotone-real-sat].
