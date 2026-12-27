#let author = "Daniel Berlin"
#let title = "An exp(Omega(N^(1/4) / sqrt(ln N))) Monotone Circuit Lower Bound in P via Monotonized Sudan List-Decoding"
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
#let calS = $cal(S)$
#let calX = $cal(X)$
#let fGS = $f_"GS"$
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
  #text(size: 14.2pt, weight: "bold", hyphenate: false)[
    An $exp(Omega(N^(1\/4) \/ sqrt(ln N)))$ Monotone Circuit Lower Bound in $Pclass$ \
    via Monotonized Sudan List-Decoding
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/monotone-p-sudan-rs")[github.com/dberlin/random-agent-research/monotone-p-sudan-rs]]
]

#v(0.45em)

*Abstract.* Without a density threshold, deciding whether a subset $S_x subset.eq FQ times FQ$ contains the graph of a low-degree univariate polynomial over $FQ$ is Andreev's (1985) polynomial function, for which Alon and Boppana (1987) proved an $exp(Omega(N^(1\/4 - o(1))))$ monotone circuit lower bound in $NPclass$. We show that adding a simple cardinality threshold—accepting $x in {0, 1}^N$ iff either $|S_x| > Mmax := floor(Q^2 \/ (3 d))$ or $S_x subset.eq FQ times FQ$ contains the graph of a polynomial $P in FQ[X]$ of degree at most $d = Theta(sqrt(Q \/ ln Q))$ (with $Q = 2^(floor((1\/2) log_2 N))$)—places this monotone function $fGS : {0, 1}^N -> {0, 1}$ in deterministic polynomial time ($Pclass$) with no loss in its $exp(Omega(N^(1\/4) \/ sqrt(ln N)))$ monotone circuit lower bound. Monotonicity is immediate, while deterministic $poly(N)$-time decidability follows from Sudan's ($r = 1$) bivariate interpolation algorithm combined with a characteristic-$2$-safe Roth–Ruckenstein root-finding procedure using brute-force univariate root search over $FQ$. The monotone circuit lower bound is proved via the Razborov approximation method powered by the Rao / Bell–Chueluecha–Warnke / Cavalar–Kumar–Rossman robust sunflower lemma, with non-circular approximation parameters and an explicit hardwired universal constant $C_0$. Relative to published monotone circuit lower bounds for functions in $Pclass$—notably Tardos (1988) at $exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$, Garg–Göös–Kamath–Sokolov (2018/2020) at $exp(N^epsilon)$ for a small unspecified constant $epsilon > 0$ (for lifted $bb(Z)_2$-Tseitin / 3XOR-SAT in $plus.o sans("L") subset.eq Pclass$), and Cavalar–Göös–Riazanov–Sofronova–Sokolov (2025/2026) at $exp(Omega(N^(1\/6 - o(1))))$ for Bipartite Perfect Matching—this construction raises the explicit exponent in $Pclass$ from $1\/6$ to $1\/4$. We also establish a distributional average-case hardness corollary on the balanced mixture $calD = (1\/2) X + (1\/2) Y$, proving agreement at most $1\/2 + delta$ for every constant $delta in (0, 1\/2]$ at size $exp(Omega(delta ln(1\/delta) N^(1\/4) \/ sqrt(ln N)))$ (and $1\/2 + 1\/20 + o(1)$ at the exact worst-case threshold), and we prove three sharpness barriers explaining why folded Reed–Solomon codes (exponent $s\/(s+1)^2$, uniquely maximized at $s = 1$) and one-point algebraic-geometry codes in the non-special Riemann–Roch regime (via the Drinfeld–Vlăduț bound) hit the same $1\/4$ exponent ceiling, while the general robust-sunflower method caps at $exp(O(sqrt(N ln N)))$ even in $NPclass$.

= Introduction and main results

Understanding the maximal possible separation between polynomial-size general circuits (or deterministic polynomial time $Pclass$) and monotone Boolean circuits (built from fan-in-$2$ $and$ and $or$ gates without negations) is a classical problem in circuit complexity. In 1985, Razborov \[1, 2\] and Andreev \[3\] introduced the approximation method and established the first superpolynomial and exponential monotone circuit lower bounds: Razborov proved $N^(Omega(log N))$ for Clique (in $NPclass$) and for Bipartite Perfect Matching (in $Pclass$), while Andreev \[3\] introduced the polynomial-graph containment function over finite fields and proved an $exp(Omega(N^(1\/8 - epsilon)))$ lower bound in $NPclass$. Alon and Boppana \[4\] sharpened the Clique lower bound to $exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$ (on $N = binom(v, 2)$ edge variables) and strengthened the lower bound for Andreev's polynomial function in $NPclass$ to $exp(Omega(N^(1\/4 - o(1))))$. Tardos \[5\] transferred the Clique exponent to $Pclass$ by constructing a monotone function sandwiched by the Lovász $theta.alt$-function, achieving $exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$ in $Pclass$.

In the decades since, monotone circuit lower bounds in $NPclass$ advanced substantially: Harnik and Raz \[6\] reached $exp(Omega((N \/ log N)^(1\/3)))$, and following the breakthrough on the sunflower conjecture by Alweiss, Lovett, Wu, and Zhang \[7\] (simplified by Rao \[8\] and sharpened by Bell, Chueluecha, and Warnke \[9\]), Cavalar, Kumar, and Rossman \[10\] combined robust sunflowers with the approximation method to obtain $exp(Omega(N^(1\/2 - o(1))))$ for an explicit function in $NPclass$ (and $n^(Omega(k))$ for Clique up to $k <= n^(1\/3 - o(1))$). For functions in $Pclass$, however, published explicit exponents have remained at or below $1\/6$: Garg, Göös, Kamath, and Sokolov \[11\] obtained $exp(N^epsilon)$ for a small unspecified constant $epsilon > 0$ for lifted $bb(Z)_2$-Tseitin / 3XOR-SAT (in $plus.o sans("L") subset.eq sans("NC")^2 subset.eq Pclass$) via Resolution-to-monotone-circuit lifting; Cavalar and Oliveira \[12\] established quasipolynomial separations against $AC0$ and exponential separations for $AC0[plus.o]$; and Cavalar, Göös, Riazanov, Sofronova, and Sokolov \[13\] resolved Razborov's forty-year open problem for Bipartite Perfect Matching on $n$-vertex graphs ($N = n^2$ input bits), proving an exponential lower bound of $exp(Omega(n^(1\/3 - o(1)))) = exp(Omega(N^(1\/6 - o(1))))$. Table 1 summarizes these published milestones alongside the present result.

#block(breakable: false)[
#align(center)[
#set text(size: 8.0pt)
#set par(justify: false)
#table(
  columns: (1.55in, 0.52in, 1.58in, 1.48in, 1.37in),
  align: (left, center, left, left, left),
  stroke: 0.4pt,
  inset: 3.4pt,
  [*Reference*], [*Class*], [*Explicit function*], [*Monotone circuit lower bound*], [*Core technique*],
  [Razborov (1985) \[2\]], [$Pclass$], [Perfect Matching ($N = n^2$)], [$N^(Omega(log N))$], [Approximation method],
  [Andreev (1985) \[3\]; Alon–Boppana (1987) \[4\]], [$NPclass$], [Polynomial graph $subset.eq FQ^2$ (unthresholded)], [$exp(Omega(N^(1\/4 - o(1))))$], [Classical sunflowers],
  [Tardos (1988) \[5\]], [$Pclass$], [Lovász $theta.alt$-sandwich ($N = binom(v, 2)$)], [$exp(Omega(N^(1\/6) \/ (ln N)^(1\/3)))$], [Alon–Boppana + SDP],
  [Harnik–Raz (2000) \[6\]], [$NPclass$], [Small-bias / RS-like witness], [$exp(Omega((N \/ log N)^(1\/3)))$], [Approximation method],
  [GGKS (2018/2020) \[11\]], [$plus.o sans("L") subset.eq Pclass$], [Lifted $bb(Z)_2$-Tseitin / 3XOR-SAT], [$exp(N^epsilon)$ (small unspecified $epsilon > 0$)], [Resolution lifting],
  [CKR (2020/2022) \[10\]], [$NPclass$], [Harnik–Raz function], [$exp(Omega(N^(1\/2 - o(1))))$], [Robust sunflowers],
  [Cavalar–Oliveira (2023) \[12\]], [$AC0$], [Monotone CSP in $AC0$], [Quasipolynomial (depth $Omega(log^k N)$)], [Monotone CSP lifting],
  [CGRSS (2025/2026) \[13\]], [$Pclass$], [Perfect Matching ($N = n^2$)], [$exp(Omega(N^(1\/6 - o(1))))$], [Matching sunflowers],
  [*This work (Theorem 1)*], [$Pclass$], [Thresholded Andreev / Sudan RS ($fGS$)], [$exp(Omega(N^(1\/4) \/ sqrt(ln N)))$], [Sudan ($r = 1$) + robust sunflowers],
)
#v(0.15em)
#text(size: 8.2pt)[*Table 1:* Published monotone Boolean circuit lower bounds in $Pclass$ and $NPclass$ compared with Theorem 1 (all bounds expressed in the number of input bits $N$).]
]
]

Our core contribution is transparent: we place Andreev's (1985) polynomial function \[3, 4\] into deterministic $Pclass$ by adjoining a cardinality threshold $|S_x| > Mmax$ and deciding the sparse regime via Sudan's ($r = 1$) list-decoding algorithm \[14\] with characteristic-$2$-safe Roth–Ruckenstein root-finding \[17\], while preserving the full $exp(Omega(N^(1\/4) \/ sqrt(ln N)))$ monotone circuit lower bound via the Rao / Bell–Chueluecha–Warnke / Cavalar–Kumar–Rossman robust sunflower lemma \[8, 9, 10\]. Relative to the published in-$Pclass$ bounds in Table 1, this raises the explicit exponent in $Pclass$ from $1\/6$ to $1\/4$.

== Main theorems

*Theorem 1 (Worst-Case Monotone Circuit Lower Bound in $Pclass$).* _There exists an explicit family of monotone Boolean functions $fGS : {0, 1}^N -> {0, 1}$ computable in deterministic polynomial time ($Pclass$) such that for all sufficiently large $N$, every monotone Boolean circuit computing $fGS$ has size at least_
$ S_0 = exp(Omega((N^(1\/4)) / (sqrt(ln N)))). $

Because the approximation proof bounds the one-sided error of *every* small monotone circuit $C$ against the YES-distribution $X$ and the $p$-biased NO-distribution $Y tilde mu_p$ without assuming $C = fGS$, we immediately obtain a distributional average-case hardness result on the balanced mixture $calD := (1\/2) X + (1\/2) Y$ for the exact same function $fGS in Pclass$.

*Theorem 2 (Distributional Average-Case Hardness in $Pclass$).* _Let $fGS : {0, 1}^N -> {0, 1}$ be the explicit monotone function in $Pclass$ of Theorem 1, and let $calD := (1\/2) X + (1\/2) Y$ be the balanced mixture of the YES-distribution $X$ and NO-distribution $Y tilde mu_p$ defined in Section 4.1._
1. _(At the worst-case size threshold): For all sufficiently large $N$, every monotone circuit $C$ of size $S < S_0 = (1\/10)(16 e)^ell = exp(Omega(N^(1\/4) \/ sqrt(ln N)))$ satisfies_
   $ PP_(Z tilde calD) [C(Z) = fGS (Z)] <= 1 / 2 + 1 / 20 + o(1). $
2. _(Arbitrarily small advantage): For every constant $delta in (0, 1\/2]$ and all sufficiently large $N$, every monotone circuit $C$ of size $S <= delta dot B^(ell') = exp(Omega((delta ln(1\/delta) N^(1\/4)) \/ sqrt(ln N)))$ (where $B := max(16 e, ceil(2\/delta))$ and $ell' := floor((16 e \/ B) ell)$) satisfies_
   $ PP_(Z tilde calD) [C(Z) = fGS (Z)] <= 1 / 2 + delta. $
   _More generally, for any $delta = delta(N) in [1\/(8 e ell), 1\/2]$ with $delta(N) -> 0$ (for example, $delta = (ln N)^(-1)$), every monotone circuit of size $<= delta B^(ell')$ agrees with $fGS$ on $calD$ with probability at most $1\/2 + delta = 1\/2 + o(1)$._

Finally, it is natural to ask whether replacing Reed–Solomon codes by stronger list-decodable algebraic codes—such as Folded Reed–Solomon codes (Guruswami–Rudra \[15\]) or algebraic-geometry (AG) codes on Garcia–Stichtenoth towers \[16\]—can push the exponent in $Pclass$ past $1\/4$. Theorem 3 proves that both families encounter the exact same $1\/4$ barrier under this framework, and recalls the general $exp(O(sqrt(N ln N)))$ ceiling of the robust-sunflower method even in $NPclass$.

*Theorem 3 (Code-Based and Robust-Sunflower Sharpness Barriers).*
1. _(Folded Reed–Solomon barrier): In the $s$-folded Reed–Solomon instantiation ($s >= 1$, block length $m = (Q - 1)\/s$, alphabet $Sigma = FQ^s$, input length $N = m Q^s = Theta(Q^(s+1)\/s)$), the interpolation-density and robust-sunflower constraints force $ell = O(N^(s\/(s+1)^2))$, whose exponent $g(s) = s\/(s+1)^2$ is uniquely maximized among integers $s >= 1$ at $s = 1$ ($g(1) = 1\/4$, whereas $g(s) <= 2\/9$ for all $s >= 2$)._
2. _(Algebraic-geometry code barrier): For any one-point AG code $C = ev(calL(a P_infinity))$ of block length $m$ over $FQ$ ($N = m Q$) on a smooth projective curve $calX \/ FQ$ of genus $g$ in the non-special Riemann–Roch regime $a >= 2 g - 1 + 2 ell$ (where the Goppa bound guarantees dual distance $> 2 ell$ and hence $2 ell$-wise independence), the Drinfeld–Vlăduț bound $m <= (1 + o(1)) g (sqrt(Q) - 1)$ combined with $r = 1$ interpolation and robust sunflowers forces $ell = O(min(sqrt(m \/ ln Q), sqrt(Q) \/ ln Q)) = O(N^(1\/4) \/ (ln N)^(3\/4))$._
3. _(General robust-sunflower ceiling): Any monotone circuit lower bound $S_0$ proved via the robust-sunflower approximation method separating a YES-distribution $X$ from a $p$-biased NO-distribution $Y tilde mu_p$ on ${0, 1}^N$ (with uniform single-coordinate bound $PP[i in X] <= q$, $kappa q <= 1$, sunflower threshold $C_0 ln(1\/epsilon)\/p <= kappa$, and NO-error budget $S_0 epsilon <= 1$) satisfies $S_0 = exp(O(sqrt(N ln N)))$, even when the target function lies only in $NPclass$._

== Proof overview

The core idea is to take the Reed–Solomon codeword-containment problem on the grid $FQ times FQ$ ($N approx Q^2$) and *monotonize* it via a cardinality threshold $Mmax = floor(Q^2 \/ (3 d))$:
- Above $Mmax$ points, $fGS$ unconditionally outputs $1$. This makes $fGS$ monotone and avoids the NP-hard regime of list-decoding dense received sets.
- At or below $Mmax$ points, the number of bivariate monomials $X^a Y^b$ of $(1, d)$-weighted degree $< Q$ exceeds $Q^2 \/ (2 d) > Mmax$, so Sudan's $r = 1$ interpolation \[14\] deterministically finds a nonzero $R(X, Y)$ vanishing on $S_x$. Every degree-$<= d$ polynomial $P$ with $graph(P) subset.eq S_x$ satisfies $(Y - P(X)) divides R(X, Y)$ and is recovered deterministically by Roth–Ruckenstein root-finding \[17\]. Because $Q = 2^k <= sqrt(N)$, univariate roots over $FQ$ at each recursion node are found by brute-force evaluation over all $Q$ field elements, avoiding randomized factorization and characteristic-$2$ derivative pitfalls.
- For the lower bound, a random degree-$<= d$ polynomial graph $X = graph(P)$ is $(d + 1)$-wise independent across distinct $x$-coordinates ($PP[T subset.eq X] <= Q^(-|T|)$ for $|T| <= d + 1$), while a $p$-biased random subset $Y tilde mu_p$ with $p = 1\/(4 d)$ has $EE[|Y|] = Q^2\/(4 d) < (3\/4)(Mmax + 1)$ and therefore misses both the cardinality threshold and every degree-$<= d$ polynomial graph w.h.p. Setting $ell = Theta(sqrt(Q \/ ln Q))$ and $d = 2 ell$ balances the robust-sunflower threshold $C_0 ln(2 ell \/ epsilon)\/p = O(ell^2 ln Q)$ against $kappa = Q\/(16 e)$, yielding $S_0 = (1\/10)(16 e)^ell = exp(Omega(N^(1\/4) \/ sqrt(ln N)))$.

= Preliminaries: Finite-field construction and robust sunflowers

For all sufficiently large $N$, define
$ k := floor((1) / (2) log_2 N), quad Q := 2^k, $
so that $Q <= sqrt(N) < 2 Q$ and hence $Q^2 <= N < 4 Q^2$. To ensure that $fGS$ is completely explicit and decidable in deterministic $poly(N)$ time (with no nonuniform advice), we construct $FQ$ deterministically from $N$ as follows: enumerate all $2^k = Q <= sqrt(N)$ monic polynomials $P(theta) in F2[theta]$ of degree $k$ in lexicographic order of their coefficient vectors, and test each $P$ for irreducibility over $F2$ using Rabin's deterministic irreducibility test \[18\] (verifying $gcd(P(theta), theta^(2^k) - theta) = P(theta)$ and $gcd(P(theta), theta^(2^(k\/q)) - theta) = 1$ for every prime divisor $q divides k$, computed via repeated squaring modulo $P(theta)$ in $poly(k) = poly(log N)$ time). Selecting the lexicographically first irreducible $P_k (theta)$ produces a canonical representation $FQ tilde.equiv F2[theta]\/(P_k (theta))$ in deterministic $O(Q dot poly(log Q)) = poly(N)$ time, with field arithmetic taking $poly(log Q)$ time per operation.

For $p in (0, 1)$, let $mu_p$ denote the $p$-biased product distribution on subsets of a finite ground set $U$, in which each element of $U$ is included independently with probability $p$. Recall that a family $calF$ of sets is *$r$-spread* if for every nonempty subset $T subset.eq U$, the link $calF_T := {A in calF : T subset.eq A}$ satisfies $|calF_T| <= |calF|\/r^(|T|)$. We invoke the published spread-lemma / robust-sunflower theorem of Rao \[8\] (following Alweiss–Lovett–Wu–Zhang \[7\]), Bell–Chueluecha–Warnke \[9\], and Cavalar–Kumar–Rossman \[10\].

*Lemma 2.1 (Robust Sunflower Lemma \[8, 9, 10\]).* _There exists a universal constant $C_0 > 1$ (any fixed valid integer constant from the spread-lemma proofs of \[8, 9\] may be hardwired once and for all) such that for every integer $s >= 1$, every $p in (0, 1)$, and every $epsilon in (0, 1\/2]$, every $s$-uniform family $calF$ of subsets of a finite ground set $U$ with_
$ |calF| > ((C_0 ln(s \/ epsilon)) / p)^s $
_contains a $(p, epsilon)$-robust sunflower $calS subset.eq calF$ with $|calS| >= 2$ and core $K := inter.big_(A in calS) A$ satisfying $|K| < s$ and_
$ PP_(Y tilde mu_p) [exists A in calS, space A without K subset.eq Y] >= 1 - epsilon. $

_Remark on $|calS| >= 2$ and $|K| < s$._ In the spread-lemma derivation \[8, 9\], setting $r := (C_0 ln(s\/epsilon))\/p > 1$ and taking a maximal subset $K subset.eq U$ with $|calF_K| >= |calF|\/r^(|K|)$, we cannot have $|K| = s$ because $|calF|\/r^s > 1$ while $|calF_K| <= 1$ for $|K| = s$. Hence $|K| < s$, the link $calS' := {A without K : A in calF_K}$ is $r$-spread with $|calS'| >= r^(s - |K|) > 1$ (so $|calS'| >= 2$), and $inter.big_(B in calS') B = emptyset$ (otherwise some element lies in all of $calS'$, contradicting $r$-spreadness for $r > 1$). Applying the spread lemma to $calS'$ gives $PP_(Y tilde mu_p)[exists B in calS', space B subset.eq Y] >= 1 - epsilon$, so $calS := calF_K$ has $|calS| >= 2$ and exact intersection $inter.big_(A in calS) A = K$ with $|K| < s$.

= Construction of $fGS$, monotonicity, and membership in $Pclass$

Identify the first $Q^2$ input coordinates of $x in {0, 1}^N$ with the grid $FQ times FQ$ (in the canonical lexicographic order of $FQ$). The remaining $N - Q^2$ coordinates are dummy variables; in any monotone circuit they may be fixed to $0$ without increasing circuit size. Each input $x in {0, 1}^N$ defines the subset
$ S_x := {(alpha, beta) in FQ times FQ : x_(alpha, beta) = 1} subset.eq FQ times FQ. $
Fix once and for all a concrete universal integer constant $C_0 > 1$ valid for Lemma 2.1 (so $fGS$ is completely explicit with no unspecified parameters), and set the integer parameters
$ ell := floor(sqrt(Q / (384 e C_0 ln Q))), quad d := 2 ell, quad Mmax := floor(Q^2 / (3 d)). $
For all sufficiently large $N$ (equivalently, sufficiently large $Q$), we have $ell >= 1$ and $d = 2 ell < Q\/2$. Define $fGS : {0, 1}^N -> {0, 1}$ by
$ fGS (x) = 1 <==> (|S_x| > Mmax) or (exists P in FQ[X], space deg(P) <= d, space graph(P) subset.eq S_x), $
where $graph(P) := {(alpha, P(alpha)) : alpha in FQ} subset.eq FQ times FQ$.

*Lemma 3.1 (Monotonicity).* _The function $fGS : {0, 1}^N -> {0, 1}$ is monotone._

_Proof._ If $x <= x'$ coordinatewise, then $S_x subset.eq S_(x')$. Hence $|S_x| > Mmax$ implies $|S_(x')| > Mmax$, and $graph(P) subset.eq S_x$ implies $graph(P) subset.eq S_(x')$. #h(1fr) $square$

*Lemma 3.2 (Deterministic Polynomial-Time Decidability).* _The family $fGS$ belongs to $Pclass$._

_Proof._ Given $x in {0, 1}^N$, first construct $FQ$ deterministically in $poly(N)$ time as in Section 2 and compute $|S_x|$.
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

= Monotone circuit lower bound (Proofs of Theorems 1 and 2)

Without loss of generality, fix all $N - Q^2$ dummy variables to $0$, so any monotone circuit $C$ on ${0, 1}^N$ becomes a monotone circuit on ${0, 1}^(Q^2)$ of no greater size.

== The YES- and NO-distributions

- *YES-distribution $X$:* Sample a polynomial $P in FQ[X]$ of degree $<= d$ uniformly at random (choosing its $d + 1$ coefficients independently and uniformly from $FQ$), and set $X := graph(P) subset.eq FQ times FQ$. By definition, $fGS (X) = 1$ with probability $1$. Moreover, for every subset $T subset.eq FQ times FQ$ of size $s <= d + 1$,
  $ PP[T subset.eq X] <= Q^(-s), $
  with equality if all $s$ points of $T$ have distinct first coordinates (since evaluating a uniform degree-$<= d$ polynomial at $s <= d + 1$ distinct points of $FQ$ yields a uniform tuple in $FQ^s$), and $PP[T subset.eq X] = 0$ otherwise (since $graph(P)$ has at most one point per first coordinate).

- *NO-distribution $Y tilde mu_p$:* Set $p := 1\/(4 d) = 1\/(8 ell)$, and form $Y subset.eq FQ times FQ$ by including each $(alpha, beta) in FQ times FQ$ independently with probability $p$.
  1. *Cardinality tail:* Since $Mmax = floor(Q^2 \/ (3 d))$, we have $Mmax + 1 > Q^2 \/ (3 d)$, and therefore
     $ EE[|Y|] = p Q^2 = (Q^2) / (4 d) < (3) / (4)(Mmax + 1), $
     i.e., $Mmax + 1 > (4\/3) EE[|Y|]$. By the multiplicative Chernoff bound $PP[|Y| >= (1 + gamma) mu] <= exp(-gamma^2 mu \/ (2 + gamma))$ with $mu = Q^2\/(4 d)$ and $gamma = 1\/3$,
     $ PP[|Y| > Mmax] = PP[|Y| >= Mmax + 1] <= exp(-(Q^2) / (84 d)) = exp(-Omega(Q^(3\/2) sqrt(ln Q))) = o(1). $
  2. *Codeword containment tail:* By a union bound over all $Q^(d + 1)$ polynomials $P in FQ[X]$ of degree $<= d$,
     $ PP[exists P, space deg(P) <= d : graph(P) subset.eq Y] <= Q^(d + 1) p^Q = exp((2 ell + 1) ln Q - Q ln(8 ell)) = exp(-Omega(Q ln Q)) = o(1), $
     since $(2 ell + 1) ln Q = O(sqrt(Q ln Q)) = o(Q ln(8 ell))$.

  Setting $eta_Q := PP_(Y tilde mu_p)[fGS (Y) = 1]$, we have
  $ eta_Q <= exp(-(Q^2) / (84 d)) + exp((2 ell + 1) ln Q - Q ln(8 ell)) = exp(-Omega(Q ln Q)) = o(1), $
  and in particular $PP_(Y tilde mu_p)[fGS (Y) = 0] = 1 - eta_Q >= 3\/4$ for all sufficiently large $Q$.

== Parameterized robust-sunflower approximation

To prove Theorems 1 and 2 simultaneously without modifying $fGS$, $X$, or $Y$, we state the gate-by-gate approximation lemma for an arbitrary base parameter $B >= 16 e$ (Theorem 1 uses $B = 16 e$; Theorem 2 tunes $B = max(16 e, ceil(2\/delta))$).

*Lemma 4.1 (Gate-by-Gate Robust-Sunflower Approximation).* _Let $Q$ be sufficiently large (in particular $Q >= 32 e$ and $ell >= 1$), and let $B$ satisfy $16 e <= B <= 16 e ell$. Set_
$ ell' := floor((16 e) / B ell), quad kappa' := Q / B, quad epsilon' := 1 / (4 (kappa')^(2 ell') B^(ell')). $
_Then for every monotone circuit $C$ on ${0, 1}^(Q^2)$ of size $S$, there exists a family $calA_"out"$ of subsets of $FQ times FQ$ of size at most $ell'$ satisfying $|calA_"out"^((s))| <= (kappa')^s$ for every $s in {0, dots, ell'}$ (where $calA^((s)) := {A in calA : |A| = s}$) such that its monotone DNF $D_"out" (x) := or.big_(A in calA_"out") bold(1)[A subset.eq S_x]$ satisfies:_
1. _(NO-side one-sided error): $PP_(Y tilde mu_p) [D_"out" (Y) = 1 "and" C(Y) = 0] <= S \/ B^(ell')$._
2. _(YES-side one-sided error): $PP_X [C(X) = 1 "and" D_"out" (X) = 0] <= 2 S B^(-ell' - 1)$._

_Proof._ First verify that the parameters are valid and non-circular. Since $B <= 16 e ell$, we have $1 <= ell' <= ell$ and $kappa' = Q\/B >= Q\/(16 e ell) >= 2$ for large $Q$, whence $epsilon' in (0, 1\/2]$. For every $s in {1, dots, 2 ell'}$,
$ ln(s / epsilon') <= ln((2 ell') / epsilon') = ln(8 ell') + 2 ell' ln(Q / B) + ell' ln B = 2 ell' ln Q - ell' ln B + ln(8 ell') < 2 ell' ln Q, $
because $B >= 16 e$ and $ell' >= 1$ imply $ell' ln B - ln(8 ell') >= ell' ln(16 e) - ln(8 ell') > 0$ (indeed, at $ell' = 1$ this is $ln(2 e) > 0$, and its derivative in $ell'$ is $ln(16 e) - 1\/ell' > 0$). Recalling $p = 1\/(8 ell)$ and $ell <= sqrt(Q\/(384 e C_0 ln Q))$, the robust-sunflower threshold of Lemma 2.1 satisfies
$ (C_0 ln(s \/ epsilon')) / p < 16 C_0 ell ell' ln Q <= 16 C_0 ell ((16 e) / B ell) ln Q <= (16 dot 16 e) / (384 e B) Q = (2) / (3) (Q) / B < Q / B = kappa'. $
Thus every $s$-uniform family $calF$ ($1 <= s <= 2 ell'$) of size $|calF| > (kappa')^s$ contains a $(p, epsilon')$-robust sunflower $calS subset.eq calF$ with $|calS| >= 2$ and core $K$ ($|K| < s$).

Now induct on the gates $g$ of $C$ in topological order, maintaining for each gate $g$ a family $calA_g$ of subsets of $FQ times FQ$ of size $<= ell'$ with $|calA_g^((s))| <= (kappa')^s$ for all $0 <= s <= ell'$, representing the DNF $D_g (x) := D(calA_g)(x) = or.big_(A in calA_g) bold(1)[A subset.eq S_x]$. Because $kappa' >= 2$, we always have $|calA_g| <= sum_(s=0)^(ell') (kappa')^s <= 2 (kappa')^(ell')$.
- *Input gate $x_(alpha, beta)$:* Set $calA_(x_(alpha, beta)) := {{(alpha, beta)}}$ (exact, zero error).
- *OR gate $g = g_1 or g_2$:* Initialize $calG := calA_(g_1) union calA_(g_2)$, so $|calG| <= 4 (kappa')^(ell')$ and all sets in $calG$ have size $<= ell'$. Repeatedly pick any $s in {1, dots, ell'}$ with $|calG^((s))| > (kappa')^s$, apply Lemma 2.1 to obtain a $(p, epsilon')$-robust sunflower $calS subset.eq calG^((s))$ with $|calS| >= 2$ and core $K = inter.big_(A in calS) A$ ($|K| < s$), and replace $calS$ by ${K}$ in $calG$ (if $K$ is already in $calG$, simply delete $calS$). Each plucking strictly decreases $|calG|$ by at least $|calS| - 1 >= 1$, so at most $4 (kappa')^(ell') <= 4 (kappa')^(2 ell')$ pluckings occur. Set $calA_g := calG$.
- *AND gate $g = g_1 and g_2$:* Initialize $calG := {A union B : A in calA_(g_1), space B in calA_(g_2)}$, so $|calG| <= (2 (kappa')^(ell'))^2 = 4 (kappa')^(2 ell')$ and all sets in $calG$ have size $<= 2 ell'$. Repeatedly pluck $(p, epsilon')$-robust sunflowers whenever $|calG^((s))| > (kappa')^s$ for any $s in {1, dots, 2 ell'}$; again at most $4 (kappa')^(2 ell')$ pluckings occur. Finally, truncate to width $ell'$ by setting $calA_g := {A in calG : |A| <= ell'}$.

*Error accounting.* Let $C_g$ denote the subcircuit rooted at gate $g$.
- *NO-side error (on $Y tilde mu_p$):* If $D_"out" (Y) = 1$ while $C(Y) = 0$, let $g$ be a first gate in topological order with $D_g (Y) = 1$ and $C_g (Y) = 0$. Since $D_(g_i)(Y) <= C_(g_i)(Y)$ for the inputs $g_i$ of $g$, the initial unplucked family $calG_"init"$ at gate $g$ evaluates to $0$ on $Y$. Truncation only deletes sets and can only turn $1$ into $0$; hence some plucking at gate $g$ (replacing $calS$ by $K$) must turn $0$ into $1$ on $Y$, meaning $K subset.eq Y$ while $A subset.eq.not Y$ for all $A in calS$. Because $K$ is disjoint from $union.big_(A in calS) (A without K)$ and $Y tilde mu_p$ is a product measure,
  $ PP_Y [K subset.eq Y "and" forall A in calS, space A subset.eq.not Y] = PP_Y [K subset.eq Y] dot PP_Y [forall A in calS, space (A without K) subset.eq.not Y] <= epsilon'. $
  Taking a union bound over at most $4 (kappa')^(2 ell')$ pluckings at each of the $S$ gates yields
  $ PP_Y [D_"out" (Y) = 1 "and" C(Y) = 0] <= S dot 4 (kappa')^(2 ell') epsilon' = S / B^(ell'). $
- *YES-side error (on $X = graph(P)$):* If $C(X) = 1$ while $D_"out" (X) = 0$, let $g$ be a first gate in topological order with $C_g (X) = 1$ and $D_g (X) = 0$. Because $C_(g_i)(X) <= D_(g_i)(X)$ for the inputs of $g$, the initial family $calG_"init"$ evaluates to $1$ on $X$. Plucking replaces $calS$ by $K subset.eq A$ ($forall A in calS$), which can only turn $0$ into $1$; hence $g$ must be an AND gate whose truncation step deleted some set $T in calG$ of size $s in {ell' + 1, dots, 2 ell'}$ with $T subset.eq X$. Before truncation, $|calG^((s))| <= (kappa')^s$ for each $s in {ell' + 1, dots, 2 ell'}$. Since $2 ell' <= 2 ell = d < d + 1$, every deleted set $T$ of size $s$ satisfies $PP_X [T subset.eq X] <= Q^(-s)$. By a union bound over all deleted sets at gate $g$, the YES-error introduced at gate $g$ is at most
  $ sum_(s = ell' + 1)^(2 ell') (kappa' / Q)^s = sum_(s = ell' + 1)^(2 ell') B^(-s) < (B^(-ell' - 1)) / (1 - 1\/B) < 2 B^(-ell' - 1) $
  (as $B >= 16 e > 2$). Summing over all $S$ gates gives $PP_X [C(X) = 1 "and" D_"out" (X) = 0] <= 2 S B^(-ell' - 1)$. #h(1fr) $square$

== Completion of Theorems 1 and 2

_Proof of Theorem 1._ Suppose a monotone circuit $C$ of size $S < S_0 := (1\/10)(16 e)^ell$ computes $fGS$. Apply Lemma 4.1 with $B = 16 e$ (so $ell' = ell$).
- If $emptyset in calA_"out"$, then $D_"out" equiv 1$, so by Lemma 4.1(1) and Section 4.1,
  $ 3 / 4 <= PP_Y [fGS (Y) = 0] = PP_Y [D_"out" (Y) = 1 "and" C(Y) = 0] <= S / (16 e)^ell < 1 / 10, $
  a contradiction.
- If $emptyset in.not calA_"out"$, then every $A in calA_"out"$ has size $s in {1, dots, ell}$, so by the YES-distribution bound ($ell < d + 1$),
  $ PP_X [D_"out" (X) = 1] <= sum_(s = 1)^ell (kappa' / Q)^s = sum_(s = 1)^ell (16 e)^(-s) < 1 / (16 e - 1) < 1 / 20. $
  Since $C(X) = fGS (X) = 1$ with probability $1$, Lemma 4.1(2) gives
  $ 19 / 20 < PP_X [C(X) = 1 "and" D_"out" (X) = 0] <= 2 S (16 e)^(-ell - 1) < 2 / (10 dot 16 e) < 1 / 100, $
  a contradiction.

#block(breakable: false)[
Hence every monotone circuit computing $fGS$ has size at least
$ S_0 = 1 / 10 (16 e)^ell = exp(Omega(sqrt(Q / (ln Q)))) = exp(Omega((N^(1\/4)) / (sqrt(ln N)))), $
completing the proof of Theorem 1. #h(1fr) $square$
]

_Proof of Theorem 2._ Let $C$ be any monotone circuit of size $S$ on ${0, 1}^N$ (fixing dummy variables to $0$). On the balanced mixture $calD = (1\/2) X + (1\/2) Y$, using $fGS (X) = 1$ always and $PP_Y [fGS (Y) = 1] = eta_Q = exp(-Omega(Q ln Q))$, we have
$ PP_(Z tilde calD) [C(Z) = fGS (Z)] = 1 / 2 PP_X [C(X) = 1] + 1 / 2 PP_Y [C(Y) = fGS (Y)] <= 1 / 2 PP_X [C(X) = 1] + 1 / 2 PP_Y [C(Y) = 0] + eta_Q / 2. $
Apply Lemma 4.1 with parameter $B in [16 e, 16 e ell]$:
- If $emptyset in calA_"out"$, then $D_"out" equiv 1$, so $PP_Y [C(Y) = 0] = PP_Y [D_"out" (Y) = 1 "and" C(Y) = 0] <= S \/ B^(ell')$, while $PP_X [C(X) = 1] <= 1$, giving
  $ PP_(Z tilde calD) [C(Z) = fGS (Z)] <= 1 / 2 (1 + S / B^(ell') + eta_Q). $
- If $emptyset in.not calA_"out"$, then $PP_X [D_"out" (X) = 1] <= sum_(s=1)^(ell') B^(-s) <= 1\/(B - 1)$, so $PP_X [C(X) = 1] <= 1\/(B - 1) + 2 S B^(-ell' - 1)$, while $PP_Y [C(Y) = 0] <= 1$, giving
  $ PP_(Z tilde calD) [C(Z) = fGS (Z)] <= 1 / 2 (1 + 1 / (B - 1) + (2 S) / (B^(ell' + 1)) + eta_Q). $

For part (1), take $B = 16 e$ ($ell' = ell$) and $S < S_0 = (1\/10)(16 e)^ell$: in the first case the agreement is at most $1\/2 + 1\/20 + eta_Q\/2$; in the second case $1\/(16 e - 1) + 2\/(160 e) < 0.03 < 1\/10$, so the agreement is at most $1\/2 + 1\/20 + eta_Q\/2 = 1\/2 + 1\/20 + o(1)$.

For part (2), let $delta in [1\/(8 e ell), 1\/2]$, set $B := max(16 e, ceil(2\/delta))$ (so $16 e <= B <= 16 e ell$ for large $Q$), and assume $S <= delta B^(ell')$. In the first case the agreement is at most $1\/2 + delta\/2 + eta_Q\/2$. In the second case, using $B >= 2\/delta$ and $delta <= 1\/2$,
$ 1 / (B - 1) + (2 S) / (B^(ell' + 1)) <= delta / (2 - delta) + (2 delta) / B <= 2 / 3 delta + delta^2 <= 7 / 6 delta, $
so the agreement is at most $1\/2 + (7\/12) delta + eta_Q\/2$. Since $eta_Q = exp(-Omega(Q ln Q)) <= delta\/6$ for all sufficiently large $N$ (for every $delta >= 1\/(8 e ell)$), both cases yield $PP_(Z tilde calD)[C(Z) = fGS (Z)] <= 1\/2 + (2\/3) delta < 1\/2 + delta$. Moreover, $ell' = floor((16 e \/ B) ell) = Omega(delta ell)$ and $ln B = Omega(ln(1\/delta))$, so $delta B^(ell') = exp(Omega(delta ln(1\/delta) N^(1\/4) \/ sqrt(ln N)))$. #h(1fr) $square$

= Sharpness barriers for code-based extensions (Proof of Theorem 3)

We now prove the three parts of Theorem 3, showing why the $1\/4$ exponent is a natural structural fixed point for list-decodable algebraic codes under this framework, and why the general robust-sunflower method stops at $exp(O(sqrt(N ln N)))$ even in $NPclass$.

== Folded Reed–Solomon codes (Proof of Theorem 3(1))

Consider an $s$-folded Reed–Solomon code ($s >= 1$) over $FQ$ with block length $m = (Q - 1)\/s$ (or $Q\/s$), alphabet $Sigma = FQ^s$, and message space ${P in FQ[X] : deg(P) <= d}$. Each codeword is a graph of $m$ points in $[m] times FQ^s$, so the natural monotone incidence-grid encoding has input length
$ N = m dot |Sigma| = m Q^s = Theta(Q^(s + 1) / s). $
- *YES-distribution constraint:* For a uniform degree-$<= d$ polynomial $P$, each folded symbol reveals $s$ distinct evaluations of $P$. For $X = graph_s (P)$ to satisfy $PP[T subset.eq X] <= |Sigma|^(-|T|) = Q^(-s |T|)$ on all sets $T$ of size $|T| <= 2 ell$ with distinct block indices (needed for AND-gate truncation at width $ell$), the degree bound must satisfy $d + 1 >= 2 s ell$, i.e., $d = Omega(s ell)$. Moreover, YES-error decay requires $kappa <= |Sigma|\/2 = Q^s \/ 2$.
- *Interpolation / NO-density constraint:* In $(s + 1)$-variate Guruswami–Rudra interpolation \[15\] with multiplicity $r >= 1$, one interpolates a nonzero polynomial $R(X, Y_1, dots, Y_s)$ of $(1, d, dots, d)$-weighted degree $< r m$ vanishing with multiplicity $r$ at every point of $S_x subset.eq [m] times FQ^s$. The number of available monomials is $U <= ((r m)^(s + 1))\/((s + 1)! d^s)(1 + o(1))$, while each point of $S_x$ imposes $binom(r + s, s + 1) >= r^(s + 1)\/(s + 1)!$ homogeneous linear equations. Thus guaranteed interpolation requires
  $ |S_x| <= Mmax < U / binom(r + s, s + 1) = O(m^(s + 1) / d^s). $
  For a $p$-biased NO-distribution $Y tilde mu_p$ on $[m] times FQ^s$ to satisfy $|Y| <= Mmax$ w.h.p., we need $p N = p m Q^s <= Mmax$, and therefore
  $ p = O(m^s / (d^s Q^s)) = O(1 / (s d)^s). $
- *Robust-sunflower balance:* Because $ln(2 ell \/ epsilon) = Omega(ell ln kappa)$ and we need $kappa <= Q^s \/ 2$ while $C_0 ln(2 ell \/ epsilon)\/p <= kappa$, substituting $p = O((s d)^(-s))$ and $d = Omega(s ell)$ yields
  $ (s^2 ell)^s dot ell <= O(Q^s) ==> ell^(s + 1) = O(Q^s) ==> ell = O(Q^(s \/ (s + 1))). $
  Since $Q = Theta((s N)^(1 \/ (s + 1)))$, we obtain
  $ ell = O(N^(s \/ (s + 1)^2)). $
  For every integer $s >= 1$, $(s + 1)^2 - 4 s = (s - 1)^2 >= 0$, with equality iff $s = 1$. Hence $g(s) := s\/(s + 1)^2$ achieves its unique maximum $g(1) = 1\/4$ at unfolded Reed–Solomon ($s = 1$), and $g(s) <= 2\/9$ for all $s >= 2$. #h(1fr) $square$

== Algebraic-geometry codes (Proof of Theorem 3(2))

Let $calX \/ FQ$ be a smooth projective curve of genus $g$ with $m + 1$ distinct $FQ$-rational points $P_infinity, P_1, dots, P_m in calX(FQ)$, and let $C = ev(calL(a P_infinity)) subset.eq FQ^m$ be the one-point AG code of block length $m$ over $FQ$ (so the incidence-grid input length is $N = m Q$).
- *Riemann–Roch / Drinfeld–Vlăduț constraint:* In the non-special Riemann–Roch regime $a >= 2 g - 1 + 2 ell$ (where the Goppa bound guarantees dual distance $d(C^perp) >= a - 2 g + 2 > 2 ell$, ensuring exact $2 ell$-wise independence $PP[T subset.eq X] <= Q^(-|T|)$ for all $|T| <= 2 ell$), we have both $a >= 2 ell$ and $a >= 2 g$. By the Drinfeld–Vlăduț bound \[19\], $m <= (1 + o(1)) g (sqrt(Q) - 1)$ as $g -> infinity$, which forces
  $ a >= 2 g = Omega(m / sqrt(Q)). $
- *Interpolation and robust-sunflower constraints:* In Shokrollahi–Wasserman / Guruswami–Sudan $r = 1$ interpolation \[20, 14\], one seeks a nonzero polynomial $R(Y) = sum_(b=0)^t f_b Y^b$ with $f_b in calL((m - 1 - b a) P_infinity)$ vanishing on $S_x subset.eq [m] times FQ$, where $t = floor((m - 1)\/a)$. Since $dim calL(D) <= deg(D) + 1$ for every effective divisor $D$, the number of unknowns is at most
  $ U = sum_(b=0)^t dim calL((m - 1 - b a) P_infinity) <= sum_(b=0)^t (m - b a) <= (m^2) / a. $
  (Higher multiplicity $r > 1$ scales both monomials and constraints by $r^2\/2$, leaving $Mmax = O(m^2 \/ a)$ unchanged.) For $Y tilde mu_p$ on $[m] times FQ$ to satisfy $p N = p m Q <= Mmax < U$, we must have $p = O(m \/ (a Q))$. Meanwhile, YES-error decay requires $kappa <= Q\/2$, and the robust-sunflower condition $C_0 ln(2 ell \/ epsilon)\/p <= kappa$ (with $ln(2 ell \/ epsilon) = Omega(ell ln Q)$) gives
  $ (a Q dot ell ln Q) / m = O(Q) ==> a dot ell ln Q = O(m). $
- *Combining the bounds:* Using $a >= 2 ell$ gives $ell^2 ln Q = O(m)$, i.e., $ell = O(sqrt(m \/ ln Q))$. Using $a = Omega(m \/ sqrt(Q))$ gives $(m \/ sqrt(Q)) dot ell ln Q = O(m)$, i.e., $ell = O(sqrt(Q) \/ ln Q)$. Taking the geometric mean yields
  $ ell = O(min(sqrt(m / (ln Q)), space sqrt(Q) / (ln Q))) <= O((m / (ln Q) dot Q / ((ln Q)^2))^(1\/4)) = O((N^(1\/4)) / ((ln N)^(3\/4))). $
  #v(-1.4em) #h(1fr) $square$

== General robust-sunflower ceiling (Proof of Theorem 3(3))

Suppose the robust-sunflower approximation method establishes a monotone circuit lower bound $S_0$ separating a YES-distribution $X$ from a $p$-biased NO-distribution $Y tilde mu_p$ on ${0, 1}^N$ (for some monotone function $f$ with $f(X) = 1$ a.s. and $PP[f(Y) = 0] >= 3\/4$), using a uniform single-coordinate bound $PP[i in X] <= q$ ($forall i in [N]$) with $kappa q <= 1$, robust-sunflower threshold $C_0 ln(1\/epsilon)\/p <= kappa$, and NO-error budget $S_0 epsilon <= 1$. Let $m in {1, dots, N}$ be a median Hamming weight of $X$, so $PP[|X| <= m] >= 1\/2$ and $PP[|X| >= m] >= 1\/2$.

1. *Trivial DNF upper bound:* Consider the monotone DNF $D_m (z) := or.big_(x in supp(X), space |x| <= m) bold(1)[x subset.eq z]$. Since $f$ is monotone and $f(x) = 1$ for every $x in supp(X)$, we have $D_m (z) <= f(z)$ pointwise, so $D_m (Y) = 0$ whenever $f(Y) = 0$ (hence with probability $>= 3\/4$), while $PP[D_m (X) = 1] >= PP[|X| <= m] >= 1\/2$. The number of terms of $D_m$ is at most $sum_(j=0)^m binom(N, j) <= (e N \/ m)^m$ (for $m <= N\/2$; and at most $2^N$ in general), each of width $<= m$, so $D_m$ is computed by a monotone circuit of size at most $m (e N \/ m)^m = exp(O(m ln N))$. Because the approximation proof rules out any monotone circuit of size $< S_0$ that accepts $>= 1\/2$ of $X$ and rejects $>= 3\/4$ of $Y$, we must have $ln S_0 = O(m ln N)$.
2. *Sunflower threshold bound:* On the other hand, $m\/2 <= EE[|X|] = sum_(i=1)^N PP[i in X] <= N q$, so $q >= m\/(2 N)$ and hence $kappa <= 1\/q <= 2 N \/ m$. Combining $S_0 epsilon <= 1$ with $C_0 ln(1\/epsilon)\/p <= kappa$ gives
   $ ln S_0 <= ln(1 / epsilon) <= (p kappa) / C_0 <= (2 N) / (C_0 m). $

Balancing the two bounds gives
$ ln S_0 <= min(O(m ln N), space (2 N) / (C_0 m)) <= O(sqrt(N ln N)), $
and therefore $S_0 = exp(O(sqrt(N ln N)))$, matching the $exp(N^(1\/2 - o(1)))$ bound of Cavalar–Kumar–Rossman \[10\] in $NPclass$ up to logarithmic factors. #h(1fr) $square$

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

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
\[19\] S. G. Vlăduț and V. G. Drinfeld. _Number of points of an algebraic curve._ Functional Analysis and Its Applications 17(1), 1983, pp. 53–54. \
\[20\] M. A. Shokrollahi and H. Wasserman. _List decoding of algebraic-geometric codes._ IEEE Transactions on Information Theory 45(2), 1999, pp. 432–437.
