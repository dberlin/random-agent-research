#let author = "Daniel Berlin"
#let title = "Adaptive and Quadratic-Exponent Soundness Thresholds for RLDC-to-LDC and RLCC-to-LCC Collapses"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let FF = $bb(F)$
#let EE = $bb(E)$
#let Pr = $op("Pr")$
#let Unif = $op("Unif")$
#let spn = $op("span")$
#let Im = $op("Im")$
#let supp = $op("supp")$
#let rank = $op("rank")$
#let TV = $upright("TV")$
#let thetaRLCC = $theta_(upright("RLCC"))$
#let ind = $bold(1)$
#let calD = $cal(D)$
#let calG = $cal(G)$
#let calH = $cal(H)$
#let calL = $cal(L)$
#let calM = $cal(M)$
#let calR = $cal(R)$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Adaptive and Quadratic-Exponent Soundness Thresholds \
    for RLDC-to-LDC and RLCC-to-LCC Collapses
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/rldc-soundness-collapse")[github.com/dberlin/random-agent-research/rldc-soundness-collapse]]
]

#v(0.45em)

*Abstract.* Relaxed locally decodable codes (RLDCs) and relaxed locally correctable codes (RLCCs) weaken standard LDCs and LCCs by allowing the decoder to output an abort symbol $bot$ on corrupted words while requiring that it rarely outputs an incorrect symbol. When the soundness error $s$ (the probability of outputting an incorrect non-$bot$ symbol) is sufficiently small, relaxation collapses: every RLDC (or RLCC) becomes an ordinary LDC (or LCC) with the same query complexity $q$. We establish four unconditional soundness-collapse theorems and a matching unconditional all-light-coordinates adaptive barrier:
(1) *Worst-case adaptive nonlinear RLDCs and RLCCs (Theorem 1):* For any (possibly nonlinear) code over an alphabet $Sigma$ of size $sigma = |Sigma| >= 2$ admitting an *adaptive* $(q, delta, c, s)$-RLDC (or RLCC) decoder with arbitrary completeness $c in (0, 1]$, we construct a *worst-case* adaptive $q$-query LDC (resp. LCC) achieving *strict plurality* whenever $s < (c sigma) \/ (sigma^q + sigma - 1)$ and *baseline ($1\/sigma$) distinguishing advantage* whenever $s < (c sigma (sigma - 1)) \/ (sigma^q + (sigma - 1)^2)$. This removes both nonadaptivity and perfect completeness ($c = 1$) from Cheng, Li, and Mao (`arXiv:2603.03717v3`, resolving Remark 3.3) while improving the threshold beyond $sigma^(-q)$.
(2) *Exact quadratic-exponent collapse for nonadaptive nonlinear $q$-RLDCs and $q$-RLCCs over arbitrary alphabets (Theorem 2 & Corollary 1):* Via a new *Dual-Grouping Codeword Swap* method combined with an even-$q$ uniform-corruption boost, every (possibly *nonlinear*) nonadaptive $(q, delta, c, s)$-RLDC over *any* finite alphabet $Sigma$ of size $sigma >= 2$ ($q >= 2$, $delta > 0$, $c in (0, 1]$) collapses to a *smooth average-case* nonadaptive $q$-LDC whenever $s < c^2 theta(q, sigma)$, where $theta(q, sigma) = sigma^(-floor(q\/2))$ for odd $q$ and $theta(q, sigma) = ((sigma^2 - 1)\/(2 sigma - 1)) sigma^(-q\/2)$ for even $q$. This completely closes nonlinear binary nonadaptive $3$-RLDCs to *all* $s < c^2 \/ 2$ (all $s < 1\/2$ at $c = 1$), yielding $n = tilde(Omega)(k^3)$ via an explicit Katz–Trevisan/Fourier reduction to a Normal $3$-LDC (Proposition 1) and Alrabiah–Guruswami–Kothari–Manohar (STOC 2024), contrasting sharply with the $n = tilde(O)(k^2)$ $3$-RLDCs over constant-size non-binary alphabets of Gur–Minzer–Weissenberg–Zheng (`arXiv:2512.12960`, STOC 2026); for general binary odd $q >= 3$, it yields $n = tilde(Omega)(k^(q\/(q-2)))$ for all $s < c^2 dot 2^(-floor(q\/2))$. For nonlinear nonadaptive $q$-RLCCs, the same proof yields the exact coordinate-dependent threshold $c^2 sigma^(-floor(q\/2))$ for odd $q$ and $c^2 thetaRLCC(2m, sigma, sigma_i) = c^2 ((sigma + 1)(sigma_i - 1)\/(sigma + sigma_i - 1)) sigma^(-m)$ for even $q = 2m$ on any non-constant coordinate attaining $sigma_i >= 2$ values (tight at $q = 2, sigma = 3, sigma_i = 2$).
(3) *Adaptive nonlinear average-case collapse and unconditional all-light-coordinates barrier (Theorem 3 & Proposition 2):* Extending codeword swap to adaptive decision trees yields a smooth average-case adaptive $q$-LDC whenever $s < c^2 sigma^(-(q - 1))$ (improving binary adaptive $3$-RLDCs at $c = 1$ from Theorem 1's $2\/9$ to $s < 1\/4$). Conversely, Proposition 2 establishes an unconditional *all-light-coordinates* ($TV = 0$) barrier at $s = sigma^(-(q - 2))$ against all heavy-corruption / codeword-independent heavy-replacement reductions, ruling out any multi-path or unbounded-query light-only decoder workaround past $sigma^(-(q - 2))$ and showing a strict structural separation from adaptive linear collapse ($p^(-floor(q\/2))$) for all $q >= 5$.
(4) *Adaptive linear RLDCs and RLCCs over arbitrary finite fields $FF$ with multiplicative linear-$c$ completeness and zero-exponential-loss nonadaptive reduction (Theorem 4 & Corollary 2):* Strictly improving Grigorescu–Kumar–Manohar–Mon (`arXiv:2511.02633v2`, STOC 2026, Corollary 1.10)—who established $p^(-floor(q\/2))$ for $c = 1$ adaptive linear RLDCs/RLCCs with an *additive* $-3(1-c)$ completeness loss—we prove that any *adaptive* linear $(q, delta, c, s)$-RLDC or RLCC over *any* finite field $FF$ of prime-power size $p = |FF| >= 2$ with arbitrary $c in (0, 1]$ and $s < c dot theta(q, p)$ collapses via offline conditioning to a *worst-case, smooth, nonadaptive, purely linear, perfect-completeness* $q$-LDC or $q$-LCC with smoothness $q \/ (epsilon delta n)$ and decoding radius $delta' = (epsilon delta) \/ (3 q)$ ($epsilon := c - s \/ theta(q, p) > 0$, zero exponential loss in $q$). In particular, adaptive linear $3$-RLCCs over $FF$ with arbitrary $c in (0, 1]$ and $s < c \/ p$ inherit exponential blocklength lower bounds ($n = 2^(Omega(k^(1\/8)))$, $2^(Omega(k^(1\/4)))$, and $2^(tilde(Omega)(k^(1\/2)))$).

= Introduction, definitions, and main results

Locally decodable codes (LDCs) and locally correctable codes (LCCs) allow recovery of any message or codeword symbol by querying only a constant number $q$ of coordinates of a corrupted codeword, but suffer from steep blocklength lower bounds: for $q = 3$, the best known lower bound is $n = tilde(Omega)(k^3)$ by Alrabiah, Guruswami, Kothari, and Manohar (AGKM \[4\], STOC 2024), and for all odd $q >= 5$, $n = tilde(Omega)(k^(q\/(q-2)))$ was recently established by Janzer and Manohar \[8\] and Basu, Hsieh, Kothari, and Lin \[9\], whereas the best constructions remain sub-exponential. To bypass these barriers, Ben-Sasson, Goldreich, Harsha, Sudan, and Vadhan \[6\] introduced *relaxed* LDCs (RLDCs), and Gur, Ramnarayan, and Rothblum \[7\] introduced *relaxed* LCCs (RLCCs), permitting the decoder to output an abort symbol $bot$ on corrupted words while requiring that it rarely outputs an incorrect symbol.

A central structural question is *when relaxation actually helps*: how small must the soundness error $s$ be before an RLDC or RLCC collapses to an ordinary LDC or LCC of the same query complexity $q$? Two recent breakthroughs established quantitative thresholds in complementary regimes:
- *Nonlinear codes at exponent $-q$:* Cheng, Li, and Mao \[1\] proved that every *nonadaptive*, *perfect-completeness* ($c = 1$) nonlinear $(q, delta, 1, s)$-RLDC or RLCC over an alphabet $Sigma$ collapses to a $q$-LDC or $q$-LCC whenever $s < |Sigma|^(-q)$, explicitly noting in Remark 3.3 that nonadaptivity is essential for their proof.
- *Linear codes at exponent $-floor(q\/2)$:* Grigorescu, Kumar, Manohar, and Mon \[2\] proved that every *linear* $(q, delta, 1, s)$-RLDC or RLCC over any finite field $FF_p$ collapses to a linear $q$-LDC or $q$-LCC whenever $s < p^(-floor(q\/2))$, even for *adaptive* decoders (\[2, Theorems 2, 4.1, and 5.2\]). For imperfect completeness $c < 1$, their Corollary 1.10 incurs an *additive* completeness penalty $s <= (1 - alpha) p^(-floor(q\/2)) - 3(1 - c)$, which becomes vacuous once $c <= 1 - 1/3 p^(-floor(q\/2))$.

Meanwhile, Gur, Minzer, Weissenberg, and Zheng \[3\] (STOC 2026) constructed $3$-query RLDCs of blocklength $n = tilde(O)(k^2)$ over a *constant-size non-binary alphabet*, beating the AGKM $tilde(Omega)(k^3)$ $3$-LDC barrier. This raises three fundamental questions: (a) can the worst-case nonlinear collapse of \[1\] be extended to *adaptive* decoders and arbitrary *imperfect completeness* $c in (0, 1]$? (b) does the quadratic-exponent threshold $sigma^(-floor(q\/2))$ hold for *arbitrary nonlinear* nonadaptive $q$-RLDCs and $q$-RLCCs over *any* finite alphabet $Sigma$, and in particular do binary nonadaptive $3$-RLDCs collapse to $n = tilde(Omega)(k^3)$ for *all* $s < 1\/2$? and (c) what is the true threshold for *adaptive* nonlinear decoders, and how does linearity sharpen the completeness dependence and worst-case guarantee? We answer all three questions completely.

== Formal definitions

Let $Sigma$ be a finite alphabet of size $sigma := |Sigma| >= 2$, and let $C : Sigma^k -> Sigma^n$ ($k >= 1$) be a code. For $y, w in Sigma^n$, let $Delta(y, w) := |{j in [n] : y_j != w_j}|$ denote the Hamming distance.

An *adaptive $(q, delta, c, s)$-RLDC* decoder $D$ for $C$ is a randomized oracle algorithm such that, for each $i in [k]$, $D(i)$ samples randomness $r$ specifying a decision tree $T_r$ of depth at most $q$—with internal nodes labeled by coordinates in $[n]$, $sigma$-ary branching indexed by $Sigma$, and leaves labeled in $Sigma union {bot}$—satisfying:
1. *(Completeness)* For all $x in Sigma^k$ and $i in [k]$, $Pr_r [T_r (C(x)) = x_i] >= c$.
2. *(Relaxed soundness)* For all $x in Sigma^k$, $i in [k]$, and $y in Sigma^n$ with $Delta(y, C(x)) <= delta n$, $Pr_r [T_r (y) in.not {x_i, bot}] <= s$.

The decoder $D$ is *nonadaptive* if each $r$ specifies a query set $Q_r subset.eq [n]$ of size $|Q_r| <= q$ and a post-processing function $f_r : Sigma^(Q_r) -> Sigma union {bot}$. An *adaptive* (resp. *nonadaptive*) *$(q, delta, c, s)$-RLCC* for a code $C subset.eq Sigma^n$ is defined identically with target index $i in [n]$ and target symbol $c_i$ for every $c in C$.

== Summary of main results

Table 1 summarizes our four main theorems and barrier result alongside prior work \[1, 2, 3, 4, 8, 9\].

#block(breakable: false)[
#align(center)[
#set text(size: 7.9pt)
#set par(justify: false)
#table(
  columns: (0.82in, 1.38in, 1.58in, 1.46in, 1.28in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.3pt,
  [*Result*], [*Setting*], [*Soundness threshold*], [*Output decoder*], [*Relation to prior work*],
  [Theorem 1 (Worst-case)], [Adaptive nonlinear RLDC/RLCC, $c in (0, 1]$], [$s < (c sigma) \/ (sigma^q + sigma - 1)$ (plur.); $(c sigma(sigma - 1)) \/ (sigma^q + (sigma - 1)^2)$ (dist.)], [Worst-case adaptive $q$-LDC/LCC (strict plur. / $1\/sigma$)], [Removes nonadaptivity & $c = 1$ from \[1\] (Remark 3.3)],
  [Theorem 2 & Cor. 1], [Nonadaptive *nonlinear* $sigma$-ary RLDC/RLCC, $c in (0, 1]$], [$s < c^2 theta(q, sigma)$ (RLDC); $c^2 thetaRLCC(q, sigma, sigma_i)$ (RLCC)], [Smooth avg.-case $q$-LDC/LCC ($->$ Normal $q$-LDC at $sigma = 2$)], [Closes binary $3$-RLDC to all $s < 1\/2$ ($n = tilde(Omega)(k^3)$ vs. \[3\]); removes linearity from \[2\]],
  [Theorem 3 & Prop. 2], [Adaptive nonlinear $sigma$-ary RLDC, $c in (0, 1]$], [$s < c^2 sigma^(-(q - 1))$ (all-light barrier: $sigma^(-(q - 2))$)], [Smooth avg.-case adaptive $q$-LDC ($s < 1\/4$ at $q = 3, sigma = 2$)], [Improves Thm. 1 ($2\/9 -> 1\/4$); $TV = 0$ barrier rules out multi-path past $sigma^(-(q - 2))$],
  [Theorem 4 & Cor. 2], [*Adaptive* linear RLDC/RLCC over any $FF$ ($p = |FF| >= 2$), $c in (0, 1]$], [$s < c dot theta(q, p)$ (linear in $c$, exact $theta$)], [Worst-case smooth *nonadaptive* linear $(q, delta', 1, 1\/3)$-LDC/LCC ($delta' = (epsilon delta)\/(3q)$)], [Beats \[2\] Cor. 1.10 ($-3(1-c) -> c dot theta(q, p)$), even-$q$ boost adaptively, $0$ exp. loss in $q$],
)
#v(0.15em)
#text(size: 7.9pt)[*Table 1:* Summary of soundness-collapse thresholds, output guarantees, and comparison with \[1–4, 8–12\]. Here $theta(2m+1, sigma) = sigma^(-m)$, $theta(2m, sigma) = ((sigma^2 - 1)\/(2 sigma - 1)) sigma^(-m)$, and $thetaRLCC(2m, sigma, sigma_i) = ((sigma + 1)(sigma_i - 1)\/(sigma + sigma_i - 1)) sigma^(-m)$.]
]
]

*Theorem 1 (Worst-Case Adaptive Nonlinear RLDCs & RLCCs with Arbitrary Completeness).* _Let $Sigma$ be a finite alphabet of size $sigma := |Sigma| >= 2$, and let $q >= 1$, $delta in (0, 1]$, $c in (0, 1]$, and $s in [0, 1)$. Set $M := sum_(d=0)^(q-1) sigma^d = (sigma^q - 1)\/(sigma - 1)$. Suppose $C : Sigma^k -> Sigma^n$ ($k >= 1$) admits an adaptive $(q, delta, c, s)$-RLDC decoder $D$._
1. _(Strict-plurality LDC)_ _If $s < (c sigma) \/ (sigma^q + sigma - 1)$, set_
   $ gamma_0 := (c sigma - s(sigma^q + sigma - 1)) / sigma^q = c sigma^(-(q-1)) - s (1 + (sigma - 1) sigma^(-q)) > 0. $
   _Then for every $delta' in (0, (gamma_0 \/ (4 M)) delta]$, $C$ admits an adaptive $q$-query decoder $tilde(D)$ such that for all $x in Sigma^k$, $i in [k]$, and $y in Sigma^n$ with $Delta(y, C(x)) <= delta' n$, letting $rho := M delta' \/ delta$,_
   $ Pr[tilde(D)^y (i) = x_i] - max_(b in Sigma without {x_i}) Pr[tilde(D)^y (i) = b] >= gamma_0 - 2 rho >= gamma_0 / 2. $
2. _(Baseline distinguishing LDC)_ _If $s < (c sigma (sigma - 1)) \/ (sigma^q + (sigma - 1)^2)$, set_
   $ eta_0 := (c sigma (sigma - 1) - s(sigma^q + (sigma - 1)^2)) / sigma^(q+1) > 0. $
   _Then for every $delta' in (0, (eta_0 \/ (2 M)) delta]$, the same adaptive $q$-query decoder $tilde(D)$ satisfies, for all $x in Sigma^k$, $i in [k]$, and $y in Sigma^n$ with $Delta(y, C(x)) <= delta' n$,_
   $ Pr[tilde(D)^y (i) = x_i] >= 1 / sigma + eta_0 - rho >= 1 / sigma + eta_0 / 2. $
3. _(RLCCs)_ _Both (1) and (2) hold identically for any adaptive $(q, delta, c, s)$-RLCC $C subset.eq Sigma^n$ (including coordinates that are constant across all codewords), yielding an adaptive $q$-query LCC with the same parameters._

Note the sharp distinction between parts (1) and (2): under total-variation coupling distance $rho = M delta' \/ delta$, the baseline advantage $Pr[tilde(D)^y(i) = x_i] - 1\/sigma$ drops by at most $rho$, whereas the strict-plurality margin $Pr[tilde(D)^y(i) = x_i] - max_(b != x_i) Pr[tilde(D)^y(i) = b]$ can drop by up to $2 rho$ (when mass $rho$ shifts from $x_i$ directly to the runner-up symbol $b$). For $sigma = 2$ both thresholds coincide at $(2 c)\/(2^q + 1)$; for $sigma >= 3$ the distinguishing threshold is strictly larger.

*Theorem 2 (Exact Quadratic-Exponent Collapse for Nonadaptive Nonlinear $q$-RLDCs & $q$-RLCCs over Arbitrary Alphabets).* _Let $Sigma$ be a finite alphabet of size $sigma := |Sigma| >= 2$, and let $q >= 2$, $delta in (0, 1]$, $c in (0, 1]$, and $s in [0, 1)$. Define_
$ theta(q, sigma) := cases(
  sigma^(-floor(q\/2)) & "if" q "is odd",
  ((sigma^2 - 1) / (2 sigma - 1)) sigma^(-q\/2) & "if" q "is even".
) $
_Suppose $C : Sigma^k -> Sigma^n$ ($k >= 1$) is any (possibly nonlinear) code admitting a nonadaptive $(q, delta, c, s)$-RLDC decoder such that $s < c^2 theta(q, sigma)$. Set $gamma := c^2 sigma^(-floor(q\/2)) - s > 0$ if $q$ is odd, and $gamma := ((2 sigma - 1)\/(sigma^2 - 1))(c^2 theta(q, sigma) - s) > 0$ if $q$ is even. Then there exists a smooth nonadaptive $q$-query decoder $D'$ for $C$ such that for every $i in [k]$:_
1. _(Smoothness)_ _Every coordinate $j in [n]$ is queried by $D'(i)$ with probability at most $q \/ (delta n)$ (and coordinates in the heavy set $H_i$ are queried with probability $0$)._
2. _(Average-case decoding)_ _For $x ~ Unif(Sigma^k)$, $Pr_(x, D') [D'^(C(x)) (i) = x_i] >= 1\/sigma + gamma\/sigma$._
3. _(Noisy average-case LDC)_ _For every $delta' in (0, (gamma delta)\/(2 q sigma))$ and every adversarial corruption strategy $x |-> y(x)$ with $Delta(y(x), C(x)) <= delta' n$,_
   $ Pr_(x, D') [D'^(y(x)) (i) = x_i] >= 1 / sigma + gamma / (2 sigma). $
4. _(Nonlinear nonadaptive $q$-RLCCs)_ _Let $C subset.eq Sigma^n$ be any (possibly nonlinear) nonadaptive $(q, delta, c, s)$-RLCC, and fix $i in [n]$. If coordinate $i$ is constant on $C$, a $0$-query corrector succeeds with probability $1$. Otherwise, let $sigma_i := |Im(C_i)| >= 2$ be the number of values attained by $c_i$ on $C$, and define_
   $ thetaRLCC(q, sigma, sigma_i) := cases(
     sigma^(-floor(q\/2)) & "if" q "is odd",
     (((sigma + 1)(sigma_i - 1)) / (sigma + sigma_i - 1)) sigma^(-q\/2) & "if" q "is even".
   ) $
   _Whenever $s < c^2 thetaRLCC(q, sigma, sigma_i)$, under the balanced fiber distribution $calD_i$ (sampling $b ~ Unif(Im(C_i))$ and $c ~ Unif({c in C : c_i = b})$), the same smooth decoder $D'(i)$ achieves advantage at least $gamma_(upright("RLCC"))\/sigma_i$ over $1\/sigma_i$ on uncorrupted codewords (and at least $gamma_(upright("RLCC"))\/(2 sigma_i)$ for $delta' < (gamma_(upright("RLCC")) delta)\/(2 q sigma_i)$), where $gamma_(upright("RLCC")) := c^2 sigma^(-floor(q\/2)) - s$ for odd $q$ and $gamma_(upright("RLCC")) := ((sigma + sigma_i - 1)\/((sigma + 1)(sigma_i - 1)))(c^2 thetaRLCC(q, sigma, sigma_i) - s)$ for even $q$. Note that $thetaRLCC(2m, sigma, sigma) = theta(2m, sigma)$, $thetaRLCC(2m, sigma, 2) = sigma^(-m)$, and $thetaRLCC(2m, sigma, sigma_i) >= sigma^(-m)$ for all $sigma_i >= 2$._

Notice that Theorem 2 completely removes both linearity and finite-field structure from Grigorescu–Kumar–Manohar–Mon \[2\] in the nonadaptive setting: it matches $sigma^(-floor(q\/2))$ for all odd $q$, exceeds $sigma^(-q\/2)$ by the factor $(sigma^2 - 1)\/(2 sigma - 1) approx sigma\/2$ for all even $q >= 2$ and $sigma >= 3$, and replaces the additive completeness penalty $-3(1-c)$ with a multiplicative $c^2$ factor. In Section 3.2 we combine Theorem 2 with an explicit Katz–Trevisan greedy matching extraction and Walsh–Fourier reduction to a *Normal $q$-LDC* (Proposition 1), obtaining our headline closure of binary nonadaptive $3$-RLDCs:

*Corollary 1 (Complete Closure of Binary Nonadaptive $3$-RLDCs to All $s < 1\/2$ and General Binary $q$-RLDCs).*
1. _(Binary $3$-RLDCs)_ _Every (possibly nonlinear) binary nonadaptive $(3, delta, c, s)$-RLDC with $delta = Omega(1)$ and $s < c^2 \/ 2$—in particular, every binary nonadaptive $3$-RLDC with perfect completeness $c = 1$ and *any* $s < 1\/2$—collapses to a smooth average-case binary $3$-LDC (with advantage $gamma = c^2 \/ 2 - s > 0$) and hence satisfies_
   $ n = Omega(k^3 / op("polylog")(k)) $
   _by Proposition 1 and AGKM \[4\] (STOC 2024). This contrasts sharply with the $n = tilde(O)(k^2)$ $3$-RLDCs over a constant-size non-binary alphabet of Gur, Minzer, Weissenberg, and Zheng \[3\] (STOC 2026), proving that breaking the cubic $3$-LDC barrier at $c = 1$ requires either a non-binary alphabet, adaptivity, or soundness $s >= 1\/2$._
2. _(General binary $q$-RLDCs)_ _For every $q >= 2$, every (possibly nonlinear) binary nonadaptive $(q, delta, c, s)$-RLDC with $s < c^2 dot 2^(-floor(q\/2))$ collapses to a smooth average-case binary $q$-LDC and hence to a Normal $q$-LDC by Proposition 1. In particular, for constant $delta, c^2 dot 2^(-floor(q\/2)) - s > 0$, every odd-$q$ ($q >= 3$) binary nonadaptive $q$-RLDC satisfies $n = tilde(Omega)(k^(q\/(q-2)))$ (via AGKM \[4\], Janzer–Manohar \[8\], and Basu–Hsieh–Kothari–Lin \[9\]), every even-$q$ ($q >= 4$) binary nonadaptive $q$-RLDC satisfies $n = tilde(Omega)(k^(q\/(q-2)))$, and every binary nonadaptive $2$-RLDC satisfies $n = 2^(Omega(gamma^2 delta k))$._

*Theorem 3 (Adaptive Nonlinear Average-Case Collapse via Decision-Tree Codeword Swap).* _Let $Sigma$ be a finite alphabet of size $sigma := |Sigma| >= 2$, and let $q >= 1$, $delta in (0, 1]$, $c in (0, 1]$, and $s in [0, 1)$. Set $M := (sigma^q - 1)\/(sigma - 1)$. Suppose $C : Sigma^k -> Sigma^n$ ($k >= 1$) is any (possibly nonlinear) code admitting an *adaptive* $(q, delta, c, s)$-RLDC decoder such that $s < c^2 sigma^(-(q - 1))$, and let $gamma_A := c^2 sigma^(-(q - 1)) - s > 0$. Then there exists a smooth adaptive $q$-query decoder $D''$ querying every coordinate $j in [n]$ with probability at most $M \/ (delta n)$ such that for every $i in [k]$ and $x ~ Unif(Sigma^k)$,_
$ Pr_(x, D'') [D''^(C(x)) (i) = x_i] >= 1 / sigma + ((sigma - 1) / sigma^2) gamma_A, $
_and for every $delta' in (0, ((sigma - 1) gamma_A delta) \/ (2 M sigma^2))$ and every adversarial corruption strategy $x |-> y(x)$ with $Delta(y(x), C(x)) <= delta' n$,_
$ Pr_(x, D'') [D''^(y(x)) (i) = x_i] >= 1 / sigma + ((sigma - 1) / (2 sigma^2)) gamma_A. $
_In particular, for binary adaptive $3$-RLDCs at $c = 1$, Theorem 3 yields smooth average-case collapse for all $s < 1\/4$ (improving Theorem 1's worst-case threshold $2\/9$)._

Can an adaptive nonlinear heavy-corruption proof reach the quadratic exponent $sigma^(-q\/2)$ by querying *multiple* light branches of $T_r$ (e.g., yielding a $q'$-query smooth decoder)? The following unconditional barrier shows that the answer is no for all $q >= 5$—not even a decoder reading *all* light coordinates simultaneously can extract any advantage past $sigma^(-(q - 2))$.

*Proposition 2 (Unconditional All-Light-Coordinates Adaptive Nonlinear Barrier).* _For every $q >= 3$ and every alphabet $Sigma$ of size $sigma >= 2$, there exist a deterministic depth-$q$ adaptive decision tree $T$ (topology $H^(q - 1)$-$L$ with $bot$ outputs, querying $|H_i| = q - 1$ fixed heavy coordinates, one per level, before branching to $sigma^(q - 1)$ distinct light coordinates in $L_i$) and a joint distribution over $(C(x)|_(H_i), C(x)|_(L_i), x_i)$ such that:_
1. _(Perfect completeness)_ _$Pr[T(C(x)) = x_i] = 1$ ($c = 1$)._
2. _(Complete independence of all light coordinates)_ _Conditioned on $x_i = b$, the joint distribution of the *entire* light vector $C(x)|_(L_i)$ (all $sigma^(q - 1)$ light coordinates simultaneously) is *strictly identical* for all $b in Sigma$, i.e., $TV(C(x)|_(L_i) | x_i = b, thin C(x)|_(L_i) | x_i = b') = 0$. Consequently, *every* decoder querying only $L_i$—regardless of query complexity $q'$, adaptivity, or computational power—has zero distinguishing advantage ($Delta = 0$)._
3. _(Uniform adversarial soundness $sigma^(-(q - 2))$)_ _Against *every* heavy assignment $v in Sigma^(H_i)$ (even chosen adversarially with full knowledge of $x_i$),_
   $ Pr[T(C(x)|_(L_i) union v|_(H_i)) in Sigma without {x_i}] <= sigma^(-(q - 2)). $

*Remark (Scope and strict adaptive linear vs. nonlinear separation).* Because $T$ is deterministic and $v in Sigma^(H_i)$ is oblivious to $C(x)|_(L_i)$, Proposition 2 is an *unconditional barrier against all heavy-corruption / codeword-independent heavy-replacement reductions* (covering Codeword Swap, Uniform Heavy Corruption, and arbitrary $x_i$-dependent heavy mixtures), rather than an explicit worst-case RLDC code $C : Sigma^k -> Sigma^n$ against codeword-dependent adversaries (which could inspect $C(x)|_(L_i)$ to defeat a deterministic tree $T$). Together with Theorem 4 below, Proposition 2 establishes a *strict structural separation* between adaptive linear collapse ($p^(-floor(q\/2))$) and adaptive nonlinear heavy-corruption collapse ($<= sigma^(-(q - 2))$ for all $q >= 5$).

Finally, when the code $C$ is *linear* over *any* finite field $FF$, even *adaptive* decoders collapse at the exact quadratic-exponent threshold $c dot theta(q, p)$—with linear-$c$ completeness, zero exponential loss in $q$, and a direct offline-conditioned reduction to a *nonadaptive, purely linear, perfect-completeness, worst-case* $q$-LDC or $q$-LCC:

*Theorem 4 (Adaptive Linear $q$-RLDC & $q$-RLCC Collapse over Arbitrary Finite Fields $FF$).* _Let $FF$ be any finite field of prime-power size $p := |FF| >= 2$, and let $C : FF^k -> FF^n$ be a linear code with generator rows $g_1, dots, g_n in FF^k$, so $C(x)_j = chevron.l g_j, x chevron.r$. Suppose $C$ admits an *adaptive* $(q, delta, c, s)$-RLDC (resp. $(q, delta, c, s)$-RLCC) decoder with $q >= 2$, $delta in (0, 1]$, arbitrary completeness $c in (0, 1]$ (allowing two-sided error and $bot$), and $s < c dot theta(q, p)$, where $theta(q, p) = p^(-floor(q\/2))$ for odd $q$ and $theta(q, p) = ((p^2 - 1)\/(2p - 1)) p^(-q\/2)$ for even $q$. Set $epsilon := c - s \/ theta(q, p) > 0$. Then there exists a *worst-case, smooth, nonadaptive, purely linear* $q$-query decoder (resp. corrector) $D_("na")^*$ for $C$ such that for every target coordinate $i in [k]$ with $g_i := e_i$ (resp. every non-constant codeword coordinate $i in [n]$ with $g_i != 0$; constant coordinates $g_i = 0$ are trivially recovered with $0$ queries):_
1. _(Nonadaptive linearity & perfect completeness)_ _$D_("na")^*(i)$ queries a subset $S subset.eq L_i$ of size $|S| <= q$ nonadaptively and outputs a linear combination $sum_(j in S) alpha_j y_j$ satisfying $sum_(j in S) alpha_j g_j = g_i$. In particular, for *every* $x in FF^k$, $Pr[D_("na")^(*, C(x))(i) = chevron.l g_i, x chevron.r] = 1$._
2. _(Smoothness — zero exponential loss in $q$)_ _Every coordinate $j in [n]$ is queried with probability at most $q \/ (epsilon delta n)$ (and coordinates in the heavy set $H_i$ are queried with probability $0$)._
3. _(Worst-case noisy decoding)_ _For any corruption radius $delta' > 0$, any $x in FF^k$, and any $y in FF^n$ with $Delta(y, C(x)) <= delta' n$,_
   $ Pr[D_("na")^(*, y)(i) != chevron.l g_i, x chevron.r] <= (q delta') / (epsilon delta). $
   _In particular, setting $delta' := (epsilon delta) \/ (3 q)$ yields a worst-case nonadaptive linear $(q, delta', 1, 1\/3)$-LDC (resp. LCC) over $FF$._

*Corollary 2 (Blocklength Lower Bounds for Adaptive Linear $q$-RLDCs & $q$-RLCCs at Arbitrary $c in (0, 1]$).* _Let $FF$ be a finite field of constant prime-power size $p = |FF| >= 2$ and let $delta = Omega(1)$:_
1. _(Adaptive linear $3$-RLDCs)_ _Whenever $s < c \/ p$ with $epsilon = c - p s = Omega(1)$ (for any $c in (0, 1]$), $C$ collapses to a smooth nonadaptive linear $3$-LDC and hence satisfies $n = tilde(Omega)(k^3)$ over $FF_2$ (and constant-size $FF$) via AGKM \[4\]._
2. _(Adaptive linear $3$-RLCCs)_ _Whenever $s < c \/ p$ with $epsilon = c - p s = Omega(1)$ (for any $c in (0, 1]$), $C$ collapses to a smooth nonadaptive linear $3$-LCC, inheriting exponential blocklength lower bounds: $n = 2^(Omega(k^(1\/8)))$ via Kothari–Manohar \[10\] (STOC 2024), $n = 2^(Omega(k^(1\/4)))$ via Yankovitz \[11\] (2024), and $n = 2^(tilde(Omega)(k^(1\/2)))$ via Alrabiah–Guruswami \[12\] (FOCS 2024)._
3. _(Adaptive linear $q$-RLDCs over $FF_2$)_ _Whenever $s < c dot 2^(-floor(q\/2))$ with $epsilon = Omega(1)$, $C$ satisfies $n = tilde(Omega)(k^(q\/(q-2)))$ for all $q >= 3$ (via \[4, 8, 9\]) and $n = 2^(Omega(epsilon delta k))$ for $q = 2$._

*Exact positioning of Theorem 4 relative to Theorem 2 and Grigorescu–Kumar–Manohar–Mon \[2\].* Compared with Theorem 2, Theorem 4 requires linearity of $C$ over $FF$, and in return handles *adaptive* decoders at the *exact* same threshold $theta(q, p)$ while delivering three qualitative strengthenings: (i) *linear-$c$* completeness dependence $c dot theta(q, p)$ rather than $c^2 theta(q, p)$ (strictly stronger whenever $c < 1$), (ii) a *worst-case* rather than average-case decoder, and (iii) a *smooth, nonadaptive, purely linear, perfect-completeness* $q$-LDC/$q$-LCC. Relative to Grigorescu–Kumar–Manohar–Mon (\[2\], STOC 2026, Theorems 2, 4.1, 5.2, and Corollary 1.10)—who proved $s < p^(-floor(q\/2))$ at $c = 1$ for adaptive linear decoders, with an *additive* $-3(1 - c)$ penalty in Corollary 1.10 (which becomes vacuous once $c <= 1 - 1/3 p^(-floor(q\/2))$, e.g., $c <= 5\/6$ for binary $3$-RLDCs)—Theorem 4 strictly improves \[2\] in three ways simultaneously: it replaces the additive completeness loss by exact *multiplicative* linear-$c$ dependence valid for *all* $c in (0, 1]$, gains the factor $(p^2 - 1)\/(2p - 1) approx p\/2$ over $p^(-q\/2)$ for all even $q >= 2$ and $p >= 3$ *even adaptively*, and eliminates any exponential loss in $q$ via a 15-line offline-conditioning reduction directly to a nonadaptive linear $q$-LDC/$q$-LCC.

= Worst-case adaptive nonlinear collapse: Proof of Theorem 1

Fix $i in [k]$. Without loss of generality, no root-to-leaf path in any decision tree $T_r$ queries the same coordinate twice: any redundant re-query can be pruned to the branch matching the previously observed symbol without changing $T_r (y)$ for any $y in Sigma^n$ or increasing the depth beyond $q$. Since each tree $T_r$ is $sigma$-ary of depth at most $q$, it has at most $sigma^d$ internal nodes at depth $d in {0, dots, q - 1}$, hence at most $M = sum_(d=0)^(q-1) sigma^d = (sigma^q - 1)\/(sigma - 1)$ internal nodes in total. Let $V(T_r) subset.eq [n]$ be the set of coordinates labeling internal nodes of $T_r$, so $|V(T_r)| <= M$.

*Edge case $delta n < 1$.* If $delta n < 1$, then $delta' n < delta n < 1$, so the only word $y in Sigma^n$ with $Delta(y, C(x)) <= delta' n$ is the uncorrupted codeword $y = C(x)$ itself. Setting $H_i := emptyset$ and letting $tilde(D)$ run $D(i)$ on $y = C(x)$ while replacing any $bot$ output by an independent $u ~ Unif(Sigma)$, we have $p_("good") := Pr[T_r (C(x)) = x_i] >= c$ and $p_("bad") := Pr[T_r (C(x)) in.not {x_i, bot}] <= s$ (since $Delta(C(x), C(x)) = 0 <= delta n$). Therefore, even when $c <= 1\/sigma$:
- $Pr[tilde(D)^(C(x))(i) = x_i] - 1\/sigma = ((sigma - 1) p_("good") - p_("bad"))\/sigma >= ((sigma - 1) c - s)\/sigma >= eta_0 > 0$, since $sigma^(-(q-1)) <= 1$ and $1 + (sigma - 1)^2 sigma^(-q) >= 1$.
- For every $b in Sigma without {x_i}$, $Pr[tilde(D)^(C(x))(i) = x_i] - Pr[tilde(D)^(C(x))(i) = b] >= p_("good") - p_("bad") >= c - s >= gamma_0 > 0$.

*Main case $delta n >= 1$.* Define the universal heavy-coordinate set (independent of $x$ and $y$)
$ H_i := {j in [n] : Pr_r [j in V(T_r)] >= tau}, quad tau := M / (delta n), $
and let $L_i := [n] without H_i$. Since $sum_(j=1)^n Pr_r [j in V(T_r)] = EE_r [|V(T_r)|] <= M$, Markov's inequality yields $|H_i| <= M \/ tau = delta n$, and since $|H_i|$ is an integer, $|H_i| <= floor(delta n)$.

Define the adaptive $q$-query decoder $tilde(D)^y (i)$ as follows: sample $r$ according to $D(i)$ and $z ~ Unif(Sigma^(H_i))$ independently; simulate $T_r$ on $y$, except that whenever $T_r$ queries a coordinate $j in H_i$, do *not* query $y_j$ and instead follow branch $z_j$. If the reached leaf is labeled $b in Sigma$, output $b$; if it is labeled $bot$, output an independent $u ~ Unif(Sigma)$. Clearly $tilde(D)^y (i)$ makes at most $q$ adaptive queries and never queries any coordinate in $H_i$.

Fix any $x in Sigma^k$ and write $c^* := C(x)$. For each $z in Sigma^(H_i)$, define the hybrid word $y_z in Sigma^n$ by $(y_z)_j := z_j$ for $j in H_i$ and $(y_z)_j := c^*_j$ for $j in L_i$. Then $tilde(D)^(c^*)(i)$ has the exact distribution of running $T_r (y_z)$ and replacing $bot$ by $u ~ Unif(Sigma)$. Because $Delta(y_z, c^*) <= |H_i| <= delta n$ for every $z in Sigma^(H_i)$, relaxed soundness gives
$ p_("bad") := Pr_(r, z) [T_r (y_z) in.not {x_i, bot}] <= s. $

Next, let $P_r (c^*) subset.eq [n]$ be the set of distinct coordinates queried along the root-to-leaf path of $T_r$ on $c^*$, and let $d_r := |P_r (c^*) inter H_i| <= q$. Consider the events
$ A := {r : T_r (c^*) = x_i}, quad B := {r in A : P_r (c^*) subset.eq H_i}. $
By completeness, $Pr[A] >= c$. We claim $Pr[B] <= s$. Indeed, since $k >= 1$ and $sigma >= 2$, there exists $x' in Sigma^k$ with $x'_i != x_i$; write $c' := C(x')$ and form the *deterministic* hybrid word $y' := c'|_(L_i) union c^*|_(H_i)$ (i.e., $y'_j = c^*_j$ for $j in H_i$ and $y'_j = c'_j$ for $j in L_i$). Then $Delta(y', c') <= |H_i| <= delta n$. For every $r in B$, every coordinate queried by $T_r$ on $c^*$ lies in $H_i$—including the vacuous case $P_r (c^*) = emptyset subset.eq H_i$, where $T_r$ outputs a constant leaf without making any queries—so $y'$ agrees with $c^*$ on all coordinates queried along the path of $T_r (c^*)$, forcing $T_r (y') = T_r (c^*) = x_i in.not {x'_i, bot}$. By relaxed soundness applied to $c' = C(x')$ and $y'$,
$ Pr[B] <= Pr_r [T_r (y') in.not {x'_i, bot}] <= s. $

We now lower-bound $p_("good") := Pr_(r, z)[T_r (y_z) = x_i]$. For any $r in A$, whenever $z$ agrees with $c^*$ on the $d_r$ distinct coordinates in $P_r (c^*) inter H_i$ (an event of probability $sigma^(-d_r)$), $T_r (y_z)$ follows the exact same root-to-leaf path as $T_r (c^*)$ and outputs $x_i$.
- If $r in A without B$, then $P_r (c^*) subset.eq.not H_i$, so at least one query along $P_r (c^*)$ lies in $L_i$ and thus $d_r <= q - 1$, giving $sigma^(-d_r) >= sigma^(-(q - 1))$.
- If $r in B$, then $d_r <= q$ (in particular, if $P_r (c^*) = emptyset$ then $d_r = 0$ and $sigma^0 = 1 >= sigma^(-q)$), giving $sigma^(-d_r) >= sigma^(-q)$.

Therefore,
$ p_("good") >= Pr[A without B] sigma^(-(q - 1)) + Pr[B] sigma^(-q) = Pr[A] sigma^(-(q - 1)) - Pr[B] (sigma - 1) sigma^(-q) >= c sigma^(-(q - 1)) - s (sigma - 1) sigma^(-q). $
Setting $p_bot := Pr_(r, z)[T_r (y_z) = bot] = 1 - p_("good") - p_("bad")$, on the uncorrupted codeword $c^*$ we obtain:
1. For every $b in Sigma without {x_i}$, $Pr[tilde(D)^(c^*)(i) = b] <= p_("bad") + (1\/sigma) p_bot$, while $Pr[tilde(D)^(c^*)(i) = x_i] = p_("good") + (1\/sigma) p_bot$, so
   $ Pr[tilde(D)^(c^*)(i) = x_i] - max_(b in Sigma without {x_i}) Pr[tilde(D)^(c^*)(i) = b] >= p_("good") - p_("bad") >= c sigma^(-(q-1)) - s(1 + (sigma - 1) sigma^(-q)) = gamma_0. $
2. Against the uniform baseline $1\/sigma$,
   $ Pr[tilde(D)^(c^*)(i) = x_i] = p_("good") + 1 / sigma (1 - p_("good") - p_("bad")) = 1 / sigma + ((sigma - 1) p_("good") - p_("bad")) / sigma >= 1 / sigma + eta_0. $

Finally, let $y in Sigma^n$ satisfy $Delta(y, c^*) <= delta' n$, and let $E := {j in [n] : y_j != c^*_j}$. Couple $tilde(D)^y (i)$ and $tilde(D)^(c^*)(i)$ using the same $(r, z, u)$. Their outputs can differ only if $V(T_r) inter (E without H_i) != emptyset$. By the union bound and the definition of $H_i$ (strict inequality $< tau$ on $L_i$),
$ Pr[tilde(D)^y (i) != tilde(D)^(c^*)(i)] <= sum_(j in E without H_i) Pr_r [j in V(T_r)] <= |E| dot tau <= (delta' n) M / (delta n) = (M delta') / delta =: rho. $
By the coupling characterization of total variation distance, $|Pr[tilde(D)^y (i) = a] - Pr[tilde(D)^(c^*)(i) = a]| <= rho$ for every $a in Sigma$, and moreover for any two distinct symbols $x_i != b$,
$ (Pr[tilde(D)^y (i) = x_i] - Pr[tilde(D)^y (i) = b]) >= (Pr[tilde(D)^(c^*)(i) = x_i] - Pr[tilde(D)^(c^*)(i) = b]) - 2 rho >= gamma_0 - 2 rho. $
Choosing $delta' <= (gamma_0 \/ (4 M)) delta$ gives $2 rho <= gamma_0 \/ 2$ for (1), and choosing $delta' <= (eta_0 \/ (2 M)) delta$ gives $rho <= eta_0 \/ 2$ for (2).

*Part (3) (RLCCs).* Let $C subset.eq Sigma^n$ be an adaptive $(q, delta, c, s)$-RLCC and fix $i in [n]$. If coordinate $i$ is constant across all codewords in $C$ (say $c_i = a_0$ for all $c in C$), a trivial $0$-query decoder outputs $a_0$ with probability $1$ (trivially satisfying both (1) and (2) for all $delta'$). Otherwise, for every $c^* in C$ there exists $c' in C$ with $c'_i != c^*_i$, and the proof above holds verbatim with $c^*_i, c'_i$ in place of $x_i, x'_i$. #h(1fr) $square$

= Nonadaptive nonlinear collapse over arbitrary alphabets: Proof of Theorem 2 and Corollary 1

== Proof of Theorem 2 (Dual-Grouping Codeword Swap and Even-$q$ Boost)

Fix $i in [k]$. Absorb all internal randomness of $D(i)$ into its random string $r$, so each $r$ specifies a deterministic query set $Q_r subset.eq [n]$ of size $|Q_r| <= q$ and a deterministic decision function $f_r : Sigma^(Q_r) -> Sigma union {bot}$.

*Step 1 (Heavy/Light Partition).* Let $p_i (j) := Pr_r [j in Q_r]$ and define
$ H_i := {j in [n] : p_i (j) > q / (delta n)}, quad L_i := [n] without H_i. $
Since $sum_(j=1)^n p_i (j) = EE_r [|Q_r|] <= q$, whenever $H_i != emptyset$ we have $|H_i| dot q \/ (delta n) < q$, so $|H_i| < delta n$ and hence $|H_i| <= floor(delta n)$. (If $delta n < 1$, then $q \/ (delta n) > q >= 1 >= p_i (j)$ for all $j$, so $H_i = emptyset$.) Every $j in L_i$ satisfies $p_i (j) <= q \/ (delta n)$. For each $r$, partition $Q_r = H_r union L_r$ with $H_r := Q_r inter H_i$, $L_r := Q_r without H_i$, $d_r := |H_r| in {0, dots, q}$, and $|L_r| <= q - d_r$.

*Step 2 (Bayes Smooth Decoder and Advantage $Delta_r$).* Sample $x ~ Unif(Sigma^k)$. For each $r$, $a in Sigma^(L_r)$, $b in Sigma$, and $u in Sigma^(H_r)$, define:
- $w_r (a, b) := Pr_x [C(x)|_(L_r) = a, thin x_i = b]$ (so $sum_a w_r (a, b) = 1\/sigma$ and $sum_(a, b) w_r (a, b) = 1$);
- $p_r (a, b, u) := Pr_x [C(x)|_(L_r) = a, thin x_i = b, thin C(x)|_(H_r) = u, thin f_r (u, a) = b]$;
- $p_r (a, b) := sum_(u in Sigma^(H_r)) p_r (a, b, u)$, $P_r (u, b) := sum_(a in Sigma^(L_r)) p_r (a, b, u)$, and $overline(c)_r := sum_(a, b, u) p_r (a, b, u)$. By completeness, $EE_r [overline(c)_r] = EE_x [Pr_r [D^(C(x)) (i) = x_i]] >= c$;
- $Delta_r := (1 \/ (sigma - 1)) sum_(b in Sigma) sum_(b' != b) sum_(a in Sigma^(L_r)) max(0, w_r (a, b') - w_r (a, b))$.

Define the smooth nonadaptive $q$-query decoder $D'(i)$: on input $y in Sigma^n$, sample $r$, query *only* $L_r subset.eq L_i$, read $a := y|_(L_r)$, and output $arg max_(b in Sigma) w_r (a, b)$ (breaking ties arbitrarily). Smoothness is immediate: $Pr_r [j in L_r] <= q \/ (delta n)$ for $j in L_i$ and $0$ for $j in H_i$. Set $M_a := max_(b in Sigma) w_r (a, b)$ and $W_a := sum_(b in Sigma) w_r (a, b)$. Because $max(0, w_r (a, b') - w_r (a, b)) <= M_a - w_r (a, b)$ for all $b, b'$, summing over $b' != b$ ($sigma - 1$ terms), $b in Sigma$, and $a in Sigma^(L_r)$ cancels $1 \/ (sigma - 1)$ and gives
$ Delta_r <= sum_a sum_(b in Sigma) (M_a - w_r (a, b)) = sum_a (sigma M_a - W_a) = sigma sum_a M_a - 1, $
so $Pr_(x, D') [D'^(C(x)) (i) = x_i] = EE_r [sum_a M_a] >= 1\/sigma + EE_r [Delta_r]\/sigma$.

*Step 3 (Dual-Grouping Codeword Swap Bound).* Sample $x ~ Unif(Sigma^k)$ and $x' ~ Unif({x' in Sigma^k : x'_i != x_i})$ independently, and form the hybrid word $y := C(x)|_(L_i) union C(x')|_(H_i)$. Since $Delta(y, C(x)) <= |H_i| <= delta n$ for every $(x, x')$, relaxed soundness gives
$ s >= EE_r [upright("Err")_("swap") (r)], quad upright("Err")_("swap") (r) := Pr_(x, x') [f_r (C(x')|_(H_r), C(x)|_(L_r)) in Sigma without {x_i}]. $
Let $Z_(b') (a) := {u in Sigma^(H_r) : f_r (u, a) = b'}$ and $mu_r (u, b') := Pr_(x') [C(x')|_(H_r) = u | x'_i = b']$. Conditioned on $(x_i, x'_i) = (b, b')$ (which occurs with probability $1\/(sigma(sigma - 1))$), $x$ and $x'$ are independent and $Pr_x [C(x)|_(L_r) = a | x_i = b] = sigma w_r (a, b)$, cancelling $1\/sigma$ and yielding
$ upright("Err")_("swap") (r) >= Pr_(x, x') [f_r (C(x')|_(H_r), C(x)|_(L_r)) = x'_i] = 1 / (sigma - 1) sum_(b in Sigma) sum_(b' != b) sum_(a in Sigma^(L_r)) w_r (a, b) sum_(u in Z_(b') (a)) mu_r (u, b'). $
Using $w_r (a, b) >= w_r (a, b') - max(0, w_r (a, b') - w_r (a, b))$ and $sum_(u in Z_(b') (a)) mu_r (u, b') <= sum_(u in Sigma^(H_r)) mu_r (u, b') = 1$, the negative term is bounded by $Delta_r$, while in the positive term each $(b', a)$ appears $sigma - 1$ times (once per $b != b'$), cancelling $1\/(sigma - 1)$ identically:
$ upright("Err")_("swap") (r) + Delta_r >= sum_(b' in Sigma) sum_(a in Sigma^(L_r)) w_r (a, b') sum_(u in Z_(b') (a)) mu_r (u, b') =: S(r). $
We now lower-bound the *same* quantity $S(r)$ in *two dual ways*:
1. _Heavy-side grouping (by $u in Sigma^(H_r)$):_ Swap the sums over $a$ and $u$. For every $(a, b', u)$, $w_r (a, b') >= p_r (a, b', u)$, and since $p_r (a, b', u) = 0$ for $u in.not Z_(b') (a)$, we have $sum_(a : u in Z_(b') (a)) w_r (a, b') >= P_r (u, b')$. Moreover, $mu_r (u, b') = sigma Pr_(x') [C(x')|_(H_r) = u, x'_i = b'] >= sigma P_r (u, b')$. By Cauchy–Schwarz over $Sigma times Sigma^(H_r)$ (of size $sigma dot sigma^(d_r)$),
   $ S(r) = sum_(b' in Sigma) sum_(u in Sigma^(H_r)) mu_r (u, b') sum_(a : u in Z_(b') (a)) w_r (a, b') >= sigma sum_(b', u) P_r (u, b')^2 >= sigma / (sigma dot sigma^(d_r)) (sum_(b', u) P_r (u, b'))^2 = sigma^(-d_r) overline(c)_r^2. $
2. _Light-side grouping (by $a in Sigma^(L_r)$):_ For every $(a, b')$,
   $ sum_(u in Z_(b') (a)) mu_r (u, b') = Pr_(x') [f_r (C(x')|_(H_r), a) = b' | x'_i = b'] >= Pr_(x') [C(x')|_(L_r) = a, f_r (C(x')|_(Q_r)) = b' | x'_i = b'] = sigma p_r (a, b'). $
   Since $w_r (a, b') >= p_r (a, b')$, Cauchy–Schwarz over $Sigma times Sigma^(L_r)$ (of size $sigma dot sigma^(|L_r|) <= sigma dot sigma^(q - d_r)$) yields
   $ S(r) >= sigma sum_(b' in Sigma) sum_(a in Sigma^(L_r)) p_r (a, b')^2 >= sigma / (sigma dot sigma^(q - d_r)) (sum_(b', a) p_r (a, b'))^2 = sigma^(-(q - d_r)) overline(c)_r^2. $

Combining (1) and (2) pointwise for every $r$ (valid in all edge cases $d_r = 0$, $d_r = q$, $|L_r| < q - d_r$):
$ upright("Err")_("swap") (r) + Delta_r >= max(sigma^(-d_r), thin sigma^(-(q - d_r))) overline(c)_r^2 >= sigma^(-floor(q\/2)) overline(c)_r^2. $
Taking $EE_r$ and applying Jensen ($EE_r [overline(c)_r^2] >= (EE_r [overline(c)_r])^2 >= c^2$) gives $EE_r [Delta_r] >= c^2 sigma^(-floor(q\/2)) - s = gamma$, proving parts (1) and (2) for all odd $q$ (and for $sigma = 2$, all $q$).

*Step 4 (Even-$q$ Boost for $sigma >= 3$ via Uniform Heavy Corruption).* Also consider $y_("unif") := C(x)|_(L_i) union v|_(H_i)$ with $v ~ Unif(Sigma^(H_i))$ independent of $x$. By relaxed soundness, $s >= EE_r [upright("Err")_("unif") (r)]$, where
$ upright("Err")_("unif") (r) = sum_(b in Sigma) sum_(b' != b) sum_(a in Sigma^(L_r)) w_r (a, b) |Z_(b') (a)| sigma^(-d_r). $
Using $w_r (a, b) >= w_r (a, b') - max(0, w_r (a, b') - w_r (a, b))$ and $|Z_(b') (a)| sigma^(-d_r) <= 1$, the negative term is at most $(sigma - 1) Delta_r$. In the positive term, if $p_r (a, b') > 0$ then $Z_(b') (a) != emptyset$, so $|Z_(b') (a)| >= 1$ and $w_r (a, b') |Z_(b') (a)| >= p_r (a, b')$; summing over $b != b'$ ($sigma - 1$ copies) gives
$ upright("Err")_("unif") (r) + (sigma - 1) Delta_r >= (sigma - 1) sigma^(-d_r) overline(c)_r >= (sigma - 1) sigma^(-d_r) overline(c)_r^2. $
For even $q = 2m$, form the convex combination with weight $alpha := sigma \/ (2 sigma - 1)$ on $upright("Err")_("unif")$ and $1 - alpha = (sigma - 1) \/ (2 sigma - 1)$ on $upright("Err")_("swap")$. The coefficient of $Delta_r$ is $alpha (sigma - 1) + (1 - alpha) = (sigma^2 - 1) \/ (2 sigma - 1)$, and the coefficient of $sigma^(-m) overline(c)_r^2$ in all three regimes is:
- $d_r <= m$: $alpha (sigma - 1) sigma^(m - d_r) + (1 - alpha) sigma^(m - d_r) >= alpha (sigma - 1) + (1 - alpha) = (sigma^2 - 1) \/ (2 sigma - 1)$;
- $d_r = m + 1$: $alpha ((sigma - 1)\/sigma) + (1 - alpha) sigma = (sigma^2 - 1) \/ (2 sigma - 1)$;
- $d_r >= m + 2$: $>= (1 - alpha) sigma^2 = ((sigma - 1) sigma^2) \/ (2 sigma - 1) >= (sigma^2 - 1) \/ (2 sigma - 1)$ (since $sigma^2 >= sigma + 1$ for all $sigma >= 2$).

Taking $EE_r$ and Jensen yields $s + ((sigma^2 - 1)\/(2 sigma - 1)) EE_r [Delta_r] >= c^2 theta(2m, sigma)$, i.e., $EE_r [Delta_r] >= gamma$, completing parts (1) and (2) for even $q$.

*Step 5 (Noisy Average-Case LDC).* For any adversarial corruption $x |-> y(x)$ with $Delta(y(x), C(x)) <= delta' n$ (note: if $delta n < 1$ then $delta' n < 1$ and $y(x) = C(x)$), let $E(x) := {j in [n] : y(x)_j != C(x)_j}$. For every $x in Sigma^k$,
$ Pr_r [L_r inter E(x) != emptyset] <= sum_(j in E(x) inter L_i) p_i (j) <= |E(x)| dot q / (delta n) <= (q delta') / delta < gamma / (2 sigma). $
Subtracting this failure probability from $1\/sigma + gamma\/sigma$ gives part (3).

*Step 6 (Part (4): Nonlinear Nonadaptive $q$-RLCCs and Tightness).* Let $C subset.eq Sigma^n$ be a nonadaptive $(q, delta, c, s)$-RLCC and fix a non-constant coordinate $i in [n]$ with $sigma_i := |Im(C_i)| >= 2$. Repeat Steps 1–3 with $c ~ calD_i$ (uniform $b in Im(C_i)$, then uniform $c in C$ with $c_i = b$) and $c'$ sampled from the uniform fiber over $Im(C_i) without {b}$. In Step 2, $Delta_r <= sigma_i sum_a M_a - 1$, giving $Pr_(c ~ calD_i, D') [D'^c (i) = c_i] >= 1\/sigma_i + EE_r [Delta_r]\/sigma_i$. In Step 3, both $mu_r (u, b') >= sigma_i P_r (u, b')$ and $sum_(u in Z_(b') (a)) mu_r (u, b') >= sigma_i p_r (a, b')$ carry a factor $sigma_i$ that cancels the factor $sigma_i$ in $|Im(C_i) times Sigma^(H_r)| = sigma_i dot sigma^(d_r)$ and $|Im(C_i) times Sigma^(L_r)| <= sigma_i dot sigma^(q - d_r)$ identically! Thus $upright("Err")_("swap") (r) + Delta_r >= sigma^(-floor(q\/2)) overline(c)_r^2$ holds for all $sigma_i >= 2$, proving part (4) for all odd $q$.

For even $q = 2m$, however, Step 4's uniform heavy corruption restricted to wrong symbols $b' in Im(C_i) without {b}$ carries the factor $sigma_i - 1$ rather than $sigma - 1$:
$ upright("Err")_("unif") (r) + (sigma_i - 1) Delta_r >= (sigma_i - 1) sigma^(-d_r) overline(c)_r^2. $
Balancing $d_r = m$ and $d_r = m + 1$ with convex weight $alpha := sigma \/ (sigma + sigma_i - 1)$ on $upright("Err")_("unif")$ and $1 - alpha = (sigma_i - 1) \/ (sigma + sigma_i - 1)$ on $upright("Err")_("swap")$ gives coefficient $((sigma + 1)(sigma_i - 1)) \/ (sigma + sigma_i - 1)$ on both $Delta_r$ and $sigma^(-m) overline(c)_r^2$ (for $d_r >= m + 2$, $(1 - alpha) sigma^2 = (sigma^2 (sigma_i - 1)) \/ (sigma + sigma_i - 1) >= ((sigma + 1)(sigma_i - 1)) \/ (sigma + sigma_i - 1)$ since $sigma^2 >= sigma + 1$), yielding the exact threshold $c^2 thetaRLCC(2m, sigma, sigma_i)$.

*Remark (Tightness of $thetaRLCC$ when $sigma_i < sigma$).* The dependence on $sigma_i$ in $thetaRLCC(2m, sigma, sigma_i)$ is sharp—one cannot replace $thetaRLCC(2m, sigma, sigma_i)$ by $theta(2m, sigma)$ when $sigma_i < sigma$. Consider $q = 2$, $sigma = 3$ ($Sigma = bb(Z)_3$), $sigma_i = 2$ ($Im(C_i) = {0, 1}$): let $r ~ Unif(bb(Z)_3)$, $C(x)_h := (C(x)_i + r) mod 3$, $C(x)_ell := r$, and let the decoder output $y_h - y_ell mod 3$ if it lies in ${0, 1}$ and $bot$ otherwise. Then $c = 1$, $Delta = 0$ (as $C(x)_ell$ is independent of $C(x)_i$), and against *every* heavy assignment $v in bb(Z)_3$, the wrong-output probability is $1\/3 = thetaRLCC(2, 3, 2) < 8\/15 = theta(2, 3)$. #h(1fr) $square$

== Reduction to a Normal LDC (Katz–Trevisan matching + Fourier) and Corollary 1

To connect Theorem 2 to binary $q$-LDC blocklength lower bounds—in particular AGKM \[4\] (STOC 2024) for $q = 3$ and \[8, 9\] for all odd $q >= 5$—we recall the exact Normal LDC definition of AGKM (\[4, Definition 2.3 and Fact 2.4\]) and verify every hypothesis explicitly. Switching to $plus.minus 1$ notation via $b |-> (-1)^b$, a map $tilde(C) : {-1, 1}^k -> {-1, 1}^(n')$ is a *$(q, delta_("norm"), epsilon_("norm"))$-Normal LDC* if for every $i in [k]$ there exists a $q$-uniform hypergraph $calH_i$ on $[n']$ that is a *matching* (pairwise disjoint edges of size *exactly* $q$) of size $|calH_i| >= delta_("norm") n'$ such that for every $e in calH_i$,
$ Pr_(x ~ Unif({-1, 1}^k)) [product_(v in e) tilde(C)(x)_v = x_i] >= 1 / 2 + epsilon_("norm"). $

*Proposition 1 (Smooth Average-Case Binary $q$-LDC to Normal $q$-LDC).* _Suppose $C : {-1, 1}^k -> {-1, 1}^n$ admits a nonadaptive $q$-query decoder distribution $(B_r, g_r)$ for each $i in [k]$ (with $|B_r| <= q$ and $g_r : {-1, 1}^(B_r) -> {-1, 1}$) satisfying smoothness $Pr_r [j in B_r] <= q \/ (delta n)$ for all $j in [n]$ and average-case correlation $EE_(r, x)[x_i dot g_r (C(x)|_(B_r))] >= overline(Delta)_0 > 0$. Then there exists a code $tilde(C) : {-1, 1}^k -> {-1, 1}^(n')$ of length $n' := (q + 1) n$ that is a $(q, delta_("norm"), epsilon_("norm"))$-Normal LDC with_
$ delta_("norm") = (overline(Delta)_0 delta) / (4 q^2 (q + 1)), quad epsilon_("norm") = overline(Delta)_0 / 2^(q\/2 + 2). $

*Proof.* Fix $i in [k]$ and proceed in three steps:
1. *Greedy matching extraction (Katz–Trevisan \[5\]):* Let $calR_i := {r : EE_x [x_i dot g_r (C(x)|_(B_r))] >= overline(Delta)_0 \/ 2}$. Since $EE_x [x_i dot g_r (C(x)|_(B_r))] <= 1$, Markov's inequality gives $overline(Delta)_0 <= Pr[calR_i] dot 1 + (1 - Pr[calR_i]) (overline(Delta)_0 \/ 2)$, hence $Pr_r [r in calR_i] >= overline(Delta)_0 \/ 2$. Moreover, no $r in calR_i$ can have $B_r = emptyset$, because a constant function $g_r equiv plus.minus 1$ has $EE_x [x_i dot g_r] = 0 < overline(Delta)_0 \/ 2$; thus $1 <= |B_r| <= q$ for all $r in calR_i$. Greedily construct a maximal collection $calM_i$ of pairwise disjoint sets $B_r$ ($r in calR_i$), keeping one associated function $g_B := g_r$ per $B in calM_i$. By maximality, every $r in calR_i$ intersects $U_i := union.big_(B in calM_i) B$, which has size $|U_i| <= q |calM_i|$. By the union bound and smoothness,
   $ overline(Delta)_0 / 2 <= Pr_r [r in calR_i] <= Pr_r [B_r inter U_i != emptyset] <= sum_(j in U_i) Pr_r [j in B_r] <= |U_i| dot q / (delta n) <= |calM_i| dot q^2 / (delta n), $
   yielding $|calM_i| >= (overline(Delta)_0 delta \/ (2 q^2)) n$.
2. *Fourier expansion:* For each $(B, g_B) in calM_i$, expand $g_B : {-1, 1}^B -> {-1, 1}$ in the Walsh–Fourier basis $g_B (z) = sum_(S subset.eq B) hat(g)_B (S) product_(v in S) z_v$. By Parseval's identity $sum_(S subset.eq B) hat(g)_B (S)^2 = 1$, and by Cauchy–Schwarz $sum_(S subset.eq B) |hat(g)_B (S)| <= 2^(|B|\/2) <= 2^(q\/2)$. Because $EE_x [x_i dot 1] = 0$, the $S = emptyset$ term vanishes:
   $ overline(Delta)_0 / 2 <= EE_x [x_i dot g_B (C(x)|_B)] = sum_(emptyset != S subset.eq B) hat(g)_B (S) EE_x [x_i product_(v in S) C(x)_v] <= 2^(q\/2) max_(emptyset != S subset.eq B) abs(EE_x [x_i product_(v in S) C(x)_v]). $
   Hence there exist a nonempty subset $S_B subset.eq B$ ($1 <= |S_B| <= q$) and a sign $sigma_B in {-1, 1}$ such that
   $ sigma_B EE_x [x_i product_(v in S_B) C(x)_v] >= overline(Delta)_0 / 2^(q\/2 + 1). $
   By pigeonhole over $sigma_B in {-1, 1}$, there exists a single sign $sigma_i in {-1, 1}$ achieved by a subcollection $calM_i^+ subset.eq calM_i$ of size $|calM_i^+| >= |calM_i|\/2 >= (overline(Delta)_0 delta \/ (4 q^2)) n$. Because the sets $B in calM_i^+$ are pairwise disjoint, the subsets ${S_B : B in calM_i^+}$ are also pairwise disjoint.
3. *Sign alignment and dummy-$+1$ padding to exact $q$-uniformity:* Define $tilde(C) : {-1, 1}^k -> {-1, 1}^(n')$ with $n' = (q + 1) n$ by first re-indexing message signs via $C'(x_1, dots, x_k) := C(sigma_1 x_1, dots, sigma_k x_k)$ (a bijection on ${-1, 1}^k$ preserving the uniform distribution) and then appending $q n$ dummy coordinates that are identically $+1$. For each $i in [k]$ and each $S_B$ ($B in calM_i^+$), pad $S_B$ with $q - |S_B| <= q - 1$ distinct fresh dummy coordinates from $[n + 1, (q + 1) n]$ to obtain a $q$-tuple $e_B subset.eq [n']$ of size *exactly* $q$. Since $|calM_i^+| <= n$, at most $(q - 1) n <= q n$ dummy coordinates are used per $i$, so the resulting $q$-uniform hypergraph $calH_i := {e_B : B in calM_i^+}$ is a pairwise disjoint matching on $[n']$ of size $|calH_i| = |calM_i^+| >= (overline(Delta)_0 delta \/ (4 q^2 (q + 1))) n' = delta_("norm") n'$. Because every dummy coordinate is $+1$ and $x_i$ was aligned by $sigma_i$, every $e in calH_i$ satisfies
   $ EE_x [x_i product_(v in e) tilde(C)(x)_v] = sigma_i EE_x [x_i product_(v in S_B) C(x)_v] >= overline(Delta)_0 / 2^(q\/2 + 1) = 2 epsilon_("norm"), $
   which is equivalent to $Pr_x [product_(v in e) tilde(C)(x)_v = x_i] >= 1\/2 + epsilon_("norm")$. #h(1fr) $square$

*Proof of Corollary 1.* At $sigma = 2$, $theta(q, 2) = 2^(-floor(q\/2))$ for both parities ($((2^2 - 1)\/(2 dot 2 - 1)) 2^(-m) = 2^(-m)$), so Theorem 2 with $s < c^2 dot 2^(-floor(q\/2))$ produces a smooth nonadaptive binary $q$-query decoder $D'$ with $Pr_(x, D') [D'^(C(x)) (i) = x_i] >= 1\/2 + gamma\/2$, where $gamma = c^2 dot 2^(-floor(q\/2)) - s > 0$. In $plus.minus 1$ notation, this is average-case correlation $EE_(r, x) [x_i dot g_r (C(x)|_(L_r))] >= gamma =: overline(Delta)_0 > 0$. Applying Proposition 1 yields a $(q, delta_("norm"), epsilon_("norm"))$-Normal LDC $tilde(C) : {-1, 1}^k -> {-1, 1}^((q+1)n)$ with $delta_("norm"), epsilon_("norm") = Omega(1)$ whenever $delta, gamma = Omega(1)$. For $q = 3$, AGKM \[4, Theorem 1.1 and Fact 2.4\] (STOC 2024) gives $4 n = Omega(k^3 \/ op("polylog")(k))$, hence $n = Omega(k^3 \/ op("polylog")(k))$. For general odd $q >= 5$, Janzer–Manohar \[8\] and Basu–Hsieh–Kothari–Lin \[9\] give $n = tilde(Omega)(k^(q\/(q-2)))$, and for even $q >= 4$ (resp. $q = 2$) the standard even-query (resp. $2$-LDC) Normal LDC lower bounds give $n = tilde(Omega)(k^(q\/(q-2)))$ (resp. $n = 2^(Omega(gamma^2 delta k))$). #h(1fr) $square$

= Adaptive average-case collapse and unconditional all-light barrier: Proof of Theorem 3 and Proposition 2

*Proof of Theorem 3.* Fix $i in [k]$. Each random string $r$ specifies a deterministic depth-$<= q$ adaptive decision tree $T_r$ (without loss of generality no coordinate is queried twice on any root-to-leaf path) with $|V(T_r)| <= M = (sigma^q - 1)\/(sigma - 1)$ internal nodes and $|calL(T_r)| <= sigma^q$ leaves. Set
$ H_i := {j in [n] : Pr_r [j in V(T_r)] > M / (delta n)}, quad L_i := [n] without H_i. $
As in Theorem 2, $|H_i| <= floor(delta n)$ (with $H_i = emptyset$ when $delta n < 1$) and $Pr_r [j in V(T_r)] <= M \/ (delta n)$ for every $j in L_i$.

For each leaf $ell in calL(T_r)$, let $H(ell) subset.eq H_i$ and $L(ell) subset.eq L_i$ be the heavy and light coordinates queried along the root-to-$ell$ path, and let $u(ell) in Sigma^(H(ell))$ and $a(ell) in Sigma^(L(ell))$ be the symbol assignments leading to $ell$. Crucially, because no coordinate is queried twice on a root-to-leaf path, $T_r (C(x)|_(L_i) union C(x')|_(H_i))$ reaches leaf $ell$ *if and only if* $C(x)|_(L(ell)) = a(ell)$ and $C(x')|_(H(ell)) = u(ell)$. For $b, b' in Sigma$, define
$ lambda_b (ell) := Pr_x [C(x)|_(L(ell)) = a(ell) | x_i = b], quad eta_(b') (ell) := Pr_(x') [C(x')|_(H(ell)) = u(ell) | x'_i = b']. $
Because $x$ and $x'$ are independent conditioned on $(x_i, x'_i) = (b, b')$ and every execution reaches a unique leaf, $sum_(ell in calL(T_r)) lambda_b (ell) eta_(b') (ell) = 1$ for every $(b, b') in Sigma^2$. Moreover, setting $p_r (ell, b') := Pr_x [T_r (C(x)) "reaches" ell, thin x_i = b'] dot ind[op("out")(ell) = b']$ (so $sum_(b', ell) p_r (ell, b') = overline(c)_r$), both $lambda_(b') (ell) >= sigma p_r (ell, b')$ and $eta_(b') (ell) >= sigma p_r (ell, b')$ hold for every $(ell, b')$.

Define the smooth adaptive $q$-query decoder $D''(i)$: sample $r$ and $x' ~ Unif(Sigma^k)$ independently, walk down $T_r$ on $y|_(L_i) union C(x')|_(H_i)$ (reading $y_j$ only for $j in L_i$) to reach a leaf $ell in calL(T_r)$, and output $arg max_(b in Sigma) lambda_b (ell)$. Smoothness ($Pr_r [j in V(T_r)] <= M \/ (delta n)$ on $L_i$, $0$ on $H_i$) is immediate. Letting $M_ell := max_(b in Sigma) lambda_b (ell)$, on $y = C(x)$ we have
$ Pr_(x, x') [D''^(C(x)) (i) = x_i | r] = 1 / sigma^2 sum_(b' in Sigma) sum_(ell in calL(T_r)) M_ell eta_(b') (ell). $
Define
$ Delta_r^("swap") := 1 / (sigma (sigma - 1)) sum_(b' in Sigma) sum_(b != b') sum_(ell in calL(T_r)) max(0, lambda_(b') (ell) - lambda_b (ell)) eta_(b') (ell). $
Since $max(0, lambda_(b') (ell) - lambda_b (ell)) <= M_ell - lambda_b (ell)$ and $M_ell - lambda_(b') (ell) >= 0$, we have $sum_(b != b') max(0, lambda_(b') (ell) - lambda_b (ell)) <= sum_(b in Sigma) (M_ell - lambda_b (ell))$. Summing against $eta_(b') (ell)$ and using $sum_ell lambda_b (ell) eta_(b') (ell) = 1$ gives
$ sigma (sigma - 1) Delta_r^("swap") <= sum_(b' in Sigma) sum_(ell in calL(T_r)) sigma M_ell eta_(b') (ell) - sigma^2 = sigma^2 (sigma Pr_(x, x') [D''^(C(x)) (i) = x_i | r] - 1), $
whence $Pr_(x, x') [D''^(C(x)) (i) = x_i | r] >= 1\/sigma + ((sigma - 1)\/sigma^2) Delta_r^("swap")$.

Meanwhile, under Codeword Swap ($x ~ Unif(Sigma^k)$, $x' ~ Unif({x' in Sigma^k : x'_i != x_i})$), since $Delta(C(x)|_(L_i) union C(x')|_(H_i), C(x)) <= |H_i| <= delta n$, relaxed soundness gives $s >= EE_r [upright("Err")_("swap") (r)]$, where
$ upright("Err")_("swap") (r) >= Pr_(x, x') [T_r (C(x)|_(L_i) union C(x')|_(H_i)) = x'_i] = 1 / (sigma (sigma - 1)) sum_(b' in Sigma) sum_(b != b') sum_(ell : op("out")(ell) = b') lambda_b (ell) eta_(b') (ell). $
Substituting $lambda_b (ell) >= lambda_(b') (ell) - max(0, lambda_(b') (ell) - lambda_b (ell))$ yields
$ upright("Err")_("swap") (r) + Delta_r^("swap") >= 1 / sigma sum_(b' in Sigma) sum_(ell : op("out")(ell) = b') lambda_(b') (ell) eta_(b') (ell) >= sigma sum_(b' in Sigma) sum_(ell : op("out")(ell) = b') p_r (ell, b')^2. $
Because each leaf $ell in calL(T_r)$ has a single deterministic label $op("out")(ell) in Sigma union {bot}$, the index sets ${ell : op("out")(ell) = b'}$ are pairwise disjoint across $b' in Sigma$, so the double sum has at most $|calL(T_r)| <= sigma^q$ terms. By Cauchy–Schwarz,
$ upright("Err")_("swap") (r) + Delta_r^("swap") >= sigma / (|calL(T_r)|) (sum_(b', ell) p_r (ell, b'))^2 >= sigma^(-(q - 1)) overline(c)_r^2. $
Taking $EE_r$ and applying Jensen ($EE_r [overline(c)_r^2] >= c^2$) gives $EE_r [Delta_r^("swap")] >= c^2 sigma^(-(q - 1)) - s = gamma_A$, proving the clean-codeword bound. On any adversarial word $y(x)$ with $Delta(y(x), C(x)) <= delta' n$, coupling $D''^(y(x)) (i)$ and $D''^(C(x)) (i)$ via the same $(r, x')$, they can differ only if $V(T_r) inter (E(x) without H_i) != emptyset$, which occurs with probability at most $(M delta') \/ delta < ((sigma - 1) gamma_A) \/ (2 sigma^2)$, yielding the noisy guarantee. #h(1fr) $square$

*Proof of Proposition 2.* Let $|H_i| = q - 1$, and let $T$ be a complete $sigma$-ary heavy tree of depth $q - 1$ querying one fixed heavy coordinate in $H_i$ at each level $0, dots, q - 2$ (yielding $sigma^(q - 1)$ heavy leaves indexed by $u in Sigma^(q - 1)$), partitioned into $sigma$ equal groups $G_b$ ($b in Sigma$) of size $sigma^(q - 2)$. At each heavy leaf $u in G_b$, $T$ queries a distinct light coordinate $j_u in L_i$ and outputs $b$ if $y_(j_u) = 0$ and $bot$ otherwise.

Conditioned on $x_i = b$: sample an independent tuple $(u^*_(b'))_(b' in Sigma) ~ Unif(product_(b' in Sigma) G_(b'))$; set the $q - 1$ heavy coordinates $C(x)|_(H_i) := u^*_b in G_b$ (so the heavy path of $T(C(x))$ lands at $u^*_b$); and for every $b' in Sigma$ and $u in G_(b')$, set $C(x)_(j_u) := 0$ if $u = u^*_(b')$ and $1$ otherwise (an independent $1$-hot-zero vector on each group $G_(b')$).
1. _Perfect completeness:_ On $C(x)$, $T(C(x))$ follows $u^*_b in G_b$, reads $C(x)_(j_(u^*_b)) = 0$, and outputs $b = x_i$ with probability $c = 1$.
2. _Complete independence of all light coordinates:_ Conditioned on $x_i = b$, the *entire* light vector $(C(x)_(j_u))_(u in Sigma^(q - 1))$ is a deterministic function of $(u^*_(b'))_(b' in Sigma) ~ Unif(product_(b') G_(b'))$, whose distribution does *not* depend on $b$ at all. Hence $TV(C(x)|_(L_i) | x_i = b, thin C(x)|_(L_i) | x_i = b') = 0$ for all $b, b' in Sigma$, so *every* decoder querying only $L_i$ (regardless of query complexity $q'$, adaptivity, or computation) has $Delta = 0$.
3. _Adversarial soundness $sigma^(-(q - 2))$:_ Any heavy assignment $v in Sigma^(H_i)$ (even chosen knowing $x_i$) selects a single heavy leaf $u(v) in G_(b^*)$ for some $b^* in Sigma$. If $b^* = x_i$, $T$ outputs $x_i$ or $bot$ (error probability $0$); if $b^* != x_i$, $T$ outputs $b^* != x_i$ iff $u(v) = u^*_(b^*)$, which occurs with probability $1 \/ |G_(b^*)| = sigma^(-(q - 2))$. #h(1fr) $square$

= Adaptive linear RLDCs and RLCCs over arbitrary finite fields: Proof of Theorem 4

*Proof of Theorem 4.* Fix a target vector $g_i in FF^k without {0}$ ($g_i = e_i$ for RLDCs; $g_i$ the $i$-th generator row for RLCCs; if $g_i = 0$ in an RLCC, then $c_i equiv 0$ is recovered with $0$ queries). Absorb all internal randomness of $D(i)$ into $r$, so each $r$ specifies a deterministic adaptive decision tree $T_r$ of depth $<= q$ (without loss of generality pruned so no coordinate is queried twice along any root-to-leaf path).

*Step 1 (Codeword-Distribution Heavy/Light Partition — No $p^q$ Blowup).* Sample $z ~ Unif(FF^k)$ and $r$ independently, and define for each $j in [n]$:
$ p_i (j) := Pr_(r, z) [j "is queried by" T_r (C(z))]. $
Since $T_r (C(z))$ makes at most $q$ queries for every $(r, z)$, we have $sum_(j=1)^n p_i (j) <= q$. Set
$ H_i := {j in [n] : p_i (j) > q / (delta n)}, quad L_i := [n] without H_i. $
If $H_i != emptyset$, then $|H_i| dot (q \/ (delta n)) < q$, so $|H_i| < delta n$ and hence $|H_i| <= floor(delta n)$; if $delta n < 1$, then $q \/ (delta n) > q >= 1 >= p_i (j)$ for all $j$, so $H_i = emptyset$.

For each $r$ and each leaf $ell in calL(T_r)$, let $H(ell) subset.eq H_i$ and $L(ell) subset.eq L_i$ be the heavy and light coordinates queried on the root-to-$ell$ path (so $|H(ell)| + |L(ell)| <= q$), with required answers $u(ell) in FF^(H(ell))$ and $a(ell) in FF^(L(ell))$, and output $op("out")(ell) in FF union {bot}$. Call $ell$ *GOOD* if $g_i in spn_FF {g_j : j in L(ell)}$, and *BAD* otherwise. Let $calL_("bad")(T_r)$ denote the BAD leaves, $calL_(b')(T_r) := {ell in calL(T_r) : op("out")(ell) = b'}$, and define
$ gamma := Pr_(r, z) [T_r (C(z)) "reaches a GOOD leaf"]. $

*Step 2 (Exact Affine-Subspace Ratios on Every BAD Leaf).* Fix any $r$, $b' in FF$, and BAD leaf $ell in calL_(b')(T_r) inter calL_("bad")(T_r)$ with positive completeness mass
$ p_r (ell, b') := Pr_x [T_r (C(x)) "reaches" ell, thin chevron.l g_i, x chevron.r = b'] > 0. $
Define the subspaces $U := spn_FF {g_j : j in H(ell)}$ and $V := spn_FF {g_j : j in L(ell)}$ of $FF^k$, with dimensions $r_H := dim U <= |H(ell)|$, $r_L := dim V <= |L(ell)|$, and $r_(H L) := dim(U + V) = r_H + r_L - dim(U inter V)$. Let $A_H := {x in FF^k : C(x)|_(H(ell)) = u(ell)}$ and $A_L := {x in FF^k : C(x)|_(L(ell)) = a(ell)}$. Because $p_r (ell, b') > 0$, the affine subspaces $A_H$, $A_L$, and $A_H inter A_L$ are all nonempty, with codimensions $r_H$, $r_L$, and $r_(H L)$ respectively (non-degeneracy of the standard dot product holds over every finite field $FF$, including prime-power fields of arbitrary characteristic, without requiring $G$ to have full column rank).

Because $ell$ is *BAD* ($g_i in.not V$), the affine hyperplane ${chevron.l g_i, x chevron.r = b}$ intersects $A_L$ transversely for *every* $b in FF$, so
$ lambda_b (ell) := Pr_x [x in A_L | chevron.l g_i, x chevron.r = b] = p^(-r_L) =: lambda(ell), quad "independent of" b in FF. $
Similarly, set $eta_(b')(ell) := Pr_(x') [x' in A_H | chevron.l g_i, x' chevron.r = b']$. We examine all three cases for $g_i$ relative to $U$ and $U + V$:
- *Case 1 ($g_i in.not U + V$):* $eta_(b')(ell) = p^(-r_H)$ and $p_r (ell, b') = p^(-(r_(H L) + 1))$, so
  $ ((1 \/ p) lambda(ell) eta_(b')(ell)) / (p_r (ell, b')) = (p^(-1) p^(-r_L) p^(-r_H)) / p^(-(r_(H L) + 1)) = p^(-dim(U inter V)). $
- *Case 2 ($g_i in U$, so $g_i in U + V$):* $A_H subset.eq {chevron.l g_i, x' chevron.r = b'}$, giving $eta_(b')(ell) = p^(-(r_H - 1))$ and $p_r (ell, b') = p^(-r_(H L))$, so
  $ ((1 \/ p) lambda(ell) eta_(b')(ell)) / (p_r (ell, b')) = (p^(-1) p^(-r_L) p^(-(r_H - 1))) / p^(-r_(H L)) = p^(-dim(U inter V)). $
- *Case 3 ($g_i in (U + V) without (U union V)$):* $eta_(b')(ell) = p^(-r_H)$ and $p_r (ell, b') = p^(-r_(H L))$, so
  $ ((1 \/ p) lambda(ell) eta_(b')(ell)) / (p_r (ell, b')) = (p^(-1) p^(-r_L) p^(-r_H)) / p^(-r_(H L)) = p^(-(dim(U inter V) + 1)). $
  Writing $g_i = u^* + v^*$ with $u^* in U without (U inter V)$ and $v^* in V without (U inter V)$ forces $r_H >= dim(U inter V) + 1$ and $r_L >= dim(U inter V) + 1$.

Thus in *all three cases*, the exponent is at most $min(r_H, r_L) <= min(|H(ell)|, q - |H(ell)|)$, yielding
$ 1 / p lambda(ell) eta_(b')(ell) >= max(p^(-|H(ell)|), thin p^(-(q - |H(ell)|))) p_r (ell, b') >= p^(-floor(q\/2)) p_r (ell, b'). $

Meanwhile, for *Uniform Heavy Corruption*, since $g_i in.not V$ implies $r_(H L) >= r_L + 1$ whenever $g_i in U + V$ (and $r_(H L) >= r_L$ when $g_i in.not U + V$), in all cases:
$ (((p - 1)\/p) lambda(ell) p^(-|H(ell)|)) / (p_r (ell, b')) = cases(
  (p - 1) p^(r_(H L) - r_L - |H(ell)|) & "if" g_i in.not U + V,
  (p - 1) p^((r_(H L) - r_L - 1) - |H(ell)|) & "if" g_i in U + V
) >= (p - 1) p^(-|H(ell)|). $

*Step 3 (Global Soundness Lower Bound via Codeword Swap + Uniform Heavy Corruption).* Consider two corruption distributions supported on $H_i$ (each within Hamming distance $|H_i| <= delta n$ of $C(x)$):
1. *Codeword Swap:* Sample $x ~ Unif(FF^k)$ and $x' ~ Unif({x' in FF^k : chevron.l g_i, x' chevron.r != chevron.l g_i, x chevron.r})$ independently, and form $y_("swap") := C(x)|_(L_i) union C(x')|_(H_i)$. By soundness, $s >= EE_r [upright("Err")_("swap")(r)]$. Because no coordinate is queried twice on a root-to-leaf path, $T_r (y_("swap"))$ reaches leaf $ell$ iff $x in A_L$ and $x' in A_H$. Restricting to BAD leaves (where $lambda_b (ell) = lambda(ell)$ for all $b$) cancels the $(p - 1)$ factor:
   $ upright("Err")_("swap")(r) >= 1 / (p (p - 1)) sum_(b' in FF) sum_(b != b') sum_(ell in calL_(b') inter calL_("bad")) lambda_b (ell) eta_(b')(ell) = 1 / p sum_(b' in FF) sum_(ell in calL_(b') inter calL_("bad")) lambda(ell) eta_(b')(ell). $
2. *Uniform Heavy Corruption:* Sample $v ~ Unif(FF^(H_i))$ independent of $x$ and form $y_("unif") := C(x)|_(L_i) union v|_(H_i)$. By soundness, $s >= EE_r [upright("Err")_("unif")(r)]$, where
   $ upright("Err")_("unif")(r) >= (p - 1) / p sum_(b' in FF) sum_(ell in calL_(b') inter calL_("bad")) lambda(ell) p^(-|H(ell)|). $

Let $c_r^("bad") := sum_(b' in FF) sum_(ell in calL_(b') inter calL_("bad")) p_r (ell, b')$. For odd $q$, Codeword Swap alone gives $upright("Err")_("swap")(r) >= p^(-floor(q\/2)) c_r^("bad") = theta(q, p) c_r^("bad")$. For even $q = 2m$, taking the convex combination with weight $alpha := p \/ (2p - 1)$ on $upright("Err")_("unif")$ and $1 - alpha = (p - 1)\/(2p - 1)$ on $upright("Err")_("swap")$ gives coefficient at least $((p^2 - 1)\/(2p - 1)) p^(-m) = theta(2m, p)$ on every BAD leaf $ell$ (checking $|H(ell)| <= m$, $|H(ell)| = m + 1$, and $|H(ell)| >= m + 2$ identically to Step 4 of Theorem 2). Taking $EE_r$ and observing that every event ${T_r (C(x)) = chevron.l g_i, x chevron.r}$ lands in either a GOOD leaf (total probability $gamma$) or a BAD leaf (total probability $EE_r [c_r^("bad")]$), we have $EE_r [c_r^("bad")] + gamma >= c$, whence
$ s >= theta(q, p) (c - gamma) ==> gamma >= c - s / (theta(q, p)) = epsilon > 0. $

*Step 4 (Offline-Conditioned Nonadaptive Linear Decoder $D_("na")^*$).* On input $y in FF^n$, $D_("na")^*(i)$ repeats *offline* ($0$ queries to $y$): sample $(r, z) ~ D(i) times Unif(FF^k)$ and simulate $T_r (C(z))$ to reach leaf $ell = ell(r, z)$, stopping at the first GOOD leaf (equivalently, sample $(r, z)$ conditioned on the event $G := {ell(r, z) "is GOOD"}$, which has probability $gamma >= epsilon > 0$). Express $g_i = sum_(j in L(ell)) alpha_j g_j$, query $y|_(L(ell))$ *nonadaptively* ($|L(ell)| <= q$, all coordinates in $L_i$), and output $sum_(j in L(ell)) alpha_j y_j$.
- On any uncorrupted $C(x)$, $sum_(j in L(ell)) alpha_j chevron.l g_j, x chevron.r = chevron.l g_i, x chevron.r$ with probability $1$.
- Every $j in H_i$ is queried with probability $0$; every $j in L_i$ is queried with probability
  $ Pr[j in L(ell(r, z)) | G] <= (p_i (j)) / gamma <= q / (gamma delta n) <= q / (epsilon delta n). $
- On any $y in FF^n$ with $Delta(y, C(x)) <= delta' n$, the union bound over the at most $delta' n$ corrupted coordinates gives error probability at most $(delta' n) dot q \/ (epsilon delta n) = (q delta') \/ (epsilon delta)$. Setting $delta' := (epsilon delta)\/(3 q)$ gives error $<= 1\/3$. #h(1fr) $square$

= Independent computational verification

All exact rational identities, minimax optimizations, barrier constructions, and finite-instance stress tests are verified by the standalone script `verify_rldc_collapse.py` (using exact `fractions.Fraction` arithmetic, exiting with code `0`):
- *Theorem 1:* Verified exact rational identities for $gamma_0$, $eta_0$, factor-of-$2$ vs. factor-of-$1$ TV coupling loss, and the $delta n < 1$ edge case across $80$ parameter tuples $(sigma, q, c) in {2, 3, 4, 5} times {1, dots, 5} times {1, 3\/4, 1\/2, 1\/5}$; stress-tested $60$ finite adaptive decision-tree RLDC instances over binary and ternary alphabets ($q in {2, 3}$, explicitly exercising depth-$0$ empty-path trees $P_r (c^*) = emptyset$) with exact worst-case soundness $s$ and $0$ failures.
- *Theorem 2 & Proposition 1:* Verified $66$ exact-rational $theta(q, sigma)$ and $thetaRLCC(2m, sigma, sigma_i)$ convex-combination checks across $sigma in {2, 3, 4, 5}$; stress-tested $460$ nonlinear $sigma$-ary instances across $(q, sigma) in {(2, 2), (3, 2), (4, 2), (3, 3), (4, 3), (4, 4)}$ (including $d_r = 0$, $d_r = q$, $|L_r| < q - d_r$, and $bot$-heavy truth tables) verifying heavy-side grouping, light-side grouping, combined swap bound, and even-$q$ boost with $0$ violations; explicitly verified tightness of $thetaRLCC(2, 3, 2) = 1\/3 < 8\/15 = theta(2, 3)$ on the $(q = 2, sigma = 3, sigma_i = 2)$ RLCC example; verified the full Katz–Trevisan greedy matching extraction, Walsh–Fourier expansion, sign alignment, and dummy-$+1$ padding pipeline end-to-end on a concrete binary $3$-LDC instance.
- *Theorem 3 & Proposition 2:* Verified the Decision-Tree Codeword Swap factorization, Bayes decoder bound $Pr[D'' = x_i | r] >= 1\/sigma + ((sigma - 1)\/sigma^2) Delta_r^("swap")$, and $upright("Err")_("swap")(r) + Delta_r^("swap") >= sigma^(-(q - 1)) overline(c)_r^2$ across $75$ finite adaptive decision-tree RLDC instances over $(q, sigma) in {(2, 2), (3, 2), (4, 2), (2, 3), (3, 3)}$ with $0$ violations; verified Proposition 2's unconditional all-light-coordinates barrier ($c = 1$, exact joint $TV = 0$ across all $sigma^(q - 1)$ light coordinates simultaneously, and worst-case heavy error $= sigma^(-(q - 2))$) by exact enumeration over $(q, sigma) in {(3, 2), (4, 2), (5, 2), (3, 3), (4, 3)}$.
- *Theorem 4:* Verified $132$ adaptive linear $q$-RLDC and $q$-RLCC instances across all $11$ configurations $(q, p) in {(2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (3, 3), (4, 3), (2, 4), (3, 4), (2, 5), (3, 5)}$ (including the prime-power field $FF_4$, alternating RLDC $e_1$ and RLCC arbitrary nonzero $g_i$, and random adaptive depth-$<= q$ trees with early stops, $bot$, and imperfect completeness) with $0$ violations and exact linear recovery on $100%$ of codewords; independently verified all three BAD-leaf affine-subspace cases over $FF_4$ ($207$ instances: $86$ Case 1, $80$ Case 2, $41$ Case 3), the $delta n < 1$ edge case ($H_i = emptyset$), and the end-to-end offline-conditioned nonadaptive linear decoder $D_("na")^*$ over $FF_4$ (perfect completeness, smoothness $<= q \/ (gamma delta n)$, and worst-case noisy decoding error $<= (q delta') \/ (gamma delta)$).

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] K. Cheng, X. Li, and S. Mao. _When relaxation does not help: RLDCs with small soundness yield LDCs._ Preprint, March–September 2026 (`arXiv:2603.03717v3`). \
\[2\] E. Grigorescu, V. M. Kumar, P. Manohar, and G. Mon. _Relaxed vs. full local decodability with few queries: Equivalence and separations for linear codes._ Proceedings of STOC 2026 (`arXiv:2511.02633v2`). \
\[3\] T. Gur, D. Minzer, O. Weissenberg, and K. Zheng. _Quadratic-length 3-query relaxed locally decodable codes._ Proceedings of STOC 2026 (`arXiv:2512.12960`). \
\[4\] O. Alrabiah, V. Guruswami, P. K. Kothari, and P. Manohar. _A near-cubic lower bound for 3-query locally decodable codes from semirandom CSP refutation._ Proceedings of STOC 2024 (`arXiv:2308.15403`). \
\[5\] J. Katz and L. Trevisan. _On the efficiency of local decoding procedures for error-correcting codes._ Proceedings of STOC 2000, pp. 80–86. \
\[6\] E. Ben-Sasson, O. Goldreich, P. Harsha, M. Sudan, and S. Vadhan. _Robust PCPs of proximity, shorter PCPs, and applications to coding._ SIAM Journal on Computing 36(4), 2006, pp. 889–974. \
\[7\] T. Gur, G. Ramnarayan, and R. D. Rothblum. _Relaxed locally correctable codes._ Theory of Computing 16(1), 2020, pp. 1–68. \
\[8\] O. Janzer and P. Manohar. _A $k^(q\/(q-2))$ lower bound for odd query locally decodable codes from bipartite Kikuchi graphs._ Preprint, November 2024 (`arXiv:2411.14276`). \
\[9\] A. Basu, J.-T. Hsieh, P. K. Kothari, and A. D. Lin. _Improved lower bounds for all odd-query locally decodable codes._ Preprint, November 2024 (`arXiv:2411.14361`). \
\[10\] P. K. Kothari and P. Manohar. _An exponential lower bound for linear 3-query locally correctable codes._ Proceedings of STOC 2024 (`arXiv:2311.00558`). \
\[11\] T. Yankovitz. _A stronger bound for linear 3-LCC._ ECCC Report TR24-036 / FOCS 2024. \
\[12\] O. Alrabiah and V. Guruswami. _Near-tight bounds for 3-query locally correctable binary linear codes via rainbow cycles._ Proceedings of FOCS 2024 / SIAM Journal on Computing 2025.
