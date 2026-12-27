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
#let slin = $s_(upright("lin"))$
#let ind = $bold(1)$
#let calG = $cal(G)$
#let calH = $cal(H)$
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

*Abstract.* Relaxed locally decodable codes (RLDCs) and relaxed locally correctable codes (RLCCs) weaken standard LDCs and LCCs by allowing the decoder to output an abort symbol $bot$ on corrupted words while requiring that it rarely outputs an incorrect symbol. When the soundness error $s$ (the probability of outputting an incorrect non-$bot$ symbol) is sufficiently small, relaxation collapses: every RLDC (or RLCC) becomes an ordinary LDC (or LCC) with the same query complexity $q$. We establish three unconditional soundness-collapse theorems covering adaptive nonlinear decoders, quadratic-exponent collapse for nonlinear binary codes, and multiplicative imperfect completeness for linear codes:
(1) *Adaptive nonlinear RLDCs and RLCCs (Theorem 1):* For any (possibly nonlinear) code over an alphabet $Sigma$ of size $sigma = |Sigma| >= 2$ admitting an *adaptive* $(q, delta, c, s)$-RLDC (or RLCC) decoder with arbitrary completeness $c in (0, 1]$, we construct an adaptive $q$-query LDC (resp. LCC) achieving *strict plurality* whenever $s < (c sigma) \/ (sigma^q + sigma - 1)$ and *baseline ($1\/sigma$) distinguishing advantage* whenever $s < (c sigma (sigma - 1)) \/ (sigma^q + (sigma - 1)^2)$. This removes both nonadaptivity and perfect completeness ($c = 1$) from Cheng, Li, and Mao (`arXiv:2603.03717v3`, resolving Remark 3.3) while improving the threshold beyond $sigma^(-q)$.
(2) *Quadratic-exponent collapse for nonlinear binary RLDCs (Theorem 2 & Corollary 1):* For any (possibly *nonlinear*) binary nonadaptive $(q, delta, c, s)$-RLDC ($q >= 2$, $c in (0, 1]$), we obtain a *smooth average-case* nonadaptive binary $q$-LDC whenever $s < max(c^(3\/2) 2^(-q\/2), c^2 slin(q, 2))$, where $slin(2m, 2) = 2^(-m)$ and $slin(2m+1, 2) = 3 dot 2^(-(m+2))$. Via an explicit Katz–Trevisan greedy matching extraction and Fourier reduction to a Normal $q$-LDC (Alrabiah–Guruswami–Kothari–Manohar, STOC 2023), any binary nonadaptive $3$-RLDC with $c = 1$ and $s < 3\/8$ (covering the standard $s = 1\/3$ regime) obeys $n = tilde(Omega)(k^3)$, contrasting sharply with the $n = tilde(O)(k^2)$ large-alphabet $3$-RLDCs of Gur–Minzer–Weissenberg–Zheng (`arXiv:2512.12960`, STOC 2026).
(3) *Linear RLDCs and RLCCs over $FF_p$ with multiplicative imperfect completeness (Theorem 3):* Complementing Grigorescu–Kumar–Manohar–Mon (`arXiv:2511.02633v2`, STOC 2026)—who established $p^(-floor(q\/2))$ for $c = 1$ linear RLDCs/RLCCs (even adaptively) with an *additive* $-3(1-c)$ completeness loss—we prove that any nonadaptive linear $(q, delta, c, s)$-RLDC or RLCC over $FF_p$ with arbitrary $c in (0, 1]$ collapses to a linear, nonadaptive, perfect-completeness $q$-LDC or $q$-LCC whenever $s < c dot slin(q, p)$, where $slin(2m, p) = ((p^2 - 1)\/(2p - 1)) p^(-m)$ and $slin(2m+1, p) = (1 - p^(-2)) p^(-m)$. This replaces the additive loss by a *multiplicative* factor $c$ (remaining non-vacuous for all $c > 0$) and gains a factor $(p^2 - 1)\/(2p - 1) approx p\/2$ over $p^(-m)$ for even $q >= 4$ and $p >= 3$.

= Introduction, definitions, and main results

Locally decodable codes (LDCs) and locally correctable codes (LCCs) allow recovery of any message or codeword symbol by querying only a constant number $q$ of coordinates of a corrupted codeword, but suffer from steep blocklength lower bounds: for $q = 3$, the best known lower bound is $n = tilde(Omega)(k^3)$ by Alrabiah, Guruswami, Kothari, and Manohar (AGKM \[4\]), whereas the best constructions remain sub-exponential. To bypass these barriers, Ben-Sasson, Goldreich, Harsha, Sudan, and Vadhan \[6\] introduced *relaxed* LDCs (RLDCs), and Gur, Ramnarayan, and Rothblum \[7\] introduced *relaxed* LCCs (RLCCs), permitting the decoder to output an abort symbol $bot$ on corrupted words while requiring that it rarely outputs an incorrect symbol.

A central structural question is *when relaxation actually helps*: how small must the soundness error $s$ be before an RLDC or RLCC collapses to an ordinary LDC or LCC of the same query complexity $q$? Two recent breakthroughs established quantitative thresholds in complementary regimes:
- *Nonlinear codes at exponent $-q$:* Cheng, Li, and Mao \[1\] proved that every *nonadaptive*, *perfect-completeness* ($c = 1$) nonlinear $(q, delta, 1, s)$-RLDC or RLCC over an alphabet $Sigma$ collapses to a $q$-LDC or $q$-LCC whenever $s < |Sigma|^(-q)$, explicitly noting in Remark 3.3 that nonadaptivity is essential for their proof.
- *Linear codes at exponent $-floor(q\/2)$:* Grigorescu, Kumar, Manohar, and Mon \[2\] proved that every *linear* $(q, delta, 1, s)$-RLDC or RLCC over any finite field $FF_p$ collapses to a linear $q$-LDC or $q$-LCC whenever $s < p^(-floor(q\/2))$, even for *adaptive* decoders (\[2, Theorems 2, 4.1, and 5.2\]). For imperfect completeness $c < 1$, their Corollary 1.10 incurs an *additive* completeness penalty $s <= (1 - alpha) p^(-floor(q\/2)) - 3(1 - c)$, which becomes vacuous once $c <= 1 - 1/3 p^(-floor(q\/2))$.

Meanwhile, Gur, Minzer, Weissenberg, and Zheng \[3\] constructed $3$-query RLDCs of blocklength $n = tilde(O)(k^2)$ over *large constant alphabets*, beating the AGKM $tilde(Omega)(k^3)$ $3$-LDC barrier. This raises two natural questions: (a) can the nonlinear collapse of \[1\] be extended to *adaptive* decoders and arbitrary *imperfect completeness* $c in (0, 1]$? and (b) does the quadratic-exponent threshold $2^(-q\/2)$ hold for *nonlinear binary* codes, and in particular, can binary nonadaptive $3$-RLDCs with standard soundness $s = 1\/3$ beat the $tilde(Omega)(k^3)$ barrier? We answer (a) affirmatively, prove (b) affirmatively for nonlinear binary nonadaptive RLDCs (ruling out $o(k^3 \/ op("polylog") k)$ blocklength for $c = 1, s < 3\/8$), and give a clean multiplicative-completeness counterpart for linear codes over $FF_p$.

== Formal definitions

Let $Sigma$ be a finite alphabet of size $sigma := |Sigma| >= 2$, and let $C : Sigma^k -> Sigma^n$ ($k >= 1$) be a code. For $y, w in Sigma^n$, let $Delta(y, w) := |{j in [n] : y_j != w_j}|$ denote the Hamming distance.

An *adaptive $(q, delta, c, s)$-RLDC* decoder $D$ for $C$ is a randomized oracle algorithm such that, for each $i in [k]$, $D(i)$ samples randomness $r$ specifying a decision tree $T_r$ of depth at most $q$—with internal nodes labeled by coordinates in $[n]$, $sigma$-ary branching indexed by $Sigma$, and leaves labeled in $Sigma union {bot}$—satisfying:
1. *(Completeness)* For all $x in Sigma^k$ and $i in [k]$, $Pr_r [T_r (C(x)) = x_i] >= c$.
2. *(Relaxed soundness)* For all $x in Sigma^k$, $i in [k]$, and $y in Sigma^n$ with $Delta(y, C(x)) <= delta n$, $Pr_r [T_r (y) in.not {x_i, bot}] <= s$.

The decoder $D$ is *nonadaptive* if each $r$ specifies a query set $Q_r subset.eq [n]$ of size $|Q_r| <= q$ and a post-processing function $f_r : Sigma^(Q_r) -> Sigma union {bot}$. An *adaptive* (resp. *nonadaptive*) *$(q, delta, c, s)$-RLCC* for a code $C subset.eq Sigma^n$ is defined identically with target index $i in [n]$ and target symbol $c_i$ for every $c in C$.

== Summary of main results

Table 1 summarizes our three main theorems and their exact relationship to prior work \[1, 2, 3, 4\].

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (0.72in, 1.38in, 1.62in, 1.48in, 1.32in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.4pt,
  [*Result*], [*Setting*], [*Soundness threshold*], [*Output decoder*], [*Relation to prior work*],
  [Theorem 1 (Plurality)], [Adaptive nonlinear RLDC/RLCC, $c in (0, 1]$], [$s < (c sigma) \/ (sigma^q + sigma - 1)$], [Adaptive $q$-LDC/LCC, strict plurality gap $>= gamma_0 \/ 2$], [Removes nonadaptivity & $c = 1$ from \[1\] (Remark 3.3)],
  [Theorem 1 (Disting.)], [Adaptive nonlinear RLDC/RLCC, $c in (0, 1]$], [$s < (c sigma(sigma - 1)) \/ (sigma^q + (sigma - 1)^2)$], [Adaptive $q$-LDC/LCC, $Pr[x_i] >= 1\/sigma + eta_0 \/ 2$], [Nearly $sigma(sigma - 1) times$ gain over $sigma^(-q)$ in \[1\]],
  [Theorem 2 & Cor. 1], [Nonadaptive *nonlinear* binary RLDC, $c in (0, 1]$], [$s < max(c^(3\/2) 2^(-q\/2), c^2 slin(q, 2))$], [Smooth avg.-case $q$-LDC $->$ Normal $q$-LDC], [$3$-RLDC ($c = 1, s < 3\/8$): $n = tilde(Omega)(k^3)$ vs. \[3\]],
  [Theorem 3], [Nonadaptive linear RLDC/RLCC over $FF_p$, $c in (0, 1]$], [$s < c dot slin(q, p)$ (multiplicative in $c$)], [Linear nonadaptive $(q, delta', epsilon)$-LDC/LCC ($c = 1$)], [Mult. $c$ & $(p^2-1)\/(2p-1)$ even-$q$ gain over \[2\]],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Summary of soundness-collapse thresholds, output guarantees, and comparison with \[1, 2, 3, 4\]. Here $slin(2m, p) = ((p^2 - 1)\/(2p - 1)) p^(-m)$ and $slin(2m+1, p) = (1 - p^(-2)) p^(-m)$; at $p = 2$, $slin(2m, 2) = 2^(-m)$ and $slin(2m+1, 2) = 3 dot 2^(-(m+2))$.]
]
]

*Theorem 1 (Adaptive Nonlinear RLDCs & RLCCs with Arbitrary Completeness).* _Let $Sigma$ be a finite alphabet of size $sigma := |Sigma| >= 2$, and let $q >= 1$, $delta in (0, 1]$, $c in (0, 1]$, and $s in [0, 1)$. Set $M := sum_(d=0)^(q-1) sigma^d = (sigma^q - 1)\/(sigma - 1)$. Suppose $C : Sigma^k -> Sigma^n$ ($k >= 1$) admits an adaptive $(q, delta, c, s)$-RLDC decoder $D$._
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

*Theorem 2 (Quadratic-Exponent Collapse for Nonlinear Binary Nonadaptive RLDCs).* _Let $q >= 2$, $delta in (0, 1]$, $c in (0, 1]$, and $s in [0, 1)$. Define_
$ slin(2m, 2) := 2^(-m), quad slin(2m + 1, 2) := 3 dot 2^(-(m + 2)) quad (m >= 1). $
_Suppose $C : {0, 1}^k -> {0, 1}^n$ is any (possibly nonlinear) binary code admitting a nonadaptive $(q, delta, c, s)$-RLDC decoder such that_
$ s < max(c^(3\/2) 2^(-q\/2), thin c^2 slin(q, 2)), $
_and set $overline(Delta)_0 := max(c - (s dot 2^(q\/2))^(2\/3), thin c - sqrt(s \/ slin(q, 2))) > 0$. Then $C$ admits a smooth average-case nonadaptive $q$-query decoder $tilde(D)_("Bayes")$ querying every coordinate with probability strictly less than $q\/(delta n)$, such that for every $i in [k]$ and every adversarial corruption strategy $x |-> y(x)$ with $Delta(y(x), C(x)) <= delta' n$ ($delta' in (0, (overline(Delta)_0 \/ (4 q)) delta]$),_
$ Pr_(x ~ Unif({0, 1}^k), tilde(D)_("Bayes")) [tilde(D)_("Bayes")^(y(x)) (i) = x_i] >= (1 + overline(Delta)_0) / 2 - (q delta') / delta >= 1 / 2 + overline(Delta)_0 / 4. $

In Section 3.2 we give a completely self-contained Katz–Trevisan greedy matching extraction and Fourier expansion reducing any smooth average-case nonadaptive binary $q$-LDC to a *Normal $q$-LDC* satisfying every hypothesis of AGKM \[4, Definition 2.3 and Fact 2.4\]. Combining Theorem 2, Proposition 1, and AGKM \[4\] immediately yields our headline separation against \[3\]:

*Corollary 1 (Cubic Blocklength Lower Bound for Binary Nonadaptive $3$-RLDCs).* _Every (possibly nonlinear) binary nonadaptive $(3, delta, c, s)$-RLDC with $delta = Omega(1)$ and $s < max(c^(3\/2) 2^(-3\/2), 3 c^2 \/ 8)$—in particular, every binary nonadaptive $3$-RLDC with perfect completeness $c = 1$ and $s < 3\/8$ (covering the standard soundness regime $s = 1\/3$)—satisfies_
$ n = Omega(k^3 / op("polylog")(k)). $
_This contrasts sharply with the large-alphabet $n = tilde(O)(k^2)$ $3$-RLDCs of Gur, Minzer, Weissenberg, and Zheng \[3\] (STOC 2026), showing that either large alphabet size, adaptivity, or soundness $s >= 3\/8$ is necessary to break the cubic $3$-LDC barrier._

*Theorem 3 (Linear RLDCs & RLCCs over $FF_p$ with Multiplicative Imperfect Completeness).* _Let $FF_p$ be a finite field of prime-power order $p >= 2$, and let $q >= 2$, $delta in (0, 1]$, $c in (0, 1]$, and $s in [0, 1)$. Define_
$ slin(q, p) := cases(
  (p^2 - 1) / (2p - 1) p^(-m) & "if" q = 2m "is even",
  (1 - p^(-2)) p^(-m) & "if" q = 2m + 1 "is odd".
) $
_(Notice that at $p = 2$, $slin(2m, 2) = 2^(-m)$ and $slin(2m+1, 2) = 3 dot 2^(-(m+2))$, matching Theorem 2 identically.) Suppose $C : FF_p^k -> FF_p^n$ ($C(x) = G x$) is a linear code admitting a nonadaptive $(q, delta, c, s)$-RLDC decoder (with arbitrary, possibly nonlinear post-processing) such that $s < c dot slin(q, p)$, and set $alpha := c - s \/ slin(q, p) > 0$. Then for every $epsilon in (0, 1)$, setting $delta' := (alpha epsilon \/ q) delta$, $C$ admits a linear, nonadaptive, perfect-completeness $q$-query decoder $tilde(D)_("lin")$ such that for all $x in FF_p^k$, $i in [k]$, and $y in FF_p^n$ with $Delta(y, G x) <= delta' n$,_
$ Pr[tilde(D)_("lin")^y (i) != x_i] < epsilon, quad "and" quad Pr[tilde(D)_("lin")^(G x) (i) = x_i] = 1. $
_The identical statement holds for any linear $(q, delta, c, s)$-RLCC $C subset.eq FF_p^n$, yielding a linear, nonadaptive, perfect-completeness $q$-LCC._

*Exact positioning relative to Grigorescu–Kumar–Manohar–Mon \[2\].* Grigorescu, Kumar, Manohar, and Mon (\[2\], STOC 2026, Theorems 2, 4.1, and 5.2) already proved the quadratic-exponent threshold $s < p^(-floor(q\/2))$ for linear $q$-RLDCs and $q$-RLCCs over any finite field $FF_p$ at perfect completeness $c = 1$, even for *adaptive* decoders. For odd $q = 2m + 1$ at $c = 1$, our threshold $(1 - p^(-2)) p^(-m)$ is strictly below \[2\]'s $p^(-m)$, and for even $q$ at $p = 2, c = 1$ both equal $2^(-m)$ (with \[2\] also allowing adaptivity). The genuine advances of Theorem 3 over \[2\] are twofold:
1. *Multiplicative imperfect completeness:* Theorem 3 requires only $s < c dot slin(q, p)$ for *arbitrary* $c in (0, 1]$, remaining non-vacuous for every $c > 0$, whereas \[2, Corollary 1.10\] incurs an *additive* completeness loss $s <= (1 - alpha) p^(-floor(q\/2)) - 3(1 - c)$ that becomes vacuous as soon as $c <= 1 - 1/3 p^(-floor(q\/2))$.
2. *Larger-field even-$q$ gain:* For every even $q >= 4$ and $p >= 3$, $slin(2m, p) = ((p^2 - 1)\/(2p - 1)) p^(-m)$ improves \[2\]'s $p^(-m)$ by a factor $(p^2 - 1)\/(2p - 1) approx p\/2$.

= Adaptive nonlinear collapse: Proof of Theorem 1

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

= Quadratic-exponent collapse for nonlinear binary RLDCs: Proof of Theorem 2 and Corollary 1

== Proof of Theorem 2

Fix $i in [k]$. Define the heavy-coordinate set
$ H_i := {j in [n] : Pr_r [j in Q_r] >= q / (delta n)}, quad L_i := [n] without H_i. $
If $delta n < 1$, then $q \/ (delta n) > q >= 1$, so $H_i = emptyset$ and $|H_i| = 0 <= delta n$; if $delta n >= 1$, Markov's inequality on $sum_(j=1)^n Pr_r [j in Q_r] = EE_r [|Q_r|] <= q$ again gives $|H_i| <= floor(delta n)$. Thus $|H_i| <= floor(delta n)$ and $Pr_r [j in Q_r] < q \/ (delta n)$ for every $j in L_i$ in all cases.

For each randomness $r$, split $Q_r$ into its heavy and light parts:
$ A_r := Q_r inter H_i, quad d_r := |A_r|, quad B_r := Q_r inter L_i, quad b_r := |B_r|, $
so $d_r + b_r = |Q_r| <= q$. For each $u in {0, 1}^(B_r)$ and $b in {0, 1}$, define:
- $w_r (u, b) := Pr_(x ~ Unif({0, 1}^k)) [C(x)|_(B_r) = u "and" x_i = b] = 1/2 P_(r, b) (u)$, where $P_(r, b)$ is the law of $C(x)|_(B_r)$ conditioned on $x_i = b$;
- $p_r (u, b) := Pr_(x ~ Unif({0, 1}^k)) [C(x)|_(B_r) = u, thin x_i = b, thin f_r (C(x)|_(Q_r)) = b]$;
- $I_r (u, b) := ind[exists w in {0, 1}^(A_r) : f_r (u, w) = b] in {0, 1}$ (where we write $f_r (u, w)$ for $f_r$ evaluated on $u$ on $B_r$ and $w$ on $A_r$).

Clearly $0 <= p_r (u, b) <= w_r (u, b) I_r (u, b) <= w_r (u, b)$ for all $u, b$. Let
$ overline(c)_r := Pr_x [f_r (C(x)|_(Q_r)) = x_i] = sum_u (p_r (u, 0) + p_r (u, 1)), $
$ Delta_r := d_TV (P_(r, 0), P_(r, 1)) = 1 / 2 sum_u |P_(r, 0)(u) - P_(r, 1)(u)| = sum_u |w_r (u, 0) - w_r (u, 1)|, $
and set $overline(Delta) := EE_r [Delta_r]$ and $t_r := max(0, overline(c)_r - Delta_r) in [0, 1]$. By completeness, $EE_r [overline(c)_r] >= c$.

We evaluate two corruption distributions supported entirely on $H_i$ (hence always at Hamming distance at most $|H_i| <= delta n$ from $C(x)$).

*Distribution 1 (uniform replacement on $H_i$).* Sample $z ~ Unif({0, 1}^(H_i))$ and form $y_z := C(x)|_(L_i) union z$. For every $u in {0, 1}^(B_r)$ and $b in {0, 1}$, if $I_r (u, 1 - b) = 1$ then at least one $w in {0, 1}^(A_r)$ satisfies $f_r (u, w) = 1 - b$, so $Pr_z [f_r (u, z|_(A_r)) = 1 - b] >= 2^(-d_r) I_r (u, 1 - b)$ (which holds trivially when $I_r (u, 1 - b) = 0$ and also when $d_r = 0$). Now observe the exact pointwise identity: since $I_r (u, 0), I_r (u, 1) in {0, 1}$, we have $|I_r (u, 1) - I_r (u, 0)| <= 1$, and therefore
$ (w_r (u, 0) I_r (u, 1) + w_r (u, 1) I_r (u, 0)) &- (w_r (u, 1) I_r (u, 1) + w_r (u, 0) I_r (u, 0)) \
  &= (w_r (u, 0) - w_r (u, 1))(I_r (u, 1) - I_r (u, 0)) >= -|w_r (u, 0) - w_r (u, 1)|. $
Using $w_r (u, b) I_r (u, b) >= p_r (u, b)$ for $b in {0, 1}$, this gives directly
$ w_r (u, 0) I_r (u, 1) + w_r (u, 1) I_r (u, 0) >= p_r (u, 0) + p_r (u, 1) - |w_r (u, 0) - w_r (u, 1)|. $
Summing over $u in {0, 1}^(B_r)$ and multiplying by $2^(-d_r)$ yields
$ Pr_(x, z) [f_r (y_z|_(Q_r)) = 1 - x_i] >= 2^(-d_r) sum_u (w_r (u, 0) I_r (u, 1) + w_r (u, 1) I_r (u, 0)) >= 2^(-d_r) (overline(c)_r - Delta_r). $
Since the left-hand side is nonnegative, we obtain
$ "Dist"_1 (r) := Pr_(x, z) [f_r (y_z|_(Q_r)) = 1 - x_i] >= t_r dot 2^(-d_r). $

*Distribution 2 (opposite-message codeword splice on $H_i$).* Given $x ~ Unif({0, 1}^k)$, sample $x' ~ Unif({x' in {0, 1}^k : x'_i = 1 - x_i})$ independently and form $y_(x') := C(x)|_(L_i) union C(x')|_(H_i)$. Whenever $C(x)|_(B_r) = C(x')|_(B_r) = u$, we have $y_(x')|_(Q_r) = C(x')|_(Q_r)$, and the probability over $x'$ that $C(x')|_(B_r) = u$ and $f_r (C(x')|_(Q_r)) = 1 - x_i$ is precisely $2 p_r (u, 1 - x_i)$ (since $x'$ ranges uniformly over $2^(k-1)$ messages). Averaging over $x$ yields
$ "Dist"_2 (r) := Pr_(x, x') [f_r (y_(x')|_(Q_r)) = 1 - x_i] >= 2 sum_u (w_r (u, 0) p_r (u, 1) + w_r (u, 1) p_r (u, 0)). $
For each $u in {0, 1}^(B_r)$, set $t(u) := max(0, p_r (u, 0) + p_r (u, 1) - |w_r (u, 0) - w_r (u, 1)|)$. We claim that
$ t(u)^2 <= 2 (w_r (u, 0) p_r (u, 1) + w_r (u, 1) p_r (u, 0)). $
Indeed, assume without loss of generality that $w_r (u, 0) >= w_r (u, 1)$ (the reverse case is symmetric), and suppose $t(u) > 0$. Then $t(u) = (p_r (u, 0) - w_r (u, 0)) + p_r (u, 1) + w_r (u, 1) <= 2 w_r (u, 1)$ (using $p_r (u, b) <= w_r (u, b)$), and simultaneously $t(u) = p_r (u, 0) + p_r (u, 1) - (w_r (u, 0) - w_r (u, 1)) <= p_r (u, 0) + p_r (u, 1)$. Multiplying these two bounds and using $w_r (u, 1) <= w_r (u, 0)$ gives
$ t(u)^2 &<= 2 w_r (u, 1)(p_r (u, 0) + p_r (u, 1)) = 2 w_r (u, 1) p_r (u, 0) + 2 w_r (u, 1) p_r (u, 1) \
  &<= 2 (w_r (u, 1) p_r (u, 0) + w_r (u, 0) p_r (u, 1)). $
Since $sum_u t(u) >= max(0, sum_u (p_r (u, 0) + p_r (u, 1) - |w_r (u, 0) - w_r (u, 1)|)) = t_r$, Cauchy–Schwarz over $|\{0, 1\}^(B_r)| = 2^(b_r) <= 2^(q - d_r)$ yields
$ t_r^2 <= (sum_u t(u))^2 <= 2^(b_r) sum_u t(u)^2 <= 2^(q - d_r) dot 2 sum_u (w_r (u, 0) p_r (u, 1) + w_r (u, 1) p_r (u, 0)) <= 2^(q - d_r) dot "Dist"_2 (r), $
whence $"Dist"_2 (r) >= t_r^2 dot 2^(-(q - d_r))$.

*Combining both distributions.* By relaxed soundness, both $EE_r ["Dist"_1 (r)] <= s$ and $EE_r ["Dist"_2 (r)] <= s$.
1. *AM-GM / Cauchy–Schwarz bound:* By Cauchy–Schwarz and Jensen's inequality on the convex nondecreasing map $v |-> max(0, v)^(3\/2)$,
   $ s >= sqrt(EE_r ["Dist"_1 (r)] dot EE_r ["Dist"_2 (r)]) >= sqrt(EE_r [t_r 2^(-d_r)] dot EE_r [t_r^2 2^(-(q - d_r))]) >= EE_r [t_r^(3\/2) 2^(-q\/2)] >= 2^(-q\/2) max(0, c - overline(Delta))^(3\/2), $
   which rearranges to $overline(Delta) >= c - (s dot 2^(q\/2))^(2\/3)$.
2. *Quadratic bound matching $slin(q, 2)$:* Since $t_r in [0, 1]$, we have $t_r >= t_r^2$. Averaging both distributions with weight $1\/2$ gives
   $ s >= 1 / 2 EE_r ["Dist"_1 (r) + "Dist"_2 (r)] >= EE_r [t_r^2 dot 1 / 2 (2^(-d_r) + 2^(-(q - d_r)))]. $
   For every integer $d in {0, dots, q}$, the function $1/2 (2^(-d) + 2^(-(q - d)))$ is minimized at $d = floor(q\/2)$ and $d = ceil(q\/2)$, where its value is $2^(-m) = slin(2m, 2)$ if $q = 2m$ is even and $1/2 (2^(-m) + 2^(-(m+1))) = 3 dot 2^(-(m+2)) = slin(2m+1, 2)$ if $q = 2m + 1$ is odd. Applying Jensen's inequality to $v |-> max(0, v)^2$ yields $s >= slin(q, 2) max(0, c - overline(Delta))^2$, i.e., $overline(Delta) >= c - sqrt(s \/ slin(q, 2))$.

Combining (1) and (2) gives $overline(Delta) >= overline(Delta)_0 > 0$.

*Smooth average-case decoder.* Define $tilde(D)_("Bayes")^y (i)$ as follows: sample $r$ according to the RLDC decoder, query $B_r subset.eq L_i$ (at most $q$ nonadaptive queries), and output $0$ if $P_(r, 0)(y|_(B_r)) >= P_(r, 1)(y|_(B_r))$ and $1$ otherwise. On the uncorrupted codeword $y = C(x)$, the Bayes-optimal success probability for a fixed $r$ is $(1 + Delta_r)\/2$, so averaging over $r$ gives $Pr_(x, r)[tilde(D)_("Bayes")^(C(x))(i) = x_i] = (1 + overline(Delta))\/2 >= (1 + overline(Delta)_0)\/2$. For any adversarial corruption $x |-> y(x)$ with $Delta(y(x), C(x)) <= delta' n$ (note: if $delta n < 1$ then $delta' n < 1$ and $y(x) = C(x)$ with zero loss), letting $E(x) := supp(y(x) - C(x))$, every $x$ satisfies
$ Pr_r [B_r inter E(x) != emptyset] <= sum_(j in E(x) inter L_i) Pr_r [j in Q_r] <= |E(x)| dot q / (delta n) <= (q delta') / delta, $
with strict inequality whenever $|E(x)| >= 1$. Subtracting this failure probability from $(1 + overline(Delta)_0)\/2$ yields the stated guarantee. #h(1fr) $square$

== Reduction to a Normal LDC (Katz–Trevisan matching + Fourier) and Corollary 1

To connect Theorem 2 to $q$-LDC blocklength lower bounds—in particular AGKM \[4\] for $q = 3$—we recall the exact Normal LDC definition of AGKM (\[4, Definition 2.3 and Fact 2.4\]) and verify every hypothesis explicitly. Switching to $plus.minus 1$ notation via $b |-> (-1)^b$, a map $tilde(C) : {-1, 1}^k -> {-1, 1}^(n')$ is a *$(q, delta_("norm"), epsilon_("norm"))$-Normal LDC* if for every $i in [k]$ there exists a $q$-uniform hypergraph $calH_i$ on $[n']$ that is a *matching* (pairwise disjoint edges of size *exactly* $q$) of size $|calH_i| >= delta_("norm") n'$ such that for every $e in calH_i$,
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

*Proof of Corollary 1.* Under the hypotheses of Corollary 1, $q = 3$, $delta = Omega(1)$, and $s < max(c^(3\/2) 2^(-3\/2), 3 c^2 \/ 8)$ give $overline(Delta)_0 = Omega(1)$ in Theorem 2. Applying Proposition 1 yields a $(3, delta_("norm"), epsilon_("norm"))$-Normal LDC $tilde(C) : {-1, 1}^k -> {-1, 1}^(4n)$ with $delta_("norm"), epsilon_("norm") = Omega(1)$. By AGKM \[4, Theorem 1.1 and Fact 2.4\] (STOC 2023), $4 n = Omega(k^3 \/ op("polylog")(k))$, hence $n = Omega(k^3 \/ op("polylog")(k))$. #h(1fr) $square$

= Linear RLDCs and RLCCs over $FF_p$: Proof of Theorem 3

We begin with the exact rational optimization lemma governing the trade-off between our two corruption distributions.

*Lemma 1 (Exact Minimax Trade-Off).* _For every prime power $p >= 2$ and every integer $q >= 1$, set $lambda^* := p \/ (2p - 1)$ if $q = 2m$ is even and $lambda^* := 1\/p$ if $q = 2m + 1$ is odd. Then for every integer $d in {0, 1, dots, q}$,_
$ F_d (lambda^*) := lambda^* (p - 1) p^(-d) + (1 - lambda^*) p^(-(q - d)) >= slin(q, p), $
_with equality at $d = floor(q\/2)$ and $d = floor(q\/2) + 1$. Moreover, $slin(q, p) >= sqrt(p - 1) dot p^(-q\/2)$._

*Proof.* Define $g(t) := p^(1 - t) + p^t$ for $t in bb(Z)$. Since $g(1 - t) = g(t)$ and for every integer $t >= 1$, $g(t + 1) - g(t) = (p - 1)(p^t - p^(-t)) >= 0$, we have $min_(t in bb(Z)) g(t) = g(0) = g(1) = p + 1$.
- If $q = 2m$ is even, then $1 - lambda^* = (p - 1)\/(2p - 1)$, so
  $ F_d (p / (2p - 1)) = (p - 1) / (2p - 1) p^(-m) (p^(m + 1 - d) + p^(d - m)) = (p - 1) / (2p - 1) p^(-m) g(d - m) >= (p^2 - 1) / (2p - 1) p^(-m) = slin(2m, p). $
- If $q = 2m + 1$ is odd, then $1 - lambda^* = (p - 1)\/p$, so
  $ F_d (1 / p) = (p - 1) / p p^(-(m + 1)) (p^(m + 1 - d) + p^(d - m)) = (p - 1) / p p^(-(m + 1)) g(d - m) >= (p^2 - 1) / p^2 p^(-m) = slin(2m + 1, p). $
Equality holds at $d - m in {0, 1}$, i.e., $d in {m, m + 1}$. Finally, for all $p >= 2$,
$ (p^2 - 1)^2 - (p - 1)(2p - 1)^2 = (p - 1)(p - 2)(p^2 - p + 1) >= 0, $
$ (p^2 - 1)^2 - p^3 (p - 1) = (p - 1)(p^2 - p - 1) > 0, $
giving $slin(q, p)^2 >= (p - 1) p^(-q)$, i.e., $slin(q, p) >= sqrt(p - 1) dot p^(-q\/2)$ in both parities. #h(1fr) $square$

*Proof of Theorem 3.* Fix $i in [k]$, and let $G in FF_p^(n times k)$ be the generator matrix of $C$. Define the heavy-coordinate set with non-strict threshold:
$ H_i := {j in [n] : Pr_r [j in Q_r] >= q / (delta n)}, quad L_i := [n] without H_i. $
As in Theorem 2, $|H_i| <= floor(delta n)$ (including $H_i = emptyset$ when $delta n < 1$) and $Pr_r [j in Q_r] < q \/ (delta n)$ strictly for every $j in L_i$. For each $r$, set $A_r := Q_r inter H_i$ ($d_r := |A_r|$) and $B_r := Q_r inter L_i$ ($b_r := |B_r|$), so $d_r + b_r = |Q_r| <= q$. Let $G_(B_r)$ denote the submatrix of $G$ with rows indexed by $B_r$, and define the good event
$ calG := {r : e_i in op("rowspan")(G_(B_r))}, quad alpha_0 := Pr_r [r in calG]. $
Let $overline(c)_r := Pr_(x ~ Unif(FF_p^k)) [f_r ((G x)|_(Q_r)) = x_i]$; by completeness, $EE_r [overline(c)_r] >= c$.

Fix any $r in.not calG$, so $e_i in.not op("rowspan")(G_(B_r))$. We evaluate two corruption distributions supported on $H_i$ (always within Hamming distance $|H_i| <= delta n$ of $G x$):

1. *Distribution 1 ($z ~ Unif(FF_p^(H_i))$, $y_z := (G x)|_(L_i) union z$):* Condition on any $u in Im(G_(B_r))$ and let $K(u) := {x in FF_p^k : G_(B_r) x = u}$. Because $e_i in.not op("rowspan")(G_(B_r))$, the coordinate $x_i$ is uniformly distributed on $FF_p$ for $x ~ Unif(K(u))$, partitioning $K(u)$ into equal-sized affine subspaces $K_b (u) := {x in K(u) : x_i = b}$ ($b in FF_p$). For each $b in FF_p$, the linear map $x |-> G_(A_r) x$ maps $K_b (u)$ onto a nonempty affine subspace $W_r^((b))(u) subset.eq FF_p^(A_r)$ with uniform fiber sizes (valid even at $d_r = 0$, where $|W_r^((b))(u)| = 1$). Setting $N_r (u, b) := |{w in FF_p^(A_r) : f_r (u, w) = b}|$, we obtain
   $ c_r (u, b) := Pr_(x ~ Unif(K_b (u))) [f_r (u, G_(A_r) x) = b] = (|{w in W_r^((b))(u) : f_r (u, w) = b}|) / (|W_r^((b))(u)|) <= N_r (u, b). $
   Therefore,
   $ Pr_(x ~ Unif(K(u)), z) [f_r (u, z|_(A_r)) in.not {x_i, bot}] = 1 / p sum_(a in FF_p) sum_(b != a) (N_r (u, b)) / p^(d_r) = (p - 1) / (p dot p^(d_r)) sum_(b in FF_p) N_r (u, b) >= (p - 1) p^(-d_r) dot 1 / p sum_(b in FF_p) c_r (u, b). $
   Averaging over $u = G_(B_r) x$ ($x ~ Unif(FF_p^k)$) gives $Pr_(x, z)[f_r (y_z|_(Q_r)) in.not {x_i, bot}] >= (p - 1) p^(-d_r) overline(c)_r$.

2. *Distribution 2 ($v ~ Unif({v in FF_p^k : v_i != 0})$, $y_v := (G x)|_(L_i) union (G(x + v))|_(H_i)$):* Let $E_r := {v : G_(B_r) v = 0}$. Since $e_i in.not op("rowspan")(G_(B_r))$, the linear form $v_i$ is independent of $G_(B_r) v$ for uniform $v in FF_p^k$, so $Pr_v [E_r | v_i != 0] = p^(-rank(G_(B_r))) >= p^(-b_r) >= p^(-(q - d_r))$. Conditioned on any $v in E_r$ with $v_i != 0$, we have $y_v|_(Q_r) = (G(x + v))|_(Q_r)$ and $(x + v)_i = x_i + v_i != x_i$. Since $x' := x + v ~ Unif(FF_p^k)$ for $x ~ Unif(FF_p^k)$,
   $ Pr_x [f_r (y_v|_(Q_r)) in.not {x_i, bot}] >= Pr_(x') [f_r ((G x')|_(Q_r)) = x'_i] = overline(c)_r, $
   whence $Pr_(x, v)[f_r (y_v|_(Q_r)) in.not {x_i, bot}] >= p^(-(q - d_r)) overline(c)_r$.

By relaxed soundness, both expected wrong-output probabilities are at most $s$. Taking the $lambda^*$-convex combination and applying Lemma 1 yields
$ s >= EE_r [ind[r in.not calG] dot overline(c)_r dot F_(d_r) (lambda^*)] >= slin(q, p) dot EE_r [overline(c)_r - ind[r in calG]] >= slin(q, p) (c - alpha_0), $
where we used $overline(c)_r ind[r in calG] <= ind[r in calG]$. Rearranging gives $alpha_0 >= c - s \/ slin(q, p) = alpha > 0$.

*Linear nonadaptive decoder.* Define $tilde(D)_("lin")^y (i)$ as follows: sample $r$ conditioned on $r in calG$ (well-defined since $alpha_0 >= alpha > 0$), query $B_r subset.eq L_i$ (at most $q$ coordinates), and output $chevron.l w_r, y|_(B_r) chevron.r$, where $w_r in FF_p^(B_r)$ is a fixed vector satisfying $w_r^T G_(B_r) = e_i^T$. On $y = G x$, $tilde(D)_("lin")^(G x)(i) = x_i$ with probability $1$. For any $y in FF_p^n$ with $Delta(y, G x) <= delta' n$ and $E := {j in [n] : y_j != (G x)_j}$: if $|E| = 0$ then the error probability is $0 < epsilon$; if $|E| >= 1$, then using the strict bound $Pr_r [j in Q_r] < q \/ (delta n)$ on $L_i$ gives
$ Pr_(r | r in calG) [B_r inter E != emptyset] <= 1 / alpha_0 sum_(j in E inter L_i) Pr_r [j in Q_r] < (|E| / alpha) dot q / (delta n) <= (q delta') / (alpha delta) = epsilon. $

*Linear RLCCs.* Let $C subset.eq FF_p^n$ be a linear $(q, delta, c, s)$-RLCC with generator matrix $G in FF_p^(n times k)$ of full column rank $k$, and fix a target coordinate $i in [n]$ with $i$-th row $g_i^T$ of $G$. If $g_i = 0$, then $c_i equiv 0$ for all $c in C$ and a $0$-query linear decoder outputs $0$ with probability $1$. If $g_i != 0$, choose an invertible $k times k$ matrix $T in op("GL")_k (FF_p)$ with $g_i^T T = e_1^T$; reparameterizing $C$ by $G' := G T$ identifies $c_i = (G' x')_i = x'_1$, reducing local correction of coordinate $i$ to local decoding of $x'_1$ above. #h(1fr) $square$

= Independent computational verification

All exact rational identities, minimax optimizations, and finite-instance stress tests are verified by the standalone script `verify_rldc_collapse.py` (using exact `fractions.Fraction` arithmetic, exiting with code `0`):
- *Theorem 1:* Verified exact rational identities for $gamma_0$, $eta_0$, factor-of-$2$ vs. factor-of-$1$ TV coupling loss, and the $delta n < 1$ edge case across $80$ parameter tuples $(sigma, q, c) in {2, 3, 4, 5} times {1, dots, 5} times {1, 3\/4, 1\/2, 1\/5}$; stress-tested $60$ finite adaptive decision-tree RLDC instances over binary and ternary alphabets ($q in {2, 3}$, explicitly exercising depth-$0$ empty-path trees $P_r (c^*) = emptyset$) with exact worst-case soundness $s$ and $0$ failures.
- *Theorem 2 & Proposition 1:* Verified the direct Distribution 1 inequality $w_0 I_1 + w_1 I_0 >= p_0 + p_1 - |w_0 - w_1|$ and Distribution 2 inequality $t(u)^2 <= 2(w_0 p_1 + w_1 p_0)$ across 5,929 exact rational grid points (and verified the counterexample showing why the naive indirect bound fails pointwise); stress-tested $120$ random nonlinear binary codes ($q in {2, 3, 4}$) with imperfect completeness; verified the full Katz–Trevisan greedy matching extraction, Fourier expansion, sign alignment, and dummy-$+1$ padding pipeline end-to-end on a concrete binary $3$-LDC instance.
- *Theorem 3:* Verified $F_d (lambda^*) >= slin(q, p)$, exact optimality of $lambda^*$, $slin(q, p) >= sqrt(p - 1) p^(-q\/2)$, and exact agreement with Theorem 2 at $p = 2$ in exact `Fraction` arithmetic across all $114$ pairs $(p, q) in {2, 3, 5, 7, 11, 17} times {1, dots, 19}$ and all $0 <= d <= q$; stress-tested $110$ random linear codes over $FF_2$ and $FF_3$ ($q in {2, 3, 4}$) with arbitrary nonlinear imperfect-completeness post-processing.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] K. Cheng, X. Li, and S. Mao. _When relaxation does not help: RLDCs with small soundness yield LDCs._ Preprint, March–September 2026 (`arXiv:2603.03717v3`). \
\[2\] E. Grigorescu, V. M. Kumar, P. Manohar, and G. Mon. _Relaxed vs. full local decodability with few queries: Equivalence and separations for linear codes._ Proceedings of STOC 2026 (`arXiv:2511.02633v2`). \
\[3\] T. Gur, D. Minzer, O. Weissenberg, and K. Zheng. _Quadratic-length 3-query relaxed locally decodable codes._ Proceedings of STOC 2026 (`arXiv:2512.12960`). \
\[4\] O. Alrabiah, V. Guruswami, P. K. Kothari, and P. Manohar. _A near-cubic lower bound for 3-query locally decodable codes from semirandom CSP refutation._ Proceedings of STOC 2023 (`arXiv:2308.15403`). \
\[5\] J. Katz and L. Trevisan. _On the efficiency of local decoding procedures for error-correcting codes._ Proceedings of STOC 2000, pp. 80–86. \
\[6\] E. Ben-Sasson, O. Goldreich, P. Harsha, M. Sudan, and S. Vadhan. _Robust PCPs of proximity, shorter PCPs, and applications to coding._ SIAM Journal on Computing 36(4), 2006, pp. 889–974. \
\[7\] T. Gur, G. Ramnarayan, and R. D. Rothblum. _Relaxed locally correctable codes._ Theory of Computing 16(1), 2020, pp. 1–68.
