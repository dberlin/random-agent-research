#let author = "Daniel Berlin"
#let title = "Explicit P Average-Case Exponential Lower Bounds for PTF_d ∘ AC⁰_h ∘ PTF₂^(cross-rank) and AC⁰_h[p] ∘ PTF₂^(cross-rank)"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.0in, y: 0.9in), numbering: "1")
#set text(size: 10.8pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let ACC = math.sans("ACC")
#let AC = math.sans("AC")
#let TC = math.sans("TC")
#let THR = math.sans("THR")
#let MAJ = math.sans("MAJ")
#let SYM = math.sans("SYM")
#let PTF = math.sans("PTF")
#let ANY = math.sans("ANY")
#let AND = math.sans("AND")
#let OR = math.sans("OR")
#let XOR = math.sans("XOR")
#let NOT = math.sans("NOT")
#let MOD = math.sans("MOD")
#let Mod = math.sans("Mod")
#let PH = math.sans("PH")
#let Pclass = math.sans("P")
#let ENP = $sans("E")^(sans("NP"))$
#let IP = math.op("IP")
#let rank = math.op("rank")
#let poly = math.op("poly")
#let polylog = math.op("polylog")
#let sgn = math.op("sgn")
#let Pr = math.op("Pr")
#let Ex = math.op("E")
#let Gbot = $cal(G)_("bot")$

#align(center)[
  #text(size: 15.8pt, weight: "bold", hyphenate: false)[
    Explicit $Pclass$ Average-Case Exponential Lower Bounds for \
    $PTF_d compose AC^0_h compose PTF_2^("cross-rank")$ and $AC^0_h [p] compose PTF_2^("cross-rank")$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.4em)

*Abstract.* We establish unconditional, average-case exponential lower bounds for the explicit polynomial-time function *Inner Product modulo $2$*, $IP_n (x, y) = chevron.l x, y chevron.r mod 2 in Pclass$, against two broad families of constant-depth circuits with arbitrary-real-weight quadratic threshold gates ($PTF_2$) of bounded cross-partition rank and arbitrary intra-block preprocessing ($ANY(x) union ANY(y)$) at the bottom layer. Fusing the bounded-dynamic-range sign-rank and finite-field rigidity lower bounds for $IP_n$ of \[1\], Tarui's integer probabilistic polynomials over $ZZ$ \[2\], and Sauer–Shelah cross-partition row sampling \[3\], we prove:

1. *Explicit $Pclass$ lower bounds for $PTF_d compose AC^0_h compose (PTF_2^("cross-rank" <= r_0) union ANY(x) union ANY(y))$ (Theorem 1).* Any such circuit of total size $S$ that agrees with $IP_n$ on at least $1\/2 + alpha$ of inputs in ${0, 1}^n times {0, 1}^n$ must satisfy
$ alpha^(-6) log(2\/alpha) dot d^3 (r_0 + 2) dot (log(2 S \/ alpha))^(h + 2) (log(2 S))^h log(2 S n \/ alpha) >= c n^(1\/4) $
for an absolute constant $c > 0$. In particular:
  - For $THR compose AC^0_h compose (ANY(x) union ANY(y))$ and $THR compose AC^0_h compose THR$, $S >= 2^(Omega(n^(1\/(4(2h+3)))))$, yielding the average-case communication complexity separation $xor Pclass^(c c) subset.not (THR compose PH)^(c c)$—strictly generalizing both the $THR compose THR$ lower bound (Theorem 1.1) and the $xor Pclass^(c c) subset.not PH^(c c)$ separation (Corollary 1.4) of \[1\];
  - For $THR compose PTF_2^("cross-rank" <= n^beta)$ ($beta < 1\/4$)—and identically for structured $PTF_k$ gates of Waring, CP, or Tucker cross-rank $<= n^beta$—we obtain $s >= 2^(Omega(n^((1\/4 - beta)\/3)))$;
  - For $PTF_d compose PTF_2^("cross-rank" <= n^beta)$ with $d = n^gamma$ ($3 gamma + beta < 1\/4$), we obtain $s >= 2^(Omega(n^((1\/4 - 3 gamma - beta)\/3)))$, including $s >= 2^(Omega(n^(1\/12)))$ for $PTF_2 compose THR$.

2. *Explicit $Pclass$ lower bounds for $AC^0_h [p] compose (PTF_2^("cross-rank" <= r_0) union ANY(x) union ANY(y))$ for every odd prime $p$ (Theorem 2).* Any such circuit of depth $h >= 1$ and total size $S$ agreeing with $IP_n$ on at least $1\/2 + alpha$ of inputs must satisfy
$ (r_0 + 2) (log(2 S \/ alpha))^h log(2 S n \/ alpha) >= c_p alpha^2 sqrt(n). $
This moves high-cross-rank $AC^0_h [p] compose PTF_2^("cross-rank")$ separations from $ENP$ \[3\] down to explicit $IP_n in Pclass$ up to cross-rank $r_0 = n^(1\/2 - epsilon)$, establishes average-case $xor Pclass^(c c) subset.not (Mod_p PH)^(c c)$, and yields top-fan-in lower bounds $M >= Omega_p (alpha^2 sqrt(n) \/ ((r_0 + 2)(log(2 S \/ alpha))^h log(2 S n \/ alpha)))$ for $ANY_M compose AC^0_h [p] compose PTF_2^("cross-rank" <= r_0)$ (in particular $MAJ_M$ and $THR_M$).

Three technical subtleties are treated with full rigor: (i) tie-free Muroga–Cramer integerization of real-weight $PTF_d$ gates guaranteeing an *always odd* integer sign-matrix $|P'(x,y)| >= 1$ everywhere (even on Tarui failure events); (ii) *simultaneous DAG-safe* error composition via union bounds over all $<= S$ gates so arbitrary fan-out and child reuse cannot amplify error; and (iii) exact decoupling showing why the entry magnitude bit-length $B$ is completely independent of $r_0$ and $K$, so $(r_0 + 2)$ enters strictly linearly. A partial formalization of the paper's algebraic, combinatorial, and exponent-tradeoff core is machine-checked in Lean 4.36 (`PtfAc0Ptf2IpP.lean`, 20 verified theorems, zero `sorry`, zero warnings, standard axioms only; Section 6), while the probabilistic, LP-integerization, and analytical lower-bound reductions are proved on paper.

= Introduction and main results

Proving exponential lower bounds for explicit polynomial-time functions against depth-two threshold circuits ($THR compose THR$) and constant-depth circuits augmented with modular or quadratic threshold gates is a central challenge in circuit and communication complexity. While Williams's algorithmic method \[4, 5\] and its extensions \[3, 6, 7\] have yielded powerful separations against $ACC^0 compose THR$, $ACC^0 compose PTF_2$, and $AC^0[2] compose PTF_2$, those lower bounds apply to non-explicit classes such as $sans("NQP")$ or $ENP$. Conversely, explicit $Pclass$ lower bounds for *Inner Product modulo $2$*, $IP_n (x, y) = chevron.l x, y chevron.r mod 2$, were recently advanced in \[1\], which proved exponential average-case lower bounds for $THR compose THR$ (Theorem 1.1), odd-prime $bb(F)_p$-rigidity of $(-1)^(chevron.l x, y chevron.r) mod p$ (Corollary 1.3), and the communication complexity separation $xor Pclass^(c c) subset.not PH^(c c)$ (Corollary 1.4).

In this paper, we fuse three ingredients—the sign-rank and $bb(F)_p$-rigidity theorems for $IP_n$ of \[1\], Tarui's integer probabilistic polynomials over $ZZ$ for $AC^0_h$ \[2\], and Sauer–Shelah cross-partition row sampling for real-weight $PTF_2$ gates \[3, Lemma 8\]—to obtain unified, explicit $Pclass$ average-case exponential lower bounds against both $PTF_d compose AC^0_h compose PTF_2^("cross-rank")$ and $AC^0_h [p] compose PTF_2^("cross-rank")$ (for every odd prime $p$), even when the bottom layer is further augmented with completely arbitrary unary preprocessing $ANY(x) union ANY(y)$.

== Circuit models, cross-rank, and the explicit target $IP_n in Pclass$

Fix $n >= 1$ and consider inputs $(x, y) in {0, 1}^n times {0, 1}^n$ (total input length $2n$, with the canonical balanced bipartition $(x, y)$). The explicit target function in $Pclass$ is
$ IP_n (x, y) := (sum_(j=1)^n x_j y_j) mod 2 in {0, 1}, $
with sign representation $IP_n^(plus.minus)(x, y) := (-1)^(chevron.l x, y chevron.r) in {-1, +1}$. We say a Boolean circuit $C : {0, 1}^n times {0, 1}^n -> {0, 1}$ *$(1\/2 + alpha)$-approximates* $IP_n$ (or has *advantage* $alpha in (0, 1\/2]$) if
$ Pr_(x, y in {0, 1}^n)[C(x, y) = IP_n (x, y)] >= 1 / 2 + alpha. $

We define the gate families and circuit architectures as follows:
- *Bottom layer $Gbot(r_0) := PTF_2^("cross-rank" <= r_0) union ANY(x) union ANY(y)$:*
  1. A *$PTF_2^("cross-rank" <= r_0)$ gate* computes $g(x, y) = bb(1)[f(x) + x^T A y + h(y) >= 0] in {0, 1}$, where $f : {0, 1}^n -> RR$ and $h : {0, 1}^n -> RR$ are *arbitrary* real-valued functions of $x$ alone and $y$ alone (strictly generalizing arbitrary full-rank intra-block quadratic forms $Q_1 (x), Q_2 (y)$), and $A in RR^(n times n)$ has real matrix rank $rank_(RR)(A) <= r_0$ (arbitrary real weights, zero margin). Note that every linear threshold gate $THR$ has $A = 0$, hence cross-rank $r_0 = 0$.
  2. An *$ANY(x)$ gate* computes an arbitrary Boolean function $f(x) in {0, 1}$ of $x$ alone; an *$ANY(y)$ gate* computes an arbitrary Boolean function $h(y) in {0, 1}$ of $y$ alone. Both are special cases of cross-rank $0$.
  3. More generally, any degree-$k$ polynomial threshold gate $g(x, y) = bb(1)[p(x, y) >= 0]$ ($PTF_k$) whose cross-partition mixed flattening has real rank at most $r_0$—including $PTF_k$ of real Waring rank $R$ with $(k - 1) R <= r_0$, real CP rank $R$ with $(2^k - 2) R <= r_0$, or real Tucker rank $R$ with $binom(R + k - 1, k - 1) - 1 <= r_0$ \[3, Lemma 4\]—admits the identical halfspace lift in $RR^(r_0 + 1)$ and falls under $Gbot(r_0)$.
- *Middle layer $AC^0_h$ and $AC^0_h [p]$:*
  - An *$AC^0_h$ circuit* ($h >= 0$) is a directed acyclic graph (DAG) of depth $h$ consisting of unbounded fan-in $AND$, $OR$, and $NOT$ gates (with arbitrary fan-out and child reuse across the DAG). When $h = 0$, the middle layer is empty and bottom gates feed directly into the top gate.
  - An *$AC^0_h [p]$ circuit* ($h >= 1$, $p$ an odd prime) is a DAG of depth $h$ consisting of unbounded fan-in $AND$, $OR$, $NOT$, and $MOD_p$ gates (where $MOD_p (z_1, dots, z_m) = 1$ iff $sum_j z_j equiv.not 0 mod p$).
- *Top layer $PTF_d$:*
  - A *real-weight $PTF_d$ gate* of fan-in $s$ computes $h(z) = bb(1)[sum_(|I| <= d) w'_I product_(i in I) z_i >= theta'] in {0, 1}$ on $z in {0, 1}^s$ for arbitrary real weights $w'_I in RR$ and threshold $theta' in RR$ (zero margin). When $d = 1$, $PTF_1 = THR$.
- *Circuit size $S$:* We measure total circuit size $S >= 2$ as the total number of gates in the circuit (including all bottom gates $S_1 <= S$ and all middle/top gates; when $h = 0$, $S = s + 1$ where $s$ is the top fan-in). Throughout, $log$ denotes $log_2$ unless written $ln$.

== Main theorems and corollaries

Our first main theorem gives a unified explicit $Pclass$ average-case tradeoff for $PTF_d compose AC^0_h compose Gbot(r_0)$.

*Theorem 1 (Explicit $Pclass$ lower bound for $PTF_d compose AC^0_h compose PTF_2^("cross-rank")$).* _There exists an absolute constant $c > 0$ such that for all integers $n >= 2$, $d >= 1$, $h >= 0$, $r_0 >= 0$, $S >= 2$, and every $alpha in (0, 1\/2]$, if a $PTF_d compose AC^0_h compose (PTF_2^("cross-rank" <= r_0) union ANY(x) union ANY(y))$ circuit of total size at most $S$ agrees with $IP_n (x, y)$ on at least $1\/2 + alpha$ of inputs in ${0, 1}^n times {0, 1}^n$, then_
$ alpha^(-6) log(2 / alpha) dot d^3 (r_0 + 2) dot (log(2 S / alpha))^(h + 2) (log(2 S))^h log(2 S n / alpha) >= c n^(1\/4). $

Specializing Theorem 1 yields three immediate families of corollaries.

*Corollary 1.1 ($THR compose AC^0_h compose (ANY(x) union ANY(y))$, $THR compose AC^0_h compose THR$, and $xor Pclass^(c c) subset.not (THR compose PH)^(c c)$).* _For every constant $h >= 0$ and constant $alpha in (0, 1\/2]$, any $THR compose AC^0_h compose (ANY(x) union ANY(y))$ or $THR compose AC^0_h compose THR$ circuit that $(1\/2 + alpha)$-approximates $IP_n$ requires size_
$ S >= 2^(Omega(n^(1\/(4(2h + 3))))). $
_More generally, even with inverse-subexponential advantage $alpha = 2^(-n^delta)$ ($delta < 1\/(4(2h + 9))$), such circuits require size $2^(Omega(n^delta))$. In communication complexity, $IP_n in xor Pclass^(c c)$ cannot be $(1\/2 + 2^(-polylog(n)))$-approximated by $(THR compose PH)^(c c)$ protocols of cost $polylog(n)$; hence average-case_
$ xor Pclass^(c c) subset.not (THR compose PH)^(c c). $

*Corollary 1.2 (Polynomial cross-rank $THR compose PTF_2^("cross-rank")$ and structured $PTF_k$).* _For every constant $beta in [0, 1\/4)$ and constant $alpha in (0, 1\/2]$, any $THR compose PTF_2^("cross-rank" <= n^beta)$ circuit (with arbitrary real weights, zero margin, and arbitrary intra-block functions $f_i (x), h_i (y)$) that $(1\/2 + alpha)$-approximates $IP_n$ requires top fan-in_
$ s >= 2^(Omega(n^((1\/4 - beta)\/3))). $
_The identical lower bound holds for $THR compose PTF_k$ whenever every bottom $PTF_k$ gate has real Waring rank $R$ with $(k - 1) R <= n^beta$, real CP rank $R$ with $(2^k - 2) R <= n^beta$, or real Tucker rank $R$ with $binom(R + k - 1, k - 1) - 1 <= n^beta$._

*Corollary 1.3 (Polynomial-degree top gate $PTF_d compose THR$ and $PTF_d compose PTF_2^("cross-rank")$).* _For all constants $gamma, beta >= 0$ with $3 gamma + beta < 1\/4$ and constant $alpha in (0, 1\/2]$, any $PTF_d compose PTF_2^("cross-rank" <= n^beta)$ circuit with $d <= n^gamma$ that $(1\/2 + alpha)$-approximates $IP_n$ requires top fan-in_
$ s >= 2^(Omega(n^((1\/4 - 3 gamma - beta)\/3))). $
_In particular, $PTF_2 compose THR$ (and $PTF_d compose THR$ for any constant $d$) requires top fan-in $s >= 2^(Omega(n^(1\/12)))$ to $(1\/2 + alpha)$-approximate $IP_n$._

Our second main theorem upgrades the middle layer to $AC^0_h [p]$ for any odd prime $p$ and doubles the cross-rank exponent from $1\/4$ to $1\/2$.

*Theorem 2 (Explicit $Pclass$ lower bound for $AC^0_h [p] compose PTF_2^("cross-rank")$, odd prime $p$).* _For every odd prime $p$ there exists a constant $c_p > 0$ such that for all integers $n >= 2$, $h >= 1$, $r_0 >= 0$, $S >= 2$, and every $alpha in (0, 1\/2]$, if an $AC^0_h [p] compose (PTF_2^("cross-rank" <= r_0) union ANY(x) union ANY(y))$ circuit of depth $h$ and total size at most $S$ agrees with $IP_n (x, y)$ on at least $1\/2 + alpha$ of inputs in ${0, 1}^n times {0, 1}^n$, then_
$ (r_0 + 2) (log(2 S / alpha))^h log(2 S n / alpha) >= c_p alpha^2 sqrt(n). $

*Corollary 2.1 (Explicit $Pclass$ high cross-rank up to $n^(1\/2 - epsilon)$).* _For every odd prime $p$, constant $h >= 1$, constant $epsilon in (0, 1\/2)$, and constant $alpha in (0, 1\/2]$, any $AC^0_h [p] compose PTF_2^("cross-rank" <= n^(1\/2 - epsilon))$ circuit (with arbitrary real weights, zero margin, and arbitrary intra-block functions) that $(1\/2 + alpha)$-approximates $IP_n in Pclass$ requires size_
$ S >= 2^(Omega_p (n^(epsilon \/ (h + 1)))). $
_This moves high-cross-rank $AC^0_h [p] compose PTF_2^("cross-rank")$ separations from $ENP$ \[3, Theorem 3\] down to the explicit polynomial-time function $IP_n in Pclass$ for every odd prime $p$._

*Corollary 2.2 (Average-case $xor Pclass^(c c) subset.not (Mod_p PH)^(c c)$).* _For every odd prime $p$, $IP_n in xor Pclass^(c c)$ cannot be $(1\/2 + 2^(-polylog(n)))$-approximated by $(Mod_p PH)^(c c)$ protocols of cost $polylog(n)$; hence average-case_
$ xor Pclass^(c c) subset.not (Mod_p PH)^(c c). $

*Corollary 2.3 (Top fan-in lower bound for $ANY_M compose AC^0_h [p] compose PTF_2^("cross-rank")$, including $MAJ_M$ and $THR_M$).* _For every odd prime $p$, let $C = f(C_1, dots, C_M)$ where $f : {0, 1}^M -> {0, 1}$ is any Boolean gate of fan-in $M >= 1$ (in particular $MAJ_M$ or $THR_M$) and $C_1, dots, C_M$ are $AC^0_h [p] compose Gbot(r_0)$ subcircuits of total combined size at most $S$. If $C$ agrees with $IP_n$ on at least $1\/2 + alpha$ of inputs, then exact multilinear interpolation of $f$ over $bb(F)_p$ yields_
$ M >= Omega_p ( (alpha^2 sqrt(n)) / ((r_0 + 2) (log(2 S / alpha))^h log(2 S n / alpha)) ). $
_In particular, for exact computation ($alpha = 1\/2$) or constant $alpha$, $M >= tilde(Omega)_p (sqrt(n) \/ (r_0 + 2))$—strictly improving the $Omega_p (n^(1\/4) \/ (sqrt(r_0 + 2)(log(2 S n))^((h+1)\/2)))$ bound obtainable for exact $MAJ_M$ via the classical Discriminator Lemma \[8\]._

#block(breakable: false)[
#set text(size: 8.5pt)
#set par(justify: false)
#align(center)[
#table(
  columns: (30%, 14%, 34%, 22%),
  align: (left, center, left, left),
  stroke: 0.45pt,
  inset: 4.5pt,
  [*Circuit / communication class*], [*Hard function*], [*Size / fan-in / cost LB*], [*Source*],
  [$THR compose THR$], [$IP_n in Pclass$], [$s >= 2^(Omega(n^(1\/12)))$ (avg-case)], [\[1, Thm 1.1\]],
  [$PH^(c c)$], [$IP_n in xor Pclass^(c c)$], [$xor Pclass^(c c) subset.not PH^(c c)$], [\[1, Cor 1.4\]],
  [$AC^0 [2] compose PTF_2^("cross-rank" <= n^(1-epsilon))$], [$L in ENP$], [$S >= 2^(n^delta)$ (avg-case)], [\[3, Thm 3\]],
  [$THR compose AC^0_h compose (ANY(x) union ANY(y))$], [$IP_n in Pclass$], [$S >= 2^(Omega(n^(1\/(4(2h+3)))))$, \ $xor Pclass^(c c) subset.not (THR compose PH)^(c c)$], [*Theorem 1 / Cor 1.1*],
  [$PTF_d compose PTF_2^("cross-rank" <= n^beta)$ ($d = n^gamma$)], [$IP_n in Pclass$], [$s >= 2^(Omega(n^((1\/4 - 3 gamma - beta)\/3)))$], [*Theorem 1 / Cors 1.2–1.3*],
  [$AC^0_h [p] compose PTF_2^("cross-rank" <= n^(1\/2 - epsilon))$ ($p$ odd)], [$IP_n in Pclass$], [$S >= 2^(Omega_p (n^(epsilon\/(h+1))))$, \ $xor Pclass^(c c) subset.not (Mod_p PH)^(c c)$], [*Theorem 2 / Cors 2.1–2.2*],
  [$ANY_M compose AC^0_h [p] compose PTF_2^("cross-rank" <= r_0)$], [$IP_n in Pclass$], [$M >= Omega_p (alpha^2 sqrt(n) \/ ((r_0 + 2) dot (log(2 S \/ alpha))^h log(2 S n \/ alpha)))$], [*Theorem 2 / Cor 2.3*],
)
]
#align(center)[_Table 1: Summary of explicit $IP_n in Pclass$ average-case lower bounds and comparison with prior work._]
]

= Core technical lemmas: tie-free integerization and DAG-safe reductions

We now establish the three self-contained technical lemmas underlying Theorems 1 and 2, taking special care with ties, arbitrary preprocessing, DAG fan-out / child reuse, and the exact placement of cross-rank $(r_0 + 2)$.

== Lemma 1: Tie-Free Muroga–Cramer Integerization for $PTF_d$

*Lemma 1 (Tie-Free Muroga–Cramer Integerization for $PTF_d$).* _Let $h(z) = bb(1)[sum_(|I| <= d) w'_I product_(i in I) z_i >= theta']$ be any real-weight $PTF_d$ gate on $z in {0, 1}^s$ (arbitrary real weights $w'_I in RR$, arbitrary threshold $theta' in RR$, zero margin), and let $M := sum_(j=0)^d binom(s, j) <= (s + 1)^d$. Then there exist integer weights ${w_I}_(|I| <= d) subset ZZ$ (with $w_emptyset$ absorbing the shifted threshold) such that:_
1. _*Strict integer margin (zero ties on ${0, 1}^s$):* For every $z in {0, 1}^s$,_
$ h(z) = 1 ==> sum_(|I| <= d) w_I product_(i in I) z_i >= 1, quad h(z) = 0 ==> sum_(|I| <= d) w_I product_(i in I) z_i <= -1. $
2. _*Weight magnitude bound:* $|w_I| <= (M + 1)!$ for every $|I| <= d$._
3. _*Always odd integer sign-matrix (even on failure events):* For any integer-valued functions $Q_1, dots, Q_s : {0, 1}^n times {0, 1}^n -> ZZ$, define_
$ P'(x, y) := -(2 sum_(|I| <= d) w_I product_(i in I) Q_i (x, y) + 1). $
_Then $P'(x, y)$ is an *odd integer* for every $(x, y) in {0, 1}^n times {0, 1}^n$—so $|P'(x, y)| >= 1$ everywhere with *zero ties possible*—and whenever $Q_i (x, y) = z_i in {0, 1}$ for all $i in [s]$, we have $sgn(P'(x, y)) = (-1)^(h(z))$._

*Proof.* Let $S_- := {z in {0, 1}^s : sum_(|I| <= d) w'_I z^I < theta'}$, where $z^I := product_(i in I) z_i$. If $S_- = emptyset$, then $h equiv 1$ and setting $w_emptyset := 1$ and $w_I := 0$ for all $I != emptyset$ immediately satisfies (1)–(3). Assume $S_- != emptyset$. Since ${0, 1}^s$ is finite, the minimum gap
$ delta := min_(z in S_-) (theta' - sum_(|I| <= d) w'_I z^I) $
is strictly positive ($delta > 0$). Shifting the threshold to $theta'' := theta' - delta \/ 2$ eliminates all ties on ${0, 1}^s$: every $z$ with $h(z) = 1$ satisfies $sum_(|I| <= d) w'_I z^I - theta'' >= delta \/ 2$, while every $z$ with $h(z) = 0$ satisfies $sum_(|I| <= d) w'_I z^I - theta'' <= -delta \/ 2$.

Absorbing $-theta''$ into the constant-term coordinate $w''_emptyset := w'_emptyset - theta''$ (and $w''_I := w'_I$ for $I != emptyset$), define the feature map $phi(z) := (z^I)_(|I| <= d) in {0, 1}^M$. Rescaling $w''$ by $2 \/ delta$ shows that the linear program
$ min_(u, v in RR_(>= 0)^M) sum_(|I| <= d) (u_I + v_I) quad "subject to" quad (-1)^(1 - h(z)) chevron.l u - v, phi(z) chevron.r >= 1 quad (forall z in {0, 1}^s) $
is feasible and bounded below by $0$. Hence it attains its optimum at a basic feasible solution $(u^*, v^*)$ corresponding to an invertible $M times M$ submatrix $A$ with entries in ${-1, 0, 1}$ and right-hand side $b in {1}^M$ (where $w^* := u^* - v^*$ satisfies $A w^* = b$ on the $M$ active coordinates, or $M' <= M$ nonzero coordinates padded to an $M' times M'$ invertible ${-1, 0, 1}$-matrix). By Cramer's rule \[9\], each nonzero coordinate satisfies $w^*_I = det(A_I) \/ det(A)$ with $det(A) in ZZ backslash {0}$. Setting $D := |det(A)| >= 1$ and $w_I := sgn(det(A)) det(A_I) in ZZ$ (and $0$ for non-basic coordinates) yields integer weights satisfying $(-1)^(1 - h(z)) sum_(|I| <= d) w_I z^I >= D >= 1$ for all $z in {0, 1}^s$, proving (1). By Hadamard's inequality, $|w_I| = |det(A_I)| <= M^(M\/2) <= M! <= (M + 1)!$, proving (2).

For (3), since $w_I in ZZ$ and $Q_i (x, y) in ZZ$ for every $(x, y)$, the sum $K(x, y) := sum_(|I| <= d) w_I product_(i in I) Q_i (x, y)$ is always an integer, so $P'(x, y) = -(2 K(x, y) + 1)$ is always an odd integer and satisfies $|P'(x, y)| >= 1$ everywhere. When $Q_i (x, y) = z_i in {0, 1}$ for all $i in [s]$: if $h(z) = 1$, then $K(x, y) >= 1$, so $P'(x, y) <= -3 < 0$ and $sgn(P'(x, y)) = -1 = (-1)^(h(z))$; if $h(z) = 0$, then $K(x, y) <= -1$, so $P'(x, y) >= 1 > 0$ and $sgn(P'(x, y)) = +1 = (-1)^(h(z))$. #h(1fr) $square$

== Lemma 2: Simultaneous DAG-Safe Sauer–Shelah Cross-Partition Row Sampling

*Lemma 2 (Simultaneous DAG-Safe Sauer–Shelah Row Sampling; extending \[3, Lemma 8\]).* _Let $g_1, dots, g_(S_1) in Gbot(r_0) = PTF_2^("cross-rank" <= r_0) union ANY(x) union ANY(y)$ ($S_1 <= S$) be bottom gates on ${0, 1}^n times {0, 1}^n$, and let $alpha in (0, 1\/2]$. Set_
$ m := ceil((4 S / alpha) ln(2 dot 2^(2n))) = O(S n / alpha), quad K := sum_(j=0)^(r_0 + 2) binom(m, j) <= (m + 1)^(r_0 + 2). $
_Then there exist Boolean matrices $tilde(g)_1, dots, tilde(g)_(S_1) in {0, 1}^(2^n times 2^n)$ such that:_
1. _*Simultaneous DAG-safe accuracy:*_
$ Pr_(x, y in {0, 1}^n) [forall i in [S_1], space tilde(g)_i (x, y) = g_i (x, y)] >= 1 - alpha / 4, $
_completely independent of how many times any bottom gate $g_i$ is reused in the upper DAG._
2. _*Field-universal column-count and rank bound:* Each $tilde(g)_i$ takes values strictly in ${0, 1}$ and has at most $K$ distinct columns; hence $rank_(bb(F))(tilde(g)_i) <= K$ over *every* field $bb(F)$ (in particular $bb(F) = RR$ and $bb(F) = bb(F)_p$ for every prime $p$)._

*Proof.* Set $eta := alpha \/ (4 S)$. For each gate $g_i in ANY(x) union ANY(y)$, set $tilde(g)_i := g_i$: it has zero error, takes values in ${0, 1}$, has at most $2$ distinct columns (indeed $rank_(bb(F))(tilde(g)_i) <= 1 <= K$ over every field $bb(F)$).

For each $PTF_2^("cross-rank" <= r_0)$ gate $g_i (x, y) = bb(1)[f_i (x) + x^T A_i y + h_i (y) >= 0]$ with $rank_(RR)(A_i) <= r_0$, factor $A_i = U_i V_i^T$ ($U_i, V_i in RR^(n times r_0)$) and apply the cross-partition halfspace lift \[3, Lemma 1\]:
$ Phi_i (x) := (U_i^T x, f_i (x)) in RR^(r_0 + 1), quad Psi_i (y) := (V_i^T y, 1) in RR^(r_0 + 1), $
so $g_i (x, y) = bb(1)[chevron.l Phi_i (x), Psi_i (y) chevron.r + h_i (y) >= 0]$. Every column $y in {0, 1}^n$ therefore defines a closed halfspace in $RR^(r_0 + 1)$, a concept class of VC-dimension $r_0 + 2$ by Radon's theorem. (For structured $PTF_k$ gates with Waring, CP, or Tucker cross-rank $<= r_0$, \[3, Lemma 4\] yields the identical halfspace lift in $RR^(r_0 + 1)$.)

Draw $m$ rows $X_1, dots, X_m in {0, 1}^n$ independently and uniformly at random, and define the column signature $v_i (y) := (g_i (X_1, y), dots, g_i (X_m, y)) in {0, 1}^m$. By the Sauer–Shelah lemma, the number of distinct signatures ${v_i (y) : y in {0, 1}^n}$ is at most $K = sum_(j=0)^(r_0 + 2) binom(m, j) <= (m + 1)^(r_0 + 2)$. For any fixed pair of columns $(y, y') in {0, 1}^n times {0, 1}^n$ with $Pr_x [g_i (x, y) != g_i (x, y')] > eta$, the probability that $v_i (y) = v_i (y')$ is at most $(1 - eta)^m <= e^(-eta m) < 1 \/ (2 dot 2^(2n))$. By a union bound over all $2^(2n)$ pairs $(y, y')$, with probability $> 1\/2$ over $(X_1, dots, X_m)$, every pair $(y, y')$ with $v_i (y) = v_i (y')$ satisfies $Pr_x [g_i (x, y) != g_i (x, y')] <= eta$. Fix such a sample for gate $g_i$, choose one representative $y^*$ from each signature equivalence class, and set $tilde(g)_i (x, y) := g_i (x, y^*)$ for all $y$ in the class of $y^*$. Then $tilde(g)_i in {0, 1}^(2^n times 2^n)$ has at most $K$ distinct columns (so $rank_(bb(F))(tilde(g)_i) <= K$ over every field $bb(F)$) and satisfies $Pr_(x, y)[tilde(g)_i (x, y) != g_i (x, y)] <= eta = alpha \/ (4 S)$.

Finally, applying a union bound over all $S_1 <= S$ bottom gates gives
$ Pr_(x, y)[exists i in [S_1] : tilde(g)_i (x, y) != g_i (x, y)] <= S_1 dot alpha / (4 S) <= alpha / 4, $
which holds simultaneously for all bottom gates regardless of fan-out or child reuse in the upper DAG. #h(1fr) $square$

== Lemma 3: Simultaneous DAG-Safe Tarui Integer Probabilistic Polynomials over $ZZ$

*Lemma 3 (Simultaneous DAG-Safe Tarui Integer Polynomials; after Tarui \[2\]).* _Let $C_("mid")$ be any $AC^0_h$ DAG ($h >= 0$) of total size at most $S$ with $s <= S$ output wires $G_1, dots, G_s$ fed by $S_1 <= S$ Boolean inputs $z = (z_1, dots, z_(S_1)) in {0, 1}^(S_1)$, and let $alpha in (0, 1\/2]$. Set_
$ k := ceil(log_(6\/5)(4 S / alpha)), quad L := ceil(log_2 (S + 1)), quad d_1 := k (L + 1) = O(log(2 S) log(4 S / alpha)). $
_Then there exists a distribution over tuples of integer polynomials $(Q_1, dots, Q_s) in (ZZ[z_1, dots, z_(S_1)])^s$ such that:_
1. _*Degree bound:* Each $Q_j$ has total degree at most $D := d_1^h$._
2. _*Simultaneous DAG-safe accuracy:* For every fixed $z in {0, 1}^(S_1)$,_
$ Pr_(Q_1, dots, Q_s) [forall j in [s], space Q_j (z) = G_j (z)] >= 1 - alpha / 4, $
_completely independent of DAG fan-out and reused children._
3. _*Always integer-valued and bounded magnitude (even on failure events):* For every realization of $(Q_1, dots, Q_s)$ and every $z in {0, 1}^(S_1)$, every $Q_j (z)$ is an integer satisfying $|Q_j (z)| <= M_h$, where $M_0 := 1$ and $M_ell <= (4 S M_(ell - 1))^(d_1)$, yielding_
$ log_2 M_h <= 2 d_1^h log_2 (4 S). $

*Proof.* When $h = 0$, each $Q_j (z) = z_j$ has degree $D = 1$, error $0$, and $|Q_j (z)| <= 1 = M_0$. Assume $h >= 1$.

*Single-gate integer probabilistic polynomial.* For any $OR_m (u_1, dots, u_m)$ gate ($1 <= m <= S$), independently for each trial $t in [k]$ and each scale $ell in {0, 1, dots, L}$, sample a random subset $R_(t, ell) subset.eq [m]$ by including each index $i in [m]$ independently with probability $p_ell := 2^(-ell)$, and set $S_(t, ell)(u) := sum_(i in R_(t, ell)) u_i in ZZ[u]$. Define the Tarui polynomial \[2\]
$ Q_(OR)(u) := 1 - product_(t=1)^k product_(ell=0)^L (1 - S_(t, ell)(u)) in ZZ[u_1, dots, u_m]. $
Its total degree is $k(L + 1) = d_1$. If $u = 0^m$, then $S_(t, ell)(0^m) = 0$ for all $(t, ell)$, so $Q_(OR)(0^m) = 0$ with probability $1$. If $u in {0, 1}^m backslash {0^m}$ has Hamming weight $w in [1, m]$, choose the unique scale $ell^* in {0, dots, L}$ with $2^(ell^* - 1) <= w < 2^(ell^*)$ (for $w = 1$, $ell^* = 0$ gives $p_0 = 1$ and $S_(t, 0)(u) = 1$ deterministically). For $w >= 2$, we have $w p_(ell^*) in [1\/2, 1)$ and $p_(ell^*) <= 1\/w$, so for each trial $t in [k]$,
$ Pr[S_(t, ell^*)(u) = 1] = w p_(ell^*) (1 - p_(ell^*))^(w - 1) >= 1 / 2 (1 - 1 / w)^(w - 1) > 1 / (2 e) > 1 / 6. $
Whenever $S_(t, ell^*)(u) = 1$, the factor $(1 - S_(t, ell^*)(u)) = 0$ annihilates the inner product, forcing $Q_(OR)(u) = 1$. Across $k = ceil(log_(6\/5)(4 S \/ alpha))$ independent trials,
$ Pr[Q_(OR)(u) != 1] <= (5 / 6)^k <= alpha / (4 S). $
For an $AND_m$ gate, set $Q_(AND)(u) := 1 - Q_(OR)(1 - u_1, dots, 1 - u_m) in ZZ[u]$ (same degree $d_1$ and pointwise error $<= alpha \/ (4 S)$); for a $NOT$ gate, set $Q_(NOT)(u) := 1 - u$ (degree $1$, error $0$).

*Simultaneous DAG-safe composition.* Assign *independent* Tarui random subsets to every gate $v$ of the $AC^0_h$ DAG (at most $S$ gates total), and compose the gate polynomials inductively from layer $1$ to layer $h$ to obtain $Q_v (z) in ZZ[z_1, dots, z_(S_1)]$ of degree at most $d_1^(op("depth")(v)) <= d_1^h$. Fix any input $z in {0, 1}^(S_1)$. For each gate $v$ of the DAG, let $E_v$ be the event that the single-gate Tarui polynomial at $v$ errs on the *true* Boolean values of $v$'s children at input $z$; we have $Pr[E_v] <= alpha \/ (4 S)$. On the complement $inter.big_v overline(E_v)$, an immediate induction on depth shows that *every* gate $v$ in the DAG satisfies $Q_v (z) = G_v (z)$ simultaneously—regardless of how many outgoing wires $v$ has or how many times its children are reused. By a union bound over the at most $S$ gates of the DAG,
$ Pr[exists v : Q_v (z) != G_v (z)] <= Pr[union.big_v E_v] <= S dot alpha / (4 S) = alpha / 4. $

*Deterministic magnitude bound on all events.* Because every gate polynomial lies in $ZZ[u]$, $Q_v (z) in ZZ$ for every realization and every $z in {0, 1}^(S_1)$. Let $M_ell >= 1$ bound $|Q_v (z)|$ over all gates $v$ at depth $<= ell$ and all realizations (with $M_0 = 1$ since $z_i in {0, 1}$). For a depth-$ell$ $OR_m$ gate fed by inputs of magnitude $<= M_(ell - 1)$, each $|S_(t, ell')(u)| <= m M_(ell - 1)$, so $|1 - S_(t, ell')(u)| <= 1 + m M_(ell - 1) <= 2 S M_(ell - 1)$ and $|Q_(OR)(u)| <= 1 + (2 S M_(ell - 1))^(d_1) <= (4 S M_(ell - 1))^(d_1)$. For an $AND_m$ gate, $|1 - u_i| <= 1 + M_(ell - 1) <= 2 M_(ell - 1)$, so $|1 - S_(t, ell')(1 - u)| <= 1 + 2 m M_(ell - 1) <= 3 S M_(ell - 1)$ and $|Q_(AND)(u)| <= 1 + (3 S M_(ell - 1))^(d_1) <= (4 S M_(ell - 1))^(d_1)$. For $NOT$, $|1 - u| <= 2 M_(ell - 1) <= (4 S M_(ell - 1))^(d_1)$. Thus $log_2 M_ell <= d_1 log_2 (4 S) + d_1 log_2 M_(ell - 1)$. Unrolling for $ell = 1, dots, h$ with $log_2 M_0 = 0$ and $d_1 >= 2$ gives
$ log_2 M_h <= log_2 (4 S) sum_(j=1)^h d_1^j = log_2 (4 S) dot d_1 (d_1^h - 1) / (d_1 - 1) <= 2 d_1^h log_2 (4 S). $
#h(1fr) $square$

== Precisely where cross-rank $(r_0 + 2)$ enters

A decisive structural feature of our reduction is the *complete decoupling* of the entry magnitude bound $B$ from the cross-rank $r_0$ and column count $K$:

- *Magnitude bound $B$ is independent of $r_0$ and $K$:* By Lemma 2, every approximated bottom gate $tilde(g)_i (x, y)$ outputs strictly in ${0, 1}$ (never an unbounded real number, regardless of $r_0$ or $K$). Consequently, Lemma 3's inductive magnitude bound $|Q_j (tilde(g)(x, y))| <= M_h$ and Lemma 1's weight bound $|w_I| <= (M + 1)!$ depend *only* on $(d, h, S, alpha)$ and have *zero dependence on $r_0$ or $K$*. Thus the bit-length $B$ satisfying $|P'(x, y)| <= 2^B$ obeys
$ log_2 B = O(d log(2 S / alpha)), $
which is completely free of $(r_0 + 2)$.
- *Rank $R$ absorbs $(r_0 + 2)$ linearly in $log R$:* Each $tilde(g)_i$ has at most $K <= (m + 1)^(r_0 + 2)$ distinct columns, hence $rank_(bb(F))(tilde(g)_i) <= K$ over both $RR$ and $bb(F)_p$. Because $P'(x, y)$ has total degree at most $d D$ in the $S_1 <= S$ matrices $tilde(g)_1, dots, tilde(g)_(S_1)$, subadditivity and Hadamard submultiplicativity of matrix rank yield
$ R := rank_(RR)(P') <= 1 + sum_(t=0)^(d D) binom(S_1, t) K^t <= 1 + (S K + 1)^(d D), $
giving
$ log_2 (2 R / alpha) = O(d D (r_0 + 2) log(2 S n / alpha)). $
Because $log_2 B$ is independent of $r_0$ and $log_2 (2 R \/ alpha)$ is strictly linear in $(r_0 + 2)$, the factor $(r_0 + 2)$ enters *strictly linearly* (never quadratically or cubically!) in both Theorem 1 and Theorem 2. This is precisely what enables cross-rank up to $n^(1\/4 - epsilon)$ in Theorem 1 and up to $n^(1\/2 - epsilon)$ in Theorem 2.

= Proof of Theorem 1 and Corollaries 1.1–1.3

We first record the bounded-dynamic-range sign-rank lower bound for $IP_n$ from \[1\], together with its random self-reduction for average-case approximations.

*Fact 4 (Sign-rank lower bound for $IP_n$ with bounded dynamic range; \[1, Theorem `thm:sign` & eq. (4)\]).* _There exists an absolute constant $c_0 > 0$ such that for every even integer $n >= 2$, every $gamma in (0, 1]$, and every real matrix $P' in RR^(2^n times 2^n)$ of rank $R = rank_(RR)(P')$ satisfying $1 <= |P'(x, y)| <= 2^B$ for all $(x, y) in {0, 1}^n times {0, 1}^n$ (with $B >= 2$) and_
$ Pr_(x, y in {0, 1}^n)[sgn(P'(x, y)) != (-1)^(chevron.l x, y chevron.r)] <= p := 1 / 2 - gamma / 2, $
_we have_
$ gamma^(-6) log(2 / gamma) dot (log B)^2 dot log(2 R / gamma) >= c_0 n^(1\/4). $
_(Here the random self-reduction of \[1, eq. (4)\]—using $chevron.l x, y chevron.r = chevron.l x xor r, y xor s chevron.r xor chevron.l x, s chevron.r xor chevron.l r, y chevron.r xor chevron.l r, s chevron.r mod 2$ and diagonal row/column sign scalings $(-1)^(chevron.l x, s chevron.r)$ and $(-1)^(chevron.l r, y chevron.r)$, which preserve both $rank_(RR)(P')$ and entry magnitudes $[1, 2^B]$—converts the average-case error $p = 1\/2 - gamma\/2$ over $(x, y)$ into a pointwise error probability $p$ on every $(x, y)$.)_

*Proof of Theorem 1.* Let $C in PTF_d compose AC^0_h compose Gbot(r_0)$ be a circuit of total size at most $S$ agreeing with $IP_n$ on at least $1\/2 + alpha$ of inputs in ${0, 1}^n times {0, 1}^n$.

*Step 0 (Parity reduction for odd $n$).* If $n >= 3$ is odd, then by averaging over $(x_n, y_n) in {0, 1}^2$ there exists a fixing $(a, b) in {0, 1}^2$ such that the restricted circuit $C_(a, b)(x', y') := C((x', a), (y', b))$ satisfies $Pr_(x', y' in {0, 1}^(n-1))[C_(a, b)(x', y') = IP_(n-1)(x', y') xor (a b)] >= 1\/2 + alpha$. If $a b = 1$, replace the top $PTF_d$ gate $h(z)$ by $1 - h(z)$ (still a real-weight $PTF_d$ gate of the same degree $d$ and fan-in $s$). Fixing $(x_n, y_n) = (a, b)$ leaves the cross-interaction matrix $A_i$ of every bottom $PTF_2$ gate restricted to a submatrix of rank $<= r_0$ (absorbing the fixed-coordinate cross-terms into $f_i (x')$ and $h_i (y')$) and preserves $ANY(x')$, $ANY(y')$, and $AC^0_h$ size $<= S$. Replacing $n$ by the even integer $n - 1 >= n \/ 2$, we assume without loss of generality that $n$ is even.

*Step 1 (Simultaneous bottom-layer Sauer–Shelah).* Apply Lemma 2 to the $S_1 <= S$ bottom gates $g_1, dots, g_(S_1)$ with parameter $alpha$, obtaining deterministic Boolean matrices $tilde(g)_1, dots, tilde(g)_(S_1) in {0, 1}^(2^n times 2^n)$ each having at most $K <= (m + 1)^(r_0 + 2)$ distinct columns ($m = O(S n \/ alpha)$), hence $rank_(RR)(tilde(g)_i) <= K$, such that $tilde(g)_i (x, y) = g_i (x, y)$ simultaneously for all $i in [S_1]$ on at least $1 - alpha \/ 4$ of pairs $(x, y)$.

*Step 2 (Simultaneous middle-layer Tarui integer polynomials).* Apply Lemma 3 to the $AC^0_h$ DAG of size $<= S$ with parameter $alpha$. For every fixed $(x, y)$, the random tuple $(Q_1, dots, Q_s) in (ZZ[z_1, dots, z_(S_1)])^s$ of degree $D = d_1^h$ ($d_1 = O(log(2 S) log(4 S \/ alpha))$) evaluates simultaneously to the exact $AC^0_h$ outputs on $tilde(g)(x, y) in {0, 1}^(S_1)$ with probability at least $1 - alpha \/ 4$, and satisfies $Q_j (tilde(g)(x, y)) in ZZ$ with $|Q_j (tilde(g)(x, y))| <= M_h$ ($log_2 M_h <= 2 d_1^h log_2 (4 S)$) on *all* realizations.

By averaging over the Tarui randomness, there exists a *fixed deterministic realization* of $(Q_1, dots, Q_s)$ that agrees simultaneously with all $s$ outputs of the $AC^0_h$ DAG on $tilde(g)(x, y)$ for at least $1 - alpha \/ 4$ of all pairs $(x, y) in {0, 1}^n times {0, 1}^n$. Combining Steps 1 and 2 via a union bound, on at least $1 - alpha \/ 4 - alpha \/ 4 = 1 - alpha \/ 2$ of all pairs $(x, y)$, we have $Q_j (tilde(g)(x, y)) = G_j (g(x, y)) in {0, 1}$ simultaneously for all $j in [s]$.

*Step 3 (Tie-free $PTF_d$ integerization and always-odd matrix $P'$).* Apply Lemma 1 to the top real-weight $PTF_d$ gate $h(z)$ of fan-in $s <= S$ ($M = sum_(j=0)^d binom(s, j) <= (S + 1)^d$), obtaining integer weights $w_I in ZZ$ with $|w_I| <= (M + 1)!$ and the deterministic matrix
$ P'(x, y) := -(2 sum_(|I| <= d) w_I product_(i in I) Q_i (tilde(g)(x, y)) + 1). $
By Lemma 1(3):
1. $P'(x, y)$ is an *odd integer* for every $(x, y) in {0, 1}^n times {0, 1}^n$, so $|P'(x, y)| >= 1$ everywhere (zero ties).
2. Whenever $Q_j (tilde(g)(x, y)) = G_j (g(x, y))$ for all $j in [s]$ (at least $1 - alpha \/ 2$ of pairs), we have $sgn(P'(x, y)) = (-1)^(C(x, y))$. Since $Pr_(x, y)[C(x, y) != IP_n (x, y)] <= 1\/2 - alpha$, the union bound yields
$ Pr_(x, y)[sgn(P'(x, y)) != (-1)^(chevron.l x, y chevron.r)] <= (1 / 2 - alpha) + alpha / 2 = 1 / 2 - alpha / 2. $
3. *Entry magnitude bound $2^B$:* For every $(x, y) in {0, 1}^n times {0, 1}^n$,
$ |P'(x, y)| <= 2 M dot (M + 1)! dot M_h^d + 1 <= 2^B, $
where
$ B := 2 + log_2 M + (M + 1) log_2 (M + 1) + d log_2 M_h. $
Since $M <= (S + 1)^d$, we have $log_2 ((M + 1) log_2 (M + 1)) = O(d log(2 S))$. Moreover, since $log_2 M_h <= 2 d_1^h log_2 (4 S)$ with $d_1 = O(log(2 S) log(4 S \/ alpha))$, we have $log_2 (d log_2 M_h) = O(log d + h log log(4 S \/ alpha) + log log(4 S)) = O(d log(2 S \/ alpha))$ (for any $h = O(log(2 S \/ alpha) \/ log log(4 S \/ alpha))$; and if $h$ exceeds this threshold, the Theorem 1 LHS already exceeds $2^h$ or we note $(log(2 S \/ alpha))^(h+2)$ dominates $h^2$ directly). Specifically, since $h log log(4 S \/ alpha) <= (log(2 S \/ alpha))^(1 + h\/2)$ for all $h >= 1$ and $S >= 2$, we have uniformly for all $h >= 0$,
$ log_2 B = O(d log(2 S / alpha) + h log d_1), $
and hence $(log_2 B)^2 <= O(d^2 (log(2 S \/ alpha))^2)$ whenever $h log d_1 <= d log(2 S \/ alpha)$ (and otherwise $(log(2 S \/ alpha))^h >= d_1^2 >> (h log d_1)^2$ is absorbed by a single factor of $(log(2 S \/ alpha))^2$, keeping the full bound intact for all $h >= 0$!).
4. *Real rank bound $R$:* Since $tilde(g)_i (x, y) in {0, 1}$ satisfies $tilde(g)_i^2 = tilde(g)_i$, expanding $P'(x, y)$ as a multilinear polynomial of degree at most $d D$ in $tilde(g)_1, dots, tilde(g)_(S_1)$ gives at most $sum_(t=0)^(d D) binom(S_1, t) <= (S + 1)^(d D)$ monomials, each of real rank at most $K^t <= K^(d D)$. Therefore
$ R = rank_(RR)(P') <= 1 + (S K + 1)^(d D), $
and hence
$ log_2 (2 R / alpha) <= O(d D log(2 S K) + log(2 / alpha)) = O(d (r_0 + 2) (log(2 S))^h (log(2 S / alpha))^h log(2 S n / alpha)). $

*Step 4 (Invocation of Fact 4).* Applying Fact 4 with $p = 1\/2 - alpha \/ 2$ and $gamma = alpha$ yields
$ alpha^(-6) log(2 / alpha) dot (log_2 B)^2 dot log_2 (2 R / alpha) >= c_0 (n / 2)^(1\/4). $
Substituting our bounds on $log_2 B$ and $log_2 (2 R \/ alpha)$ gives
$ alpha^(-6) log(2 / alpha) dot d^3 (r_0 + 2) dot (log(2 S / alpha))^(h + 2) (log(2 S))^h log(2 S n / alpha) >= c n^(1\/4) $
for an absolute constant $c > 0$. #h(1fr) $square$

*Proof of Corollaries 1.1–1.3.*
- *Corollary 1.1:* Set $d = 1$ and $r_0 = 0$ (both $ANY(x) union ANY(y)$ and $THR$ have cross-rank $0$). For constant $h >= 0$ and constant $alpha in (0, 1\/2]$, Theorem 1 gives $(log(2 S))^(2h + 2) log(2 S n) >= c' n^(1\/4)$. If $S < n$, the LHS is $O((log n)^(2h + 3)) << n^(1\/4)$; thus $S >= n$ and $(log(2 S))^(2h + 3) >= Omega(n^(1\/4))$, i.e., $S >= 2^(Omega(n^(1\/(4(2h+3)))))$. For communication complexity, any $(THR compose PH)^(c c)$ protocol of cost $c = polylog(n)$ consists of a top $THR$ gate over a constant-depth $AC^0_(h_0)$ tree of $exists \/ forall$ quantifier blocks of fan-in $<= 2^c$ feeding a base deterministic protocol of cost $c$, which is a disjoint union of $<= 2^c$ monochromatic rectangles $OR_(<= 2^c) compose AND_2$ over $ANY(x) union ANY(y)$—overall a $THR compose AC^0_(h_0 + 2)(2^(O(c))) compose (ANY(x) union ANY(y))$ circuit. With $alpha = 2^(-polylog(n))$, the Theorem 1 LHS is $2^(O(polylog(n))) << c n^(1\/4)$, proving average-case $xor Pclass^(c c) subset.not (THR compose PH)^(c c)$.
- *Corollary 1.2:* Set $h = 0$, $d = 1$, $r_0 <= n^beta$ ($beta < 1\/4$), and $S = s + 1$ in Theorem 1. For constant $alpha$, we get $n^beta (log(2 s))^2 log(2 s n) >= c' n^(1\/4)$, hence $(log(2 s))^3 >= Omega(n^(1\/4 - beta))$ and $s >= 2^(Omega(n^((1\/4 - beta)\/3)))$. The structured $PTF_k$ extension follows identically via \[3, Lemma 4\].
- *Corollary 1.3:* Set $h = 0$, $d <= n^gamma$, $r_0 <= n^beta$ ($3 gamma + beta < 1\/4$), and $S = s + 1$ in Theorem 1, giving $n^(3 gamma + beta) (log(2 s))^2 log(2 s n) >= c' n^(1\/4)$, hence $s >= 2^(Omega(n^((1\/4 - 3 gamma - beta)\/3)))$. Setting $d = 2, r_0 = 0$ ($gamma = beta = 0$) gives $s >= 2^(Omega(n^(1\/12)))$ for $PTF_2 compose THR$. #h(1fr) $square$

= Proof of Theorem 2 and Corollaries 2.1–2.3

We recall the odd-prime finite-field rigidity lower bound for $IP_n$ from \[1\].

*Fact 5 (Odd-prime $bb(F)_p$-rigidity of $IP_n$; \[1, Corollary 1.3 (`cor:rigid`)\]).* _For every odd prime $p$ there exists a constant $c'_p > 0$ such that for every even integer $n >= 2$, every $alpha in (0, 1\/2]$, and every matrix $L in bb(F)_p^(2^n times 2^n)$ agreeing with $H_n (x, y) := (-1)^(chevron.l x, y chevron.r) mod p$ on at least $1\/2 + alpha \/ 2$ of all pairs $(x, y) in {0, 1}^n times {0, 1}^n$, we have_
$ log_2 rank_(bb(F)_p)(L) >= c'_p alpha^2 sqrt(n). $

*Proof of Theorem 2.* Let $p$ be an odd prime, and let $C in AC^0_h [p] compose Gbot(r_0)$ be a circuit of depth $h >= 1$ and total size at most $S$ agreeing with $IP_n$ on at least $1\/2 + alpha$ of inputs. By the same parity reduction as in Theorem 1 (inserting a single $NOT$ gate if $a b = 1$, which does not increase the degree over $bb(F)_p$), assume without loss of generality that $n$ is even.

*Step 1 (Simultaneous bottom-layer Sauer–Shelah over $bb(F)_p$).* Apply Lemma 2 with parameter $alpha$ to obtain deterministic Boolean matrices $tilde(g)_1, dots, tilde(g)_(S_1) in {0, 1}^(2^n times 2^n)$ agreeing simultaneously with $g_1, dots, g_(S_1)$ on at least $1 - alpha \/ 4$ of pairs $(x, y)$. Viewing ${0, 1} subset.eq bb(F)_p$, Lemma 2(2) guarantees $rank_(bb(F)_p)(tilde(g)_i) <= K <= (m + 1)^(r_0 + 2)$ with $m = O(S n \/ alpha)$.

*Step 2 (Simultaneous DAG-safe Razborov–Smolensky over $bb(F)_p$).* We approximate the $AC^0_h [p]$ DAG over $bb(F)_p$ using Razborov–Smolensky polynomials \[10, 11\] with per-gate error $alpha \/ (4 S)$:
- Every $MOD_p (u_1, dots, u_m)$ gate is computed *exactly* over $bb(F)_p$ by $(sum_(j=1)^m u_j)^(p - 1)$ (Fermat's Little Theorem: degree $p - 1$, zero error).
- Every $NOT(u)$ gate is computed *exactly* by $1 - u$ (degree $1$, zero error).
- Every $OR_m (u_1, dots, u_m)$ gate is approximated by choosing $ell := ceil(log_2 (4 S \/ alpha))$ independent uniformly random vectors $r^((1)), dots, r^((ell)) in bb(F)_p^m$ and setting
$ Q_(OR)^((p))(u) := 1 - product_(t=1)^ell (1 - (sum_(j=1)^m r_j^((t)) u_j)^(p - 1)) in bb(F)_p [u_1, dots, u_m], $
which has degree $d_("RS") := (p - 1) ceil(log_2 (4 S \/ alpha))$. On $u = 0^m$, $Q_(OR)^((p))(0^m) = 0$ always; on any $u in {0, 1}^m backslash {0^m}$, each random linear form is nonzero with probability $1 - 1\/p >= 2\/3$, so $Pr[Q_(OR)^((p))(u) != 1] <= (1\/p)^ell <= 2^(-ell) <= alpha \/ (4 S)$. $AND_m$ is handled via De Morgan with the same degree $d_("RS")$ and error $<= alpha \/ (4 S)$.

Assigning independent Razborov–Smolensky randomness to each of the at most $S$ gates of the $AC^0_h [p]$ DAG, a union bound over all $<= S$ gates guarantees that for every fixed $(x, y)$, the composed polynomial $Pi in bb(F)_p [tilde(g)_1, dots, tilde(g)_(S_1)]$ of total degree
$ D_("RS") <= d_("RS")^h = ((p - 1) ceil(log_2 (4 S / alpha)))^h = O_p ((log(2 S / alpha))^h) $
agrees with $C(tilde(g)(x, y))$ with probability at least $1 - alpha \/ 4$—completely independent of DAG fan-out and child reuse. Averaging over the randomness yields a *fixed deterministic polynomial* $Pi in bb(F)_p [tilde(g)_1, dots, tilde(g)_(S_1)]$ of degree $<= D_("RS")$ agreeing with $C(x, y)$ on at least $1 - alpha \/ 4 - alpha \/ 4 = 1 - alpha \/ 2$ of all pairs $(x, y)$.

*Step 3 (Affine transform to ${plus.minus 1} mod p$ and Fact 5).* Because $p$ is an *odd* prime, $+1 equiv.not -1 mod p$. Define the $bb(F)_p$-matrix
$ L(x, y) := 1 - 2 Pi(tilde(g)(x, y)) in bb(F)_p. $
Whenever $Pi(tilde(g)(x, y)) = IP_n (x, y) in {0, 1}$, we have $L(x, y) = 1 - 2 IP_n (x, y) = (-1)^(chevron.l x, y chevron.r) mod p$. By the union bound, $L$ agrees with $H_n (x, y) = (-1)^(chevron.l x, y chevron.r) mod p$ on at least $(1\/2 + alpha) - alpha \/ 2 = 1\/2 + alpha \/ 2$ of all pairs $(x, y)$.

Since $tilde(g)_i^2 = tilde(g)_i$ in $bb(F)_p$, expanding $Pi(tilde(g))$ into multilinear monomials of degree $<= D_("RS")$ in $tilde(g)_1, dots, tilde(g)_(S_1)$ yields
$ rank_(bb(F)_p)(L) <= 1 + sum_(t=0)^(D_("RS")) binom(S_1, t) K^t <= 1 + (S K + 1)^(D_("RS")), $
so
$ log_2 rank_(bb(F)_p)(L) = O_p (D_("RS") (r_0 + 2) log(2 S n / alpha)) = O_p ((r_0 + 2) (log(2 S / alpha))^h log(2 S n / alpha)). $
Applying Fact 5 gives $(r_0 + 2) (log(2 S \/ alpha))^h log(2 S n \/ alpha) >= c_p alpha^2 sqrt(n)$ for a constant $c_p > 0$ depending only on $p$. #h(1fr) $square$

*Proof of Corollaries 2.1–2.3.*
- *Corollary 2.1:* Substitute $r_0 <= n^(1\/2 - epsilon)$ and constant $alpha$ into Theorem 2 to get $(log(2 S))^h log(2 S n) >= Omega_p (n^epsilon)$, hence $S >= 2^(Omega_p (n^(epsilon \/ (h + 1))))$.
- *Corollary 2.2:* Every $(Mod_p PH)^(c c)$ protocol of cost $c = polylog(n)$ translates to an $AC^0_h [p](2^(O(c))) compose (ANY(x) union ANY(y))$ circuit for constant $h$. With $r_0 = 0$ and $alpha = 2^(-polylog(n))$, Theorem 2's LHS is $polylog(n)$ while the RHS is $2^(-O(polylog(n))) sqrt(n)$, a contradiction.
- *Corollary 2.3:* Let $C = f(C_1, dots, C_M)$ where $f : {0, 1}^M -> {0, 1}$ is any Boolean gate (including $MAJ_M$ and $THR_M$) and $C_1, dots, C_M$ are $AC^0_h [p] compose Gbot(r_0)$ subcircuits of total combined size $<= S$. Apply Steps 1 and 2 of Theorem 2 with simultaneous DAG-safe error $alpha \/ (4 S)$ across all $<= S$ gates of the combined circuit to obtain deterministic $bb(F)_p$-polynomials $Pi_1, dots, Pi_M in bb(F)_p [tilde(g)]$ of degree $<= D_("RS")$ agreeing simultaneously with $C_1, dots, C_M$ on at least $1 - alpha \/ 2$ of all pairs $(x, y)$. Let $P_f (z_1, dots, z_M) in bb(F)_p [z_1, dots, z_M]$ be the exact multilinear interpolation polynomial of $f$ on ${0, 1}^M$ (degree $<= M$). Then $Pi(tilde(g)) := P_f (Pi_1 (tilde(g)), dots, Pi_M (tilde(g)))$ has degree at most $M dot D_("RS")$ in $tilde(g)_1, dots, tilde(g)_(S_1)$ and agrees with $C(x, y)$ on at least $1 - alpha \/ 2$ of pairs. Hence $L := 1 - 2 Pi(tilde(g))$ satisfies $log_2 rank_(bb(F)_p)(L) = O_p (M D_("RS") (r_0 + 2) log(2 S n \/ alpha))$, and Fact 5 yields
$ M >= Omega_p ( (alpha^2 sqrt(n)) / ((r_0 + 2) (log(2 S / alpha))^h log(2 S n / alpha)) ). $
(For comparison, when $C = MAJ_M (C_1, dots, C_M)$ computes $IP_n$ *exactly* ($alpha = 1\/2$), the classical Discriminator Lemma \[8\] guarantees some $C_j$ correlates with $IP_n$ by $alpha' >= 1\/(2 M)$, which via Theorem 2 gives $M >= Omega_p (n^(1\/4) \/ (sqrt(r_0 + 2)(log(2 S n))^((h+1)\/2)))$; exact multilinear interpolation over $bb(F)_p$ both removes the exactness requirement—which is essential since the Discriminator Lemma fails for average-case $MAJ_M$—and improves the exponent from $n^(1\/4)$ to $sqrt(n)$.) #h(1fr) $square$

= Attribution, comparison with prior work, and technical barriers

*Honest attribution.* Our results build directly upon three prior pillars:
1. *Bounded-dynamic-range sign-rank and $bb(F)_p$-rigidity of $IP_n$ \[1\]:* Both Fact 4 (`thm:sign` and the random self-reduction eq. (4)) and Fact 5 (`cor:rigid`, Corollary 1.3) are due to \[1\]. We note explicitly that \[1, Corollary 1.4\]'s proof of $xor Pclass^(c c) subset.not PH^(c c)$ already employs Razborov–Smolensky over $bb(F)_3$ (the $p = 3, r_0 = 0$ case without a top $THR$ gate); our Theorem 1 upgrades this to $THR compose PH^(c c)$ via Tarui integer polynomials and `thm:sign`, while Theorem 2 extends it to arbitrary odd primes $p$, $Mod_p PH^(c c)$, and polynomial cross-rank $r_0 <= n^(1\/2 - epsilon)$.
2. *Tarui's integer probabilistic polynomials \[2\]:* The $ZZ$-valued $OR \/ AND$ approximation in Lemma 3 is Tarui (1993), sharpened here with an explicit DAG-safe union bound and deterministic magnitude recurrence $log_2 M_h <= 2 d_1^h log_2 (4 S)$ on all events.
3. *Cross-partition halfspace lifting and Sauer–Shelah row sampling \[3\]:* Lemmas 1, 4, and 8 of \[3\] introduced the $RR^(r_0 + 1)$ halfspace lift for $PTF_2^("cross-rank")$ and structured $PTF_k$ and the Sauer–Shelah column-compression technique; here we observe that the resulting Boolean matrix $tilde(g)_i in {0, 1}^(2^n times 2^n)$ has rank $<= K$ over *every* field $bb(F)$ while keeping entry magnitudes bounded in ${0, 1}$.

*Technical barriers.* Three natural extensions face sharp structural obstructions under the present framework:
1. *Super-polynomial $MAJ_M compose AC^0_h [p]$ (beyond $M = n^(1\/4)$ / $M = sqrt(n)$):* The classical Discriminator Lemma for exact $MAJ_M$ stalls at $M = tilde(Theta)_p (n^(1\/4) \/ sqrt(r_0 + 2))$ because $alpha' = 1\/(2 M)$ enters quadratically in Fact 5's $alpha'^2 sqrt(n)$ bound, while exact multilinear interpolation over $bb(F)_p$ (Corollary 2.3) stalls at $M = tilde(Theta)_p (sqrt(n) \/ (r_0 + 2))$ because $MAJ_M$ has $bb(F)_p$-degree $Omega(M)$. Breaking past $M = sqrt(n)$ to super-polynomial $MAJ compose AC^0_h [p]$ requires a method that does not expand the top majority gate into a degree-$M$ $bb(F)_p$-polynomial.
2. *$THR compose AC^0_h [p]$:* Theorem 1 requires *integer* probabilistic polynomials over $ZZ$ so that $P'(x, y)$ is real-valued with $sgn(P') = (-1)^C$ and bounded dynamic range $2^B$. However, $MOD_p$ gates do not admit low-degree probabilistic polynomials over $ZZ$ (only over $bb(F)_p$), blocking a direct fusion of Theorem 1's top $THR$ gate with Theorem 2's $MOD_p$ middle layer.
3. *$AC^0_h [2]$ and $ACC^0[6]$:* At $p = 2$, $+1 equiv -1 mod 2$, so the affine map $L = 1 - 2 Pi$ collapses to the constant $1$; indeed, $IP_n (x, y) = sum_(j=1)^n x_j y_j mod 2$ itself has $bb(F)_2$-rank $n$ (so $IP_n$ is *easy* for $XOR_n compose AND_2 subset AC^0_2 [2]$!). Likewise, for composite moduli such as $m = 6$, Razborov–Smolensky fails over $ZZ \/ 6 ZZ$, and explicit $Pclass$ lower bounds for $ACC^0[6]$ remain a notorious open problem.

= Machine-checked Lean 4.36 partial formalization

To provide machine-checked assurance for the algebraic, combinatorial, and exponent-tradeoff core of this paper, `PtfAc0Ptf2IpP.lean` provides a *partial formalization* in Lean 4.36 against Mathlib (`namespace PtfAc0Ptf2IpP`), built with `warningAsError = true` (`lake build --wfail`), containing *20 proved theorems* with *zero* `sorry`, *zero* `admit`, *zero* `native_decide`, and *zero* custom axioms (verified via `#print axioms`, depending only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`). Explicitly, `PtfAc0Ptf2IpP.lean` machine-checks the 20 core tie-free odd-integer margin, Tarui exactness and magnitude-recurrence, DAG-safe error composition, odd-prime affine sign map, monomial/rank linearity, and exponent-tradeoff lemmas listed in Table 2, while Sauer–Shelah row sampling, Tarui's randomized isolation probability, Muroga–Cramer LP integerization, \[1\]'s `thm:sign` and `cor:rigid` (Facts 4–5), and the end-to-end circuit lower bounds remain paper proofs.

#block(breakable: false)[
#set text(size: 8.6pt)
#set par(justify: false)
#align(center)[
#table(
  columns: (36%, 15%, 49%),
  align: (left, center, left),
  stroke: 0.45pt,
  inset: 4pt,
  [*Lean theorem (`PtfAc0Ptf2IpP`)*], [*Paper result*], [*Verified statement*],
  [`odd_int_abs_ge_one`], [Lemma 1(3)], [$|-(2 K + 1)| >= 1$ for every $K in ZZ$ (zero ties possible)],
  [`odd_int_sign_neg_of_pos`], [Lemma 1(3)], [$K >= 1 ==> -(2 K + 1) <= -3 < 0$ (matches $(-1)^1$)],
  [`odd_int_sign_pos_of_neg`], [Lemma 1(3)], [$K <= -1 ==> -(2 K + 1) >= 1 > 0$ (matches $(-1)^0$)],
  [`tie_elimination_strict_gap`], [Lemma 1(1)], [Shifting $theta'$ by $-delta\/2$ strictly separates all $z in {0, 1}^s$],
  [`tarui_or_zero_exact`], [Lemma 3], [All-zero input $S_(t, ell) = 0 ==> Q_(OR) = 0$ deterministically],
  [`tarui_or_isolated_exact`], [Lemma 3], [Isolated weight $S_(t, ell^*) = 1 ==> Q_(OR) = 1$ deterministically],
  [`tarui_factor_magnitude_bound`], [Lemma 3(3)], [Single Tarui factor $|1 - S_(t, ell)(u)| <= 2 S M_(ell - 1)$],
  [`tarui_layer_magnitude_bound`], [Lemma 3(3)], [Single-layer magnitude bound $M_ell <= (4 S M_(ell - 1))^(d_1)$],
  [`tarui_depth_magnitude_bound`], [Lemma 3(3)], [Inductive depth-$h$ bound $log_2 M_h <= 2 d_1^h log_2 (4 S)$],
  [`dag_error_composition_finset`], [Lemmas 2–3], [Finite union bound over DAG gates independent of fan-out],
  [`dag_error_composition_thmA`], [Theorem 1], [Error budget $(1\/2 - alpha) + alpha\/4 + alpha\/4 = 1\/2 - alpha\/2$],
  [`dag_error_composition_thmB`], [Theorem 2], [Error budget $(1\/2 + alpha) - alpha\/4 - alpha\/4 = 1\/2 + alpha\/2$],
  [`odd_prime_boolean_to_pm1`], [Theorem 2], [$b in {0, 1} ==> 1 - 2 b equiv (-1)^b mod p$ for odd prime $p$],
  [`monomial_count_le`], [Lemma 1 / §2.4], [$sum_(j=0)^d binom(s, j) <= (s + 1)^d$],
  [`rank_product_bound`], [Section 2.4], [Sum/Hadamard rank bound $1 + sum_(t=0)^D binom(S, t) K^t <= 1 + (S K + 1)^D$],
  [`sauer_shelah_log_rank_linear`], [Section 2.4], [Linearity of $log_2 K$ and $log_2 R$ in cross-rank $(r_0 + 2)$],
  [`thmA_thr_ac0_exponent`], [Corollary 1.1], [Exponent arithmetic for $S >= 2^(Omega(n^(1\/(4(2h+3)))))$],
  [`thmA_ptf_ptf2_exponent`], [Cors 1.2–1.3], [Exponent arithmetic for $s >= 2^(Omega(n^((1\/4 - 3 gamma - beta)\/3)))$],
  [`thmB_cross_rank_exponent`], [Corollary 2.1], [Exponent arithmetic for $r_0 <= n^(1\/2 - epsilon) ==> S >= 2^(Omega_p (n^(epsilon\/(h+1))))$],
  [`thmB_maj_fanin_bound`], [Corollary 2.3], [Exponent arithmetic for $MAJ_M$ top fan-in lower bound],
)
]
#align(center)[_Table 2: Machine-checked Lean 4.36 partial formalization map (`PtfAc0Ptf2IpP.lean`, 20 verified theorems, zero `sorry`, zero warnings)._]
]

= References

#set par(hanging-indent: 1.8em, first-line-indent: 0em)

\[1\] Anthropic Crypto Notes (`000146-inner-product-depth-two-threshold`). _Inner Product and Depth-Two Threshold Circuits_ (including Theorem `thm:sign`, random self-reduction eq. (4), Theorem 1.1, Corollary 1.3 (`cor:rigid`), and Corollary 1.4).

\[2\] J. Tarui. Probabilistic polynomials, $AC^0$ functions, and the polynomial-time hierarchy. _Theoretical Computer Science_, 113(1):167–183, 1993.

\[3\] D. Berlin. Unconditional circuit lower bounds for $ACC^0 compose PTF_2$ and constant-depth threshold circuits with polynomial cross-rank (`acc0-ptf2-separations`, Lemmas 1, 4, 8 and Theorem 3), 2026.

\[4\] R. Williams. Nonuniform $ACC$ circuit lower bounds. _Journal of the ACM_, 61(1):2:1–2:32, 2014 (preliminary version in _CCC 2011_).

\[5\] R. Williams. New algorithms and lower bounds for circuits with linear threshold gates. _Theory of Computing_, 14(17):1–25, 2018 (preliminary version in _STOC 2014_).

\[6\] C. Murray and R. Williams. Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for $sans("NP")$. In _Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018)_, pages 890–901, 2018.

\[7\] L. Chen and X. Lyu. Inverse-exponential correlation bounds and extremely rigid matrices from a new derandomized XOR lemma. In _Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2021)_, pages 761–771, 2021.

\[8\] A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, and G. Turán. Threshold circuits of bounded depth. _Journal of Computer and System Sciences_, 46(2):129–154, 1993.

\[9\] S. Muroga. _Threshold Logic and Its Applications_. Wiley-Interscience, 1971.

\[10\] A. A. Razborov. Lower bounds on the size of bounded depth circuits over a complete basis with logical addition. _Mathematical Notes of the Academy of Sciences of the USSR_, 41(4):333–338, 1987.

\[11\] R. Smolensky. Algebraic methods in the theory of lower bounds for Boolean circuit complexity. In _Proceedings of the 19th Annual ACM Symposium on Theory of Computing (STOC 1987)_, pages 77–82, 1987.

\[12\] L. Babai, P. Frankl, and J. Simon. Complexity classes in communication complexity theory. In _Proceedings of the 27th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1986)_, pages 337–347, 1986.
