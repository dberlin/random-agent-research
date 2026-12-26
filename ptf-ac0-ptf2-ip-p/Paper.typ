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

*Abstract.* We establish unconditional, fixed-depth average-case exponential lower bounds for the explicit polynomial-time function *Inner Product modulo $2$*, $IP_n (x, y) = chevron.l x, y chevron.r mod 2 in Pclass$, against two broad families of constant-depth circuits with arbitrary-real-weight bottom threshold gates of bounded cross-partition rank (on a single common bipartition $(x, y)$) and arbitrary intra-block preprocessing ($ANY(x) union ANY(y)$). Fusing the bounded-dynamic-range sign-rank and finite-field rigidity lower bounds for $IP_n$ of \[1\], Tarui's integer probabilistic polynomials over $ZZ$ \[2\], and Sauer–Shelah cross-partition row sampling \[3\], we prove:

1. *Explicit $Pclass$ lower bounds for $PTF_d compose AC^0_h compose Gbot(r_0)$ (Theorem 1).* For each fixed depth $h >= 0$, there exists a constant $c_h > 0$ such that any circuit of total size $S$ in $PTF_d compose AC^0_h compose Gbot(r_0)$ agreeing with $IP_n$ on at least $1\/2 + alpha$ of uniform inputs in ${0, 1}^n times {0, 1}^n$ satisfies
$ alpha^(-6) log(2\/alpha) dot d^3 (r_0 + 2) dot (log(2 S))^(h + 2) (log(2 S \/ alpha))^h log(2 S n \/ alpha) >= c_h n^(1\/4), $
with an accompanying depth-uniform form replacing $(log(2 S))^h (log(2 S \/ alpha))^h$ by $min(D, S)$ (where $D = d_1^h$). In particular:
  - For $THR compose AC^0_h compose (ANY(x) union ANY(y))$ and $THR compose AC^0_h compose THR$ at fixed $h >= 0$ and polynomial advantage $alpha = c_0 n^(-a)$ ($c_0 in (0, 1\/2]$, $0 <= a < 1\/24$), $log(2 S) = Omega_(h, a, c_0)((n^(1\/4 - 6 a) \/ log n)^(1\/(2 h + 3)))$ (omitting the $log n$ loss when $a = 0$, giving $S >= 2^(Omega_(h, c_0)(n^(1\/(4(2h+3)))))$). Under the explicit bounded-top-fan-in communication model defined in Section 1.1, this excludes every fixed $a in [0, 1\/24)$ and $c_0 in (0, 1\/2]$ at quasipolynomial size and fixed depth, yielding average-case and exact $xor Pclass^(c c) subset.not (THR compose PH)^(c c)$. (By contrast, a size-$(n+1)$ $THR compose THR$ circuit achieves advantage $Omega(1\/sqrt(n))$ on $IP_n$, precluding inverse-subexponential advantage bounds.)
  - For $THR compose PTF_2^("cross-rank" <= n^beta)$ ($beta < 1\/4$)—and identically for structured $PTF_k$ gates of Waring, CP, or shared-form Tucker cross-rank $<= n^beta$—constant-advantage approximation requires $s >= 2^(Omega(n^((1\/4 - beta)\/3)))$.
  - For $PTF_d compose PTF_2^("cross-rank" <= r_0)$ with $d <= C_d n^gamma$, $r_0 <= C_r n^beta$, and $alpha = c_0 n^(-a)$ ($c_0 in (0, 1\/2]$, $3 gamma + beta + 6 a < 1\/4$), $log(2 s) = Omega_(gamma, beta, a, c_0, C_d, C_r)((n^(1\/4 - 3 gamma - beta - 6 a) \/ log n)^(1\/3))$, including $s >= 2^(Omega(n^(1\/12)))$ at constant advantage for $PTF_2 compose THR$.

2. *Explicit $Pclass$ lower bounds for $AC^0_h [p] compose Gbot(r_0)$ for every odd prime $p$ (Theorem 2).* For every odd prime $p$ and each fixed depth $h >= 1$, there exists a constant $c_(p, h) > 0$ such that any $AC^0_h [p] compose Gbot(r_0)$ circuit of total size $S$ agreeing with $IP_n$ on at least $1\/2 + alpha$ of uniform inputs satisfies
$ (r_0 + 2) (log(2 S \/ alpha))^h log(2 S n \/ alpha) >= c_(p, h) alpha^2 sqrt(n), $
with an accompanying depth-uniform form $(r_0 + 2) min(D_("RS"), S) log(2 S n \/ alpha) >= c' alpha^2 sqrt(n)$. For $r_0 <= C_r n^beta$ and $alpha = c_0 n^(-a)$ ($c_0 in (0, 1\/2]$, $beta + 2 a < 1\/2$), this gives $log(2 S) = Omega_(p, h, a, beta, c_0, C_r)(n^((1\/2 - beta - 2 a)\/(h + 1)))$. This provides an odd-$p$ explicit-$Pclass$ counterpart to the characteristic-$2$ $ENP$ separation of \[3, Theorem 3\] (where $IP_n$ is easy), establishes average-case and exact $xor Pclass^(c c) subset.not (Mod_p PH)^(c c)$ (excluding every fixed $a in [0, 1\/4)$ and $c_0 in (0, 1\/2]$), and yields top-fan-in lower bounds $M >= Omega_(p, h)(alpha^2 sqrt(n) \/ ((r_0 + 2)(log(2 S \/ alpha))^h log(2 S n \/ alpha)))$ for $ANY_M compose AC^0_h [p] compose Gbot(r_0)$.

Three technical subtleties are treated explicitly: (i) tie-free Muroga–Cramer integerization of real-weight $PTF_d$ gates via the full-rank signed inclusion matrix, guaranteeing an *always odd* integer sign-matrix $|P'(x,y)| >= 1$ everywhere; (ii) *simultaneous DAG-safe* error composition via union bounds over all $<= S$ gates so arbitrary fan-out and child reuse cannot amplify error; and (iii) exact decoupling (combining Boolean column partitions with exact multilinear interpolation when $D > S$) showing that $log_2 B = O(d log(2 S))$ is uniform in $h, alpha, r_0$, so $(r_0 + 2)$ enters strictly linearly. Selected scalar and finite-set lemmas supporting these arguments are machine-checked in Lean 4.36 (`PtfAc0Ptf2IpP.lean`, 20 verified theorems, zero `sorry`, zero warnings; Section 6), while all circuit-model, probabilistic, LP-integerization, and analytical lower-bound reductions are proved on paper.

= Introduction and main results

Proving exponential lower bounds for explicit polynomial-time functions against depth-two threshold circuits ($THR compose THR$) and constant-depth circuits augmented with modular or quadratic threshold gates is a central challenge in circuit and communication complexity. While Williams's algorithmic method \[4, 5\] and its extensions \[3, 6, 7\] have yielded powerful separations against $ACC^0 compose THR$, $ACC^0 compose PTF_2$, and $AC^0[2] compose PTF_2$, those lower bounds apply to non-explicit classes such as $sans("NQP")$ or $ENP$. Conversely, explicit $Pclass$ lower bounds for *Inner Product modulo $2$*, $IP_n (x, y) = chevron.l x, y chevron.r mod 2$, were recently advanced in \[1\] (with parallel rigidity and $PH^(c c)$ results credited to Cao–Qi–Wang \[13\], and an odd-$p$ $AC^0[p]$ above $THR$/rectangles bound stated in Williams \[14\]), which proved exponential average-case lower bounds for $THR compose THR$ (Theorem 1.1), finite-field rigidity of $(-1)^(chevron.l x, y chevron.r)$ in every characteristic $!= 2$ (Corollary 1.3), and the exact communication separation $xor Pclass^(c c) subset.not PH^(c c)$ (Corollary 1.4).

In this paper, we fuse three ingredients—the sign-rank and finite-field rigidity theorems for $IP_n$ of \[1\], Tarui's integer probabilistic polynomials over $ZZ$ for $AC^0_h$ \[2\], and Sauer–Shelah cross-partition row sampling for low-cross-rank real-weight threshold gates \[3, Lemma 8\]—to obtain unified, fixed-depth explicit $Pclass$ average-case exponential lower bounds against both $PTF_d compose AC^0_h compose Gbot(r_0)$ and $AC^0_h [p] compose Gbot(r_0)$ (for every odd prime $p$), extending the bottom layer to arbitrary-real-weight quadratic (and structured higher-degree) threshold gates of polynomial cross-rank together with arbitrary intra-block preprocessing $ANY(x) union ANY(y)$.

== Circuit models, cross-rank, and communication classes

Fix $n >= 1$ and consider inputs $(x, y) in {0, 1}^n times {0, 1}^n$ (total input length $2n$) under *one common* balanced bipartition $(x, y)$ shared by every gate in the circuit. The explicit target function in $Pclass$ is
$ IP_n (x, y) := (sum_(j=1)^n x_j y_j) mod 2 in {0, 1}, $
with sign matrix $H_n (x, y) := (-1)^(chevron.l x, y chevron.r) in {-1, +1}$. A Boolean circuit $C : {0, 1}^n times {0, 1}^n -> {0, 1}$ *$(1\/2 + alpha)$-approximates* $IP_n$ (or has *advantage* $alpha in (0, 1\/2]$) with respect to the uniform distribution over independent $(x, y) in {0, 1}^n times {0, 1}^n$ if
$ Pr_(x, y in {0, 1}^n)[C(x, y) = IP_n (x, y)] >= 1 / 2 + alpha. $

We define the gate families, circuit size convention, and communication classes as follows:
- *Bottom layer $Gbot(r_0)$ (bounded cross-partition rank on the common $x | y$ partition):*
  1. A *cross-rank-$<= r_0$ threshold gate* computes
  $ g(x, y) = bb(1)[f(x) + sum_(j=1)^(r_0) u_j (x) v_j (y) + h(y) >= 0] in {0, 1}, $
  where $f, u_1, dots, u_(r_0) : {0, 1}^n -> RR$ and $h, v_1, dots, v_(r_0) : {0, 1}^n -> RR$ are *arbitrary* real-valued functions of $x$ alone and $y$ alone (arbitrary real weights, zero margin). This strictly generalizes *$PTF_2^("cross-rank" <= r_0)$ gates* $bb(1)[f(x) + x^T A y + h(y) >= 0]$ with $rank_(RR)(A) <= r_0$ (factoring $A = U V^T$ over $RR$), as well as every linear threshold gate $THR$ ($r_0 = 0$) and every unary local gate in $ANY(x) union ANY(y)$ ($r_0 = 0$).
  2. *Structured $PTF_k$ gates:* Any degree-$k$ real polynomial threshold gate $bb(1)[p(x, y) >= 0]$ on the common partition $(x, y)$ lies in $Gbot(r_0)$ whenever its mixed terms admit a real cross-rank decomposition of rank $<= r_0$. Splitting each real affine form as $ell(x, y) = ell_x (x) + ell_y (y)$ and absorbing pure-$x$ and pure-$y$ terms into $f(x)$ and $h(y)$ yields elementary real expansions (with no integer-coefficient assumption or rounding) for:
    - *Waring rank $R$* ($p = sum_(m=1)^R c_m ell_m (x, y)^k$): each binomial expansion $(ell_(m, x) + ell_(m, y))^k$ contributes at most $k - 1$ mixed terms, so $r_0 <= (k - 1) R$;
    - *CP rank $R$* ($p = sum_(m=1)^R c_m product_(j=1)^k ell_(m, j)(x, y)$): each product contributes at most $2^k - 2$ proper nonempty mixed subsets, so $r_0 <= (2^k - 2) R$;
    - *Shared-form Tucker rank $R$* ($p(x, y) = q(ell_1 (x, y), dots, ell_R (x, y))$ for a degree-$k$ real polynomial $q$ in $R$ shared affine forms): grouping mixed terms by the $x$-side multi-index $alpha in NN^R$ of degree $1 <= |alpha| <= k - 1$ yields at most $binom(R + k - 1, k - 1) - 1$ cross terms, so $r_0 <= binom(R + k - 1, k - 1) - 1$.
- *Middle layer $AC^0_h$ and $AC^0_h [p]$:*
  - An *$AC^0_h$ circuit* ($h >= 0$) is a directed acyclic graph (DAG) of depth $h$ consisting of unbounded fan-in $AND$ and $OR$ gates and *unary* $NOT$ gates (with arbitrary fan-out and child reuse). When $h = 0$, the middle layer is empty and bottom gates feed directly into the top gate.
  - An *$AC^0_h [p]$ circuit* ($h >= 1$, $p$ an odd prime) is a DAG of depth $h$ consisting of unbounded fan-in $AND$, $OR$, and $MOD_p$ gates and unary $NOT$ gates, where $MOD_p (z_1, dots, z_m) = 1$ iff $sum_(j=1)^m z_j equiv.not 0 mod p$.
- *Top layer $PTF_d$:*
  - A *real-weight $PTF_d$ gate* of fan-in $s$ computes $h(z) = bb(1)[sum_(|I| <= d) w'_I product_(i in I) z_i >= theta'] in {0, 1}$ on $z in {0, 1}^s$ for arbitrary real weights $w'_I in RR$ and threshold $theta' in RR$ (zero margin). When $d = 1$, $PTF_1 = THR$.
- *Circuit size $S$ and fan-in hygiene:* Total circuit size $S >= 2$ counts *all distinct Boolean signals* in the circuit—all $S_1$ bottom gates (including any local input/preprocessing gates), all middle gates, and the top gate—so every gate has at most $S$ distinct predecessors. Repeated children of any $AND$ or $OR$ gate (and repeated arguments of the top $PTF_d$ gate) are collapsed by Boolean idempotence before bounding fan-in; repeated inputs to a $MOD_p$ gate are combined as integer coefficients modulo $p$. When $h = 0$, $S = s + 1$ where $s$ is the top fan-in. Throughout, $log$ denotes $log_2$ unless written $ln$.
- *Communication complexity classes:*
  - A *cost-$c$ $PH^(c c)$ (resp. $(Mod_p PH)^(c c)$) protocol* of fixed depth $h_0 >= 1$ consists of $h_0$ alternating quantifier blocks ($exists \/ forall$, resp. $exists \/ forall \/ Mod_p$), each quantifying over a witness string of bit-length at most $c$, feeding a deterministic two-party leaf protocol of communication cost at most $c$ \[12\]. Each leaf protocol's accepting transcripts partition into at most $2^c$ monochromatic rectangles (each an $AND_2$ of two local predicates in $ANY(x) union ANY(y)$), so unrolling $h_0 = O(1)$ blocks yields an $AC^0_(h_0 + 2)$ (resp. $AC^0_(h_0 + 2)[p]$) circuit of total size $2^(O(c))$ over $ANY(x) union ANY(y)$.
  - A *cost-$c$ $(THR compose PH)^(c c)$ protocol* of fixed depth $h_0$ applies an input-independent real-weighted linear threshold gate of fan-in at most $2^c$ to outputs of cost-$c$ $PH^(c c)$ subprotocols. Crucially, the logarithm of the top fan-in is charged to the cost $c$ (an uncharged unlimited top fan-in would trivially compute any Boolean function as a threshold over its accepting point rectangles).
  - *Average-case guarantee:* All communication noncontainments below hold with respect to the *uniform distribution* over independent $(x, y) in {0, 1}^n times {0, 1}^n$ (not merely worst-case randomized protocols), and imply the corresponding exact separations.
  - *Membership $IP_n in xor Pclass^(c c)$:* Writing $IP_n (x, y) = xor.big_(i=1)^n (x_i and y_i)$ as the parity of $n$ rectangles, a cost-$O(log n)$ $xor Pclass^(c c)$ protocol nondeterministically guesses an index $i in [n]$ using $ceil(log_2 n)$ bits (rejecting unused encodings) and verifies $x_i = y_i = 1$ in $O(1)$ bits of communication.

== Main theorems and corollaries

Our first main theorem gives a unified fixed-depth explicit $Pclass$ average-case tradeoff for $PTF_d compose AC^0_h compose Gbot(r_0)$.

*Theorem 1 (Explicit $Pclass$ lower bound for $PTF_d compose AC^0_h compose Gbot(r_0)$).* _For each fixed integer $h >= 0$, there exists a constant $c_h > 0$ such that for all integers $n >= 2$, $d >= 1$, $r_0 >= 0$, $S >= 2$, and every $alpha in (0, 1\/2]$, if a $PTF_d compose AC^0_h compose Gbot(r_0)$ circuit of total size at most $S$ agrees with $IP_n (x, y)$ on at least $1\/2 + alpha$ of uniform inputs in ${0, 1}^n times {0, 1}^n$, then_
$ alpha^(-6) log(2 / alpha) dot d^3 (r_0 + 2) dot (log(2 S))^(h + 2) (log(2 S / alpha))^h log(2 S n / alpha) >= c_h n^(1\/4). $
_Moreover, with $d_1 := ceil(log_(6\/5)(4 S \/ alpha))(ceil(log_2 (S + 1)) + 1)$ and $D := d_1^h$, the proof yields the depth-uniform bound_
$ alpha^(-6) log(2 / alpha) dot d^3 (r_0 + 2) dot (log(2 S))^2 min(D, S) log(2 S n / alpha) >= c n^(1\/4) $
_for an absolute constant $c > 0$ independent of $h$._

Specializing Theorem 1 yields three families of corollaries.

*Corollary 1.1 ($THR compose AC^0_h compose (ANY(x) union ANY(y))$, $THR compose AC^0_h compose THR$, and $xor Pclass^(c c) subset.not (THR compose PH)^(c c)$).* _Fix an integer $h >= 0$, a constant $c_0 in (0, 1\/2]$, and a constant $a in [0, 1\/24)$. Any $THR compose AC^0_h compose (ANY(x) union ANY(y))$ or $THR compose AC^0_h compose THR$ circuit that $(1\/2 + c_0 n^(-a))$-approximates $IP_n$ requires size $S$ satisfying_
$ log(2 S) = Omega_(h, a, c_0) ((n^(1\/4 - 6 a) / (log n))^(1\/(2 h + 3))) $
_(omitting the $log n$ loss when $a = 0$, i.e., $S >= 2^(Omega_(h, c_0)(n^(1\/(4(2 h + 3)))))$). In communication complexity, for every fixed depth $h_0$, every $c_0 in (0, 1\/2]$, and every fixed $a in [0, 1\/24)$, $IP_n in xor Pclass^(c c)$ cannot be $(1\/2 + c_0 n^(-a))$-approximated under the uniform distribution by $(THR compose PH)^(c c)$ protocols of cost $polylog(n)$ (and in particular at constant advantage $a = 0$); hence both average-case and exact_
$ xor Pclass^(c c) subset.not (THR compose PH)^(c c). $

*Remark (Sharp counterexample against inverse-subexponential advantage for $THR compose THR$).* _No super-linear lower bound can hold for $THR compose THR$ (or $(THR compose PH)^(c c)$) at advantage $alpha = o(1\/sqrt(n))$, let alone inverse-subexponential advantage. Indeed, let $W(x, y) := sum_(i=1)^n x_i y_i in {0, dots, n}$ and $C_t (x, y) := bb(1)[W(x, y) >= t]$. Each $C_t$ is a size-$(n + 1)$ $THR compose THR$ circuit (its $n$ children are $AND_2$ gates, hence rectangles indexed by $O(log n)$ bits). Setting $rho_t := Ex[(-1)^(W + C_t)]$, we have $|rho_t - rho_(t+1)| = 2 Pr[W = t]$. At a mode $t$ of $W ~ op("Bin")(n, 1\/4)$, $Pr[W = t] = Omega(1\/sqrt(n))$ (and even trivially $max_t Pr[W = t] >= 1\/(n + 1)$). Thus at least one of $C_t, C_(t+1)$ (possibly complemented by negating the top threshold) agrees with $IP_n$ on at least $1\/2 + Omega(1\/sqrt(n))$ of inputs. Our polynomial advantage regime $a < 1\/24$ in Corollary 1.1 is consistent with this barrier._

*Corollary 1.2 (Polynomial cross-rank $THR compose PTF_2^("cross-rank")$ and structured $PTF_k$).* _For every constant $beta in [0, 1\/4)$ and constant $alpha in (0, 1\/2]$, any $THR compose Gbot(n^beta)$ circuit—in particular $THR compose PTF_2^("cross-rank" <= n^beta)$ with arbitrary real weights, zero margin, and arbitrary intra-block functions $f_i (x), h_i (y)$, or $THR compose PTF_k$ of real Waring rank $(k - 1) R <= n^beta$, real CP rank $(2^k - 2) R <= n^beta$, or shared-form Tucker rank $binom(R + k - 1, k - 1) - 1 <= n^beta$—that $(1\/2 + alpha)$-approximates $IP_n$ requires top fan-in_
$ s >= 2^(Omega_(alpha, beta)(n^((1\/4 - beta)\/3))). $

*Corollary 1.3 (Polynomial-degree top gate $PTF_d compose THR$ and $PTF_d compose PTF_2^("cross-rank")$).* _For all constants $gamma, beta, a >= 0$ with $3 gamma + beta + 6 a < 1\/4$, any $c_0 in (0, 1\/2]$, and any explicit constants $C_d, C_r >= 1$, any $PTF_d compose Gbot(r_0)$ circuit with $d <= C_d n^gamma$ and $r_0 <= C_r n^beta$ that $(1\/2 + c_0 n^(-a))$-approximates $IP_n$ requires top fan-in $s$ satisfying_
$ log(2 s) = Omega_(gamma, beta, a, c_0, C_d, C_r) ((n^(1\/4 - 3 gamma - beta - 6 a) / (log n))^(1\/3)) $
_(omitting the $log n$ factor when $a = 0$, giving $s >= 2^(Omega_(gamma, beta, c_0, C_d, C_r)(n^((1\/4 - 3 gamma - beta)\/3)))$). In particular, setting $d = 2, r_0 = 0$ ($gamma = beta = 0, C_d = 2$), constant-advantage approximation by $PTF_2 compose THR$ (and $PTF_d compose THR$ for any constant $d$) requires top fan-in $s >= 2^(Omega_(d, c_0)(n^(1\/12)))$._

Our second main theorem upgrades the middle layer to $AC^0_h [p]$ for any odd prime $p$ and doubles the cross-rank exponent from $1\/4$ to $1\/2$.

*Theorem 2 (Explicit $Pclass$ lower bound for $AC^0_h [p] compose Gbot(r_0)$, odd prime $p$).* _For every odd prime $p$ and each fixed integer $h >= 1$, there exists a constant $c_(p, h) > 0$ such that for all integers $n >= 1$, $r_0 >= 0$, $S >= 2$, and every $alpha in (0, 1\/2]$, if an $AC^0_h [p] compose Gbot(r_0)$ circuit of depth $h$ and total size at most $S$ agrees with $IP_n (x, y)$ on at least $1\/2 + alpha$ of uniform inputs in ${0, 1}^n times {0, 1}^n$, then_
$ (r_0 + 2) (log(2 S / alpha))^h log(2 S n / alpha) >= c_(p, h) alpha^2 sqrt(n). $
_Moreover, with $D_("RS") := ((p - 1) ceil(log_2 (4 S \/ alpha)))^h$, the proof yields the depth-uniform bound_
$ (r_0 + 2) min(D_("RS"), S) log(2 S n / alpha) >= c' alpha^2 sqrt(n) $
_for an absolute constant $c' > 0$ independent of $p$ and $h$._

*Corollary 2.1 (Explicit $Pclass$ high cross-rank and polynomial advantage).* _For every odd prime $p$, fixed integer $h >= 1$, constants $beta, a >= 0$ with $beta + 2 a < 1\/2$, $c_0 in (0, 1\/2]$, and $C_r >= 1$, any $AC^0_h [p] compose Gbot(r_0)$ circuit with $r_0 <= C_r n^beta$ that $(1\/2 + c_0 n^(-a))$-approximates $IP_n in Pclass$ requires size $S$ satisfying_
$ log(2 S) = Omega_(p, h, a, beta, c_0, C_r)(n^((1\/2 - beta - 2 a)\/(h + 1))). $
_In particular, at constant advantage $alpha = c_0 in (0, 1\/2]$ ($a = 0$) and $r_0 <= n^(1\/2 - epsilon)$ ($epsilon in (0, 1\/2)$), $S >= 2^(Omega_(p, h, c_0)(n^(epsilon \/ (h + 1))))$. This provides an odd-$p$ explicit-$Pclass$ counterpart to the characteristic-$2$ $ENP$ lower bound of \[3, Theorem 3\] (which treats modulus $p = 2$, where $IP_n$ is easy, with cross-rank up to $n^(1 - epsilon)$)._

*Corollary 2.2 (Average-case and exact $xor Pclass^(c c) subset.not (Mod_p PH)^(c c)$).* _For every odd prime $p$, fixed depth $h_0$, every $c_0 in (0, 1\/2]$, and every fixed $a in [0, 1\/4)$, $IP_n in xor Pclass^(c c)$ cannot be $(1\/2 + c_0 n^(-a))$-approximated under the uniform distribution by $(Mod_p PH)^(c c)$ protocols of cost $polylog(n)$ (and in particular at constant advantage $a = 0$); hence both average-case and exact_
$ xor Pclass^(c c) subset.not (Mod_p PH)^(c c). $

*Corollary 2.3 (Top fan-in lower bound for $ANY_M compose AC^0_h [p] compose Gbot(r_0)$, including $MAJ_M$ and $THR_M$).* _For every odd prime $p$ and fixed integer $h >= 1$, let $C = f(C_1, dots, C_M)$ where $f : {0, 1}^M -> {0, 1}$ is any Boolean gate of fan-in $M >= 1$ (in particular $MAJ_M$ or $THR_M$) and $C_1, dots, C_M$ are $AC^0_h [p] compose Gbot(r_0)$ subcircuits of total combined size at most $S$. If $C$ agrees with $IP_n$ on at least $1\/2 + alpha$ of uniform inputs, then exact multilinear interpolation of $f$ over $bb(F)_p$ yields_
$ M >= Omega_(p, h) ( (alpha^2 sqrt(n)) / ((r_0 + 2) (log(2 S / alpha))^h log(2 S n / alpha)) ). $
_In particular, for fixed $h$, quasipolynomial (or $log S = polylog(n)$) size $S$, and constant $alpha$ (including exact computation $alpha = 1\/2$), $M >= tilde(Omega)_(p, h)(sqrt(n) \/ (r_0 + 2))$. Whenever the classical Discriminator Lemma \[8\] bound $Omega_(p, h)(n^(1\/4) \/ (sqrt(r_0 + 2)(log(2 S n))^((h+1)\/2)))$ for exact odd-$M$ $MAJ_M$ (or tie-broken even $M$) is growing, Corollary 2.3 strictly improves it while removing the exactness requirement._

#block(breakable: false)[
#set text(size: 8.3pt)
#set par(justify: false)
#align(center)[
#table(
  columns: (30%, 14%, 35%, 21%),
  align: (left, center, left, left),
  stroke: 0.45pt,
  inset: 4.5pt,
  [*Circuit / communication class*], [*Hard function*], [*Size / fan-in / cost LB (fixed $h$)*], [*Source*],
  [$THR compose THR$ (raw inputs allowed)], [$IP_n in Pclass$], [$s >= 2^(Omega(n^(1\/12)))$ (const. adv.)], [\[1, Thm 1.1\]],
  [$PH^(c c)$], [$IP_n in xor Pclass^(c c)$], [Exact $xor Pclass^(c c) subset.not PH^(c c)$], [\[1, Cor 1.4\], \[13\]],
  [$AC^0_h [p] compose (THR union "rect.")$ ($p$ odd)], [$IP_n in Pclass$], [Const.-adv. exp. $1\/(2 h)$ (stated)], [\[14, Thm 4\]],
  [$AC^0 [2] compose PTF_2^("cross-rank" <= n^(1-epsilon))$], [$L in ENP$], [$S >= 2^(n^delta)$ (char. $2$, avg-case)], [\[3, Thm 3\]],
  [$THR compose AC^0_h compose (ANY(x) union ANY(y))$], [$IP_n in Pclass$], [$log(2 S) = Omega_(h, a)((n^(1\/4 - 6 a)\/log n)^(1\/(2h+3)))$ ($a < 1\/24$); $xor Pclass^(c c) subset.not (THR compose PH)^(c c)$], [*Theorem 1 / Cor 1.1*],
  [$PTF_d compose Gbot(n^beta)$ ($d = O(n^gamma)$)], [$IP_n in Pclass$], [$log(2 s) = Omega((n^(1\/4 - 3 gamma - beta - 6 a)\/log n)^(1\/3))$], [*Theorem 1 / Cors 1.2–1.3*],
  [$AC^0_h [p] compose Gbot(n^beta)$ ($p$ odd)], [$IP_n in Pclass$], [$log(2 S) = Omega_(p, h)(n^((1\/2 - beta - 2 a)\/(h+1)))$ ($beta + 2 a < 1\/2$); $xor Pclass^(c c) subset.not (Mod_p PH)^(c c)$], [*Theorem 2 / Cors 2.1–2.2*],
  [$ANY_M compose AC^0_h [p] compose Gbot(r_0)$], [$IP_n in Pclass$], [$M >= Omega_(p, h)(alpha^2 sqrt(n) \/ ((r_0 + 2) dot (log(2 S \/ alpha))^h log(2 S n \/ alpha)))$], [*Theorem 2 / Cor 2.3*],
)
]
#align(center)[_Table 1: Summary of fixed-depth explicit $IP_n in Pclass$ average-case lower bounds and comparison with prior work._]
]

= Core technical lemmas: tie-free integerization and DAG-safe reductions

We now establish the three self-contained technical lemmas underlying Theorems 1 and 2, taking special care with ties, arbitrary preprocessing, DAG fan-out / child reuse, and the exact placement of cross-rank $(r_0 + 2)$.

== Lemma 1: Tie-Free Muroga–Cramer Integerization for $PTF_d$

*Lemma 1 (Tie-Free Muroga–Cramer Integerization for $PTF_d$).* _Let $h(z) = bb(1)[sum_(|I| <= d) w'_I product_(i in I) z_i >= theta']$ be any real-weight $PTF_d$ gate on $z in {0, 1}^s$ (arbitrary real weights $w'_I in RR$, arbitrary threshold $theta' in RR$, zero margin), and let $M := sum_(j=0)^d binom(s, j) <= (s + 1)^d$. Then there exist integer weights ${w_I}_(|I| <= d) subset ZZ$ (with $w_emptyset$ absorbing the shifted threshold) such that:_
1. _*Strict integer margin (zero ties on ${0, 1}^s$):* For every $z in {0, 1}^s$,_
$ h(z) = 1 ==> sum_(|I| <= d) w_I product_(i in I) z_i >= 1, quad h(z) = 0 ==> sum_(|I| <= d) w_I product_(i in I) z_i <= -1. $
2. _*Weight magnitude bound:* $|w_I| <= M!$ for every $|I| <= d$._
3. _*Always odd integer sign-matrix (even on failure events):* For any integer-valued functions $Q_1, dots, Q_s : {0, 1}^n times {0, 1}^n -> ZZ$, define_
$ P'(x, y) := -(2 sum_(|I| <= d) w_I product_(i in I) Q_i (x, y) + 1). $
_Then $P'(x, y)$ is an *odd integer* for every $(x, y) in {0, 1}^n times {0, 1}^n$—so $|P'(x, y)| >= 1$ everywhere with *zero ties possible*—and whenever $Q_i (x, y) = z_i in {0, 1}$ for all $i in [s]$, we have $sgn(P'(x, y)) = (-1)^(h(z))$._

*Proof.* Let $S_- := {z in {0, 1}^s : sum_(|I| <= d) w'_I z^I < theta'}$, where $z^I := product_(i in I) z_i$. If $S_- = emptyset$, then $h equiv 1$ and setting $w_emptyset := 1$ and $w_I := 0$ for all $I != emptyset$ immediately satisfies (1)–(3). Assume $S_- != emptyset$ (which includes the all-negative case $S_- = {0, 1}^s$). Since ${0, 1}^s$ is finite, the minimum gap
$ delta := min_(z in S_-) (theta' - sum_(|I| <= d) w'_I z^I) $
is strictly positive ($delta > 0$). Shifting the threshold to $theta'' := theta' - delta \/ 2$ eliminates all ties on ${0, 1}^s$: every $z$ with $h(z) = 1$ satisfies $sum_(|I| <= d) w'_I z^I - theta'' >= delta \/ 2$, while every $z$ with $h(z) = 0$ satisfies $sum_(|I| <= d) w'_I z^I - theta'' <= -delta \/ 2$.

Absorbing $-theta''$ into the constant-term coordinate $w''_emptyset := w'_emptyset - theta''$ (and $w''_I := w'_I$ for $I != emptyset$), define the feature map $phi(z) := (z^I)_(|I| <= d) in {0, 1}^M$ and the polyhedron
$ cal(P) := {w in RR^M : (-1)^(1 - h(z)) chevron.l w, phi(z) chevron.r >= 1 quad forall z in {0, 1}^s}. $
Rescaling $w''$ by $2 \/ delta$ shows that $cal(P)$ is nonempty. Moreover, $cal(P)$ is pointed (contains no line): evaluating the $M$ monomials $z^I$ ($|I| <= d$) on the $M$ indicator points $z = bb(1)_J$ ($|J| <= d$) yields the $M times M$ inclusion matrix $E_(J, I) = bb(1)[I subset.eq J]$. Ordering rows and columns by nondecreasing subset size $|J|, |I|$ makes $E$ lower-triangular with all diagonal entries equal to $1$, hence invertible; multiplying each row $J$ by $(-1)^(1 - h(bb(1)_J)) in {-1, +1}$ preserves invertibility. Thus the signed feature vectors ${(-1)^(1 - h(z)) phi(z) : z in {0, 1}^s}$ span $RR^M$, so $cal(P)$ contains no line and therefore has at least one vertex $w^* in cal(P)$.

At the vertex $w^*$, there exist $M$ linearly independent tight constraints, giving an invertible $M times M$ matrix $A$ with entries in ${-1, 0, 1}$ satisfying $A w^* = bb(1)$ (the all-ones vector in $RR^M$). By Cramer's rule \[9\], each coordinate satisfies $w^*_I = det(A_I) \/ det(A)$ with $det(A) in ZZ backslash {0}$, where $A_I$ is obtained from $A$ by replacing column $I$ with $bb(1)$. Multiplying every coordinate by the *same* positive integer $D := |det(A)| >= 1$ preserves all inequalities in $cal(P)$ and yields integer weights $w_I := sgn(det(A)) det(A_I) in ZZ$ satisfying $(-1)^(1 - h(z)) sum_(|I| <= d) w_I z^I >= D >= 1$ for all $z in {0, 1}^s$, proving (1). Since every entry of $A_I$ lies in ${-1, 0, 1}$, the Leibniz determinant expansion immediately gives $|w_I| = |det(A_I)| <= M!$, proving (2).

For (3), since $w_I in ZZ$ and $Q_i (x, y) in ZZ$ for every $(x, y)$, the sum $K(x, y) := sum_(|I| <= d) w_I product_(i in I) Q_i (x, y)$ is always an integer, so $P'(x, y) = -(2 K(x, y) + 1)$ is always an odd integer and satisfies $|P'(x, y)| >= 1$ everywhere (even on failure events). When $Q_i (x, y) = z_i in {0, 1}$ for all $i in [s]$: if $h(z) = 1$, then $K(x, y) >= 1$, so $P'(x, y) <= -3 < 0$ and $sgn(P'(x, y)) = -1 = (-1)^(h(z))$; if $h(z) = 0$, then $K(x, y) <= -1$, so $P'(x, y) >= 1 > 0$ and $sgn(P'(x, y)) = +1 = (-1)^(h(z))$. #h(1fr) $square$

== Lemma 2: Simultaneous DAG-Safe Sauer–Shelah Cross-Partition Row Sampling

*Lemma 2 (Simultaneous DAG-Safe Sauer–Shelah Row Sampling; extending \[3, Lemma 8\]).* _Let $g_1, dots, g_(S_1) in Gbot(r_0)$ ($S_1 <= S$) be bottom gates on the common bipartition $(x, y) in {0, 1}^n times {0, 1}^n$, and let $alpha in (0, 1\/2]$. Set_
$ m := ceil((4 S / alpha) ln(2 dot 2^(2n))) = O(S n / alpha), quad K := sum_(j=0)^(r_0 + 2) binom(m, j) <= (m + 1)^(r_0 + 2). $
_Then there exist deterministic Boolean matrices $tilde(g)_1, dots, tilde(g)_(S_1) in {0, 1}^(2^n times 2^n)$ such that:_
1. _*Simultaneous DAG-safe accuracy:*_
$ Pr_(x, y in {0, 1}^n) [forall i in [S_1], space tilde(g)_i (x, y) = g_i (x, y)] >= 1 - alpha / 4, $
_completely independent of how many times any bottom gate $g_i$ is reused in the upper DAG._
2. _*Boolean column-partition bound (field-universal rank):* Each $tilde(g)_i$ takes values strictly in ${0, 1}$ and has at most $K$ distinct Boolean columns; hence over *each* field $bb(F)$ separately (in particular $bb(F) = RR$ and $bb(F) = bb(F)_p$), the column space of $tilde(g)_i$ has dimension $rank_(bb(F))(tilde(g)_i) <= K$._

*Proof.* Set $eta := alpha \/ (4 S)$. For each unary local gate $g_i in ANY(x) union ANY(y)$, set $tilde(g)_i := g_i$: it has zero error, takes values in ${0, 1}$, and has at most $2$ distinct Boolean columns (hence $rank_(bb(F))(tilde(g)_i) <= 1 <= K$ over every field $bb(F)$).

For each gate $g_i (x, y) = bb(1)[f_i (x) + sum_(j=1)^(r_0) u_(i, j)(x) v_(i, j)(y) + h_i (y) >= 0]$ in $Gbot(r_0)$, define the real halfspace lift \[3, Lemma 1\] (using the real cross-factorization *solely* to obtain the low-VC signature family, with no rounding or field reduction of real weights):
$ Phi_i (x) := (u_(i, 1)(x), dots, u_(i, r_0)(x), f_i (x)) in RR^(r_0 + 1), quad Psi_i (y) := (v_(i, 1)(y), dots, v_(i, r_0)(y), 1) in RR^(r_0 + 1), $
so $g_i (x, y) = bb(1)[chevron.l Phi_i (x), Psi_i (y) chevron.r + h_i (y) >= 0]$. Every column $y in {0, 1}^n$ therefore defines a closed affine halfspace on the points $Phi_i (x) in RR^(r_0 + 1)$, a concept class of VC-dimension *at most* $r_0 + 2$ by Radon's theorem (including with ties, repeated sample points, or $r_0 = 0$).

For a fixed gate $g_i$, draw $m$ rows $X_1, dots, X_m in {0, 1}^n$ independently and uniformly at random, and define the column signature $v_i (y) := (g_i (X_1, y), dots, g_i (X_m, y)) in {0, 1}^m$. By the Sauer–Shelah lemma, the number of distinct signatures ${v_i (y) : y in {0, 1}^n}$ is at most $K = sum_(j=0)^(r_0 + 2) binom(m, j) <= (m + 1)^(r_0 + 2)$. For any fixed pair of columns $(y, y') in {0, 1}^n times {0, 1}^n$ with Hamming distance $q := Pr_x [g_i (x, y) != g_i (x, y')] > eta$, the probability that $v_i (y) = v_i (y')$ is
$ (1 - q)^m < e^(-eta m) <= 1 / (2 dot 2^(2n)). $
By a union bound over all $2^(2n)$ column pairs $(y, y')$ for gate $g_i$, with probability $> 1\/2$ over $(X_1, dots, X_m)$, every pair $(y, y')$ with $v_i (y) = v_i (y')$ satisfies $Pr_x [g_i (x, y) != g_i (x, y')] <= eta$. Fix one such successful row sample for gate $g_i$, choose one actual representative column $y^*$ from each signature equivalence class, and define $tilde(g)_i (x, y) := g_i (x, y^*)$ for all $y$ in the class of $y^*$. Then $tilde(g)_i in {0, 1}^(2^n times 2^n)$ has at most $K$ distinct Boolean columns and achieves columnwise uniform-$x$ error $Pr_x [tilde(g)_i (x, y) != g_i (x, y)] <= eta$ for every $y$, hence $Pr_(x, y)[tilde(g)_i (x, y) != g_i (x, y)] <= eta = alpha \/ (4 S)$.

Finally, a second union bound over all $S_1 <= S$ bottom gates gives
$ Pr_(x, y)[exists i in [S_1] : tilde(g)_i (x, y) != g_i (x, y)] <= S_1 dot alpha / (4 S) <= alpha / 4, $
which holds simultaneously for all bottom gates regardless of fan-out or child reuse in the upper DAG. Because each $tilde(g)_i$ is a Boolean matrix with at most $K$ distinct columns, over *each* field $bb(F)$ separately its columns lie in the $bb(F)$-span of those $<= K$ representative Boolean columns, giving $rank_(bb(F))(tilde(g)_i) <= K$. (We emphasize that what transfers across fields is the *Boolean column partition*, never a numerical matrix rank from $bb(F)_p$ to $RR$ or vice versa—indeed, the $0\/1$ matrix $J - I$ of order $p + 1$ has full real rank $p + 1$ but is singular over $bb(F)_p$.) #h(1fr) $square$

== Lemma 3: Simultaneous DAG-Safe Tarui Integer Probabilistic Polynomials over $ZZ$

*Lemma 3 (Simultaneous DAG-Safe Tarui Integer Polynomials with Exact-Interpolation Cap; after Tarui \[2\]).* _Let $C_("mid")$ be any $AC^0_h$ DAG ($h >= 0$) of total circuit size at most $S$ (counting all $S_1 <= S$ distinct bottom inputs and all middle/top gates, with unary $NOT$ and collapsed repeated children) having $s <= S$ output wires $G_1, dots, G_s$ fed by Boolean inputs $z = (z_1, dots, z_(S_1)) in {0, 1}^(S_1)$, and let $alpha in (0, 1\/2]$. Set_
$ k := ceil(log_(6\/5)(4 S / alpha)), quad L := ceil(log_2 (S + 1)), quad d_1 := k (L + 1) = O(log(2 S) log(4 S / alpha)), quad D := d_1^h. $
_Then there exists a distribution over tuples of integer polynomials $(Q_1, dots, Q_s) in (ZZ[z_1, dots, z_(S_1)])^s$ such that:_
1. _*Degree upper bound:* Each $Q_j$ has total degree at most $D^* := min(D, S)$._
2. _*Simultaneous DAG-safe accuracy:* For every fixed $z in {0, 1}^(S_1)$,_
$ Pr_(Q_1, dots, Q_s) [forall j in [s], space Q_j (z) = G_j (z)] >= 1 - alpha / 4, $
_completely independent of DAG fan-out and reused children._
3. _*Always integer-valued and bounded magnitude (even on failure events):* For every realization of $(Q_1, dots, Q_s)$ and every $z in {0, 1}^(S_1)$, every $Q_j (z)$ is an integer satisfying $|Q_j (z)| <= M_h^*$, where_
$ log_2 M_h^* <= 2 D^* log_2 (4 S) <= 2 S log_2 (4 S). $

*Proof.* *Case 1 ($h = 0$):* Each output wire is $Q_j (z) = z_(i(j))$ for the appropriate bottom wire $i(j) in [S_1]$, which has degree $<= 1 = D^*$, error $0$, and $|Q_j (z)| <= 1$ ($log_2 M_0^* = 0$).

*Case 2 ($h >= 1$ and $D > S$):* Since $S_1 <= S < D$, replace each middle output $G_j (z)$ by its *exact integer multilinear Boolean interpolation* in the $S_1$ bottom bits:
$ Q_j (z) := sum_(a in {0, 1}^(S_1) : G_j (a) = 1) (product_(i : a_i = 1) z_i) (product_(i : a_i = 0) (1 - z_i)) in ZZ[z_1, dots, z_(S_1)]. $
This deterministic tuple has total degree at most $S_1 <= S = D^*$, error $0$ simultaneously for all $j in [s]$ and all $z in {0, 1}^(S_1)$, and evaluates strictly in ${0, 1}$ (so $|Q_j (z)| <= 1$ and $log_2 M_h^* = 0 <= 2 D^* log_2 (4 S)$).

*Case 3 ($h >= 1$ and $D <= S$):* We construct the Tarui probabilistic polynomials gate by gate.

*Single-gate integer probabilistic polynomial.* For any $OR_m (u_1, dots, u_m)$ gate ($1 <= m <= S$, after collapsing repeated children), independently for each trial $t in [k]$ and each scale $ell in {0, 1, dots, L}$, sample a random subset $R_(t, ell) subset.eq [m]$ by including each index $i in [m]$ independently with probability $p_ell := 2^(-ell)$, and set $S_(t, ell)(u) := sum_(i in R_(t, ell)) u_i in ZZ[u]$. Define the Tarui polynomial \[2\]
$ Q_(OR)(u) := 1 - product_(t=1)^k product_(ell=0)^L (1 - S_(t, ell)(u)) in ZZ[u_1, dots, u_m]. $
Its total degree is *at most* $k(L + 1) = d_1$ (some subsets $R_(t, ell)$ may be empty). If $u = 0^m$, then $S_(t, ell)(0^m) = 0$ for all $(t, ell)$, so $Q_(OR)(0^m) = 0$ deterministically. If $u in {0, 1}^m backslash {0^m}$ has Hamming weight $w = 1$, then scale $ell^* = 0$ has $p_0 = 1$, so $S_(t, 0)(u) = 1$ and $Q_(OR)(u) = 1$ deterministically. If $w >= 2$, choose the unique scale $ell^* in {1, dots, L}$ with $2^(ell^* - 1) <= w < 2^(ell^*)$. Then $w p_(ell^*) in [1\/2, 1)$ and $p_(ell^*) <= 1\/w$, so for each trial $t in [k]$,
$ Pr[S_(t, ell^*)(u) = 1] = w p_(ell^*) (1 - p_(ell^*))^(w - 1) >= 1 / 2 (1 - 1 / w)^(w - 1) > 1 / (2 e) > 1 / 6. $
Whenever $S_(t, ell^*)(u) = 1$, the factor $(1 - S_(t, ell^*)(u)) = 0$ annihilates the product, forcing $Q_(OR)(u) = 1$. Across $k = ceil(log_(6\/5)(4 S \/ alpha))$ independent trials,
$ Pr[Q_(OR)(u) != 1] <= (5 / 6)^k <= alpha / (4 S). $
For an $AND_m$ gate, set $Q_(AND)(u) := 1 - Q_(OR)(1 - u_1, dots, 1 - u_m) in ZZ[u]$ (degree $<= d_1$, pointwise error $<= alpha \/ (4 S)$); for a unary $NOT$ gate, set $Q_(NOT)(u) := 1 - u$ (degree $1$, error $0$).

*Simultaneous DAG-safe composition.* Assign *independent* Tarui random subsets to every gate $v$ of the $AC^0_h$ DAG (at most $S$ gates total), and compose inductively from layer $1$ to layer $h$ to obtain $Q_v (z) in ZZ[z_1, dots, z_(S_1)]$ of degree at most $d_1^(op("depth")(v)) <= d_1^h = D = D^*$. Fix any input $z in {0, 1}^(S_1)$. For each gate $v$ of the DAG, let $E_v$ be the event that the single-gate Tarui polynomial at $v$ errs on the *true* Boolean values of $v$'s children at input $z$; we have $Pr[E_v] <= alpha \/ (4 S)$. On the joint complement $inter.big_v overline(E_v)$, topological induction on gate depth shows that *every* gate $v$ in the DAG satisfies $Q_v (z) = G_v (z)$ simultaneously—independent of fan-out, child reuse, or dependence among error events. By a union bound over the at most $S$ gates of the DAG,
$ Pr[exists v : Q_v (z) != G_v (z)] <= Pr[union.big_v E_v] <= S dot alpha / (4 S) = alpha / 4. $

*Deterministic magnitude bound on all events.* Because every gate polynomial lies in $ZZ[u]$, $Q_v (z) in ZZ$ for every realization and every $z in {0, 1}^(S_1)$. Let $M_ell >= 1$ bound $|Q_v (z)|$ over all gates $v$ at depth $<= ell$ and all realizations ($M_0 = 1$ since $z_i in {0, 1}$). For a depth-$ell$ $OR_m$ gate fed by inputs of magnitude $<= M_(ell - 1)$, each $|S_(t, ell')(u)| <= m M_(ell - 1)$, so $|1 - S_(t, ell')(u)| <= 1 + m M_(ell - 1) <= 2 S M_(ell - 1)$ and $|Q_(OR)(u)| <= 1 + (2 S M_(ell - 1))^(d_1) <= (4 S M_(ell - 1))^(d_1)$. For $AND_m$, $|1 - u_i| <= 1 + M_(ell - 1) <= 2 M_(ell - 1)$, so $|1 - S_(t, ell')(1 - u)| <= 1 + 2 m M_(ell - 1) <= 3 S M_(ell - 1)$ and $|Q_(AND)(u)| <= 1 + (3 S M_(ell - 1))^(d_1) <= (4 S M_(ell - 1))^(d_1)$. For unary $NOT$, $|1 - u| <= 2 M_(ell - 1) <= (4 S M_(ell - 1))^(d_1)$. Thus $log_2 M_ell <= d_1 log_2 (4 S) + d_1 log_2 M_(ell - 1)$. Unrolling for $ell = 1, dots, h$ with $log_2 M_0 = 0$ and $d_1 >= 2$ gives
$ log_2 M_h <= log_2 (4 S) sum_(j=1)^h d_1^j = log_2 (4 S) dot d_1 (d_1^h - 1) / (d_1 - 1) <= 2 D log_2 (4 S) = 2 D^* log_2 (4 S) <= 2 S log_2 (4 S). $
#h(1fr) $square$

== Decoupling of magnitude $B$ and linear entry of cross-rank $(r_0 + 2)$

A decisive structural feature of our reduction is the *complete decoupling* of the entry magnitude bit-length $B$ from $(r_0, K, h, alpha)$:

- *Uniform magnitude bound $log_2 B = O(d log(2 S))$:* By Lemma 2, every approximated bottom gate $tilde(g)_i (x, y)$ outputs strictly in ${0, 1}$. Consequently, Lemma 3's exact-interpolation cap gives $log_2 M_h^* <= 2 S log_2 (4 S)$ uniformly for all $h >= 0$ (without ever taking $log 0$ at $h = 0$), while Lemma 1 gives $|w_I| <= M!$ for $M <= (S + 1)^d$. Thus $B := 2 + log_2 M + M log_2 M + d log_2 M_h^*$ satisfies $B = O(d (S + 1)^d log(2 S))$ and hence
$ log_2 B = O(d log(2 S)), $
uniformly in $h, alpha, r_0$, and $K$!
- *Rank $R$ absorbs $(r_0 + 2)$ linearly in $log R$ via the ordered-slot encoding:* Let $bb(F)$ be any field ($RR$ or $bb(F)_p$). Each $tilde(g)_i in {0, 1}^(2^n times 2^n)$ has at most $K <= (m + 1)^(r_0 + 2)$ distinct Boolean columns, so its column space over $bb(F)$ has dimension $<= K$. The Hadamard product of any $t$ matrices $tilde(g)_(i_1) circle.small dots.c circle.small tilde(g)_(i_t)$ has at most $K^t$ distinct Boolean columns, hence $bb(F)$-rank at most $K^t$. Because $tilde(g)_i^2 = tilde(g)_i$ in every field, any polynomial of degree at most $q >= 1$ in $tilde(g)_1, dots, tilde(g)_(S_1)$ (with $q = d D^*$, $min(D_("RS"), S)$, or $M min(D_("RS"), S)$) expands into squarefree monomials of degree $t <= q$. By subadditivity of matrix rank over $bb(F)$, its rank is at most
$ sum_(t=0)^q binom(S_1, t) K^t <= (1 + S_1 K)^q <= (1 + S K)^q, $
where the inequality follows immediately by encoding each choice of an increasing subset of $t <= q$ indices from $[S_1]$ together with one of $K$ labels per chosen index injectively as an ordered $q$-tuple in $({bot} union ([S_1] times [K]))^q$ padded with $q - t$ blanks $bot$. Adding a constant term increases the rank by at most $1$, giving $rank_(bb(F)) <= 1 + (S K + 1)^q$ and therefore
$ log_2 (2 R / alpha) = O(q (r_0 + 2) log(2 S n / alpha)) quad "and" quad log_2 (1 + rank_(bb(F)_p)(L)) = O(q (r_0 + 2) log(2 S n / alpha)). $
Because $log_2 B = O(d log(2 S))$ is completely free of $r_0$ and $log R$ is linear in $(r_0 + 2)$, cross-rank enters *strictly linearly* in both Theorems 1 and 2.

= Proof of Theorem 1 and Corollaries 1.1–1.3

We record the bounded-dynamic-range sign-rank lower bound for $IP_n$ from \[1\] together with its explicit random self-reduction.

*Fact 4 (Sign-rank lower bound for $IP_n$ with bounded dynamic range; \[1, Theorem 10.1 (`thm:sign`) & eq. (9.2)\]).* _There exists an absolute constant $c_0 > 0$ such that for every even integer $n >= 2$, every $gamma in (0, 1]$, and every real matrix $P' in RR^(2^n times 2^n)$ of rank $R = rank_(RR)(P')$ satisfying $1 <= |P'(x, y)| <= 2^B$ for all $(x, y) in {0, 1}^n times {0, 1}^n$ (with $B >= 2$) and_
$ Pr_(x, y in {0, 1}^n)[sgn(P'(x, y)) != H_n (x, y)] <= p := 1 / 2 - gamma / 2, $
_we have_
$ gamma^(-6) log(2 / gamma) dot (log B)^2 dot log(2 R / gamma) >= c_0 n^(1\/4). $
_Indeed, for independent uniformly random $r, s in {0, 1}^n$, define the randomized matrix \[1, eq. (9.2)\]_
$ P(x, y) := P'(x xor r, y xor s) dot H_n (x, s) H_n (r, y) H_n (r, s). $
_Because $H_n (x xor r, y xor s) H_n (x, s) H_n (r, y) H_n (r, s) = H_n (x, y)$ identically, every realization $(r, s)$ preserves $rank_(RR)(P')$ and entry magnitudes $[1, 2^B]$ (via row/column permutation, diagonal $plus.minus 1$ row/column scalings, and the global sign $H_n (r, s)$). For every fixed $(x, y)$, the pair $(x xor r, y xor s)$ is uniform in ${0, 1}^n times {0, 1}^n$, so the deterministic average-case bound yields $Pr_(r, s)[P(x, y) > 0] >= 1\/2 + gamma\/2$ when $H_n (x, y) = +1$ and $Pr_(r, s)[P(x, y) > 0] <= 1\/2 - gamma\/2$ when $H_n (x, y) = -1$, matching \[1, Theorem 10.1\] with $p = 1\/2 - gamma\/2$ and margin $gamma$._

*Proof of Theorem 1.* Let $C in PTF_d compose AC^0_h compose Gbot(r_0)$ be a circuit of total size at most $S$ agreeing with $IP_n$ on at least $1\/2 + alpha$ of uniform inputs in ${0, 1}^n times {0, 1}^n$.

*Step 0 (Parity reduction for odd $n$).* If $n >= 3$ is odd, then by averaging over $(x_n, y_n) in {0, 1}^2$ there exists a fixing $(a, b) in {0, 1}^2$ such that the restricted circuit $C_(a, b)(x', y') := C((x', a), (y', b))$ satisfies $Pr_(x', y' in {0, 1}^(n-1))[C_(a, b)(x', y') = IP_(n-1)(x', y') xor (a b)] >= 1\/2 + alpha$. If $a b = 1$, replace the top $PTF_d$ gate $h(z)$ by $1 - h(z)$ (still a real-weight $PTF_d$ gate of degree $d$ and fan-in $s$; equivalently, negate the final sign matrix $P'$). Fixing $(x_n, y_n) = (a, b)$ restricts each bottom gate in $Gbot(r_0)$ to a gate in $Gbot(r_0)$ on ${0, 1}^(n-1) times {0, 1}^(n-1)$ and preserves total size $<= S$. Replacing $n$ by the even integer $n - 1 >= n \/ 2$, assume without loss of generality that $n$ is even.

*Step 1 (Simultaneous bottom-layer Sauer–Shelah).* Apply Lemma 2 to the $S_1 <= S$ bottom gates $g_1, dots, g_(S_1)$ with parameter $alpha$, obtaining deterministic Boolean matrices $tilde(g)_1, dots, tilde(g)_(S_1) in {0, 1}^(2^n times 2^n)$ each having at most $K <= (m + 1)^(r_0 + 2)$ distinct Boolean columns ($m = O(S n \/ alpha)$), such that $tilde(g)_i (x, y) = g_i (x, y)$ simultaneously for all $i in [S_1]$ on at least $1 - alpha \/ 4$ of pairs $(x, y)$.

*Step 2 (Simultaneous middle-layer Tarui integer polynomials).* Apply Lemma 3 to the $AC^0_h$ DAG of total size $<= S$ with parameter $alpha$. For every fixed $(x, y)$, the random tuple $(Q_1, dots, Q_s) in (ZZ[z_1, dots, z_(S_1)])^s$ of degree at most $D^* = min(D, S)$ evaluates simultaneously to the exact $AC^0_h$ outputs on $tilde(g)(x, y) in {0, 1}^(S_1)$ with probability at least $1 - alpha \/ 4$, and satisfies $Q_j (tilde(g)(x, y)) in ZZ$ with $|Q_j (tilde(g)(x, y))| <= M_h^*$ ($log_2 M_h^* <= 2 D^* log_2 (4 S) <= 2 S log_2 (4 S)$) on *all* realizations.

Averaging over the uniform pair $(x, y)$ and the Tarui randomness yields a *fixed deterministic realization* of $(Q_1, dots, Q_s)$ that agrees simultaneously with all $s$ outputs of the $AC^0_h$ DAG on $tilde(g)(x, y)$ for at least $1 - alpha \/ 4$ of pairs $(x, y)$. Combining Steps 1 and 2 via a union bound, on at least $1 - alpha \/ 4 - alpha \/ 4 = 1 - alpha \/ 2$ of pairs $(x, y)$ we have $Q_j (tilde(g)(x, y)) = G_j (g(x, y)) in {0, 1}$ simultaneously for all $j in [s]$.

*Step 3 (Tie-free $PTF_d$ integerization and always-odd matrix $P'$).* Apply Lemma 1 to the top real-weight $PTF_d$ gate $h(z)$ of fan-in $s <= S$ ($M = sum_(j=0)^d binom(s, j) <= (S + 1)^d$), obtaining integer weights $w_I in ZZ$ with $|w_I| <= M!$ and the deterministic matrix
$ P'(x, y) := -(2 sum_(|I| <= d) w_I product_(i in I) Q_i (tilde(g)(x, y)) + 1). $
By Lemma 1(3):
1. $P'(x, y)$ is an *odd integer* for every $(x, y)$, so $|P'(x, y)| >= 1$ everywhere (zero ties).
2. Whenever $Q_j (tilde(g)(x, y)) = G_j (g(x, y))$ for all $j in [s]$ (at least $1 - alpha \/ 2$ of pairs), $sgn(P'(x, y)) = (-1)^(C(x, y))$. Since $Pr_(x, y)[C(x, y) != IP_n (x, y)] <= 1\/2 - alpha$, the union bound yields
$ Pr_(x, y)[sgn(P'(x, y)) != H_n (x, y)] <= (1 / 2 - alpha) + alpha / 2 = 1 / 2 - alpha / 2. $
3. *Uniform entry magnitude bound $2^B$:* For every $(x, y) in {0, 1}^n times {0, 1}^n$,
$ |P'(x, y)| <= 2 M dot M! dot (M_h^*)^d + 1 <= 2^B, $
where $B := 2 + log_2 M + M log_2 M + d log_2 M_h^*$. Since $M <= (S + 1)^d$ and $log_2 M_h^* <= 2 S log_2 (4 S)$, we have uniformly for all $h >= 0$, $d >= 1$, $S >= 2$, and $alpha in (0, 1\/2]$:
$ log_2 B = O(d log(2 S)). $
4. *Real rank bound $R$:* Since $P'(x, y)$ has total degree at most $d D^*$ in the Boolean matrices $tilde(g)_1, dots, tilde(g)_(S_1)$, the ordered-slot bound of Section 2.4 gives $R = rank_(RR)(P') <= 1 + (S K + 1)^(d D^*)$, and hence
$ log_2 (2 R / alpha) = O(d D^* (r_0 + 2) log(2 S n / alpha)). $

*Step 4 (Invocation of Fact 4).* Applying Fact 4 (with its independent random self-reduction applied afterward) at $p = 1\/2 - alpha \/ 2$ and $gamma = alpha$ yields
$ alpha^(-6) log(2 / alpha) dot (log_2 B)^2 dot log_2 (2 R / alpha) >= c_0 (n / 2)^(1\/4). $
Substituting $log_2 B = O(d log(2 S))$ and $log_2 (2 R \/ alpha) = O(d min(D, S) (r_0 + 2) log(2 S n \/ alpha))$ gives the depth-uniform bound
$ alpha^(-6) log(2 / alpha) dot d^3 (r_0 + 2) dot (log(2 S))^2 min(D, S) log(2 S n / alpha) >= c n^(1\/4) $
for an absolute constant $c > 0$. For each *fixed* $h >= 0$, since $min(D, S) <= d_1^h = O_h ((log(2 S))^h (log(2 S \/ alpha))^h)$, absorbing the depth-dependent factor into $c_h > 0$ yields the displayed inequality of Theorem 1. #h(1fr) $square$

*Proof of Corollaries 1.1–1.3.*
- *Corollary 1.1:* Set $d = 1$, $r_0 = 0$, and $alpha = c_0 n^(-a) in (0, 1\/2]$ ($c_0 in (0, 1\/2]$, $0 <= a < 1\/24$) in Theorem 1 for fixed $h >= 0$. First exclude $S < n$: if $S < n$, then $log(2 S) = O(log n)$ and $log(2 S n \/ alpha) = O_(a, c_0)(log n)$, so the LHS is $O_(h, a, c_0)(n^(6 a) (log n)^(2 h + 4)) = o(n^(1\/4))$ since $6 a < 1\/4$, a contradiction for large $n$. Thus $S >= n$, so $log(2 S \/ alpha) = O_(a, c_0)(log(2 S))$ and $log(2 S n \/ alpha) = O_(a, c_0)(log(2 S))$, giving $n^(6 a) log(2 n^a \/ c_0) dot (log(2 S))^(2 h + 3) >= Omega_(h, a, c_0)(n^(1\/4))$ and hence $log(2 S) = Omega_(h, a, c_0)((n^(1\/4 - 6 a) \/ log n)^(1\/(2 h + 3)))$ (dropping the $log n$ factor when $a = 0$). For communication complexity, a cost-$c$ $(THR compose PH)^(c c)$ protocol of fixed depth $h_0$ unrolls to a $THR compose AC^0_(h_0 + 2) compose (ANY(x) union ANY(y))$ circuit of total size $S = 2^(O(c))$. When $c = polylog(n)$ and $alpha = c_0 n^(-a)$ with fixed $a in [0, 1\/24)$ and $c_0 in (0, 1\/2]$, $log(2 S) = O(polylog(n))$ violates the lower bound above, establishing average-case (and hence exact) $xor Pclass^(c c) subset.not (THR compose PH)^(c c)$.
- *Corollaries 1.2 and 1.3:* Set $h = 0$, $d <= C_d n^gamma$, $r_0 <= C_r n^beta$, $alpha = c_0 n^(-a) in (0, 1\/2]$ ($3 gamma + beta + 6 a < 1\/4$), and $S = s + 1$ in Theorem 1. If $s < n$, the LHS is $O_(gamma, beta, a, c_0, C_d, C_r)(n^(3 gamma + beta + 6 a) (log n)^4) = o(n^(1\/4))$, a contradiction for large $n$. Hence $s >= n$, so $log(2 s n \/ alpha) = O_(a, c_0)(log(2 s))$ and $n^(3 gamma + beta + 6 a) log(2 n^a \/ c_0) (log(2 s))^3 >= Omega_(gamma, beta, a, c_0, C_d, C_r)(n^(1\/4))$, yielding $log(2 s) = Omega_(gamma, beta, a, c_0, C_d, C_r)((n^(1\/4 - 3 gamma - beta - 6 a) \/ log n)^(1\/3))$ (omitting $log n$ when $a = 0$). Setting $gamma = 0, a = 0, C_d = 1, C_r = 1$ gives Corollary 1.2 (including structured $PTF_k$ via Section 1.1's elementary real expansions); setting $d = 2, r_0 = 0$ ($gamma = beta = a = 0, C_d = 2$) gives $s >= 2^(Omega_(c_0)(n^(1\/12)))$ for $PTF_2 compose THR$. #h(1fr) $square$

= Proof of Theorem 2 and Corollaries 2.1–2.3

We recall the finite-field rigidity lower bound for $IP_n$ from \[1\], retaining the essential $+ 1$ offset inside the logarithm.

*Fact 5 (Finite-field rigidity of $IP_n$ in characteristic $!= 2$; \[1, Corollary 1.3 (`cor:rigid`)\]).* _There exists an absolute constant $c_1 > 0$ such that for every integer $n >= 1$, every field $bb(F)$ of characteristic $!= 2$ (in particular $bb(F) = bb(F)_p$ for every odd prime $p$), every $alpha in (0, 1\/2]$, and every matrix $L in bb(F)^(2^n times 2^n)$ agreeing with $H_n (x, y) := (-1)^(chevron.l x, y chevron.r) in bb(F)$ on at least $1\/2 + alpha \/ 2$ of all pairs $(x, y) in {0, 1}^n times {0, 1}^n$, we have_
$ log_2 (1 + rank_(bb(F))(L)) >= c_1 (alpha / 2)^2 sqrt(n). $
_(Note that the $+ 1$ offset is essential: the all-ones matrix has rank $1$ and agrees with $H_n$ on $1\/2 + 2^(-n-1)$ of pairs, so $log_2 rank(L) = 0$ would fail at $alpha = 2^(-n)$.)_

*Proof of Theorem 2.* Let $p$ be an odd prime, and let $C in AC^0_h [p] compose Gbot(r_0)$ be a circuit of depth $h >= 1$ and total size at most $S$ agreeing with $IP_n$ on at least $1\/2 + alpha$ of uniform inputs in ${0, 1}^n times {0, 1}^n$. (Since Fact 5 holds for all $n >= 1$, no parity reduction is needed.)

*Step 1 (Simultaneous bottom-layer Sauer–Shelah over $bb(F)_p$).* Apply Lemma 2 with parameter $alpha$ to obtain deterministic Boolean matrices $tilde(g)_1, dots, tilde(g)_(S_1) in {0, 1}^(2^n times 2^n)$ agreeing simultaneously with $g_1, dots, g_(S_1)$ on at least $1 - alpha \/ 4$ of pairs $(x, y)$. Viewing ${0, 1} subset.eq bb(F)_p$, Lemma 2(2) guarantees that each $tilde(g)_i$ has at most $K <= (m + 1)^(r_0 + 2)$ distinct Boolean columns ($m = O(S n \/ alpha)$), hence $rank_(bb(F)_p)(tilde(g)_i) <= K$.

*Step 2 (Simultaneous DAG-safe Razborov–Smolensky over $bb(F)_p$ with exact-interpolation cap).* Set $d_("RS") := (p - 1) ceil(log_2 (4 S \/ alpha))$ and $D_("RS") := d_("RS")^h$. If $D_("RS") > S >= S_1$, replace the circuit's Boolean function of $tilde(g) in {0, 1}^(S_1)$ directly by its exact multilinear Boolean interpolation polynomial $Pi in bb(F)_p [tilde(g)_1, dots, tilde(g)_(S_1)]$ of degree at most $S_1 <= S$ (zero error). Otherwise ($D_("RS") <= S$), approximate the $AC^0_h [p]$ DAG over $bb(F)_p$ using Razborov–Smolensky polynomials \[10, 11\] with per-gate error $alpha \/ (4 S)$:
- Every $MOD_p (u_1, dots, u_m)$ gate (with repeated inputs combined as coefficients mod $p$) is computed *exactly* over $bb(F)_p$ by $(sum_(j=1)^m c_j u_j)^(p - 1)$ (Fermat's Little Theorem: degree at most $p - 1$, zero error).
- Every unary $NOT(u)$ gate is computed *exactly* by $1 - u$ (degree $1$, zero error).
- Every $OR_m (u_1, dots, u_m)$ gate (after collapsing repeated children) is approximated by choosing $ell := ceil(log_2 (4 S \/ alpha))$ independent uniformly random vectors $r^((1)), dots, r^((ell)) in bb(F)_p^m$ and setting
$ Q_(OR)^((p))(u) := 1 - product_(t=1)^ell (1 - (sum_(j=1)^m r_j^((t)) u_j)^(p - 1)) in bb(F)_p [u_1, dots, u_m], $
which has degree *at most* $d_("RS")$. On $u = 0^m$, $Q_(OR)^((p))(0^m) = 0$ always; on any $u in {0, 1}^m backslash {0^m}$, each random linear form is uniform in $bb(F)_p$, hence nonzero with probability $1 - 1\/p >= 2\/3$, so $Pr[Q_(OR)^((p))(u) != 1] <= (1\/p)^ell <= 2^(-ell) <= alpha \/ (4 S)$. $AND_m$ is handled via De Morgan with degree at most $d_("RS")$ and error $<= alpha \/ (4 S)$.

Assigning independent randomness to each of the at most $S$ gates of the $AC^0_h [p]$ DAG and applying the same topological-induction union bound as in Lemma 3 guarantees that for every fixed $(x, y)$, the composed polynomial of degree at most $D_("RS")^* := min(D_("RS"), S)$ agrees with $C(tilde(g)(x, y))$ with probability at least $1 - alpha \/ 4$—completely independent of DAG fan-out and child reuse. Averaging over $(x, y)$ and the randomness yields a *fixed deterministic polynomial* $Pi in bb(F)_p [tilde(g)_1, dots, tilde(g)_(S_1)]$ of degree at most $D_("RS")^*$ agreeing with $C(x, y)$ on at least $1 - alpha \/ 4 - alpha \/ 4 = 1 - alpha \/ 2$ of all pairs $(x, y)$.

*Step 3 (Affine transform to ${plus.minus 1} mod p$ and Fact 5).* Because $p$ is an *odd* prime, $+1 equiv.not -1 mod p$. Define the $bb(F)_p$-matrix
$ L(x, y) := 1 - 2 Pi(tilde(g)(x, y)) in bb(F)_p. $
Whenever $Pi(tilde(g)(x, y)) = IP_n (x, y) in {0, 1}$, we have $L(x, y) = 1 - 2 IP_n (x, y) = (-1)^(chevron.l x, y chevron.r) = H_n (x, y)$ in $bb(F)_p$. By the union bound, $L$ agrees with $H_n$ on at least $(1\/2 + alpha) - alpha \/ 2 = 1\/2 + alpha \/ 2$ of pairs $(x, y)$.

Since $tilde(g)_i^2 = tilde(g)_i$ in $bb(F)_p$, the ordered-slot bound of Section 2.4 gives $rank_(bb(F)_p)(L) <= 1 + (S K + 1)^(D_("RS")^*)$. Since $D_("RS")^* >= 1$, we have $1 + rank_(bb(F)_p)(L) <= 2 + (S K + 1)^(D_("RS")^*) <= 3 (S K + 1)^(D_("RS")^*)$, and hence
$ log_2 (1 + rank_(bb(F)_p)(L)) = O(D_("RS")^* (r_0 + 2) log(2 S n / alpha)). $
Applying Fact 5 gives the depth-uniform bound $(r_0 + 2) min(D_("RS"), S) log(2 S n \/ alpha) >= c' alpha^2 sqrt(n)$ for an absolute constant $c' > 0$. For each *fixed* $h >= 1$ and odd prime $p$, bounding $min(D_("RS"), S) <= D_("RS") = O_(p, h)((log(2 S \/ alpha))^h)$ yields $(r_0 + 2) (log(2 S \/ alpha))^h log(2 S n \/ alpha) >= c_(p, h) alpha^2 sqrt(n)$. #h(1fr) $square$

*Proof of Corollaries 2.1–2.3.*
- *Corollary 2.1:* Substitute $r_0 <= C_r n^beta$ and $alpha = c_0 n^(-a) in (0, 1\/2]$ ($c_0 in (0, 1\/2]$, $beta + 2 a < 1\/2$) into Theorem 2 for fixed $h >= 1$. If $S < n$, the LHS is $O_(p, h, a, c_0, C_r)(n^beta (log n)^(h + 1)) = o(n^(1\/2 - 2 a))$, a contradiction for large $n$. Thus $S >= n$, so $log(2 S \/ alpha) = O_(a, c_0)(log(2 S))$ and $log(2 S n \/ alpha) = O_(a, c_0)(log(2 S))$, giving $(log(2 S))^(h + 1) >= Omega_(p, h, a, beta, c_0, C_r)(n^(1\/2 - beta - 2 a))$ and hence $log(2 S) = Omega_(p, h, a, beta, c_0, C_r)(n^((1\/2 - beta - 2 a)\/(h + 1)))$.
- *Corollary 2.2:* Every cost-$c$ $(Mod_p PH)^(c c)$ protocol of fixed depth $h_0$ translates to an $AC^0_(h_0 + 2)[p] compose (ANY(x) union ANY(y))$ circuit of size $S = 2^(O(c))$ ($r_0 = 0$). For $c = polylog(n)$ and $alpha = c_0 n^(-a)$ with fixed $a in [0, 1\/4)$ and $c_0 in (0, 1\/2]$, $log(2 S) = O(polylog(n))$ contradicts Corollary 2.1's bound $Omega_(p, h_0, a, c_0)(n^((1\/2 - 2 a)\/(h_0 + 3)))$, establishing average-case and exact $xor Pclass^(c c) subset.not (Mod_p PH)^(c c)$.
- *Corollary 2.3:* Let $C = f(C_1, dots, C_M)$ where $f : {0, 1}^M -> {0, 1}$ is any Boolean gate (even when $M >= p$) and $C_1, dots, C_M$ are $AC^0_h [p] compose Gbot(r_0)$ subcircuits of total combined size $<= S$. Apply Steps 1 and 2 of Theorem 2 simultaneously across all $<= S$ gates of the combined DAG with per-gate error $alpha \/ (4 S)$ to obtain a single deterministic tuple $(Pi_1, dots, Pi_M)$ of $bb(F)_p$-polynomials of degree $<= D_("RS")$ agreeing simultaneously with $C_1, dots, C_M$ on at least $1 - alpha \/ 2$ of pairs $(x, y)$. Let $P_f (z_1, dots, z_M) in bb(F)_p [z_1, dots, z_M]$ be the exact multilinear indicator-product interpolation polynomial of $f$ on ${0, 1}^M$ (degree $<= M$). Then $Pi(tilde(g)) := P_f (Pi_1 (tilde(g)), dots, Pi_M (tilde(g)))$ has degree at most $M dot D_("RS")$ in $tilde(g)_1, dots, tilde(g)_(S_1)$ and agrees with $C(x, y)$ on at least $1 - alpha \/ 2$ of pairs. Hence $L := 1 - 2 Pi(tilde(g))$ satisfies $log_2 (1 + rank_(bb(F)_p)(L)) = O_(p, h)(M (r_0 + 2) (log(2 S \/ alpha))^h log(2 S n \/ alpha))$, and Fact 5 yields
$ M >= Omega_(p, h) ( (alpha^2 sqrt(n)) / ((r_0 + 2) (log(2 S / alpha))^h log(2 S n / alpha)) ). $
When $h$ is fixed, $log S = polylog(n)$, and $alpha$ is constant, the denominator is $(r_0 + 2) polylog(n)$, giving $M >= tilde(Omega)_(p, h)(sqrt(n) \/ (r_0 + 2))$ (without the $log S = polylog(n)$ assumption, even $M = 1$ with an exponential-size DNF computes $IP_n$ exactly). For comparison, when $C = MAJ_M (C_1, dots, C_M)$ computes $IP_n$ *exactly* with odd $M$ (or even $M$ padded with a constant tie-breaker), the Discriminator Lemma \[8\] guarantees some $C_j$ correlates with $IP_n$ by $alpha' = Omega(1\/M)$; if $M <= S$ then Theorem 2 gives $M >= Omega_(p, h)(n^(1\/4) \/ (sqrt(r_0 + 2)(log(2 S n))^((h+1)\/2)))$ (and otherwise $M > S$ trivially). Whenever this discriminator bound is growing, Corollary 2.3 strictly improves it while removing the exactness requirement. #h(1fr) $square$

= Attribution, comparison with prior work, and technical barriers

*Honest attribution and prior art.* Our results build directly upon prior pillars and should be positioned cleanly relative to concurrent work:
1. *Bounded-dynamic-range sign-rank and finite-field rigidity of $IP_n$ \[1, 13\]:* Both Fact 4 (`thm:sign`, Theorem 10.1, and random self-reduction eq. (9.2)) and Fact 5 (`cor:rigid`, Corollary 1.3) are due to \[1\], which also credits parallel rigidity and $PH^(c c)$ results to Cao–Qi–Wang \[13\]. Note the distinction between *class inclusion* and *numerical strength*: \[1, Theorem 1.1\] allows the top $THR$ gate to read raw input variables (compare by adding $<= 2 n$ local bits to $Gbot(0)$), and \[1, Corollary 1.4\] proves exact $xor Pclass^(c c) subset.not PH^(c c)$ via Razborov–Smolensky over $bb(F)_3$ with a stronger size exponent for $PH^(c c)$ alone. Our Theorem 1 extends the circuit class to $PTF_d compose AC^0_h compose Gbot(r_0)$ and $(THR compose PH)^(c c)$ via Tarui integer polynomials and Fact 4.
2. *Odd-$p$ $AC^0[p]$ above $THR$/rectangles \[14\]:* Williams's December 13 writeup \[14, Theorem 4\] states an average-case odd-$p$ $AC^0_h [p]$ above $THR$/rectangles lower bound with constant-advantage exponent $1\/(2 h)$ (stronger numerically than our $1\/(h + 1)$ for that $r_0 = 0$ subcase; we compare statements without independently certifying its proof). Our contribution in Theorem 2 is the *low-cross-rank $PTF_2$ / $Gbot(r_0)$* extension up to $r_0 = O(n^(1\/2 - epsilon))$ and the $ANY_M$ top-fan-in tradeoff, rather than claiming the entire odd-$p$ direction as new.
3. *Tarui's integer probabilistic polynomials \[2\] and Sauer–Shelah row sampling \[3\]:* The $ZZ$-valued $OR \/ AND$ approximation in Lemma 3 is Tarui (1993), augmented here with an explicit DAG-safe union bound, deterministic magnitude recurrence, and the $D > S$ exact-interpolation cap. The $RR^(r_0 + 1)$ halfspace lift and Sauer–Shelah column compression follow \[3, Lemmas 1 and 8\] (with elementary real expansions here replacing \[3, Lemma 4\]'s integer-coefficient factorization).

*Technical barriers.* Three natural extensions face structural obstructions under the present framework:
1. *Super-polynomial $MAJ_M compose AC^0_h [p]$:* Exact multilinear interpolation of $MAJ_M$ over $bb(F)_p$ (Corollary 2.3) stalls at $M = tilde(Theta)_(p, h)(sqrt(n) \/ (r_0 + 2))$ because $MAJ_M$ has exact $bb(F)_p$-degree $Omega(M)$. However, $sqrt(n)$ is *only* an exact-expansion ceiling, not an intrinsic ceiling for the probabilistic method: Alman and Williams \[15, Theorem 1.2\] construct probabilistic polynomials of degree $O(sqrt(M log(1 \/ epsilon)))$ for *every* symmetric Boolean function over $ZZ$ and over any field. Reserving error $alpha \/ 4$ for the top $MAJ_M$ approximation (leaving residual advantage $>= alpha \/ 4$) and applying the same rank inequality yields $sqrt(M log(4 \/ alpha)) dot D_("RS") (r_0 + 2) log(2 S n \/ alpha) = Omega(alpha^2 sqrt(n))$, which still stalls at $M = tilde(Theta)(n \/ (r_0 + 2)^2)$ rather than reaching super-polynomial $M$.
2. *$THR compose AC^0_h [p]$:* Theorem 1 requires *integer* probabilistic polynomials over $ZZ$ so that $P'(x, y)$ is real-valued with $sgn(P') = (-1)^C$ and bounded dynamic range $2^B$. While $MOD_p$ admits probabilistic polynomials of degree $O(sqrt(M log(1 \/ epsilon)))$ over $ZZ$ \[15\], it does not admit *polylogarithmic*-degree probabilistic polynomials over $ZZ$ (or $RR$) for unbounded fan-in $M$ \[11\], blocking a direct fusion of Theorem 1's top $THR$ gate with Theorem 2's $MOD_p$ middle layer.
3. *$AC^0_h [2]$ and $ACC^0[6]$:* At $p = 2$, $+1 equiv -1 mod 2$, so the affine map $L = 1 - 2 Pi$ collapses to the constant $1$; indeed, $IP_n (x, y) = sum_(j=1)^n x_j y_j mod 2$ itself has $bb(F)_2$-rank $n$ (factor $X Y^T$ and restrict to standard basis vectors) and is computed exactly by $XOR_n compose AND_2 subset AC^0_2 [2]$. Likewise, neither method yields composite-modulus ($m = 6$) lower bounds, and explicit $Pclass$ lower bounds for $ACC^0[6]$ remain a major open problem.

= Machine-checked Lean 4.36 selected scalar and finite-set lemmas

As a narrow supplementary check, `PtfAc0Ptf2IpP.lean` formalizes *20 selected scalar, arithmetic, and finite-set lemmas* in Lean 4.36 against Mathlib (`namespace PtfAc0Ptf2IpP`), built cleanly with `warningAsError = true` (`lake build --wfail`, zero warnings) and containing zero `sorry`, `admit`, `native_decide`, or custom axioms. Table 2 maps each Lean theorem to its exact proved proposition. *Explicitly unformalized components:* no circuit model, LP integerization or determinant estimate, Sauer–Shelah row sampling, Tarui isolation probability, DAG induction, sign-rank, finite-field rigidity, field-to-real implication, or end-to-end lower bound is formalized in Lean; all of those remain paper proofs.

#block(breakable: false)[
#set text(size: 8.3pt)
#set par(justify: false)
#align(center)[
#table(
  columns: (33%, 14%, 53%),
  align: (left, center, left),
  stroke: 0.45pt,
  inset: 3.8pt,
  [*Lean theorem (`PtfAc0Ptf2IpP`)*], [*Related to*], [*Exact formalized statement*],
  [`odd_int_abs_ge_one`], [Lemma 1(3)], [$forall V in ZZ, space 1 <= |-(2 V + 1)| and -(2 V + 1) != 0$],
  [`odd_int_sign_neg_of_pos`], [Lemma 1(3)], [$V >= 0 ==> -(2 V + 1) < 0$],
  [`odd_int_sign_pos_of_neg`], [Lemma 1(3)], [$V <= -1 ==> -(2 V + 1) > 0$],
  [`tie_elimination_strict_gap`], [Lemma 1(1)], [On finite $S$ with $exists x in S, f(x) < theta$, $exists theta' < theta$ with $f(x) >= theta <==> f(x) > theta'$ and $f(x) != theta'$ on $S$],
  [`tarui_or_zero_exact`], [Lemma 3], [$1 - product_j (1 - sum_(i in S_j) 0) = 0$ over $ZZ$],
  [`tarui_or_isolated_exact`], [Lemma 3], [If $exists j_0, sum_(i in S_(j_0)) z_i = 1$, then $1 - product_j (1 - sum_(i in S_j) z_i) = 1$],
  [`tarui_factor_magnitude_bound`], [Lemma 3(3)], [Single factor $|1 - sum_(i in A) z_i| <= 2 S M_("prev")$],
  [`tarui_layer_magnitude_bound`], [Lemma 3(3)], [Single OR-layer $|1 - product_(j=1)^(d_1) (1 - sum_(i in A_j) z_i)| <= (4 S M_("prev"))^(d_1)$],
  [`tarui_depth_magnitude_bound`], [Lemma 3(3)], [Exact formula `taruiDepthMag B d ℓ` $= B^(sum_(j=0)^(ell-1) d^(j+1))$ for the recursive sequence],
  [`dag_error_composition_finset`], [Lemmas 2–3], [Two-set subtraction $|Omega_("agree")| - |Omega_("err"_1)| - |Omega_("err"_2)| <= |Omega_("agree" and not "err"_1 and not "err"_2)|$],
  [`dag_error_composition_thmA`], [Theorem 1], [Real arithmetic (quarters): $op("acc") >= 1\/2 + alpha, e_1, e_2 <= alpha\/4 ==> op("acc") - e_1 - e_2 >= 1\/2 + alpha\/2$],
  [`dag_error_composition_thmB`], [Theorem 2], [Real arithmetic (thirds): $op("acc") >= 1\/2 + alpha, e_1, e_2 <= alpha\/3 ==> op("acc") - e_1 - e_2 >= 1\/2 + alpha\/3$],
  [`odd_prime_boolean_to_pm1`], [Theorem 2], [Over `ZMod p` for prime $p != 2$: $1 - 2 dot 0 = 1$, $1 - 2 dot 1 = -1$, and $1 != -1$],
  [`monomial_count_le`], [Lemma 1], [Unweighted binomial sum $sum_(j=0)^d binom(s, j) <= (s + 1)^d$],
  [`rank_product_bound`], [Section 2.4], [Logarithm of power: $log_2 ((S K + 1)^(d D)) = (d D) log_2 (S K + 1)$],
  [`sauer_shelah_log_rank_linear`], [Section 2.4], [Assuming $1 <= K <= (m + 1)^(r_0 + 2)$, taking logs gives $log_2 K <= (r_0 + 2) log_2 (m + 1)$],
  [`thmA_thr_ac0_exponent`], [Corollary 1.1], [Positivity $0 < 1\/(4(2 h + 3))$ and identity $(h + 2) + h + 1 = 2 h + 3$],
  [`thmA_ptf_ptf2_exponent`], [Cors 1.2–1.3], [Positivity $0 < (1\/4 - 3 gamma - beta)\/3$ when $3 gamma + beta < 1\/4$],
  [`thmB_cross_rank_exponent`], [Corollary 2.1], [Positivity $0 < (1\/2 - beta - 2 delta)\/(h + 1)$ when $beta + 2 delta < 1\/2$],
  [`thmB_maj_fanin_bound`], [Corollary 2.3], [Algebraic rearrangement: $alpha' = alpha\/(2 M)$ and $c_p (alpha')^2 sqrt(n) <= (r_0 + 2) L ==> M^2 >= c_p alpha^2 sqrt(n)\/(4(r_0 + 2) L)$],
)
]
#align(center)[_Table 2: Selected scalar and finite-set lemmas machine-checked in `PtfAc0Ptf2IpP.lean` (20 theorems, zero `sorry`, zero warnings)._]
]

= References

#set par(hanging-indent: 1.8em, first-line-indent: 0em)

\[1\] Claude (Anthropic Crypto Notes, `000146-inner-product-depth-two-threshold`). _Inner Product Is Hard for Depth-Two Threshold Circuits_ (Theorem 1.1, Corollary 1.3 (`cor:rigid`), Corollary 1.4, Theorem 10.1 (`thm:sign`), and eq. (9.2)), December 2026.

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

\[13\] Cao, Qi, and Wang. Parallel rigidity and polynomial-hierarchy communication complexity results (`arXiv:2612.21418`), December 2026 (credited in \[1\]).

\[14\] R. Williams. Fourier matrix rigidity and constant-depth circuits (`fourier-matrix-rigidity.pdf`, Theorem 4, p. 3), December 13, 2026.

\[15\] J. Alman and R. Williams. Probabilistic polynomials and Hamming nearest neighbors (`probpolyham.pdf`, Theorem 1.2). In _Proceedings of the 56th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2015)_, pages 136–150, 2015.
