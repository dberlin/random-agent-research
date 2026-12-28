#let author = "Daniel Berlin"
#let title = "Unconditional NEXP and NQP Lower Bounds Against Weighted EPTF_d o ACC^0 o THR Circuits"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let NEXP = $sans("NEXP")$
#let coNEXP = $sans("coNEXP")$
#let NQP = $sans("NQP")$
#let coNQP = $sans("coNQP")$
#let EXP = $sans("EXP")$
#let MA = $sans("MA")$
#let NP = $sans("NP")$
#let Pclass = $sans("P")$
#let coP = $sans("coP")$
#let Ppoly = $sans("P/poly")$
#let NTIME = $sans("NTIME")$
#let Eclass = $sans("E")$
#let EPTF = $sans("EPTF")$
#let NEPTF = $sans("NEPTF")$
#let PTF = $sans("PTF")$
#let TC = $sans("TC")$
#let ACC = $sans("ACC")$
#let THR = $sans("THR")$
#let MOD = $sans("MOD")$
#let AND = $sans("AND")$
#let OR = $sans("OR")$
#let NOT = $sans("NOT")$
#let EMAJ = $sans("EMAJ")$
#let SYM = $sans("SYM")$
#let CAPP = $sans("CAPP")$
#let TAUT = $sans("TAUTOLOGY")$
#let SharpSAT = $sans("#SAT")$
#let poly = $op("poly")$
#let lcm = $op("lcm")$
#let spn = $op("span")$
#let rank = $op("rank")$
#let adj = $op("adj")$
#let Pr = $op("Pr")$
#let Valid = $upright("Valid")$
#let ECC = $upright("ECC")$
#let ind = $bold(1)$
#let ZZ = $bb(Z)$
#let RR = $bb(R)$
#let FF = $bb(F)$
#let calC = $cal(C)$
#let calM = $cal(M)$
#let comp = $thin circle.small thin$
#let pmod(x) = $space (op("mod") #x)$

#align(center)[
  #text(size: 14.2pt, weight: "bold", hyphenate: false)[
    Unconditional $NEXP$ and $NQP$ Lower Bounds Against \
    Weighted $EPTF_d comp ACC^0 comp THR$ Circuits
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/weighted-eptf-acc0-thr")[github.com/dberlin/random-agent-research/weighted-eptf-acc0-thr]]
]

#v(0.45em)

*Abstract.* Vyas and Williams (STACS 2020 / ToCS 2023) proved that $NQP$ does not have polynomial-size $f comp ACC^0 comp THR$ circuits whenever $f$ is an *unweighted* sparse symmetric function (such as exact majority $EMAJ$, corresponding to degree $d = 1$ and unit weights $W = 1$). We extend this frontier unconditionally along both degree and weight axes to *weighted exact polynomial threshold gates* $EPTF_(d, W)$ (accepting iff $P(y) = 0$) and their negations $NEPTF_(d, W)$ (accepting iff $P(y) != 0$) for arbitrary constant degree $d >= 1$, while keeping arbitrary real weights in the bottom $THR$ layer:
(1) *$NEXP$ lower bound against subexponentially weighted $EPTF_d$ and $NEPTF_d$ (Theorem 1):* For every constant depth $h >= 1$, modulus $m >= 2$, and degree $d >= 1$, there exists $beta = beta(h, m, d) > 0$ such that $NEXP cancel(subset.eq) EPTF_(d, 2^(n^beta)) comp ACC^0_h [m] comp THR$ and $NEXP cancel(subset.eq) NEPTF_(d, 2^(n^beta)) comp ACC^0_h [m] comp THR$ for polynomial-size circuits.
(2) *$NQP$ lower bound against quasipolynomially weighted $EPTF_d$ and $NEPTF_d$ (Theorem 2):* For every constant $h >= 1$, $m >= 2$, $d >= 1$, and every constant $a >= 1$, $NQP cancel(subset.eq) EPTF_(d, 2^((log n)^a)) comp ACC^0_h [m] comp THR$ and $NQP cancel(subset.eq) NEPTF_(d, 2^((log n)^a)) comp ACC^0_h [m] comp THR$ for polynomial-size circuits.
(3) *Constant-fanin Boolean and $O(1)$-sparse extensions (Corollary 3):* Both lower bounds immediately subsume $OR_r comp EPTF_(d, W)$, $AND_r comp EPTF_(d, W)$ (and their De Morgan duals for $NEPTF_(d, W)$), and $k$-sparse degree-$d$ polynomial threshold gates $ind[P(y) in {t_1, dots, t_k}]$ on top of $ACC^0_h [m] comp THR$, strictly generalizing Vyas–Williams.
(4) *Exact integerization (Lemma 4):* Via a Cramer–Hadamard integer basis of the zero-set orthogonal complement combined with hyperplane avoidance (and a one-parameter moment-curve variant), every real-weight $EPTF_d$ or $NEPTF_d$ gate on $s$ inputs with $M <= (s + 1)^d$ monomials admits an exact integer representation on $\{0, 1\}^n$ of bit-length $O(M log M + n)$, establishing polynomial-size $EPTF_d comp ACC^0_h [m] comp THR subset.eq Ppoly$.
(5) *Unbounded-weight deterministic exact TAUTOLOGY (Theorem 5):* Via exact sum-of-squares expansion $sum_x P(y(x))^2 = 0$ and Williams's deterministic $SharpSAT$ algorithm for $ACC^0 comp THR$, we obtain a deterministic $2^(n - Omega(n^epsilon)) dot poly(B)$-time exact $TAUT$ algorithm for $AND_(2^(n^delta)) comp OR_r comp EPTF_d comp ACC^0_h [m] comp THR$ with *zero weight cap* (only polynomial dependence on weight bit-length $B$). We conclude by showing via a random mod-$p$ reduction ($p = poly(n)$) that nondeterministic $2^(n - Omega(n^epsilon))$-time $CAPP$ for growing-modulus $MOD_p comp ACC^0 comp THR$ is the exact algorithmic bottleneck to removing the $2^(n^beta)$ weight cap for $E^NP$.

= Introduction and main results

A landmark achievement of the algorithmic method in circuit complexity—initiated by Williams \[2, 3\] and sharpened by Murray–Williams \[4\], Chen–Ren \[5\], and Vyas–Williams \[1\]—is the conversion of nontrivial satisfiability and counting algorithms into unconditional circuit lower bounds against $ACC^0$ and its extensions with linear threshold ($THR$) gates. Williams \[3\] gave a deterministic $2^(n - Omega(n^epsilon))$-time $SharpSAT$ algorithm for $ACC^0 comp THR$ circuits with arbitrary real weights in the bottom $THR$ layer, proving $NEXP cancel(subset.eq) ACC^0 comp THR$; Murray and Williams \[4\] strengthened the lower bound to $NQP cancel(subset.eq) ACC^0 comp THR$.

To push beyond $ACC^0 comp THR$ toward $TC^0$ and $PTF comp ACC^0 comp THR$, Vyas and Williams \[1\] introduced a PCP/FGLSS-based technique that exploits *exact* $SharpSAT$ counts rather than approximate acceptance probabilities, proving $NQP cancel(subset.eq) f comp ACC^0 comp THR$ whenever $f$ is an *unweighted* sparse symmetric function (such as $EMAJ$ or any $O(1)$-sparse symmetric gate $ind[sum_i y_i in T]$ with $|T| = O(1)$). Their method relies critically on the top gate being an unweighted linear sum ($d = 1, W = 1$), leaving open whether *weighted* exact threshold gates, *higher-degree* exact polynomial threshold gates ($d >= 2$), or *subexponentially/quasipolynomially large* top weights admit unconditional lower bounds against $NEXP$ and $NQP$.

We resolve this question affirmatively by combining:
1. A *two-sided sum-of-squares sandwich* $(1 - C(x)) <= P(y(x))^2 <= (M W)^2 (1 - C(x))$ for degree-$d$ integer polynomials $P$ with $M <= (s + 1)^d$ monomials and weights $|w_A| <= W$, evaluated exactly via $M^2$ (resp. $M^4$) calls to Williams's deterministic $SharpSAT$ algorithm for $ACC^0_(h+2) [lcm(m, 2)] comp THR$;
2. *Double-layer derandomized expander-walk repetition* (using explicit power-of-2 degree $d_("exp") = 2^b$ expanders) on both an outer succinct PCP and an inner linear-ECC + PCPP + FGLSS reduction whose ambient graph $(V, E)$ is independent of the outer randomness $r$ and whose vertex-validity predicate satisfies $Valid_v (r) in AND_(O(k)) comp MOD_2$; and
3. Cleanly separated contradiction chains for $NEXP$ (via Lemma 4 and the Impagliazzo–Kabanets–Wigderson collapse \[6\], decoupling the evaluation input length $N_("eval") = O(n)$ from the witness-circuit exponent $c_w$) and $NQP$ (via Lemma 4, the Murray–Williams Easy Witness Lemma for $NQP$ \[4\], and direct $L_("eval"), overline(L_("eval")) in Pclass = coP subset.eq NQP$ without any $NQP = coNQP$ collapse).

== Formal definitions

For integers $s >= 1$ and $d >= 1$, let $calM_(s, d) := {A subset.eq [s] : |A| <= d}$ be the family of multilinear monomials of degree at most $d$ on $s$ variables, of cardinality
$ M(s, d) := |calM_(s, d)| = sum_(j=0)^d binom(s, j) <= (s + 1)^d. $
A *degree-$d$ multilinear polynomial* over Boolean inputs $y = (y_1, dots, y_s) in {0, 1}^s$ is $P(y) = sum_(A in calM_(s, d)) w_A product_(i in A) y_i$ with real coefficients $w = (w_A)_(A in calM_(s, d)) in RR^(M(s, d))$.

- An *$EPTF_d$ gate* computes $ind[P(y) = 0]$ (accepting iff $P(y) = 0$); an *$NEPTF_d$ gate* computes its negation $ind[P(y) != 0]$.
- For a weight bound $W >= 1$, we write *$EPTF_(d, W)$* (resp. *$NEPTF_(d, W)$*) when every coefficient is an integer $w_A in ZZ$ satisfying $|w_A| <= W$.
- A circuit in *$EPTF_(d, W) comp ACC^0_h [m] comp THR$* (resp. $NEPTF_(d, W) comp ACC^0_h [m] comp THR$) of size $s$ on $n$ Boolean inputs $x in {0, 1}^n$ consists of: (i) a bottom layer of linear threshold gates $THR$ with *arbitrary real weights* on $x_1, dots, x_n$; (ii) a depth-$h$ $ACC^0_h [m]$ network of unbounded-fanin $AND, OR, NOT, MOD_m$ gates producing $s_0 <= s$ wires $y_1 (x), dots, y_(s_0)(x) in {0, 1}$; and (iii) a single top $EPTF_(d, W)$ (resp. $NEPTF_(d, W)$) gate over $y_1 (x), dots, y_(s_0)(x)$. We say a language $L subset.eq {0, 1}^*$ is in polynomial-size $EPTF_(d, W(n)) comp ACC^0_h [m] comp THR$ if there is a constant $c >= 1$ such that for all $n >= 1$, $L inter {0, 1}^n$ is decided by such a circuit of size at most $n^c$ and top weight bound $W(n)$.

We invoke Williams's deterministic $SharpSAT$ algorithm \[3\] as our base counting primitive.

*Fact 1 (Williams \[3, Theorem 1.1\]).* _For every constant depth $h' >= 1$ and constant modulus $m' >= 2$, there exists a constant $epsilon = epsilon(h', m') in (0, 1\/4)$ such that given an $N$-input $ACC^0_(h') [m'] comp THR$ circuit $D$ of size $S <= 2^(N^epsilon)$ (with arbitrary real weights in the bottom $THR$ layer, represented as integers of bit-length $O(N log N)$ via Muroga \[7\]), the exact count $SharpSAT(D) = |{x in {0, 1}^N : D(x) = 1}|$ can be computed deterministically in time $O(2^(N - N^epsilon))$._

== Main results

Table 1 summarizes our five main results and contrasts the weight, degree, and complexity regimes cleanly across $NEXP$, $NQP$, and deterministic $TAUT$.

#block(breakable: false)[
#align(center)[
#set text(size: 8.0pt)
#set par(justify: false)
#table(
  columns: (0.88in, 1.55in, 1.48in, 1.38in, 1.25in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.4pt,
  [*Result*], [*Circuit Class*], [*Top Weight Bound*], [*Complexity / Algorithm*], [*Key Mechanism*],
  [Theorem 1], [$EPTF_(d, W)$ & $NEPTF_(d, W)$ $comp ACC^0_h [m] comp THR$], [Subexponential: $W <= 2^(n^beta)$, $beta = epsilon\/3$], [$NEXP cancel(subset.eq)$ poly-size], [$k(n) = ceil(n^(2 epsilon\/3))$, IKW \[6\] decouples $N_("eval") = O(n)$ from $c_w$],
  [Theorem 2], [$EPTF_(d, W)$ & $NEPTF_(d, W)$ $comp ACC^0_h [m] comp THR$], [Quasipolynomial: $W <= 2^((log n)^a)$, any $a >= 1$], [$NQP cancel(subset.eq)$ poly-size], [$k(n) = ceil((log n)^(a+1))$, Murray–Williams \[4\], $L_("eval") in Pclass = coP$],
  [Corollary 3], [$OR_r, AND_r, k$-sparse PTF $comp ACC^0_h [m] comp THR$], [$2^(n^(beta'))$ ($NEXP$) or $2^((log n)^a)$ ($NQP$)], [$NEXP, NQP cancel(subset.eq)$ poly-size], [Degree-$r d$, $2 d$, $k d$ reductions with $s$-free weight blowup],
  [Lemma 4], [$EPTF_d, NEPTF_d$ \ $comp ACC^0_h [m] comp THR$], [Arbitrary real weights $w in RR^M$], [Poly-size $subset.eq Ppoly$], [Cramer–Hadamard $U^perp$ basis + hyperplane avoidance: $O(M log M + n)$ bits],
  [Theorem 5], [$AND_(2^(n^delta)) comp OR_r comp EPTF_d$ \ $comp ACC^0_h [m] comp THR$], [*Zero weight cap* (arbitrary $B$-bit integers)], [Det. $TAUT$ in $2^(n - Omega(n^epsilon)) poly(B)$], [Exact $sum_x Q_ell (y(x))^2 = 0$ via $M_r^2$ calls to Williams's $SharpSAT$],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Summary of unconditional lower bounds, exact integerization, and deterministic $TAUT$ algorithms. In all results, the bottom $THR$ layer allows arbitrary real weights.]
]
]

*Theorem 1 ($NEXP$ Lower Bound Against Subexponentially Weighted $EPTF_d$ and $NEPTF_d$).* _For every constant depth $h >= 1$, modulus $m >= 2$, and degree $d >= 1$, let $epsilon = epsilon(h + 2, lcm(m, 2)) in (0, 1\/4)$ be the constant from Fact 1 and set $beta := epsilon \/ 3 > 0$. Then for polynomial-size circuits (with arbitrary real weights in the bottom $THR$ layer),_
$ NEXP cancel(subset.eq) EPTF_(d, 2^(n^beta)) comp ACC^0_h [m] comp THR quad "and" quad NEXP cancel(subset.eq) NEPTF_(d, 2^(n^beta)) comp ACC^0_h [m] comp THR. $

*Theorem 2 ($NQP$ Lower Bound Against Quasipolynomially Weighted $EPTF_d$ and $NEPTF_d$).* _For every constant depth $h >= 1$, modulus $m >= 2$, degree $d >= 1$, and every constant $a >= 1$, for polynomial-size circuits (with arbitrary real weights in the bottom $THR$ layer),_
$ NQP cancel(subset.eq) EPTF_(d, 2^((log n)^a)) comp ACC^0_h [m] comp THR quad "and" quad NQP cancel(subset.eq) NEPTF_(d, 2^((log n)^a)) comp ACC^0_h [m] comp THR. $

*Corollary 3 (Constant-Fanin Boolean and $O(1)$-Sparse PTF Extensions).* _For all constants $h >= 1$, $m >= 2$, $d >= 1$, $r >= 1$, and $k >= 1$:_
1. _$OR_r comp EPTF_(d, W) subset.eq EPTF_(r d, 2^(r^2 d) W^r)$, $AND_r comp EPTF_(d, W) subset.eq EPTF_(2 d, r dot 2^(4 d) W^2)$, and every $k$-sparse degree-$d$ PTF gate $ind[P(y) in {t_1, dots, t_k}]$ with $|w_A|, |t_j| <= W$ lies in $EPTF_(k d, 2^(k^2 d) (2 W)^k)$ (with weight blowup completely independent of the fan-in $s$). Dual inclusions hold for $AND_r comp NEPTF_(d, W)$ and $OR_r comp NEPTF_(d, W)$._
2. _Consequently, there exists $beta' = beta'(h, m, d, r, k) > 0$ such that $NEXP$ does not have polynomial-size circuits of any of these forms with top weight bound $2^(n^(beta'))$ on top of $ACC^0_h [m] comp THR$, and for every constant $a >= 1$, $NQP$ does not have polynomial-size circuits of any of these forms with top weight bound $2^((log n)^a)$ on top of $ACC^0_h [m] comp THR$. Setting $d = 1, W = 1$ recovers and strictly generalizes Vyas–Williams \[1\]._

*Lemma 4 (Exact Integerization and Inclusion in $Ppoly$).* _Let $P(y) = sum_(A in calM_(s, d)) w_A product_(i in A) y_i$ be any degree-$d$ multilinear polynomial with arbitrary real weights $w in RR^M$ ($M = M(s, d)$), evaluated on a family of at most $2^n$ Boolean vectors $\{y(x) : x in {0, 1}^n\} subset.eq {0, 1}^s$. Then there exists an integer vector $w^* in ZZ^M$ such that:_
1. _For all $x in {0, 1}^n$, $sum_(A in calM_(s, d)) w^*_A product_(i in A) y_i (x) = 0$ iff $P(y(x)) = 0$;_
2. _Every entry $w^*_A$ has magnitude at most $M (2^n + 1) M^(M\/2)$, hence bit-length $O(M log M + n)$ (and a one-parameter moment-curve choice yields bit-length $O(M(n + log M))$)._

_In particular, for every constant $h >= 1, m >= 2, d >= 1$, polynomial-size $EPTF_d comp ACC^0_h [m] comp THR$ and $NEPTF_d comp ACC^0_h [m] comp THR$ (with arbitrary real weights in both top and bottom layers) are contained in $Ppoly$._

*Theorem 5 (Deterministic Exact $TAUT$ for Unbounded-Weight $AND_K comp OR_r comp EPTF_d comp ACC^0_h [m] comp THR$).* _For every constant $h >= 1, m >= 2, d >= 1, r >= 1$, let $epsilon = epsilon(h + 1, m) > 0$ be the constant from Fact 1, and set $delta := epsilon \/ 4$ and $delta' := epsilon \/ (8 r d)$. Given an $n$-input circuit $C in AND_K comp OR_r comp EPTF_d comp ACC^0_h [m] comp THR$ with $K <= 2^(n^delta)$, $ACC^0_h [m] comp THR$ subcircuit size $s <= 2^(n^(delta'))$, and arbitrary integer top weights of bit-length at most $B$ (with *no* bound on $B$ relative to $n$), one can decide deterministically whether $C(x) = 1$ for all $x in {0, 1}^n$ in time $2^(n - Omega(n^epsilon)) dot poly(B)$. By De Morgan duality, exact $sans("SAT")$ for $OR_K comp AND_r comp NEPTF_d comp ACC^0_h [m] comp THR$ is solvable deterministically in the same time._

= Proof of Lemma 4 (exact integerization) and Corollary 3

*Proof of Lemma 4.* For each $y in {0, 1}^s$, define the monomial evaluation vector $phi(y) := (product_(i in A) y_i)_(A in calM_(s, d)) in {0, 1}^M$. Note that $emptyset in calM_(s, d)$ contributes coordinate $1$, so $phi(y) != 0$ for every $y$. Let $Y := {y(x) : x in {0, 1}^n}$ ($|Y| <= 2^n$), and partition $Y$ into $Z := {y in Y : chevron.l w, phi(y) chevron.r = 0}$ and $N := Y without Z$.

Let $U := spn_RR {phi(y) : y in Z} subset.eq RR^M$ and $r := dim(U) <= M$. If $N = emptyset$ (which includes $r = M$), then $w^* := 0 in ZZ^M$ works trivially. Assume therefore $N != emptyset$ and $r < M$, and set $k := M - r >= 1$. Since $w in U^perp$ and $chevron.l w, phi(y) chevron.r != 0$ for all $y in N$, we have $phi(y) in.not U$ for every $y in N$.

Choose a basis $b_1, dots, b_r in {phi(y) : y in Z} subset.eq {0, 1}^M$ of $U$, and form the $r times M$ $\{0, 1\}$-matrix $B$ with rows $b_1, dots, b_r$. Permuting columns without loss of generality, write $B = [B_1 mid(|) B_2]$ where $B_1 in {0, 1}^(r times r)$ is invertible and $B_2 in {0, 1}^(r times k)$. Set $Delta := det(B_1) in ZZ without {0}$. Since every row of $B_1$ has Euclidean norm at most $sqrt(r)$, Hadamard's inequality yields $|Delta| <= r^(r\/2) <= M^(M\/2)$. For each $j in {1, dots, k}$, define $v^((j)) in ZZ^M$ by placing $Delta dot e_j$ in the $B_2$-coordinates and $-adj(B_1) (B_2)_(dot, j)$ in the $B_1$-coordinates. By Cramer's rule, each entry of $v^((j))$ is $plus.minus$ the determinant of an $r times r$ $\{0, 1\}$-matrix, so $|v^((j))_A| <= r^(r\/2) <= M^(M\/2)$, and
$ B v^((j)) = -B_1 adj(B_1) (B_2)_(dot, j) + Delta (B_2)_(dot, j) = 0. $
Thus $v^((1)), dots, v^((k)) in U^perp inter ZZ^M$ form a basis of $U^perp$.

*Hyperplane avoidance ($O(M log M + n)$ bits).* Set $T := 2^n + 1$, and for $c = (c_1, dots, c_k) in {1, dots, T}^k$, define $w(c) := sum_(j=1)^k c_j v^((j)) in U^perp inter ZZ^M$. Every $y in Z$ satisfies $chevron.l w(c), phi(y) chevron.r = 0$ identically. For any fixed $y in N$, since $phi(y) in.not U$ and $\{v^((1)), dots, v^((k))\}$ spans $U^perp$, there exists an index $j_0 in [k]$ with $chevron.l v^((j_0)), phi(y) chevron.r != 0$. Conditioning on any choice of $(c_j)_(j != j_0) in [T]^(k - 1)$, at most one value of $c_(j_0) in [T]$ solves $sum_(j=1)^k c_j chevron.l v^((j)), phi(y) chevron.r = 0$. Hence for $c$ uniform in $[T]^k$,
$ Pr_c [exists y in N : chevron.l w(c), phi(y) chevron.r = 0] <= sum_(y in N) 1 / T <= 2^n / (2^n + 1) < 1. $
Therefore there exists $c^* in [T]^k$ such that $w^* := w(c^*) in ZZ^M$ vanishes on $Z$ and is nonzero on $N$. Each entry satisfies $|w^*_A| <= k dot T dot M^(M\/2) <= M (2^n + 1) M^(M\/2)$, giving bit-length $O(M log M + n)$.

*Moment-curve variant ($O(M(n + log M))$ bits).* Restricting $c$ to the one-parameter moment curve $w(t) := sum_(j=1)^k t^(j - 1) v^((j))$ makes each $q_y (t) := chevron.l w(t), phi(y) chevron.r$ ($y in N$) a nonzero univariate polynomial of degree at most $k - 1 <= M - 1$, having at most $M - 1$ roots. By the pigeonhole principle, some $t^* in {1, dots, 2^n (M - 1) + 1}$ avoids all roots simultaneously, yielding $|w(t^*)_A| <= M (2^n M)^(M - 1) M^(M\/2)$ and bit-length $O(M(n + log M))$.

*Inclusion in $Ppoly$.* Given a polynomial-size $EPTF_d comp ACC^0_h [m] comp THR$ (or $NEPTF_d$) circuit on $n$ inputs of size $s = poly(n)$, Muroga's theorem \[7\] replaces each bottom $THR$ gate by an integer-weight threshold gate of bit-length $O(n log n)$, computable in $poly(n)$ Boolean gates. The middle $ACC^0_h [m]$ layer has $poly(n)$ gates. For the top gate, $M <= (s + 1)^d = poly(n)$, so Lemma 4 replaces its weights by integers of bit-length $O(M log M + n) = poly(n)$; multiplying $d$ bits per monomial, summing $M$ integers of $poly(n)$ bits, and testing equality to $0$ takes $poly(n)$ Boolean gates. #h(1fr) $square$

*Proof of Corollary 3.* Let $P_1, dots, P_r$ be degree-$d$ multilinear polynomials with integer weights bounded in magnitude by $W$.
1. *$OR_r$:* $or.big_(j=1)^r (P_j (y) = 0) <==> Q_(OR)(y) := product_(j=1)^r P_j (y) = 0$. After multilinear reduction ($y_i^2 = y_i$), every monomial $C$ of $Q_(OR)$ has $|C| <= r d$. Every tuple $(A_1, dots, A_r)$ contributing to $C$ satisfies $A_1 union dots.c union A_r = C$, hence $A_j subset.eq C$ for all $j in [r]$. Since $|C| <= r d$, $C$ has at most $2^(r d)$ subsets, so at most $(2^(r d))^r = 2^(r^2 d)$ tuples contribute to $C$, each of magnitude at most $W^r$. Thus every coefficient of $Q_(OR)$ has magnitude at most $2^(r^2 d) W^r$.
2. *$AND_r$:* $and.big_(j=1)^r (P_j (y) = 0) <==> Q_(AND)(y) := sum_(j=1)^r P_j (y)^2 = 0$. Each $P_j (y)^2$ has degree at most $2 d$; for each monomial $C$ with $|C| <= 2 d$, at most $(2^(2 d))^2 = 2^(4 d)$ pairs $(A, B)$ satisfy $A union B = C$, giving total coefficient magnitude at most $r dot 2^(4 d) W^2$.
3. *$k$-sparse PTF:* $P(y) in {t_1, dots, t_k} <==> product_(j=1)^k (P(y) - t_j) = 0$. Each factor $P(y) - t_j$ has degree $d$ and coefficients of magnitude at most $2 W$; applying (1) with $r = k$ and weight bound $2 W$ yields $EPTF_(k d, 2^(k^2 d) (2 W)^k)$.

Part (2) follows immediately from Theorems 1 and 2: for Theorem 1, choosing $beta' < beta(h, m, max(r, 2, k) dot d) \/ max(r, 2, k)$ ensures $O_(r, k, d)(W^(max(r, 2, k))) <= 2^(n^beta)$ for all large $n$; for Theorem 2, $O_(r, k, d)((2^((log n)^a))^(max(r, 2, k))) <= 2^((log n)^(a + 1))$ for all large $n$. #h(1fr) $square$

= The double-layer expander-FGLSS sum-of-squares engine

Both Theorems 1 and 2 use a common deterministic verification engine that turns a guessed $EPTF_(d, W)$ or $NEPTF_(d, W)$ circuit into an exact sum-of-squares test evaluated via Williams's $SharpSAT$ algorithm. We first state the exact $SharpSAT$ weight-expansion lemma and then construct the fixed-ambient FGLSS reduction.

*Lemma 6 (Exact $SharpSAT$ Weight-Expansion Primitive).* _Let $h >= 1, m >= 2, d >= 1$ be constants, and let $epsilon = epsilon(h + 2, lcm(m, 2)) in (0, 1\/4)$ be the constant from Fact 1. Let $y_1 (r), dots, y_s (r)$ and $z_1 (r), dots, z_s (r)$ be $ACC^0_h [m] comp THR$ circuits on $R$ input bits of total size $s$, and let $P(y) = sum_(A in calM_(s, d)) w_A product_(i in A) y_i$ have integer weights $|w_A| <= W$ (bit-length $B = ceil(log_2(W + 1))$), with $M := M(s, d) <= (s + 1)^d$. Let $Phi(r) in AND_L comp MOD_2$ be a predicate of fan-in $L$ on $r in {0, 1}^R$. Suppose $4 d s + L R <= 2^(R^epsilon)$. Then:_
1. _The exact integer sum $sum_(r in {0, 1}^R) Phi(r) dot P(y(r))^2$ can be computed deterministically in time $O(M^2 dot 2^(R - R^epsilon) dot poly(B, R))$ via $M^2$ calls to Fact 1 on $ACC^0_(h+2) [lcm(m, 2)] comp THR$ circuits of size at most $2 d s + L R + 2$._
2. _The exact integer sum $sum_(r in {0, 1}^R) P(y(r))^2 dot P(z(r))^2$ can be computed deterministically in time $O(M^4 dot 2^(R - R^epsilon) dot poly(B, R))$ via $M^4$ calls to Fact 1 on $ACC^0_(h+1) [m] comp THR$ circuits of size at most $4 d s + 1$._

*Proof.* Since $y_i (r) in {0, 1}$ satisfies $y_i (r)^2 = y_i (r)$, expanding $P(y(r))^2$ yields
$ sum_(r in {0, 1}^R) Phi(r) dot P(y(r))^2 = sum_(A, B in calM_(s, d)) w_A w_B dot SharpSAT(Phi(r) and and.big_(i in A union B) y_i (r)). $
There are exactly $M^2$ pairs $(A, B)$. For each pair, $|A union B| <= 2 d$, so $and.big_(i in A union B) y_i (r)$ has depth $h + 1$ and size at most $2 d s + 1$. Conjoining it with $Phi(r) in AND_L comp MOD_2$ (depth $2$, modulus $2$, size $O(L R)$) merges the top $AND$ gates into a single $ACC^0_(h+2) [lcm(m, 2)] comp THR$ circuit of size at most $2 d s + L R + 2 <= 2^(R^epsilon)$ (depth $h + 1$ when $h >= 1$, or at most $h + 2$ if negation gates are counted separately). Each product $w_A w_B$ has bit-length at most $2 B$, each $SharpSAT$ output has bit-length at most $R + 1$, and summing $M^2$ terms takes $O(M^2 dot poly(B, R))$ arithmetic time.

Similarly, for (2),
$ sum_(r in {0, 1}^R) P(y(r))^2 dot P(z(r))^2 = sum_(A, B, A', B' in calM_(s, d)) w_A w_B w_(A') w_(B') dot SharpSAT(and.big_(i in A union B) y_i (r) and and.big_(j in A' union B') z_j (r)), $
which requires $M^4$ calls to Fact 1 on $ACC^0_(h+1) [m] comp THR$ circuits of size at most $4 d s + 1 <= 2^(R^epsilon)$, with products of bit-length $4 B$. #h(1fr) $square$

== Double-layer expander-walk repetition and the fixed-ambient FGLSS graph

Let $L in NTIME[T(n)]$ be a language (with $T(n) = 2^n$ for Theorem 1, or $T(n) = 2^((log n)^c)$ for Theorem 2), and let $k = k(n)$ be a repetition parameter *fixed up front* before any witness-circuit size exponent is invoked.

*Step 1 (Outer succinct PCP + derandomized expander-walk repetition).* By the succinct PCP theorem \[2, 4, 9\], on input $x in {0, 1}^n$, $L in NTIME[T(n)]$ reduces in $poly(n)$ time to a succinct $3$-CNF (or constant-query PCP verifier) with randomness length $N = log_2 T(n) + O(log log T(n))$, query complexity $q_("out") = O(1)$, perfect completeness $1$, and constant soundness error at most $1\/2$: if $x in L$, there is a proof $pi : {0, 1}^N -> {0, 1}$ accepted on all $2^N$ random strings; if $x in.not L$, every proof is accepted on at most half of $\{0, 1\}^N$.

Fix an explicit $d_("exp")$-regular expander graph $H_("out")$ on $\{0, 1\}^N$ with power-of-2 degree $d_("exp") = 2^b$ and second normalized eigenvalue $lambda < 1\/4$. By the Expander Hitting Lemma \[11\], repeating the outer verifier along a random walk of length $k_("out") = c_("out") k$ (for a universal constant $c_("out") >= 1$) uses
$ R := N + b (k_("out") - 1) = N + O(k) $
random bits, makes $O(k)$ queries $i_1 (r), dots, i_(q_("out") k_("out"))(r) in {0, 1}^N$ to $pi$, retains perfect completeness $1$, and reduces soundness error to at most $2^(-k)$.

Given any candidate witness circuit $C_pi$ of size $s_pi = poly(n)$ computing a proof $pi : {0, 1}^N -> {0, 1}$, define the local outer-check circuit $D_x (r)$ on $R$ input bits: on input $r in {0, 1}^R$, $D_x (r)$ computes the $O(k)$ query indices along the walk $r$, evaluates $C_pi$ on each, and checks that all $k_("out")$ outer checks accept. Thus $D_x$ is a general Boolean circuit of size $s_D = poly(n, k, s_pi)$.
- If $x in L$ and $C_pi$ computes a valid proof, then $D_x (r) = 1$ for all $r in {0, 1}^R$.
- If $x in.not L$, then for *every* circuit $C_pi$, $Pr_(r in {0, 1}^R) [D_x (r) = 1] <= 2^(-k)$.

*Step 2 (Inner Linear-ECC + PCPP + expander walk + FGLSS reduction).* We now reduce testing "$D_x (r) = 1$" (for each $r in {0, 1}^R$) to an independent-set problem in a *fixed ambient graph* $G = (V, E)$ independent of $r$.
1. Encode $r in {0, 1}^R$ by an explicit $FF_2$-linear error-correcting code $ECC : {0, 1}^R -> {0, 1}^(R')$ with $R' = O(R)$ and constant relative distance. Every bit $ECC(r)_j$ is a parity ($MOD_2$ gate) of a fixed subset of bits of $r$.
2. By the PCPP theorem \[9\], for the circuit $D_x$ of size $s_D$, there is a verifier $V_("in")$ with oracle access to $(ECC(r), sigma(r))$ using $O(log s_D)$ random bits, making $q_("in") = O(1)$ queries, having perfect completeness (with a canonical proof $sigma_(D_x)(r)$ computable in $poly(s_D)$ deterministic time from $(D_x, r)$ whenever $D_x (r) = 1$), and soundness error at most $1\/2$ whenever $D_x (r) = 0$.
3. Repeat $V_("in")$ along a $k_("in") = c_("in") k$-step walk on an explicit $2^b$-regular expander on the $poly(s_D)$ random strings of $V_("in")$. The amplified inner verifier $V_("in")^((k))$ has randomness space $R_("in")$ of size $|R_("in")| = poly(s_D) dot 2^(b (k_("in") - 1)) = poly(s_D) dot 2^(O(k))$, makes $q' = q_("in") k_("in") = O(k)$ queries to $(ECC(r), sigma(r))$, retains perfect completeness, and has soundness error at most $2^(-k)$ whenever $D_x (r) = 0$.
4. Form the *ambient FGLSS graph* $G = (V, E)$ \[10\] of $V_("in")^((k))$:
   - *Vertices:* $V$ consists of all triples $v = (rho, a_(ECC), a_sigma)$ where $rho in R_("in")$ and $(a_(ECC), a_sigma) in {0, 1}^(q')$ is an *accepting* transcript of $V_("in")^((k))$ on walk $rho$. Note $|V| <= |R_("in")| dot 2^(q') = poly(s_D) dot 2^(O(k))$.
   - *Edges:* $(v, v') in E$ iff $v$ and $v'$ either share the same walk $rho = rho'$ (with $v != v'$) or assign conflicting values to some common queried coordinate of $sigma$ (or $ECC$). Thus $G = (V, E)$ depends *only* on $(D_x, k)$ and is *completely independent of $r$*, with $|E| <= |V|^2 = poly(s_D) dot 2^(O(k))$.
   - *Validity predicate:* For each $v = (rho, a_(ECC), a_sigma) in V$, define $Valid_v (r) := 1$ iff $ECC(r)$ matches $a_(ECC)$ on all $q_(ECC) <= q' = O(k)$ queried $ECC$ coordinates. Because $ECC$ is $FF_2$-linear, checking each coordinate is a single $MOD_2$ gate, so $Valid_v (r) in AND_(O(k)) comp MOD_2$ of size $O(k R)$.
   - *Induced FGLSS properties:* Let $V(r) := {v in V : Valid_v (r) = 1}$ and $G(r) := G[V(r)]$.
     - If $D_x (r) = 1$, the canonical proof $sigma_(D_x)(r)$ yields a unique accepting transcript $v_rho (r) in V(r)$ for every $rho in R_("in")$, forming an independent set $I_(D_x)(r) subset.eq V(r)$ of size $|R_("in")|$ (computable in $poly(s_D)$ time from $(D_x, r, v)$).
     - If $D_x (r) = 0$, every independent set in $G(r)$ has size at most $2^(-k) |R_("in")|$ (any independent set assigns consistent bits to all queried proof locations, hence extends to a proof accepted on at most $2^(-k)$ fraction of $R_("in")$).
     - For *every* $r in {0, 1}^R$, since vertices sharing the same $rho$ form a clique in $G$, every independent set in $G(r)$ has size at most $|R_("in")|$.

*Step 3 (The Validity, Edge, and Size Sum-of-Squares Tests).* Suppose we are given a candidate polynomial $P(y(r, v))$ (the top polynomial of a guessed $EPTF_(d, W)$ or $NEPTF_(d, W)$ circuit $C(r, v)$ of size $s$ and top weight bound $W$, with $M = M(s, d) <= (s + 1)^d$). Regardless of whether $C$ is an $EPTF$ or $NEPTF$ circuit, interpret $P$ as defining the candidate vertex set
$ I_C (r) := {v in V : P(y(r, v)) != 0}. $
Because $P(y(r, v)) in ZZ$, every $(r, v)$ obeys the two-sided sandwich
$ ind[v in I_C (r)] <= P(y(r, v))^2 <= (M W)^2 dot ind[v in I_C (r)]. $

Our deterministic verifier performs three exact integer checks using Lemma 6:
1. *Validity Test:* For every $v in V$, compute
   $ T_("val")(v) := sum_(r in {0, 1}^R) (1 - Valid_v (r)) dot P(y(r, v))^2 = sum_(r in {0, 1}^R) P(y(r, v))^2 - sum_(r in {0, 1}^R) Valid_v (r) dot P(y(r, v))^2. $
   Require $T_("val")(v) = 0$ for all $v in V$. Since $1 - Valid_v (r) in {0, 1}$ and $P^2 >= 0$, this holds iff $I_C (r) subset.eq V(r)$ for *every* $r in {0, 1}^R$. (Writing $1 - Valid_v$ as a difference avoids adding a negation layer above $Valid_v$.)
2. *Edge Test:* For every edge $(u, v) in E$, compute
   $ T_("edge")(u, v) := sum_(r in {0, 1}^R) P(y(r, u))^2 dot P(y(r, v))^2. $
   Require $T_("edge")(u, v) = 0$ for all $(u, v) in E$. Since $P(y(r, u))^2 P(y(r, v))^2 >= 0$, this holds iff $I_C (r)$ is an independent set in $G$ for *every* $r in {0, 1}^R$.
3. *Size Test:* Compute
   $ S_("size") := sum_(v in V) sum_(r in {0, 1}^R) P(y(r, v))^2 = sum_(r in {0, 1}^R) sum_(v in I_C (r)) P(y(r, v))^2, $
   and accept iff $S_("size") >= 2^R dot |R_("in")|$.

*Proposition 7 (Soundness and Completeness of the Sum-of-Squares Verifier).* _Assume $(M W)^2 < 2^k \/ 4$._
- *(Completeness):* _If $x in L$, $C_pi$ is a valid outer proof circuit, and $I_C (r) = I_(D_x)(r)$ for all $r in {0, 1}^R$, then $T_("val")(v) = 0$ for all $v in V$, $T_("edge")(u, v) = 0$ for all $(u, v) in E$, and $S_("size") >= 2^R dot |R_("in")|$ (since $|I_C (r)| = |R_("in")|$ and $P(y(r, v))^2 >= 1$ for every $v in I_C (r)$)._
- *(Soundness):* _If $x in.not L$, then for *any* guessed $C_pi$ and *any* guessed $C$ passing the Validity and Edge Tests, $I_C (r)$ is a valid independent set in $G(r)$ for every $r in {0, 1}^R$. Partitioning $r$ according to whether $D_x (r) = 1$ (at most $2^(-k) dot 2^R$ strings, each with $|I_C (r)| <= |R_("in")|$) or $D_x (r) = 0$ (at most $2^R$ strings, each with $|I_C (r)| <= 2^(-k) |R_("in")|$) yields_
  $ S_("size") <= (M W)^2 sum_(r in {0, 1}^R) |I_C (r)| <= (M W)^2 dot (2^(-k) dot 2^R dot |R_("in")| + 2^R dot 2^(-k) |R_("in")|) = 2 (M W)^2 2^(-k) dot 2^R |R_("in")| < 1 / 2 dot 2^R |R_("in")|, $
  _so the Size Test rejects._
- *(Running time):* _Provided $4 d s + O(k R) <= 2^(R^epsilon)$, the deterministic verification time is $O((|V| M^2 + |E| M^4) dot 2^(R - R^epsilon) dot poly(log W, R)) = poly(s_D, M, log W) dot 2^(O(k) + R - R^epsilon)$._

= Proofs of Theorems 1, 2, and 5

== Proof of Theorem 1 ($NEXP$ lower bound)

Fix constants $h >= 1, m >= 2, d >= 1$, let $epsilon = epsilon(h + 2, lcm(m, 2)) in (0, 1\/4)$ be the constant from Fact 1, and fix *up front* (before any witness exponent is introduced):
$ beta := epsilon / 3, quad k(n) := ceil(n^(2 epsilon \/ 3)). $
Suppose for contradiction that $NEXP subset.eq calC$, where $calC$ is polynomial-size $EPTF_(d, 2^(n^beta)) comp ACC^0_h [m] comp THR$ (or $NEPTF_(d, 2^(n^beta)) comp ACC^0_h [m] comp THR$).

*Step 1 (IKW collapse and decoupling $N_("eval") = O(n)$ from $c_w$).* By Lemma 4, $calC subset.eq Ppoly$, so $NEXP subset.eq Ppoly$. By the theorem of Impagliazzo, Kabanets, and Wigderson \[6\],
$ NEXP subset.eq Ppoly ==> NEXP = EXP = MA ==> Pclass^NEXP = Pclass^EXP = EXP = NEXP. $
Moreover, every language $L in NTIME[2^n]$ has polynomial-size witness circuits of size $n^(c_w)$ for some constant $c_w = c_w (L) >= 1$ (since $NEXP = EXP$ implies every $L in NTIME[2^n]$ has a deterministic $2^(poly(n))$-time witness-finder, and in fact by \[6\] polynomial-size witnesses). Let $L in NTIME[2^n] without NTIME[2^n \/ n]$ be a language guaranteed by Žák's Nondeterministic Time Hierarchy Theorem \[8\].

Define the auxiliary language $L^*_("eval")$ on inputs $(x, r, v)$ where $|x| = n$, $r in {0, 1}^R$ with $R = N + O(k(n)) = n + O(log n) + O(n^(2 epsilon \/ 3))$, and $v in V$ encoded in $O(k(n) + log n)$ bits:
- On input $(x, r, v)$, let $C_(pi, x)$ be the *lexicographically first* Boolean circuit of size $n^(c_w)$ computing a valid outer PCP proof for $x in L$ (if $x in L$), form $D_x$ from $C_(pi, x)$, and accept iff $v in I_(D_x)(r)$.

*Claim:* Both $L^*_("eval")$ and $overline(L^*_("eval"))$ belong to $NEXP$.
Indeed, verifying whether a candidate circuit $C$ of size $n^(c_w)$ encodes a valid outer PCP proof for $x in L$ is in $sans("coNTIME")[2^(O(n))] subset.eq coNEXP = EXP = NEXP$. Therefore, a $Pclass^NEXP$ machine can recover $C_(pi, x)$ bit-by-bit in $poly(n)$ prefix queries to an $NEXP$ oracle ("does there exist a valid circuit $C$ of size $n^(c_w)$ with prefix $p$?"), construct $D_x$, and evaluate whether $v in I_(D_x)(r)$ in deterministic $poly(n)$ time. Since $Pclass^NEXP = EXP = NEXP$ is closed under complement, both $L^*_("eval")$ and $overline(L^*_("eval"))$ lie in $NEXP$.

Crucially, the input length of $L^*_("eval")$ is
$ N_("eval") := |x| + |r| + |v| = n + (n + O(n^(2 epsilon \/ 3))) + O(n^(2 epsilon \/ 3)) = 2 n + O(n^(2 epsilon \/ 3)) <= 3 n, $
which is *completely independent of $c_w$*.

*Step 2 (Circuit parameters and contradiction).* By hypothesis $NEXP subset.eq calC$:
- If $calC = EPTF_(d, 2^(m^beta)) comp ACC^0_h [m] comp THR$, apply the hypothesis to $overline(L^*_("eval")) in NEXP$; hardwiring $x$ yields a circuit $C^*_x (r, v)$ with top polynomial $P$ such that $P(y(r, v)) = 0 <==> v in.not I_(D_x)(r)$, hence $I_(C^*_x)(r) = {v : P(y(r, v)) != 0} = I_(D_x)(r)$.
- If $calC = NEPTF_(d, 2^(m^beta)) comp ACC^0_h [m] comp THR$, apply the hypothesis to $L^*_("eval") in NEXP$; hardwiring $x$ yields $C^*_x (r, v)$ with $P(y(r, v)) != 0 <==> v in I_(D_x)(r)$, hence again $I_(C^*_x)(r) = I_(D_x)(r)$.

In both cases, $C^*_x$ has size $s <= (N_("eval"))^(c^*) = poly(n)$ (for a constant $c^*$), monomial count $M <= (s + 1)^d = poly(n)$, and top weight bound
$ W <= 2^((N_("eval"))^beta) <= 2^((3 n)^(epsilon \/ 3)). $
Because $epsilon \/ 3 < 2 epsilon \/ 3$, for all sufficiently large $n$ we have
$ (M W)^2 = poly(n) dot 2^(2 (3 n)^(epsilon \/ 3)) < 1 / 4 dot 2^(n^(2 epsilon \/ 3)) <= 1 / 4 dot 2^(k(n)). $

*Step 3 (Nondeterministic simulation in $o(2^n)$).* On input $x in {0, 1}^n$:
1. Nondeterministically guess $C_pi$ (size $n^(c_w)$) and $C$ (size $s = poly(n)$, top weights of bit-length $O(n^(epsilon \/ 3))$, total guess length $poly(n)$).
2. Deterministically build $D_x$ and the ambient FGLSS graph $G = (V, E)$ in time $poly(n) dot 2^(O(k(n))) = 2^(O(n^(2 epsilon \/ 3)))$.
3. Run the Validity, Edge, and Size Tests of Proposition 7 via Lemma 6. Since $4 d s + O(k(n) R) = poly(n) <= 2^(R^epsilon)$ and $R = n + O(n^(2 epsilon \/ 3))$, the total time is
   $ poly(n) dot 2^(O(n^(2 epsilon \/ 3)) + R - R^epsilon) = 2^(n + O(n^(2 epsilon \/ 3)) - Omega(n^epsilon)) = 2^(n - Omega(n^epsilon)) = o(2^n \/ n). $

By Proposition 7, this nondeterministic algorithm decides $L$ in $NTIME[2^n \/ n]$, contradicting $L in.not NTIME[2^n \/ n]$. #h(1fr) $square$

== Proof of Theorem 2 ($NQP$ lower bound)

Fix constants $h >= 1, m >= 2, d >= 1$, and $a >= 1$. Let $epsilon = epsilon(h + 2, lcm(m, 2)) in (0, 1\/4)$ be the constant from Fact 1. Fix *up front* (zero circularity):
$ c := ceil((2 (a + 2)) / epsilon), quad k(n) := ceil((log_2 n)^(a + 1)). $
Note that $c epsilon >= 2 (a + 2) > a + 1$. Suppose for contradiction that $NQP subset.eq calC$, where $calC$ is polynomial-size $EPTF_(d, 2^((log n)^a)) comp ACC^0_h [m] comp THR$ (or $NEPTF_(d, 2^((log n)^a)) comp ACC^0_h [m] comp THR$).

*Step 1 (Easy Witness Lemma for $NQP$ without $NQP = coNQP$).* By Lemma 4, $NQP subset.eq calC subset.eq Ppoly$. By the Murray–Williams Easy Witness Lemma for $NQP$ \[4, Theorem 1.1\], since $NQP subset.eq Ppoly$, every language $L in NTIME[2^((log_2 n)^c)]$ has polynomial-size witness circuits (of size $n^(c_w)$ for some constant $c_w = c_w (L) >= 1$). Fix $L in NTIME[2^((log_2 n)^c)] without NTIME[2^((log_2 n)^c) \/ n]$ by Žák's Nondeterministic Time Hierarchy Theorem \[8\].

Unlike the $NEXP$ case, we do *not* require an IKW collapse or $NQP = coNQP$. Instead, define the direct evaluation language $L_("eval")$ on triples $(D, r, v)$ (where $D$ is an explicit description of a circuit of size $s_D$, $r in {0, 1}^R$, and $v in V$): accept iff $v in I_D (r)$ (i.e., $v$ belongs to the canonical PCPP independent set for $D(r) = 1$). Since the canonical PCPP proof $sigma_D (r)$ is computable in deterministic polynomial time in $|D| + |r| + |v|$, we have
$ L_("eval") in Pclass = coP subset.eq NQP quad "and" quad overline(L_("eval")) in Pclass = coP subset.eq NQP. $

*Step 2 (Input length absorption under quasipolynomial weights).* For $L in NTIME[2^((log_2 n)^c)]$, the outer succinct PCP has randomness $N = (log_2 n)^c + O(log log n)$, and after $k_("out") = O(k(n))$ expander-walk repetitions,
$ R = (log_2 n)^c + O((log_2 n)^(a + 1)) = (1 + o(1)) (log_2 n)^c. $
Given a witness circuit $C_pi$ of size $n^(c_w)$, the outer-check circuit $D_x$ has size $s_D = poly(n, k(n), n^(c_w)) = poly(n)$, and $|v| = O(k(n) + log n) = O((log_2 n)^(a + 1))$. Hence the input length of $L_("eval")(D_x, r, v)$ is
$ N_("eval") := |D_x| + |r| + |v| = poly(n) <= n^(c_1) $
for a constant $c_1$ depending on $c_w$. Critically, under *quasipolynomial* weights, a polynomial blowup in $N_("eval")$ only multiplies $log_2 N_("eval")$ by a constant:
$ log_2 N_("eval") <= c_1 log_2 n ==> W <= 2^((log_2 N_("eval"))^a) <= 2^(c_1^a (log_2 n)^a). $

Applying the hypothesis $NQP subset.eq calC$ to $overline(L_("eval")) in NQP$ (for $EPTF$) or $L_("eval") in NQP$ (for $NEPTF$) and hardwiring $D_x$ yields a circuit $C^*_x (r, v)$ of size $s = poly(N_("eval")) = poly(n)$, monomial count $M <= (s + 1)^d = poly(n) = 2^(O(log n))$, and top weight bound $W <= 2^(c_1^a (log_2 n)^a)$ satisfying $I_(C^*_x)(r) = I_(D_x)(r)$ for all $r in {0, 1}^R$. Since $k(n) = ceil((log_2 n)^(a + 1))$ grows strictly faster than $c_1^a (log_2 n)^a + O(log n)$ for *every* constant $c_1$, all sufficiently large $n$ satisfy
$ (M W)^2 = 2^(2 c_1^a (log_2 n)^a + O(log n)) < 1 / 4 dot 2^((log_2 n)^(a + 1)) <= 1 / 4 dot 2^(k(n)). $

*Step 3 (Nondeterministic simulation in $o(2^((log_2 n)^c) \/ n)$).* On input $x in {0, 1}^n$, guess $C_pi$ (size $n^(c_w)$) and $C$ (size $poly(n)$, top weight bit-length $O((log n)^a)$), build $D_x$ and $G = (V, E)$, and run Proposition 7 via Lemma 6. Since $R^epsilon = Omega((log_2 n)^(c epsilon)) = Omega((log_2 n)^(2 a + 4))$ strictly dominates $k(n) = O((log_2 n)^(a + 1))$ and $log_2(4 d s + O(k R)) = O(log n)$, we have $4 d s + O(k R) <= 2^(R^epsilon)$ and total running time
$ poly(n) dot 2^(O((log_2 n)^(a + 1)) + R - R^epsilon) = 2^((log_2 n)^c + O((log_2 n)^(a + 1)) - Omega((log_2 n)^(2 a + 4))) = o(2^((log_2 n)^c) \/ n). $
By Proposition 7, this puts $L in NTIME[2^((log_2 n)^c) \/ n]$, a contradiction. #h(1fr) $square$

== Proof of Theorem 5 (unbounded-weight deterministic exact TAUTOLOGY)

Let $C(x) = and.big_(ell=1)^K or.big_(j=1)^r ind[P_(ell, j)(y(x)) = 0]$ be an $n$-input $AND_K comp OR_r comp EPTF_d comp ACC^0_h [m] comp THR$ circuit with $K <= 2^(n^delta)$, subcircuit size $s <= 2^(n^(delta'))$, and arbitrary integer weights of bit-length at most $B$.

For each $ell in [K]$, define the multilinear product polynomial $Q_ell (y) := product_(j=1)^r P_(ell, j)(y)$ of degree at most $r d$ (after reducing $y_i^2 = y_i$). By Corollary 3(1), $Q_ell$ has at most $M_r := M(s, r d) <= (s + 1)^(r d)$ monomials and integer weights of bit-length at most $B' := r B + r^2 d = O_(r, d)(B)$. Crucially, $C(x) = 1$ for all $x in {0, 1}^n$ iff for every $ell in [K]$, $Q_ell (y(x)) = 0$ for all $x in {0, 1}^n$, which holds iff
$ forall ell in [K], quad Sigma_ell := sum_(x in {0, 1}^n) Q_ell (y(x))^2 = 0. $
Expanding $Q_ell (y(x))^2$ exactly (as in Lemma 6 with $Phi equiv 1$) expresses each $Sigma_ell$ as a weighted sum of $M_r^2$ calls to Fact 1 on $ACC^0_(h+1) [m] comp THR$ circuits of size at most $2 r d s + 1 <= 2^(n^epsilon)$:
$ Sigma_ell = sum_(A, B in calM_(s, r d)) w_(ell, A) w_(ell, B) dot SharpSAT(and.big_(i in A union B) y_i (x)). $
Since $K <= 2^(n^(epsilon \/ 4))$ and $M_r^2 <= (s + 1)^(2 r d) <= 2^(O(n^(epsilon \/ 4)))$, the total deterministic running time across all $ell in [K]$ is
$ K dot M_r^2 dot O(2^(n - n^epsilon) dot poly(B', n)) = 2^(n - Omega(n^epsilon)) dot poly(B), $
with *zero exponential dependence on the weight magnitude* $2^B$. The dual exact $sans("SAT")$ algorithm for $OR_K comp AND_r comp NEPTF_d comp ACC^0_h [m] comp THR$ follows immediately by checking whether its negation is a tautology. #h(1fr) $square$

= Discussion, open problems, and computational verification

== The mod-$p$ bottleneck to removing the $2^(n^beta)$ weight cap for $E^NP$

Theorem 5 achieves deterministic $2^(n - Omega(n^epsilon))$-time exact $TAUT$ for $EPTF_d comp ACC^0 comp THR$ with *no weight cap*, whereas Theorems 1 and 2 require subexponential ($2^(n^beta)$) and quasipolynomial ($2^((log n)^a)$) top weights because the Size Test must overcome the factor $(M W)^2$ via $k$-fold expander-walk repetition. What is the exact obstacle to removing the weight cap entirely—for instance, proving $E^NP cancel(subset.eq) EPTF_d comp ACC^0 comp THR$ (via Chen–Ren \[5\])?

Consider an arbitrary polynomial-size $EPTF_d comp ACC^0_h [m] comp THR$ circuit $C(x) = ind[P(y(x)) = 0]$ with *arbitrary real weights*. By Lemma 4, its weights round exactly to integers of bit-length $B = O(M log M + n) = poly(n)$, so $|P(y(x))| <= M dot 2^B <= 2^(B')$ with $B' = poly(n)$ for all $x in {0, 1}^n$. Every nonzero integer of magnitude at most $2^(B')$ has at most $B'$ distinct prime divisors. Hence, if we sample a uniformly random prime $p in [2, P_(max)]$ with $P_(max) = Theta(B' log B' \/ delta) = poly(n)$:
- whenever $P(y(x)) = 0$, $P(y(x)) equiv 0 pmod(p)$ with probability $1$;
- whenever $P(y(x)) != 0$, $Pr_p [P(y(x)) equiv 0 pmod(p)] <= delta$.

Reducing the coefficients modulo $p$ and duplicating each monomial $(w_A mod p) < p = poly(n)$ times converts the unbounded-weight $EPTF_d$ gate into a polynomial-size $MOD_p comp ACC^0_(h+1) [m] comp THR$ circuit with a *growing polynomial modulus* $p = poly(n)$. Consequently, a nondeterministic $2^(n - Omega(n^epsilon))$-time $CAPP$ algorithm for growing-modulus $MOD_p comp ACC^0 comp THR$ ($p = poly(n)$) would immediately yield nondeterministic $2^(n - Omega(n^epsilon))$-time $CAPP$ for *unbounded-weight* $EPTF_d comp ACC^0 comp THR$ (by guessing a prime $p$ achieving the average acceptance probability) and hence unconditional $E^NP$ lower bounds via \[5\]. Because current $ACC^0$ modulus-amplification techniques incur super-polynomial blowup for growing $p = poly(n)$, nondeterministic $CAPP$ for $MOD_(poly(n)) comp ACC^0 comp THR$ is the exact algorithmic bottleneck to removing the $2^(n^beta)$ weight cap.

== Independent computational verification

The standalone script `verify_weighted_eptf.py` (exiting with code `0`) independently verifies:
1. *Non-circular parameter budgets (Theorems 1 & 2):* Verified across $epsilon in {0.18, 0.12, 0.06, 0.03}$, $c_w in {2, 5, 10}$, $d in {1, 2, 3, 4}$ (Theorem 1) and $a in {1, 2, 3}$ (Theorem 2) that fixing $k(n)$ up front satisfies both $(M W)^2 < 2^k \/ 4$ and total runtime $o(T(n) \/ n)$.
2. *Exact $SharpSAT$ sum-of-squares expansion and finite FGLSS tests (Lemma 6 & Proposition 7):* Verified exact equality between direct sum-of-squares evaluation and $M^2$-term / $M^4$-term $SharpSAT$ monomial expansion on a concrete ambient FGLSS graph with $FF_2$-linear $Valid_v (r) in AND comp MOD_2$, confirming YES acceptance and NO rejection across invalid-vertex, edge-conflict, and small-independent-set witnesses.
3. *Corollary 3 reductions:* Verified exact truth-table equivalence and $s$-free coefficient bounds ($2^(r^2 d) W^r$, $r dot 2^(4 d) W^2$, $2^(k^2 d) (2 W)^k$) on random integer polynomials of degrees $d in {1, 2}$ and $r, k in {2, 3}$.
4. *Lemma 4 exact integerization:* Verified exact Cramer–Hadamard integer nullspace bases (via exact Bareiss determinants), Hadamard entry bounds $|v^((j))_A| <= r^(r\/2)$, and exact zero-set preservation for both hyperplane-avoidance ($O(M log M + n)$ bits) and one-parameter moment-curve integerizers on irrational-weight ($sqrt(2), pi, e, phi$) polynomials.
5. *Theorem 5 unbounded-weight $TAUT$:* Verified exact $sum_x Q_ell (y(x))^2 = 0$ detection on weights exceeding $10^(32)$ for both tautologies and single-falsifying-assignment near-tautologies.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] N. Vyas and R. R. Williams. _Lower bounds against sparse symmetric functions of ACC circuits: Expanding the reach of \#SAT algorithms._ Proceedings of STACS 2020, LIPIcs 154, pp. 59:1–59:17; journal version in Theory of Computing Systems 67, 2023 (`arXiv:2001.07788`). \
\[2\] R. R. Williams. _Nonuniform ACC circuit lower bounds._ Journal of the ACM 61(1), Article 2, 2014 (preliminary version in CCC 2011). \
\[3\] R. R. Williams. _New algorithms and lower bounds for circuits with linear threshold gates._ Theory of Computing 14(17), 2018, pp. 1–25 (preliminary version in STOC 2014; also SIAM Journal on Computing / ToC 2018). \
\[4\] C. Murray and R. R. Williams. _Circuit lower bounds for nondeterministic quasi-polytime: An easy witness lemma for NP and NQP._ Proceedings of STOC 2018, pp. 890–901. \
\[5\] L. Chen and H. Ren. _Strong average-case circuit lower bounds from non-trivial derandomization._ Proceedings of STOC 2020, pp. 1327–1334. \
\[6\] R. Impagliazzo, V. Kabanets, and A. Wigderson. _In search of an easy witness: Exponential time vs. probabilistic polynomial time._ Journal of Computer and System Sciences 65(4), 2002, pp. 672–694. \
\[7\] S. Muroga. _Threshold Logic and Its Applications._ Wiley-Interscience, New York, 1971. \
\[8\] S. Žák. _A Turing machine time hierarchy._ Theoretical Computer Science 26(3), 1983, pp. 327–333. \
\[9\] E. Ben-Sasson, O. Goldreich, P. Harsha, M. Sudan, and S. Vadhan. _Robust PCPs of proximity, shorter PCPs, and applications to coding._ SIAM Journal on Computing 36(4), 2006, pp. 889–974. \
\[10\] U. Feige, S. Goldwasser, L. Lovász, S. Safra, and M. Szegedy. _Interactive proofs and the hardness of approximating cliques._ Journal of the ACM 43(2), 1996, pp. 268–292. \
\[11\] M. Ajtai, J. Komlós, and E. Szemerédi. _Deterministic simulation in LOGSPACE._ Proceedings of STOC 1987, pp. 132–140.
