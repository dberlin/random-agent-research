#let author = "Daniel Berlin"
#let title = "Deterministic CAPP and Unconditional Circuit Lower Bounds for ACC⁰ ∘ (THR ∪ SYM) ∘ THR^(d−1)"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.0in, y: 0.9in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let ACC = math.sans("ACC")
#let AC = math.sans("AC")
#let TC = math.sans("TC")
#let THR = math.sans("THR")
#let SYM = math.sans("SYM")
#let MOD = math.sans("MOD")
#let MAJ = math.sans("MAJ")
#let AND = math.sans("AND")
#let OR = math.sans("OR")
#let XOR = math.sans("XOR")
#let NOT = math.sans("NOT")
#let PARITY = math.sans("PARITY")
#let CAPP = math.sans("CAPP")
#let SAT = math.sans("SAT")
#let RP = math.sans("RP")
#let Pclass = math.sans("P")
#let NP = math.sans("NP")
#let EXP = math.sans("EXP")
#let NEXP = math.sans("NEXP")
#let NQP = math.sans("NQP")
#let NTIME = math.sans("NTIME")
#let ENP = $sans("E")^(sans("NP"))$
#let poly = math.op("poly")
#let polylog = math.op("polylog")
#let Var = math.op("Var")
#let Inf = math.op("Inf")
#let Ber = math.op("Ber")
#let Bin = math.op("Bin")
#let Enc = math.op("Enc")
#let Dec = math.op("Dec")

#align(center)[
  #text(size: 16.5pt, weight: "bold", hyphenate: false)[
    100% Deterministic CAPP and Unconditional $ENP$ / $NEXP$ \
    Lower Bounds for $ACC^0 compose (THR union SYM) compose THR^(d-1)$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* We give a *100% deterministic* Circuit Acceptance Probability Problem ($CAPP$) algorithm and unconditional worst-case $ENP$ and $NEXP$ circuit lower bounds for constant-depth circuits of the form
$ ACC^0_(d_0)[m](2^(n^delta)) compose (THR union SYM) compose THR^(d-1) [sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)], $
where $d >= 2$, $d_0 >= 1$, and $m >= 2$ (an arbitrary composite modulus) are constants, the bottom $d - 1$ layers of linear threshold gates ($THR$) have total incoming wires $W = sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)$, and *zero wire bound* is imposed on Layer $d$ (which may contain up to $2^(n^delta)$ arbitrary $THR$ and $SYM$ gates of fan-in $<= 2^(n^delta)$) or on the top $ACC^0_(d_0)[m](2^(n^delta))$ subcircuit. The wire-exponent sequence is
$ alpha_2 = 1 / 2, quad alpha_3 = 1 / 6, quad alpha_d = alpha_(d-1) / (3 + 2 alpha_(d-1)) = 1 / (7 dot 3^(d-3) - 1) quad (d >= 4), $
yielding $W <= n^(3\/2 - epsilon)$ at $d = 2$, $n^(7\/6 - epsilon)$ at $d = 3$, $n^(21\/20 - epsilon)$ at $d = 4$, and $n^(63\/62 - epsilon)$ at $d = 5$. Our $CAPP$ algorithm runs in deterministic time $2^(n - Omega(n^(delta')))$ with additive error $1\/10$, uses *no* pseudorandom generators (relying instead on a sharp Margulis–Russo unate non-triviality lemma, a deterministic 1D quantile dynamic program with the method of conditional expectations, a one-step Block Littlewood–Offord lemma for arbitrary partitions, and Williams's exact $\#SAT$ algorithm for $ACC^0 compose THR$), and respects an explicit finite-bit weight model. Combining this deterministic $CAPP$ with Ben-Sasson–Viola projection PCPs, Chen–Williams PCPP encodings (implemented via free Layer-$d$ $SYM$ gates), and a zero-bit-overhead $1\/2$-biased shift-walk gap amplification yields unconditional worst-case separations of $ENP$ (against size $2^(n^delta)$) and $NEXP$ (against polynomial size) for arbitrary real weights via Muroga's theorem. Twenty core algebraic, probabilistic, and combinatorial lemmas are formally verified in Lean 4.36 (`Acc0DepthDThreshold.lean`, zero warnings, zero `sorry`).

= Introduction and main results

Proving superlinear wire lower bounds and nontrivial derandomization algorithms for constant-depth threshold circuits augmented with composite-modulus modular gates ($ACC^0[m]$) sits at the intersection of two landmark lines of research: Williams's algorithmic method for $ACC^0[m]$ and $ACC^0[m] compose THR$ \[1, 2\], and restriction-based wire lower bounds for constant-depth threshold circuits \[3, 4, 5, 6, 7, 8\]. While Williams \[2\] gave a deterministic $2^(n - Omega(n^(delta')))$-time exact $\#SAT$ algorithm and $NEXP \/ ENP$ lower bounds for $ACC^0[m] compose THR$ (depth $d = 1$ of threshold gates), extending deterministic $CAPP$ and $ACC^0[m]$-topped lower bounds to depth $d >= 2$ threshold circuits with superlinear wires—without losing composite moduli $m$ or determinism—has remained open.

In this paper, we establish a 100% deterministic $(1\/10)$-$CAPP$ algorithm running in time $2^(n - Omega(n^(delta')))$ and unconditional worst-case $ENP$ (size $2^(n^delta)$) and $NEXP$ (polynomial size) lower bounds for
$ cal(C)_(d, d_0, m)(S, W) := ACC^0_(d_0)[m](S) compose (THR union SYM) compose THR^(d-1) [sum_(j=1)^(d-1) W_j <= W] $
with *zero wire bound* on Layer $d$ and on the top $ACC^0_(d_0)[m](S)$ subcircuit, whenever $W <= n^(1 + alpha_d - epsilon)$ and $S = 2^(n^delta)$.

== Circuit model and explicit input-weight conventions

Let $n >= 1$ be the number of Boolean input variables $x = (x_1, dots, x_n) in {0,1}^n$.
- A _linear threshold gate_ ($THR$) of fan-in $k$ computes $g(z_1, dots, z_k) = bold(1)[sum_(i=1)^k w_i z_i >= theta]$ for weights $w_1, dots, w_k in RR$ and threshold $theta in RR$.
- A _symmetric gate_ ($SYM$) of fan-in $M$ computes $g(z_1, dots, z_M) = f(sum_(i=1)^M z_i)$ for an arbitrary Boolean function $f : {0, 1, dots, M} -> {0,1}$ (complemented input pins and parallel wires are permitted, with parallel-wire multiplicities counted in $M$).
- An $ACC^0_(d_0)[m](S)$ subcircuit has depth at most $d_0$, size at most $S$, and uses unbounded fan-in $AND$, $OR$, $MOD_m$ (for a fixed constant integer $m >= 2$, possibly composite), and unary $NOT$ gates.

A circuit $C in cal(C)_(d, d_0, m)(S, W)$ has $d$ layers of threshold/symmetric gates below an $ACC^0_(d_0)[m](S)$ subcircuit:
1. *Bottom layers (Layers $1, dots, d-1$):* Arbitrary-weight $THR$ gates, with arbitrary skip connections from inputs or earlier layers (parallel wires into a $THR$ gate may always be merged by summing weights). Without loss of generality every gate in Layers $1, dots, d-1$ has fan-in at least $1$, and the total number of incoming wires across Layers $1, dots, d-1$ is $W = sum_(j=1)^(d-1) W_j$. In particular, the total number of gates in Layers $1, dots, d-1$ is at most $W$.
2. *Uncharged top threshold/symmetric layer (Layer $d$):* Up to $S$ gates, each either a $THR$ gate or a $SYM$ gate of fan-in $M <= S$ (counting parallel-wire multiplicities in $M$, in both uniform and nonuniform models), reading arbitrary outputs of Layers $1, dots, d-1$ and input variables (possibly negated). *Zero wire bound* is charged to Layer $d$.
3. *Top $ACC^0_(d_0)[m](S)$ subcircuit:* An arbitrary $ACC^0_(d_0)[m]$ subcircuit of size at most $S$ reading Layer $d$, Layers $1, dots, d-1$, and inputs, computing the single output bit $C(x)$. *Zero wire bound* is charged to this subcircuit.

*Input-weight models.* We carefully distinguish the uniform algorithmic input model from the nonuniform lower-bound model:
- *Uniform finite-bit encoded model (for Theorem 1, Deterministic $CAPP$):* The input circuit $C$ is given by an explicit finite-pin description of total size at most $2^(O(n^delta))$. Every $THR$ gate in Layers $1, dots, d-1$ has explicitly encoded integer (or rational, cleared to a common denominator) weights and threshold of bit-length at most $B_("wt") <= poly(n)$ (more generally, $B_("wt") <= 2^(O(n^delta))$; our 1D quantile DP runs in deterministic time $poly(n, W, B_("wt"))$, specifically $tilde(O)(k_g^2 \/ eta dot B_("wt"))$ bit operations per gate). Every Layer-$d$ $THR$ gate has at most $2^(n^delta)$ incoming pins with explicitly encoded integer weights and threshold of bit-length $B_("wt")^((d)) <= 2^(O(n^delta))$, and every Layer-$d$ $SYM$ gate has fan-in $M <= 2^(n^delta)$ with an explicit truth table of size $M + 1$. Crucially, once restriction and literal substitution eliminate Layers $1, dots, d-1$, every surviving wire entering a Layer-$d$ $THR$ gate is a constant or a literal on the $ell <= n$ live variables $x_S$; summing coefficients of identical surviving literals collapses every Layer-$d$ $THR$ gate to fan-in at most $ell <= n$ with integer weights of bit-length at most $B_("wt")^((d)) + ceil(log_2(2^(n^delta) + 1)) = 2^(O(n^delta))$, which is converted to small-weight $ACC^0 compose THR$ via Williams's $AC^0 compose SYM$ integer-addition theorem \[2, Theorem 2.2\] (Fact 7).
- *Nonuniform arbitrary-real-weight model (for Theorems 2 and 3, $ENP$ and $NEXP$ lower bounds):* Every $THR$ gate at every layer (Layers $1, dots, d-1$ and Layer $d$) may have *arbitrary real weights* with zero bit-length bound. By Muroga's theorem \[9\], any fan-in-$k$ $THR$ gate over ${0,1}^k$ is equivalent to an integer-weight $THR$ gate of bit-length $O(k log k)$. Thus every gate in Layers $1, dots, d-1$ (fan-in $k_g <= W <= n^(3\/2)$) has equivalent integer weights of bit-length $O(W log W) = O(n^(3\/2) log n) = poly(n)$. For Layer $d$, each gate has fan-in $M <= S$ (so $M <= poly(n)$ for Theorem 3, giving $poly(n)$-bit weights immediately, and $M <= 2^(n^delta)$ for Theorem 2, giving pre-restriction integer weights of bit-length $O(M log M) = 2^(O(n^delta))$ and total circuit description size $2^(O(n^delta))$). Furthermore, *after* restriction and literal substitution eliminate Layers $1, dots, d-1$, every Layer-$d$ $THR$ gate depends only on the $ell <= n$ remaining live variables $x_S$, so by Muroga's theorem on $ell$ variables it is even semantically equivalent to an integer-weight $THR$ gate of bit-length $O(ell log ell) = O(n log n)$.

== Main theorems and comparison with prior work

Define the depth-$d$ wire-exponent sequence $alpha_d$ for $d >= 2$ by
$ alpha_2 = 1 / 2, quad alpha_3 = 1 / 6, quad alpha_d = alpha_(d-1) / (3 + 2 alpha_(d-1)) = 1 / (7 dot 3^(d-3) - 1) quad (d >= 4). $
Concretely, $alpha_2 = 1\/2$ ($W <= n^(3\/2 - epsilon)$), $alpha_3 = 1\/6$ ($W <= n^(7\/6 - epsilon)$), $alpha_4 = 1\/20$ ($W <= n^(21\/20 - epsilon)$), and $alpha_5 = 1\/62$ ($W <= n^(63\/62 - epsilon)$).

*Theorem 1 (100% deterministic $(1\/10)$-$CAPP$).* _For every constant integer $d >= 2$, $d_0 >= 1$, $m >= 2$, and real $epsilon > 0$, there exist constants $delta = delta(d, d_0, m, epsilon) > 0$ and $delta' = delta'(d, d_0, m, epsilon) > 0$ and a *100% deterministic* algorithm that, given any circuit $C in cal(C)_(d, d_0, m)(2^(n^delta), n^(1 + alpha_d - epsilon))$ on $n$ variables in the explicit finite-bit encoded model (with $B_("wt") <= 2^(O(n^delta))$ and $B_("wt")^((d)) <= 2^(O(n^delta))$), outputs a rational number $hat(p) in [0, 1]$ satisfying_
$ abs(hat(p) - Pr_(x in {0,1}^n)[C(x) = 1]) <= 1 / 10 $
_in deterministic time $2^(n - Omega(n^(delta')))$._

*Theorem 2 (Unconditional worst-case $ENP$ lower bound, subexponential size).* _For every constant integer $d >= 2$, $d_0 >= 1$, $m >= 2$, and real $epsilon > 0$, there exist a constant $delta = delta(d, d_0, m, epsilon) > 0$ and a language $L in ENP$ such that $L$ cannot be computed (in the worst case) by any family of arbitrary-real-weight circuits in $cal(C)_(d, d_0, m)(2^(n^delta), n^(1 + alpha_d - epsilon))$._

*Theorem 3 (Unconditional worst-case $NEXP$ lower bound, polynomial size).* _For every constant integer $d >= 2$, $d_0 >= 1$, $m >= 2$, and real $epsilon > 0$, there exists a language $L in NEXP$ such that $L$ cannot be computed (in the worst case) by any family of arbitrary-real-weight circuits in $cal(C)_(d, d_0, m)(poly(n), n^(1 + alpha_d - epsilon))$._

*Comparison with prior work and the reversed charging convention.* Table 1 contrasts Theorems 1–3 with the companion paper `depth-d-threshold-wires/` \[10\] and earlier work. Crucially, this paper and \[10\] use *reversed wire-charging conventions*:
- In \[10\], *zero wires* are charged to *Layer 1* (up to $2^(n^delta)$ Layer-1 gates), wires $W = sum_(j=2)^d W_j <= n^(1 + 1\/(2^(d-2)-1) - epsilon)$ are charged to Layers $2, dots, d$, $(THR union SYM)$ is permitted at all layers with $AC^0[2]$ subcircuits (modulus $2$ only), and the proof uses probabilistic $bb(F)_2$-polynomials, yielding randomized $RP$-$SAT$ and almost-everywhere average-case $ENP$ lower bounds.
- In *this paper*, *zero wires* are charged to *Layer $d$* and the top $ACC^0_(d_0)[m](2^(n^delta))$ subcircuit (handling *arbitrary composite moduli* $m >= 2$), wires $W = sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)$ are charged to Layers $1, dots, d-1$, the algorithm is *100% deterministic $(1\/10)$-$CAPP$*, and the lower bounds are worst-case separations for both $ENP$ (size $2^(n^delta)$) and $NEXP$ (polynomial size).

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Reference*], [*Circuit class*], [*Wire charging & bound*], [*Algorithm*], [*Lower bound*],
  [Williams 14 \[2\]], [$ACC^0[m] compose THR$ ($d = 1$)], [Uncharged Layer $1$ ($2^(n^delta)$)], [Det. $\#SAT$], [$NEXP, ENP$],
  [KW16 \[5\], CSS16 \[4\]], [$THR^2$, $THR^d$ (no top $ACC^0$)], [All layers: $n^(5\/2)$ ($d=2$), $n^(1+c^(-d))$], [Rand./ZPP $SAT$], [$Pclass$ / $ENP$],
  [CT19 \[7\]], [Pure $THR^d$ (no top $ACC^0$)], [All layers: $n^(1 + exp(-O(d)))$], [Bootstrapped], [Avg-case $ENP$],
  [HHTT21 \[8\]], [Pure $THR^d$ (no top $ACC^0$)], [All layers: $n^(1 + 2^(-O(d)))$], [PRG / Det. $CAPP$], [Subexp. seed],
  [Companion \[10\]], [$(THR union SYM)^d$ + $AC^0[2]$ (mod $2$)], [*Layer 1 free*; $sum_(j=2)^d W_j <= n^(1 + 1\/(2^(d-2)-1)-epsilon)$], [Rand. $RP$-$SAT$], [a.e. Avg-case $ENP$],
  [*This paper* \ *(Thms. 1–3)*], [*$ACC^0_(d_0)[m](2^(n^delta)) compose (THR union SYM) compose THR^(d-1)$* \ *(composite $m >= 2$)*], [*Layer $d$ & $ACC^0$ free*; \ $sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)$ \ ($alpha_2 = 1\/2, alpha_3 = 1\/6, alpha_4 = 1\/20, dots$)], [*100% Det.* \ *$(1\/10)$-$CAPP$* \ *$2^(n - Omega(n^(delta')))$*], [*Worst-case* \ *$ENP$ ($2^(n^delta)$)* \ *& $NEXP$ ($poly$)*],
)
]
]

== Technical overview

Our proof of Theorem 1 proceeds in four self-contained steps:
1. *Step 1 (Sharp Margulis–Russo Unate Non-Triviality, Section 2):* Under a $p$-random restriction $rho ~ cal(R)_p$ ($p in (0, 1\/2]$), combining the non-constancy indicator $Phi_g$ (expectation $<= (2\/sqrt(3)) p sqrt(k)$) with the live-variable non-triviality potential $Psi_g\/2$ (expectation $<= (2\/sqrt(3)) p^2 k^(3\/2)$) via their geometric mean shows that any unate function $g$ on $k$ variables fails to collapse to a constant or a single literal with probability at most $(2\/sqrt(3)) p^(3\/2) k < sqrt(5\/3) p^(3\/2) k$.
2. *Step 2 (PRG-Free 1D Quantile DP + Method of Conditional Expectations, Section 3):* To derandomize live-set selection ($d = 2$) and balanced $B$-partition selection ($d >= 3$) in deterministic $poly(n, W, B_("wt"))$ time *without* any biased-PRG assumption, we evaluate the conditional expectations of $Phi_g$ and $Psi_g$ using a deterministic 1D quantile DP for Bernoulli-sum CDFs, combined with exact rational MGF products and exact rational binomial tail sums (via the method of conditional expectations \[13\]) for large fan-in $k_g > 32 B ceil(log_2(4 B n (W + 1)))$.
3. *Step 3 (Block Littlewood–Offord Lemma + Fan-In Split, Section 4):* For *every* partition $(S_1, dots, S_B)$ of $[n]$ and *every* $THR$ gate $g$, averaging over $b in [B]$ and $alpha in {0,1}^([n] without S_b)$ makes $g|_(S_b, alpha)$ fail to be $delta$-almost-constant with probability $O(sqrt(log(1\/delta) \/ B))$, proved in ten lines by sorting block variances, applying fourth-moment Paley–Zygmund ($3\/16$) + Chernoff, and conditioning on block magnitudes to invoke Erdős–Littlewood–Offord. Combining this with the fan-in split, averaging over all $b in [B]$, and deterministic $delta_0$-constancy testing reduces depth $d$ to $d - 1$ with telescoping error $< 1\/10$ and exact recurrence $alpha_2 = 1\/2$, $alpha_3 = 1\/6$, $alpha_d = alpha_(d-1)\/(3 + 2 alpha_(d-1)) = 1\/(7 dot 3^(d-3) - 1)$ ($d >= 4$).
4. *Step 4 (Top-Layer $SYM$ Elimination + Williams Exact $\#SAT$, Section 5):* Once Layers $1, dots, d-1$ are eliminated on $ell = Omega(n^(gamma_d))$ live variables, every Layer-$d$ $SYM$ gate of fan-in $M <= 2^(n^delta)$ is replaced in one line by $f(N(x)) = or.big_(v : f(v)=1) (bold(1)[N(x) >= v] and bold(1)[N(x) <= v])$, and large-weight Layer-$d$ $THR$ gates ($B_("wt")^((d)) <= 2^(O(n^delta))$) are reduced to $AC^0 compose SYM$ via Williams \[2, Theorem 2.2\], yielding an $ACC^0 compose THR$ circuit on $ell$ variables solved *exactly* in deterministic time $2^(ell - Omega(ell^(delta')))$ by Williams \[2\].

To deduce Theorems 2 and 3 (Section 6) without exceeding the near-linear wire budget $n^(1 + alpha_d - epsilon)$, we start from any $L in NTIME[2^n]$, apply Ben-Sasson–Viola's full $poly(n)$-query projection PCP \[11\], guess *one* general witness circuit $D$, deterministically form the rejection circuit $C_D(z)$, apply the Chen–Williams PCPP \[12, Lemma 24\] to $not C_D(Dec(y))$ ($y = Enc(z)$), guess *one* shared list of PCPP proof-bit circuits $T_j$, test *each* PCPP constraint $i$ separately using $<= 3$ proof circuits $T_j$ plus free Layer-$d$ $SYM$ parity gates and our zero-bit-overhead $1\/2$-biased shift-walk amplification (Lemma 8), and accept iff all constraints pass.

= Sharp Margulis–Russo unate non-triviality (Step 1)

A Boolean function $g : {0,1}^k -> {0,1}$ is _unate_ if it is monotone (nondecreasing or nonincreasing) in each coordinate individually; every $THR$ gate is unate. For $p in (0, 1\/2]$, let $cal(R)_p$ denote the $p$-random restriction distribution on ${0, 1, *}^k$ that independently sets each coordinate to $*$ (live) with probability $p$, to $0$ with probability $(1-p)\/2$, and to $1$ with probability $(1-p)\/2$. Let $S(rho) = {i in [k] : rho_i = *}$ be the live set.

For any unate function $g : {0,1}^k -> {0,1}$ and any restriction $rho in {0, 1, *}^k$, define two pointwise potentials:
$ Phi_g (rho) := bold(1)[g|_rho "is non-constant"], $
$ Psi_g (rho) := sum_(j=1)^k bold(1)[j in S(rho)] dot (bold(1)[g|_(rho_(-j), x_j = 0) "non-const"] + bold(1)[g|_(rho_(-j), x_j = 1) "non-const"]). $

*Lemma 1 (Sharp Margulis–Russo unate non-triviality).* _For every unate function $g : {0,1}^k -> {0,1}$ ($k >= 1$) and every $p in (0, 1\/2]$,_
1. _$EE_(rho ~ cal(R)_p)[Phi_g (rho)] <= (2 \/ sqrt(3)) p sqrt(k)$;_
2. _pointwise for every $rho in {0, 1, *}^k$,_
   $ bold(1)[g|_rho "neither const nor lit"] <= min(Phi_g (rho), (1 / 2) Psi_g (rho)), $
   _and $|S(rho)| dot bold(1)[g|_rho "neither const nor lit"] <= Psi_g (rho)$;_
3. _$EE_(rho ~ cal(R)_p)[Psi_g (rho)] <= (4 \/ sqrt(3)) p^2 k^(3\/2)$;_
4. _consequently, for all $k >= 1$ and $p in (0, 1\/2]$,_
   $ Pr_(rho ~ cal(R)_p)[g|_rho "is neither constant nor a single literal"] <= min(2 / sqrt(3) p sqrt(k), 2 / sqrt(3) p^2 k^(3\/2)) <= 2 / sqrt(3) p^(3\/2) k < sqrt(5 / 3) p^(3\/2) k. $

*Proof.* Flipping negatively monotone coordinates preserves unateness and the distribution $cal(R)_p$, so assume without loss of generality that $g$ is monotone increasing.

_Part 1._ By monotonicity, $g|_rho$ is non-constant if and only if $g(rho <- 0) = 0$ and $g(rho <- 1) = 1$, where $rho <- b$ replaces every $*$ by $b in {0, 1}$. Since $rho <- 0 ~ Ber((1-p)\/2)^k$ and $rho <- 1 ~ Ber((1+p)\/2)^k$, writing $mu_t (g) = EE_(x ~ Ber(t)^k)[g(x)]$ and applying the Margulis–Russo formula gives
$ EE_(rho ~ cal(R)_p)[Phi_g (rho)] = mu_((1+p)\/2)(g) - mu_((1-p)\/2)(g) = integral_((1-p)\/2)^((1+p)\/2) sum_(i=1)^k Inf_i^((t))(g) d t. $
In the $t$-biased orthonormal Fourier basis $chi_({i})^((t))(x) = (x_i - t)\/sqrt(t(1-t))$, monotonicity gives $hat(g)^((t))({i}) = sqrt(t(1-t)) Inf_i^((t))(g)$. By Cauchy–Schwarz and Parseval's identity (using $Var_t (g) = mu_t (g)(1 - mu_t (g)) <= 1\/4$),
$ sum_(i=1)^k Inf_i^((t))(g) = 1 / sqrt(t(1-t)) sum_(i=1)^k hat(g)^((t))({i}) <= sqrt(k) / sqrt(t(1-t)) sqrt(Var_t (g)) <= sqrt(k) / (2 sqrt(t(1-t))). $
For $p in (0, 1\/2]$, every $t in [(1-p)\/2, (1+p)\/2] subset.eq [1\/4, 3\/4]$ satisfies $4 t (1 - t) >= 3\/4$, so $1\/(2 sqrt(t(1-t))) <= 2\/sqrt(3)$. Integrating over an interval of length $p$ yields $EE[Phi_g (rho)] <= (2\/sqrt(3)) p sqrt(k)$.

_Part 2._ If $g|_rho$ is neither constant nor a single literal, then $g|_rho$ is non-constant (so $Phi_g (rho) = 1$) and depends on at least two distinct live variables, so $|S(rho)| >= 2$. Moreover, for *every* $j in S(rho)$, at least one of $g|_(rho_(-j), x_j = 0)$ or $g|_(rho_(-j), x_j = 1)$ must be non-constant (otherwise $g|_rho$ would be $0$, $1$, or the literal $x_j$). Hence each $j in S(rho)$ contributes at least $1$ to $Psi_g (rho)$, giving $Psi_g (rho) >= |S(rho)| >= 2$ whenever $g|_rho$ is neither constant nor a single literal. Both pointwise inequalities follow immediately.

_Part 3._ For each $j in [k]$, the indicator $bold(1)[j in S(rho)]$ (of expectation $p$) is independent of $rho_(-j)$, and $g_(x_j = 0), g_(x_j = 1)$ are monotone functions on $k - 1$ variables. Applying Part 1 to each yields
$ EE_(rho ~ cal(R)_p)[Psi_g (rho)] = p sum_(j=1)^k (EE[Phi_(g_(x_j = 0))(rho_(-j))] + EE[Phi_(g_(x_j = 1))(rho_(-j))]) <= p k dot 2 dot 2 / sqrt(3) p sqrt(k - 1) <= 4 / sqrt(3) p^2 k^(3\/2). $

_Part 4._ Taking expectations in Part 2 and applying Parts 1 and 3 gives $Pr[g|_rho "neither const nor lit"] <= min((2\/sqrt(3)) p sqrt(k), (2\/sqrt(3)) p^2 k^(3\/2)) <= sqrt(((2\/sqrt(3)) p sqrt(k))((2\/sqrt(3)) p^2 k^(3\/2))) = (2\/sqrt(3)) p^(3\/2) k < sqrt(5\/3) p^(3\/2) k$. #h(1fr) $square$

For a fixed live set $S subset.eq [n]$ and unate gate $g$ on variable set $I_g$ of size $k_g$, define the averaged potentials over uniform external assignments $alpha in {0,1}^([n] without S)$:
$ overline(Phi)_g (S) := EE_alpha [Phi_g (S, alpha)], quad overline(Psi)_g (S) := EE_alpha [Psi_g (S, alpha)]. $

*Corollary 1.1 (Expected live variables in non-trivial small-fan-in gates).* _For every unate gate $g$ of fan-in $k_g$ and every $S subset.eq [n]$,_
$ EE_(alpha in {0,1}^([n] without S)) [|I_g inter S| dot bold(1)[g|_(S, alpha) "neither const nor lit"]] <= overline(Psi)_g (S). $
_Moreover, when $S ~ Ber(p)^n$ with $p in (0, 1\/2]$ and $k_g <= K_"cut"$,_
$ EE_(S ~ Ber(p)^n) [overline(Psi)_g (S)] <= 4 / sqrt(3) p^2 k_g^(3\/2) <= 4 / sqrt(3) sqrt(p K_"cut") dot p^(3\/2) k_g. $

*Proof.* Immediate from Lemma 1(2) and Lemma 1(3), using $p^2 k_g^(3\/2) = sqrt(p k_g) dot p^(3\/2) k_g <= sqrt(p K_"cut") dot p^(3\/2) k_g$. #h(1fr) $square$

= PRG-free 1D quantile DP and method of conditional expectations (Step 2)

To avoid any pseudorandom generator assumption, we compute conditional expectations of $overline(Phi)_g$ and $overline(Psi)_g$ deterministically via a 1D quantile dynamic program for sums of independent weighted Bernoulli random variables.

*Lemma 2 (Deterministic 1D quantile DP for Bernoulli-sum CDFs).* _Let $w_1, dots, w_k$ be explicitly given $B_("wt")$-bit integers (or rationals with common denominator), let $q_1, dots, q_k in [0, 1]$ be explicitly given rational probabilities of bit-length $O(log n)$, and let $Z_1, dots, Z_k$ be independent with $Z_r ~ Ber(q_r)$. Given any threshold $theta$ and accuracy parameter $eta in (0, 1)$, there is a deterministic algorithm running in $tilde(O)((k^2 \/ eta) dot B_("wt"))$ bit operations that outputs $hat(p) in [0, 1]$ satisfying_
$ abs(hat(p) - Pr[sum_(r=1)^k w_r Z_r >= theta]) <= eta. $

*Proof.* Set $M = ceil(k \/ eta)$ and $delta_("step") = 1 \/ M <= eta \/ k$. For $r = 0, 1, dots, k$, let $F_r (t) = Pr[sum_(j=1)^r w_j Z_j >= t]$ be the exact upper-tail CDF, which satisfies the convolution recurrence
$ F_(r+1)(t) = (1 - q_(r+1)) F_r (t) + q_(r+1) F_r (t - w_(r+1)). $
We inductively maintain a deterministic $M$-point discrete distribution $tilde(S)_r$ (each atom carrying probability mass $1\/M$, stored as $M$ sorted $(B_("wt") + ceil(log_2(k+1)))$-bit numbers) with upper-tail CDF $tilde(F)_r (t) = Pr[tilde(S)_r >= t]$. At $r = 0$, $tilde(S)_0 equiv 0$ (all $M$ atoms at $0$), so $tilde(F)_0 = F_0$. Given $tilde(S)_r$, form the exact convolution distribution $tilde(S)_r + w_(r+1) Z_(r+1)$ supported on at most $2 M$ sorted atoms (with masses $(1 - q_(r+1))\/M$ and $q_(r+1)\/M$). Partition the unit probability interval $[0, 1]$ into $M$ contiguous buckets of mass $1\/M$ each, and define $tilde(S)_(r+1)$ by replacing every bucket with its maximum support point (rounding up). For every $t in RR$, this re-quantization increases the upper-tail CDF by at most one bucket's mass $delta_("step") = 1\/M$:
$ 0 <= tilde(F)_(r+1)(t) - ((1 - q_(r+1)) tilde(F)_r (t) + q_(r+1) tilde(F)_r (t - w_(r+1))) <= delta_("step"). $
By induction on $r$ (using the triangle inequality and $q_r in [0, 1]$), for all $r$ and $t$,
$ abs(tilde(F)_r (t) - F_r (t)) <= r dot delta_("step"). $
At $r = k$, returning $hat(p) = tilde(F)_k (theta)$ achieves error at most $k \/ M <= eta$. Each of the $k$ steps merges two sorted lists of length $M$ and scans $2 M$ atoms of bit-length $O(B_("wt") + log k)$, using $O(k M (B_("wt") + log k)) = tilde(O)((k^2 \/ eta) dot B_("wt"))$ bit operations. #h(1fr) $square$

*Lemma 3 (PRG-free deterministic live-set and partition selection).* _Let $cal(G)$ be a collection of Layer-1 $THR$ gates on $n$ variables with total incoming wires $W_1 = sum_(g in cal(G)) k_g$, let $W >= max(W_1, 1)$ be an integer wire upper bound, and let all weights be explicit $B_("wt")$-bit integers._
1. _($d = 2$ live-set selection.) For any target error $eta in (0, 1\/10]$ and dyadic probability $p = 2^(-r) in (0, 1\/2]$ satisfying $(2\/sqrt(3)) p^(3\/2) W <= eta \/ 16$ and $p n >= 10 ln(16 \/ eta)$, there is a deterministic $poly(n, W, B_("wt"), 1\/eta)$-time algorithm outputting a live set $S subset.eq [n]$ with $|S| >= (1\/2) p n$ and_
   $ sum_(g in cal(G)) Pr_(alpha in {0,1}^([n] without S)) [g|_(S, alpha) "neither const nor lit"] <= eta / 4 < eta. $
2. _($d >= 3$ balanced $B$-partition selection.) For any dyadic integer $B = 2^r >= 2$ with $n >= 32 B ceil(log_2(4 B n (W + 1)))$, set $K_"cut" := 32 B ceil(log_2(4 B n (W + 1)))$, $cal(G)_("small") := {g in cal(G) : k_g <= K_"cut"}$, and $cal(G)_("large") := {g in cal(G) : k_g > K_"cut"}$. There is a deterministic $poly(n, W, B_("wt"))$-time algorithm outputting a partition $[n] = S_1 union.sq dots union.sq S_B$ such that:_
   - _$|S_b| in [n\/(2 B), 2 n\/B]$ for all $b in [B]$;_
   - _$|I_g inter S_b| <= 2 k_g \/ B$ for all $g in cal(G)_("large")$ and all $b in [B]$; and_
   - _$frac(1, B) sum_(b=1)^B sum_(g in cal(G)_("small")) overline(Psi)_g (S_b) <= O(B^(-3\/2) W sqrt(log(B n (W + 1))))$._

*Proof.*
_Part 1 ($d = 2$)._ Normalize each $g in cal(G)$ to have positive weights $w_i > 0$. Partition $cal(G)$ into $cal(G)_1 = {g : k_g <= 1\/p}$ and $cal(G)_2 = {g : k_g > 1\/p}$. For any $S subset.eq [n]$, define the potential
$ Phi(S) := sum_(g in cal(G)_1) 1 / 2 overline(Psi)_g (S) + sum_(g in cal(G)_2) overline(Phi)_g (S) + 2^(floor(p n \/ 2) - |S|). $
For $S ~ Ber(p)^n$, Lemma 1(1, 3) gives
$ EE[sum_(g in cal(G)_1) 1 / 2 overline(Psi)_g (S) + sum_(g in cal(G)_2) overline(Phi)_g (S)] <= sum_(g in cal(G)_1) 2 / sqrt(3) p^2 k_g^(3\/2) + sum_(g in cal(G)_2) 2 / sqrt(3) p sqrt(k_g) <= 2 / sqrt(3) p^(3\/2) W <= eta / 16. $
For the exact dyadic MGF term, using $1 - x <= e^(-x)$ and $(1 - ln 2)\/2 > 0.15$:
$ EE[2^(floor(p n \/ 2) - |S|)] <= 2^(p n \/ 2) (1 - p + p / 2)^n = 2^(p n \/ 2) (1 - p / 2)^n <= exp(-(1 - ln 2) / 2 p n) <= exp(-1.5 ln(16 \/ eta)) <= eta / 16. $
Hence $EE[Phi(S)] <= eta \/ 8$.

For any partial assignment $s_1, dots, s_t in {0, 1}$ (where $s_i = bold(1)[i in S]$), the conditional expectation $EE[Phi(S) | s_1, dots, s_t]$ decomposes into:
- the exact rational product $2^(floor(p n \/ 2) - sum_(i <= t) s_i) dot (1 - p\/2)^(n - t)$ (exact $O(n log n)$-bit rational since $p = 2^(-r)$ is dyadic);
- for each $g in cal(G)_2$, the exact difference of two 1D Bernoulli-sum CDFs:
  $ EE[overline(Phi)_g (S) | s_1, dots, s_t] = Pr[sum_(i in I_g) w_i Z_i >= theta_g] - Pr[sum_(i in I_g) w_i Y_i >= theta_g], $
  where $Z_i = 1, Y_i = 0$ if $i <= t, s_i = 1$; $Z_i = Y_i ~ Ber(1\/2)$ if $i <= t, s_i = 0$; and $Z_i ~ Ber((1+p)\/2)$, $Y_i ~ Ber((1-p)\/2)$ independently for $i > t$; and
- for each $g in cal(G)_1$ and each $j in I_g$: if $j <= t$ and $s_j = 0$, the $j$-th summand of $overline(Psi)_g$ is $0$; if $j <= t$ and $s_j = 1$, it is the sum of two differences of 1D Bernoulli-sum CDFs on $I_g without {j}$ (for $x_j = 0$ and $x_j = 1$); and if $j > t$, by independence of $s_j ~ Ber(p)$ from $I_g without {j}$, it is $p$ times the sum of those same two differences of 1D Bernoulli-sum CDFs on $I_g without {j}$.

Across all $g in cal(G)$, there are at most $4 W$ CDF queries at each step $t$. Evaluating each CDF via Lemma 2 with per-CDF accuracy $eta_("DP") := eta \/ (1000 n (W + 1))$ estimates $EE[Phi(S) | s_1, dots, s_t]$ to additive error at most $eta \/ (250 n)$ in deterministic $poly(n, W, B_("wt"), 1\/eta)$ time. Running the method of conditional expectations for $t = 1, dots, n$ incurs total accumulated approximation error at most $2 n dot (eta \/ (250 n)) = eta \/ 125$, yielding $S$ with $Phi(S) <= eta\/8 + eta\/125 < eta\/4 < 1$. Since $2^(floor(p n \/ 2) - |S|) <= Phi(S) < 1$, we have $|S| >= floor(p n \/ 2) + 1 >= (1\/2) p n$, and by Lemma 1(2), $sum_(g in cal(G)) Pr_alpha [g|_(S, alpha) "neither const nor lit"] <= Phi(S) <= eta \/ 4$.

_Part 2 ($d >= 3$)._ Consider a uniform random $B$-partition $(S_1, dots, S_B)$ assigning each $i in [n]$ independently and uniformly to a block $b(i) in [B]$. Let $C_1 := (4\/sqrt(3)) sqrt(32)$ so that by Corollary 1.1, $EE[frac(1, B) sum_(b=1)^B sum_(g in cal(G)_("small")) overline(Psi)_g (S_b)] <= U := C_1 B^(-3\/2) W sqrt(ceil(log_2(4 B n (W + 1))))$, and round $U$ up to the nearest dyadic power $tilde(U) := 2^(ceil(log_2 U)) in [U, 2 U)$ (so $1\/(2 tilde(U))$ is an exact dyadic rational). Define the combined potential
$ cal(P)(S_1, dots, S_B) := 1 / (2 tilde(U)) dot (1 / B sum_(b=1)^B sum_(g in cal(G)_("small")) overline(Psi)_g (S_b)) + R_"size" + R_"large", $
where $R_"size" := sum_(b=1)^B bold(1)[|S_b| in.not [n\/(2 B), 2 n\/B]]$ and $R_"large" := sum_(g in cal(G)_("large")) sum_(b=1)^B bold(1)[|I_g inter S_b| > 2 k_g \/ B]$ are the exact bad-event count indicators. Since $n\/B >= 32 ceil(log_2(4 B n (W + 1))) >= 32 ln(4 B n (W + 1))$ and $k_g \/ B > 32 ln(4 B n (W + 1))$ for every $g in cal(G)_("large")$, standard multiplicative Chernoff bounds give
$ EE[R_"size"] <= 2 B exp(-n / (12 B)) <= 2 B (4 B n (W + 1))^(-8\/3) < 1 / 8, $
$ EE[R_"large"] <= B W exp(-k_g / (3 B)) <= B W (4 B n (W + 1))^(-32\/3) < 1 / 8, $
so $EE[cal(P)] <= 1\/2 + 1\/4 = 3\/4$. At each step $t = 1, dots, n$ and candidate block $b in [B]$ for variable $t$, the conditional expectations of $R_"size"$ and $R_"large"$ are *exact rational binomial tail sums* (since $1\/B$ is dyadic, computable in exact $poly(n, B, W)$ rational arithmetic with zero irrational comparisons!), and the conditional expectation of each $overline(Psi)_g (S_b)$ ($g in cal(G)_("small")$) is a sum of at most $4 k_g$ 1D Bernoulli-sum CDFs (with dyadic probabilities in ${0, 1\/2, 1, (1 plus.minus 1\/B)\/2}$), computable via Lemma 2 with per-CDF accuracy $eta_("DP") = tilde(U) \/ (1000 n (W + 1))$ in deterministic $poly(n, W, B_("wt"))$ time. Choosing $b(t) in [B]$ minimizing the estimated conditional expectation for $t = 1, dots, n$ yields $(S_1, dots, S_B)$ with $cal(P)(S_1, dots, S_B) <= 3\/4 + 2 n \/ (250 n) < 1$. Hence $R_"size" < 1$ and $R_"large" < 1$ (so $R_"size" = R_"large" = 0$, enforcing all block-size and large-gate balance inequalities), and $frac(1, B) sum_(b=1)^B sum_(g in cal(G)_("small")) overline(Psi)_g (S_b) <= 2 tilde(U) < 4 U = O(B^(-3\/2) W sqrt(log(B n (W + 1))))$. #h(1fr) $square$

= Block Littlewood–Offord lemma, fan-in split, and depth recurrence (Step 3)

A Boolean function $h : {0,1}^S -> {0,1}$ is _$delta$-almost-constant_ if there exists $c in {0,1}$ such that $Pr_(x in {0,1}^S)[h(x) != c] <= delta$. The key analytic engine for $d >= 3$ is a clean Block Littlewood–Offord lemma showing that *every* partition of $[n]$ into $B$ disjoint blocks collapses *every* linear threshold gate to $delta$-almost-constant on all but an $O(sqrt(log(1\/delta) \/ B))$ fraction of blocks and external assignments.

*Lemma 4 (Block Littlewood–Offord lemma for arbitrary partitions).* _Let $g(x) = bold(1)[sum_(i=1)^n w_i x_i >= theta]$ be any linear threshold gate on $n$ variables, let $[n] = S_1 union.sq dots union.sq S_B$ be *any* partition into $B >= 2$ disjoint blocks, and let $delta in (0, 1\/4)$. Then_
$ 1 / B sum_(b=1)^B Pr_(alpha in {0,1}^([n] without S_b)) [g|_(S_b, alpha) "is not" delta"-almost-constant"] <= O(sqrt(log(1 \/ delta) / B)). $

*Proof.* Write $g(x) = bold(1)[sum_(b=1)^B X_b >= theta']$ where $X_b = sum_(i in S_b) w_i (2 x_i - 1)$ are independent symmetric mean-$0$ Rademacher sums with variances $sigma_b^2 = Var(X_b) = sum_(i in S_b) w_i^2$. Relabel the blocks so that $sigma_1 >= sigma_2 >= dots >= sigma_B >= 0$.

Fix any block $b in [B]$, and let $p_b := Pr_alpha [g|_(S_b, alpha) "not" delta"-almost-const"]$. If $sigma_b = 0$, then $X_b equiv 0$, so $g|_(S_b, alpha)$ is constant for every $alpha$ and $p_b = 0$. Now suppose $sigma_b > 0$, and let $Y_(-b) = sum_(j != b) X_j$ (determined by $alpha$). By Hoeffding's inequality on $X_b$, setting $R_b := sigma_b sqrt(2 ln(1\/delta))$, we have $Pr[X_b > R_b] <= delta$ and $Pr[X_b < -R_b] <= delta$. Hence if $|Y_(-b) - theta'| > R_b$, then $g|_(S_b, alpha)$ is $delta$-almost-constant, so
$ p_b <= Pr[|Y_(-b) - theta'| <= R_b]. $

For $b = 1$, trivially $p_1 <= 1$. For $b >= 2$, consider every earlier block $j in {1, dots, b - 1}$, which satisfies $sigma_j >= sigma_b > 0$. Since $X_j$ is a Rademacher sum, Khintchine's inequality gives $EE[X_j^4] <= 3 sigma_j^4$. Applying the Paley–Zygmund inequality to $X_j^2$ yields
$ Pr[|X_j| >= sigma_b / 2] >= Pr[X_j^2 > sigma_j^2 / 4] >= (1 - 1 / 4)^2 (EE[X_j^2])^2 / EE[X_j^4] >= 9 / 16 dot 1 / 3 = 3 / 16. $
Let $J := {j in {1, dots, b - 1} : |X_j| >= sigma_b \/ 2}$. Because the events ${|X_j| >= sigma_b \/ 2}$ are mutually independent across $j < b$ with $EE[|J|] >= (3\/16)(b - 1)$, a multiplicative Chernoff bound gives
$ Pr[|J| < (b - 1) / 16] <= exp(-Omega(b)). $
Condition on the magnitudes $(|X_j|)_(j != b)$ and on the signs of $X_j$ for all $j in.not J$. Because each $X_j$ is symmetric around $0$, conditioned on $(|X_j|)_(j in J)$ the random signs $epsilon_j in {-1, +1}$ in $X_j = epsilon_j |X_j|$ ($j in J$, ignoring zero magnitudes) remain mutually independent uniform fair signs! Thus, whenever $|J| = m >= (b - 1)\/16$, the conditional sum $Y_(-b)$ has the form $c + sum_(j in J) epsilon_j a_j$ with fixed $c in RR$ and step sizes $a_j = |X_j| >= sigma_b \/ 2$.

By the Erdős–Littlewood–Offord theorem \[14\] (flipping any $epsilon_j$ shifts the sum by $2 a_j >= sigma_b$, so the set of $epsilon in {-1, +1}^m$ landing in any open interval of length $< sigma_b$ forms an antichain in ${0,1}^m$ of size $<= binom(m, floor(m\/2))$ by Sperner's theorem), for every open interval $I$ of length $< sigma_b$,
$ Pr_(epsilon in {-1, +1}^m)[c + sum_(j in J) epsilon_j a_j in I] <= binom(m, floor(m \/ 2)) 2^(-m) = O(1 / sqrt(m)) = O(1 / sqrt(b)). $
Cover the closed interval $[theta' - R_b, theta' + R_b]$ of length $2 R_b = 2 sigma_b sqrt(2 ln(1\/delta))$ by at most $ceil(2 sqrt(2 ln(1\/delta))) + 1 = O(sqrt(log(1\/delta)))$ open intervals of length $< sigma_b$. Summing over these intervals gives
$ p_b <= exp(-Omega(b)) + O(sqrt(log(1 \/ delta) / b)) = O(sqrt(log(1 \/ delta) / b)). $
Averaging over $b = 1, dots, B$ and using $sum_(b=1)^B b^(-1\/2) <= 2 sqrt(B)$ yields
$ 1 / B sum_(b=1)^B p_b <= O(sqrt(log(1 \/ delta) / B)). $ #h(1fr) $square$

We now combine Lemmas 2, 3, and 4 to obtain the deterministic depth-reduction step from depth $d$ to depth $d - 1$. Without loss of generality we assume $epsilon in (0, alpha_d \/ 2)$ (a smaller $epsilon$ only strengthens Theorems 1–3).

*Lemma 5 (Deterministic depth-reduction step, $d >= 3$).* _Fix $d >= 3$, $epsilon in (0, alpha_d \/ 2)$, and $eta_"step" in (0, 1\/10)$. Let $C in cal(C)_(d, d_0, m)(2^(n^delta), W)$ with $W = sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)$ and explicit $B_("wt")$-bit weights on Layers $1, dots, d-1$. (If $W_1 = 0$, every Layer-1 gate is constant, so $C$ immediately simplifies to depth $d - 1$ on $n$ variables with zero error.) For $W_1 >= 1$, set $B := 2^(floor(log_2(n^(2 alpha_d - epsilon \/ 2)))) = Theta(n^(2 alpha_d - epsilon \/ 2))$ and $delta_0 := eta_"step" \/ (4 W)$. In deterministic $poly(n, W, B_("wt"))$ time we can construct a partition $[n] = S_1 union.sq dots union.sq S_B$ such that, defining for each $b in [B]$ and $alpha in {0,1}^([n] without S_b)$ the live subset $S'_(b, alpha) subset.eq S_b$ and simplified depth-$(d-1)$ circuits $tilde(C)_(b, alpha, beta)$ ($beta in {0,1}^(S_b without S'_(b, alpha))$) by:_
1. _testing each Layer-1 gate $g in cal(G)_("large")$ ($k_g > K_"cut" = 32 B ceil(log_2(4 B n (W + 1)))$) for $delta_0$-almost-constancy under $(S_b, alpha)$ via Lemma 2 (error $delta_0 \/ 2$): if $hat(p) <= (3\/2) delta_0$ (resp. $>= 1 - (3\/2) delta_0$), replace $g$ by $0$ (resp. $1$); otherwise kill (branch on both values of) all variables in $I_g inter S_b$;_
2. _testing each Layer-1 gate $g in cal(G)_("small")$ ($k_g <= K_"cut"$) via the same $(3\/2) delta_0$ tolerant test from Lemma 2 (error $delta_0 \/ 2$): if $hat(p) <= (3\/2) delta_0$ (resp. $>= 1 - (3\/2) delta_0$), replace $g$ by $0$ (resp. $1$); else if $g|_(S_b, alpha)$ is a single literal, substitute that literal directly into Layers $2, dots, d$; else kill (branch on both values of) all variables in $I_g inter S_b$ (and replace $g$ by its resulting constant for each branch $beta$);_
_there is a deterministically checkable event $"Good"(b, alpha)$ holding with probability at least $1 - eta_"step" \/ 2$ under the two-stage distribution sampling $b$ uniformly from $[B]$ and then $alpha$ uniformly from ${0,1}^([n] without S_b)$ given $b$, such that whenever $"Good"(b, alpha)$ holds:_
- _$ell' := |S'_(b, alpha)| >= n \/ (4 B) = Omega(n^(1 - 2 alpha_d + epsilon \/ 2))$;_
- _for every branch $beta in {0,1}^(S_b without S'_(b, alpha))$, the simplified circuit $tilde(C)_(b, alpha, beta) in cal(C)_(d-1, d_0, m)(2^(n^delta), W')$ on $ell'$ variables satisfies $W' <= (ell')^(1 + alpha_(d-1) - epsilon')$ for a constant $epsilon' = epsilon'(d, epsilon) > 0$; and_
- _$abs(EE_(beta in {0,1}^(S_b without S'_(b, alpha)))[Pr_(x_(S'_(b, alpha)))[tilde(C)_(b, alpha, beta)(x_(S'_(b, alpha))) = 1]] - Pr_(x_(S_b))[C|_(S_b, alpha)(x_(S_b)) = 1]) <= 2 W delta_0 <= eta_"step" \/ 2$._

*Proof.* Run Lemma 3(2) with the total bottom-layer wire count $W = sum_(j=1)^(d-1) W_j >= W_1$ (using the same $W$ in $K_"cut"$) to obtain the balanced partition $(S_1, dots, S_B)$ in deterministic $poly(n, W, B_("wt"))$ time. For every $(b, alpha)$, branching on both values of every killed variable $x_i in S_b without S'_(b, alpha)$ preserves acceptance probability identically ($Pr_(x_(S_b))[C|_(S_b, alpha) = 1] = EE_beta [Pr_(x_(S'))[C|_(S', alpha, beta) = 1]]$). Thus the *only* approximation error on a good $(b, alpha)$ comes from replacing at most $W$ Layer-1 gates that passed the $(3\/2) delta_0$-test by constants, each incurring error at most $(3\/2) delta_0 + delta_0 \/ 2 = 2 delta_0$, for a total error at most $2 W delta_0 = eta_"step" \/ 2$ by a union bound over Layer-1 gates.

Let $K_"kill" (b, alpha)$ be the number of live variables in $S_b$ killed in steps (1) and (2). Averaging over uniform $b in [B]$ and $alpha in {0,1}^([n] without S_b)$:
- From $cal(G)_("large")$: every $g in cal(G)_("large")$ has $|I_g inter S_b| <= 2 k_g \/ B$ (Lemma 3(2)) and fails the $(3\/2) delta_0$-test only if $g|_(S_b, alpha)$ is not $delta_0$-almost-constant, which by Lemma 4 occurs with average probability $O(sqrt(log(1\/delta_0) \/ B))$. Summing over $cal(G)_("large")$ gives
  $ EE_(b, alpha)[K_"kill"^("large")] <= sum_(g in cal(G)_("large")) (2 k_g) / B dot O(sqrt(log(1 \/ delta_0) / B)) = tilde(O)(W / B^(3\/2)). $
- From $cal(G)_("small")$: by Corollary 1.1 and Lemma 3(2),
  $ EE_(b, alpha)[K_"kill"^("small")] <= 1 / B sum_(b=1)^B sum_(g in cal(G)_("small")) overline(Psi)_g (S_b) = O(B^(-3\/2) W sqrt(log(B n (W + 1)))). $

Since $W <= n^(1 + alpha_d - epsilon)$ and $B = Theta(n^(2 alpha_d - epsilon \/ 2))$, we have
$ W / B^(3\/2) = O(n^(1 + alpha_d - epsilon - 3 alpha_d + (3\/4) epsilon)) = O(n^(1 - 2 alpha_d - epsilon \/ 4)) = o(n / B), $
so $EE_(b, alpha)[K_"kill"] = o(n \/ B)$.

Now bound the remaining wires $W' = W'(b, alpha)$ in Layers $2, dots, d-1$:
- *At $d = 3$ ($alpha_3 = 1\/6$, $alpha_2 = 1\/2$):* Layers $2, dots, d-1$ consist *solely* of Layer 2, and every incoming wire $e = (g -> h)$ into Layer 2 comes from either an input variable $x_i$ (surviving only if $i in S_b$, average probability $1\/B$) or a Layer-1 $THR$ gate $g$ (surviving only if $g|_(S_b, alpha)$ is not $delta_0$-almost-constant, average probability $O(sqrt(log(1\/delta_0)\/B))$ by Lemma 4). Hence
  $ EE_(b, alpha)[W'] <= tilde(O)(W_2 dot B^(-1\/2)) <= tilde(O)(n^(1 + 1\/6 - epsilon) dot n^(-1\/6 + epsilon \/ 4)) = tilde(O)(n^(1 - (3\/4) epsilon)). $
  Meanwhile, for $ell' >= n \/ (4 B) = Omega(n^(2\/3 + epsilon \/ 2))$, we have $(ell')^(1 + alpha_2) = (ell')^(3\/2) = Omega(n^(1 + (3\/4) epsilon)) >> EE[W']$.
- *At $d >= 4$ ($alpha_d = alpha_(d-1)\/(3 + 2 alpha_(d-1))$):* Without assuming any shrinkage of wires in Layers $3, dots, d-1$, we trivially have $W' <= W <= n^(1 + alpha_d - epsilon)$. Meanwhile, for $ell' >= n \/ (4 B) = Omega(n^(1 - 2 alpha_d + epsilon \/ 2))$, the recurrence $(1 - 2 alpha_d)(1 + alpha_(d-1)) = 1 + alpha_d$ gives
  $ (ell')^(1 + alpha_(d-1)) = Omega(n^((1 - 2 alpha_d + epsilon \/ 2)(1 + alpha_(d-1)))) = Omega(n^(1 + alpha_d + (epsilon \/ 2)(1 + alpha_(d-1)))) >> n^(1 + alpha_d - epsilon) >= W'. $

Defining $"Good"(b, alpha)$ to be the event that $K_"kill"(b, alpha) <= |S_b|\/2$ and (for $d = 3$) $W'(b, alpha) <= (ell')^(3\/2 - epsilon \/ 4)$, Markov's inequality implies $Pr_(b, alpha)[not "Good"(b, alpha)] <= eta_"step" \/ 2$ for all sufficiently large $n$. #h(1fr) $square$

*Remark 1 (Why $d = 3$ achieves $alpha_3 = 1\/6$ while $d >= 4$ follows $alpha_d = alpha_(d-1)\/(3 + 2 alpha_(d-1))$: the parity-block obstruction).* At $d = 3$, every wire in Layer 2 enters from Layer 1 (a linear threshold gate on $x$), so Lemma 4 shrinks $W_2$ by $B^(-1\/2)$, giving the balance $(1 - 2 alpha_3)(1 + alpha_2) = 1$, i.e., $alpha_3 = 1\/6$. At $d >= 4$, if all wires in Layers $2, dots, d-1$ shrank by $B^(-1\/2)$, one would obtain $alpha_d = alpha_(d-1)\/(2(1 + alpha_(d-1)))$ ($alpha_4 = 1\/14$, $B = n^(1\/7)$). However, this fails for Layer-3+ wires: take $m = n^(1\/2)$ disjoint blocks of $B = n^(1\/7)$ variables each ($m B = n^(9\/14) << n$), compute $h_r = PARITY_B$ on each block via a depth-2 $THR compose THR$ circuit ($W_1 = m B^2 = n^(11\/14)$, $W_2 = m B = n^(9\/14)$), and wire all $m$ Layer-2 outputs into $n^(1\/2 + 1\/14 - epsilon)$ Layer-3 $THR$ gates ($W_3 = n^(15\/14 - epsilon)$). Under any balanced $B$-partition ($|S_b| = n^(6\/7)$), each block $r$ hits $S_b$ in *exact $1$* live variable with probability $approx 1\/e$, making every Layer-1 gate of $h_r$ constant or a single literal (zero variables killed) and making $h_r|_(S_b, alpha)$ a single literal (never $delta_0$-almost-constant!). Hence $Omega(W_3) = Omega(n^(15\/14 - epsilon))$ Layer-3 wires survive on $ell = n^(6\/7)$ live variables, exceeding $ell^(7\/6) = n^1$. Dropping the unjustified $B^(-1\/2)$ shrinkage on Layers $3, dots, d-1$ yields the airtight recurrence $alpha_d = alpha_(d-1)\/(3 + 2 alpha_(d-1)) = 1\/(7 dot 3^(d-3) - 1)$ for all $d >= 4$.

= Top-layer $SYM$ elimination and proof of Theorem 1 (Step 4)

Once Layers $1, dots, d-1$ have been eliminated on the surviving $ell$ live variables, the remaining circuit belongs to $ACC^0_(d_0)[m](2^(n^delta)) compose (THR union SYM)$ on $ell$ variables. A one-line reduction eliminates all Layer-$d$ $SYM$ gates.

*Lemma 6 (1-line $SYM -> AC^0_2(O(M)) compose THR$ reduction).* _Every symmetric gate $g(z_1, dots, z_M) = f(sum_(i=1)^M z_i)$ of fan-in $M$ with $N(z) := sum_(i=1)^M z_i in {0, 1, dots, M}$ is computed identically by a depth-2 $AC^0_2(O(M)) compose THR$ circuit:_
$ f(N(z)) = or.big_(v in {0, dots, M} : f(v) = 1) (bold(1)[N(z) >= v] and bold(1)[N(z) <= v]). $

*Proof.* Since $N(z) in {0, dots, M}$, the conjunction $bold(1)[N(z) >= v] and bold(1)[N(z) <= v]$ equals $1$ if and only if $N(z) = v$, and $bold(1)[N(z) <= v] = bold(1)[-N(z) >= -v]$ is a single $THR$ gate (with weights of bit-length $O(log M)$). There are at most $M + 1$ accepting values $v$, yielding $O(M)$ gates in $AC^0_2 compose THR$. #h(1fr) $square$

We combine Lemma 6 with Williams's exact counting algorithm for $ACC^0 compose THR$, explicitly handling large explicit bit-lengths $B = 2^(O(ell^(delta_1)))$ on Layer $d$.

*Fact 7 (Williams STOC 2014 / ToC 2018 exact $\#SAT$ for large-weight $ACC^0 compose THR$ \[2\]).* _For every constant $d_1 >= 1$ and $m >= 2$, there exists a constant $delta_1 = delta_1(d_1, m) > 0$ such that the exact number of satisfying assignments of any $ACC^0_(d_1)[m](2^(ell^(delta_1))) compose THR$ circuit on $ell$ variables—with explicit integer $THR$ weights and thresholds of bit-length at most $B <= 2^(O(ell^(delta_1)))$—can be computed deterministically in time $2^(ell - Omega(ell^(delta_1)))$._

*Proof sketch (reducing $B$-bit weights to Williams \[2, §2, fn. 3\]).* Williams's base $\#SAT$ theorem \[2, Theorem 1.2 and §2, fn. 3\] assumes $O(ell log ell)$-bit integer weights on the bottom $THR$ gates. Given an explicit $B$-bit $THR$ gate $bold(1)[sum_(i=1)^ell w_i x_i >= theta]$ with $B = 2^(O(ell^(delta_1)))$, first flip negative weights via $w_i x_i = |w_i|(1 - x_i) - |w_i|$, yielding nonnegative integer weights $tilde(w)_i = |w_i|$ and adjusted threshold $tilde(theta) = theta + sum_(i : w_i < 0) |w_i|$. Discharge constant gates directly (if $tilde(theta) <= 0$ the gate is identically $1$; if $tilde(theta) > sum_(i=1)^ell tilde(w)_i$ it is identically $0$). Otherwise $0 < tilde(theta) <= sum_(i=1)^ell tilde(w)_i < 2^(B')$ for $B' = B + ceil(log_2(ell + 1))$, so adding the threshold offset $2^(B') - tilde(theta) in {1, dots, 2^(B') - 1}$ and padding to $K = O(B + ell) = 2^(O(ell^(delta_1)))$ nonnegative $K$-bit summands (each bit a constant or literal on $x_1, dots, x_ell$) reduces the gate to bit $B'$ of their sum. By Williams \[2, Theorem 2.2\], bit $B'$ of the sum of $K$ $K$-bit integers is computed by a uniform $AC^0_c compose SYM$ circuit of constant depth $c$ and size $poly(K) = 2^(O(ell^(delta_1)))$. Replacing each bottom $SYM$ gate (fan-in $<= poly(K)$) via Lemma 6 yields $O(log K)$-bit $THR$ gates (or invoking Williams's $SYM$-bottom counting extension \[2, Theorem 1.2\] directly) inside an $ACC^0_(d_1 + c + 2)[m](2^(O(ell^(delta_1)))) compose THR$ circuit with small weights, which is solved exactly in deterministic time $2^(ell - Omega(ell^(delta_1)))$ after shrinking $delta_1$ by a constant factor. #h(1fr) $square$

*Proof of Theorem 1.* We prove by induction on $d >= 2$ that for every $d_0 >= 1$, $m >= 2$, $epsilon in (0, alpha_d \/ 2)$, and constant error budget $eta in (0, 1\/10]$, there exist $delta_d = delta_d(d_0, m, epsilon) > 0$ and $delta'_d = delta'_d(d_0, m, epsilon) > 0$ and a deterministic algorithm approximating $Pr_(x in {0,1}^n)[C(x) = 1]$ to within additive error $eta$ in time $2^(n - Omega(n^(delta'_d)))$ for every $C in cal(C)_(d, d_0, m)(2^(n^(delta_d)), n^(1 + alpha_d - epsilon))$ with $B_("wt"), B_("wt")^((d)) <= 2^(O(n^(delta_d)))$.

_Base case $d = 2$ ($alpha_2 = 1\/2$, $W_1 <= n^(3\/2 - epsilon)$)._ If $W_1 = 0$, every Layer-1 gate is constant; apply Lemma 6 to Layer-2 $SYM$ gates and invoke Fact 7 directly on all $n$ variables (error $0$). For $W_1 >= 1$, choose the largest dyadic probability $p = 2^(-r) in (0, 1\/2]$ satisfying $(2\/sqrt(3)) p^(3\/2) W_1 <= eta \/ 16$, so $p = Theta((eta \/ W_1)^(2\/3)) = Omega(n^(-1 + (2\/3) epsilon))$ and $p n = Omega(n^((2\/3) epsilon)) >= 10 ln(16 \/ eta)$ for all sufficiently large $n$. Run Lemma 3(1) in deterministic $poly(n, W_1, B_("wt"), 1\/eta)$ time to obtain a live set $S subset.eq [n]$ of size $ell := |S| >= (1\/2) p n = Omega(n^((2\/3) epsilon))$ such that $sum_(g in L_1) Pr_alpha [g|_(S, alpha) "neither const nor lit"] <= eta \/ 4 < eta$. Enumerate *all* $2^(n - ell)$ assignments $alpha in {0,1}^([n] without S)$:
- Check in deterministic $poly(n, W_1, B_("wt"))$ time whether every Layer-1 gate $g$ collapses under $(S, alpha)$ to a constant or a single literal. (For a positive-weight $THR$ gate $g(x) = bold(1)[sum_(i in I_g inter S) w_i x_i >= tilde(theta)]$ with $w_i > 0$, $g$ is constant $1$ iff $tilde(theta) <= 0$; constant $0$ iff $sum_(i in I_g inter S) w_i < tilde(theta)$; and the single literal $x_(i^*)$ iff $i^* = op("arg max")_(i in I_g inter S) w_i$ satisfies $w_(i^*) >= tilde(theta) > sum_(i in (I_g inter S) without {i^*}) w_i$—all checkable in linear time.)
- If any Layer-1 gate fails to collapse, output $0$ for this $alpha$ (contributing at most $eta$ to the overall error by Lemma 3(1)).
- Otherwise, substitute every Layer-1 gate (constant or literal) into Layer 2 and the top $ACC^0_(d_0)[m]$ subcircuit, merge identical literals in every Layer-2 $THR$ gate (producing fan-in $<= ell$ and weight bit-length $<= B_("wt")^((2)) + O(n^(delta_2)) = 2^(O(n^(delta_2)))$), and apply Lemma 6 to every Layer-2 $SYM$ gate (fan-in $M <= 2^(n^(delta_2))$). This yields an $ACC^0_(d_0 + 2)[m](2^(O(n^(delta_2)))) compose THR$ circuit on $ell = Omega(n^((2\/3) epsilon))$ variables. Choosing $delta_2 < (1\/2) dot (2\/3) epsilon dot delta_1(d_0 + 2, m)$, Fact 7 computes $Pr_(x_S)[C|_(S, alpha)(x_S) = 1]$ *exactly* in deterministic time $2^(ell - Omega(ell^(delta_1)))$.
Averaging over all $2^(n - ell)$ choices of $alpha$ takes total deterministic time $2^(n - ell) dot (poly(n, 2^(O(n^(delta_2)))) + 2^(ell - Omega(ell^(delta_1)))) = 2^(n - Omega(n^(delta'_2)))$ with $delta'_2 = (2\/3) epsilon dot delta_1(d_0 + 2, m)$ and additive error at most $eta$.

_Inductive step $d >= 3$._ Given error budget $eta <= 1\/10$, set $eta_"step" = eta \/ (2 d)$. Choose the size exponent $delta_d$ strictly below $(1 - 2 alpha_d + epsilon \/ 2) dot delta_(d-1)(d_0, m, epsilon')$ so that $2^(n^(delta_d)) <= 2^((ell')^(delta_(d-1)))$ holds on every good branch with $ell' = Omega(n^(1 - 2 alpha_d + epsilon \/ 2))$ live variables. Run Lemma 5 to obtain the partition $[n] = S_1 union.sq dots union.sq S_B$ ($B = Theta(n^(2 alpha_d - epsilon \/ 2))$). Average over all $b in [B]$ and enumerate all $alpha in {0,1}^([n] without S_b)$:
- If $not "Good"(b, alpha)$, output $0$ (contributing at most $eta_"step" \/ 2$ to the overall error).
- If $"Good"(b, alpha)$, enumerate all $beta in {0,1}^(S_b without S'_(b, alpha))$ for the killed live variables and recursively invoke the depth-$(d-1)$ $CAPP$ algorithm on $tilde(C)_(b, alpha, beta)$ (which has $ell' = Omega(n^(1 - 2 alpha_d + epsilon \/ 2))$ live variables, size $<= 2^((ell')^(delta_(d-1)))$, and $W' <= (ell')^(1 + alpha_(d-1) - epsilon')$) with error budget $eta - eta_"step"$.
The total additive error is at most $eta_"step" \/ 2 + eta_"step" \/ 2 + (eta - eta_"step") = eta$, and the total deterministic runtime is
$ B dot 2^(n - |S_b|) dot 2^(|S_b| - ell') dot 2^(ell' - Omega((ell')^(delta'_(d-1)))) = 2^(n - Omega(n^(delta'_d))), $
where $delta'_d = (1 - 2 alpha_d + epsilon \/ 2) delta'_(d-1) > 0$. Setting $eta = 1\/10$ completes Theorem 1. #h(1fr) $square$

= Wire-preserving $ENP$ and $NEXP$ lower bounds (Theorems 2 and 3)

Converting Theorem 1's deterministic $(1\/10)$-$CAPP$ into worst-case $ENP$ and $NEXP$ circuit lower bounds via Williams's algorithmic method \[1, 15\] requires avoiding two pitfalls: (i) the *near-linear wire-budget pitfall*, where composing a large verifier with a witness circuit would blow up bottom-layer wires past $n^(1 + alpha_d - epsilon)$; and (ii) *soundness loss* from guessing a verifier circuit directly rather than constructing it deterministically from a guessed witness. We resolve both cleanly via Ben-Sasson–Viola projection PCPs \[11\], Chen–Williams PCPPs \[12, Lemma 24\], and zero-bit-overhead shift-walk amplification.

== Step A: Zero-bit-overhead shift-walk gap amplification

We first establish the shift-walk amplification lemma that boosts any constant rejection density $g > 0$ to $> 1\/2$ with *zero extra input bits* and only a constant factor $t$ in wire count.

*Lemma 8 (Zero-bit-overhead shift-walk gap amplification).* _Let $V : {0,1}^m -> {0,1}$ be a rejection circuit in $cal(C)_(d, d_1, m_0)(S, W)$ such that either $Pr_z [V(z) = 1] = 0$ (YES case, identically $0$) or $Pr_z [V(z) = 1] >= g$ (NO case) for a constant $g in (0, 1)$. Set $t := ceil(2 ln(2) \/ g) = O(1)$, and let $H subset.eq {0,1}^m$ be an explicit $1\/2$-biased XOR sample space of size $|H| = poly(m)$ \[17\]. Define the amplified test family, indexed by $h = (h_1, dots, h_(t-1)) in H^(t-1)$, by_
$ V_h (z) := or.big_(r=0)^(t-1) V(z xor h_1 xor dots xor h_r) quad (h_0 := 0^m). $
_Then:_
1. _Each $V_h$ has the *exact same* $m$ input bits, belongs to $cal(C)_(d, d_1 + 1, m_0)(t S + 1, t W)$ (since XORing $z$ with a fixed shift $s in {0,1}^m$ merely flips input literals—handled directly by $THR$ weight negation and complemented input pins on Layer-$d$ $SYM$ gates, or equivalently for linear parity gates $Enc_k (z)$ by flipping the parity truth table according to $Enc_k (s) in {0,1}$), and $|H|^(t-1) = poly(m)$._
2. _In the YES case, $EE_(h in H^(t-1))[Pr_z [V_h (z) = 1]] = 0$._
3. _In the NO case,_
   $ EE_(h in H^(t-1))[Pr_z [V_h (z) = 1]] >= 1 - (1 - g) (1 - g / 2)^(t - 1) >= 1 - exp(-g (t + 1) / 2) > 1 / 2. $

*Proof.* Part (1) and Part (2) are immediate (the outer $OR_t$ adds depth $1$ and $1$ gate to the top $ACC^0$ subcircuit). For Part (3), let $A = {z in {0,1}^m : V(z) = 0}$ be the non-rejecting set, which has density $mu = |A|\/2^m <= 1 - g$. View the random walk $Z_0 = z, Z_1 = Z_0 xor h_1, dots, Z_(t-1) = Z_(t-2) xor h_(t-1)$ on the Cayley graph $G = ({0,1}^m, H)$. Because $H$ is a $1\/2$-biased set, every nontrivial character $chi_S$ ($S != emptyset$) of $({0,1}^m, xor)$ satisfies $|EE_(h in H)[chi_S (h)]| <= 1\/2$, so the normalized adjacency operator $M$ of $G$ has second-largest singular value $lambda <= 1\/2$. Let $P_A$ be the orthogonal projection onto $A$. By the standard expander-walk spectral norm bound ($||P_A M P_A|| <= mu + lambda (1 - mu)$), the probability that the walk avoids the rejecting set $overline(A)$ for all $t$ steps is
$ EE_(h in H^(t-1))[Pr_z [V_h (z) = 0]] = (chevron.l bold(1)_A, (P_A M)^(t-1) bold(1)_A chevron.r) / 2^m <= mu (mu + lambda (1 - mu))^(t - 1). $
Since $mu <= 1 - g$ and $lambda <= 1\/2$, we have $mu + lambda(1 - mu) <= (1 - g) + (1\/2) g = 1 - g\/2$, whence
$ EE_h [Pr_z [V_h (z) = 0]] <= (1 - g)(1 - g / 2)^(t - 1) <= exp(-g) dot exp(-g (t - 1) / 2) = exp(-g (t + 1) / 2). $
For $t >= 2 ln(2) \/ g$, we have $g(t + 1)\/2 > ln 2$, so $exp(-g(t + 1)\/2) < 1\/2$ and $EE_h [Pr_z [V_h (z) = 1]] > 1\/2$. #h(1fr) $square$

== Step B: Projection PCP, per-constraint PCPP testing, and proofs of Theorems 2 and 3

*Proofs of Theorems 2 and 3.* Denote the fixed $ACC^0$ modulus by $m_0 >= 2$ throughout this section (to distinguish it from the BSV randomness length $m = n + O(log n)$). Let $delta = delta(d, d_0 + 3, m_0, epsilon \/ 2) > 0$ and $delta' = delta'(d, d_0 + 3, m_0, epsilon \/ 2) > 0$ be the constants from Theorem 1, and fix $delta_0 < min(delta, delta') \/ 4$. Suppose for contradiction that $ENP subset.eq cal(C)_(d, d_0, m_0)(2^(n^(delta_0)), n^(1 + alpha_d - epsilon))$ (Theorem 2) or $NEXP subset.eq cal(C)_(d, d_0, m_0)(poly(n), n^(1 + alpha_d - epsilon))$ (Theorem 3), with arbitrary real weights. Let $S_0(n) = 2^(n^(delta_0))$ (Theorem 2) or $S_0(n) = poly(n)$ (Theorem 3).

Take *any* language $L in NTIME[2^n]$. By the Ben-Sasson–Viola full projection PCP \[11, Theorem 1.1\], on input $x in {0,1}^n$, $L$ reduces in deterministic $poly(n)$ time to a succinct verifier on randomness $z in {0,1}^m$ ($m = n + O(log n)$) making $q = poly(n)$ projection queries $pi_1(z), dots, pi_q(z) in {0,1}^m$ (each output bit of $pi_r(z)$ is a constant or a literal of $z$) and evaluating a deterministic $poly(n)$-size local rejection predicate $R_x (z, a_1, dots, a_q) in {0,1}$ such that:
- *(YES)* If $x in L$, there exists a witness $w : {0,1}^m -> {0,1}$ such that $R_x (z, w(pi_1(z)), dots, w(pi_q(z))) = 0$ for *all* $z in {0,1}^m$.
- *(NO)* If $x in.not L$, then for *every* function $w : {0,1}^m -> {0,1}$, $Pr_(z in {0,1}^m)[R_x (z, w(pi_1(z)), dots, w(pi_q(z))) = 1] >= 1\/2$.

We now design a nondeterministic algorithm deciding $L$ in time $2^(n - Omega(n^(delta')))$:
1. *Guess one general witness circuit $D$:* Nondeterministically guess a single padded general Boolean circuit descriptor $D$ on $m$ inputs of length $<= S_1 = poly(S_0(n))$ (we do *not* guess the verifier!).
2. *Deterministically construct the rejection circuit $C_D$ and PCPP constraints:* From $x$ and $D$, deterministically form the rejection circuit
   $ C_D (z) := R_x (z, D(pi_1(z)), dots, D(pi_q(z))) $
   of size $S_2 = poly(S_1, n)$. Apply the Chen–Williams PCPP construction \[12, Lemma 24 and Lemma 26\] to the circuit $not C_D (Dec(y))$, where $y = Enc(z)$ is an explicit linear error-correcting code of $z$ whose decoder $Dec$ (\[12, Lemma 26\]) has decoding radius strictly exceeding the proximity parameter of \[12, Lemma 24\] (so every bit $y_k = Enc_k (z)$ is a parity of a subset of $z_1, dots, z_m$, and whenever $C_D (z) = 1$, $y = Enc(z)$ is far from every accepting input of $not C_D compose Dec$). This produces in deterministic $poly(S_2)$ time a PCPP verifier with $M_"con" = poly(S_2)$ local constraints $i in [M_"con"]$ and proof length $L_"pf" = poly(S_2)$, where each constraint $i$ reads at most $3$ proof bits $j_1(i), j_2(i), j_3(i) in [L_"pf"]$ and $O(1)$ linear-codeword bits $Enc_(k_1(i))(z), dots, Enc_(k_c(i))(z)$ and evaluates a constant-size local rejection predicate $phi_i in {0,1}$, such that:
   - whenever $C_D (z) = 0$, there is a deterministic honest proof string $pi(D, z) in {0,1}^(L_"pf")$ (computable in $poly(S_2)$ time from $(x, D, z)$) satisfying $phi_i = 0$ for all $i in [M_"con"]$; and
   - whenever $C_D (z) = 1$, *every* proof string $pi in {0,1}^(L_"pf")$ violates at least a constant fraction $g_0 > 0$ of the $M_"con"$ constraints.
3. *Guess one shared list of PCPP proof-bit circuits $T_1, dots, T_(L_"pf")$:* Nondeterministically guess $L_"pf" = poly(S_2)$ separate circuits $T_1, dots, T_(L_"pf") in cal(C)_(d, d_0, m_0)(poly(S_0(m)), O(m^(1 + alpha_d - epsilon)))$ on $m$ inputs in the explicit finite-bit encoded model (with $O(W log W) = poly(n)$-bit weights on Layers $1, dots, d-1$ and $poly(S_0(m))$-bit weights on Layer $d$, total description size $poly(S_0(m))$ per circuit). The *same* list $(T_1, dots, T_(L_"pf"))$ is reused across all $M_"con"$ constraints.
4. *Per-constraint single-output $CAPP$ verification:* For *each* constraint $i in [M_"con"]$ separately:
   - Deterministically construct the single-output rejection circuit
     $ V_i (z) := phi_i (T_(j_1(i))(z), T_(j_2(i))(z), T_(j_3(i))(z), Enc_(k_1(i))(z), dots, Enc_(k_c(i))(z)). $
     Because $V_i$ combines at most $3$ circuits from $cal(C)_(d, d_0, m_0)(poly(S_0(m)), O(m^(1 + alpha_d - epsilon)))$, its bottom $d - 1$ layers have total wires $O(m^(1 + alpha_d - epsilon))$; each linear codeword bit $Enc_(k_r(i))(z)$ is implemented by a *free Layer-$d$ $SYM$ gate* of fan-in $<= m <= poly(S_0(m))$; and the constant-size predicate $phi_i$ is absorbed into the top $ACC^0_(d_0 + 2)[m_0](poly(S_0(m)))$ subcircuit. Thus $V_i in cal(C)_(d, d_0 + 2, m_0)(poly(S_0(m)), O(m^(1 + alpha_d - epsilon)))$.
   - Apply Lemma 8 with $g := g_0 \/ 2$ ($t = ceil(2 ln(2) \/ g) = O(1)$) to obtain $|H|^(t-1) = poly(m)$ shifted circuits $V_(i, h) in cal(C)_(d, d_0 + 3, m_0)(poly(S_0(m)), O(m^(1 + alpha_d - epsilon)))$ on $m$ inputs. Absorbing the constant wire factor into $epsilon \/ 2$ (and using $delta_0 < delta \/ 4$ so $poly(S_0(m)) <= 2^(m^delta)$ for sufficiently large $n$), every $V_(i, h)$ lies in $cal(C)_(d, d_0 + 3, m_0)(2^(m^delta), m^(1 + alpha_d - epsilon \/ 2))$.
   - Run Theorem 1's deterministic $(1\/10)$-$CAPP$ algorithm on each $V_(i, h)$ and average the $|H|^(t-1)$ estimates to obtain $hat(p)_i$.
5. *Decision rule:* Accept if and only if $hat(p)_i <= 1\/4$ for *all* $i in [M_"con"]$.

_Completeness (YES case, $x in L$)._ Define $D^*(x)$ to be the lexicographically first padded general circuit descriptor of length $<= S_1 = poly(S_0(n))$ whose rejection circuit $C_(D^*)$ rejects on *no* seed $z in {0,1}^m$ (defaulting to the all-$0$ string if none exists).
- *Existence of a valid $D^*(x)$:* For Theorem 2 ($ENP$), the lexicographically first BSV witness $w^*$ for $x$ has canonical bit-evaluation $(x, "addr") |-> w^*("addr")$ in $ENP$ (via binary search using an $NP$ oracle \[15, 16\]), so under $ENP subset.eq cal(C)_(d, d_0, m_0)(2^(n^(delta_0)), n^(1 + alpha_d - epsilon))$ it is computed by a circuit of size $poly(S_0(n))$ (hence a valid descriptor of length $<= S_1$ exists). For Theorem 3 ($NEXP$), since $NEXP subset.eq cal(C)_(d, d_0, m_0)(poly(n), n^(1 + alpha_d - epsilon)) subset.eq Pclass\/poly$, the Impagliazzo–Kabanets–Wigderson easy-witness theorem \[18\] applied to the $NEXP$ verifier checking every BSV seed $z in {0,1}^m$ (which runs in time $2^m poly(n) = 2^(n + O(log n))$; cf. Williams \[1, Theorem 5.3\] for the exponential-time verifier formulation) yields a valid $poly(n)$-size witness circuit $D^*$ and implies $NEXP = EXP$.
- *Uniform recovery of $D^*(x)$ and honest PCPP bits:* For Theorem 2 ($ENP$), $D^*(x)$ is recovered bit-by-bit in $ENP$ via $NP$ prefix queries padded to length $2^(O(n))$ (on a $2^(O(n))$-padded input, verifying that a candidate descriptor $D$ rejects on *no* seed $z in {0,1}^m$ takes deterministic $2^(O(n))$ time, so deciding whether a prefix extends to a valid descriptor is in $NP$!). For Theorem 3 ($NEXP$), since $NEXP = EXP$, $D^*(x)$ is found in $EXP$ by exhausting all $poly(n)$-bit descriptors in lexicographical order and checking all $2^m$ seeds for each.
- *Circuit size and wire budget for $T_1^*, dots, T_(L_"pf")^*$:* Consequently, the uniform map $(x, z, j) |-> pi_j(D^*(x), z)$ (outputting $0$ if no valid $D^*(x)$ exists) belongs to $ENP$ (Theorem 2) or $EXP = NEXP$ (Theorem 3). Its input length is $N_"in" = n + m + O(log S_0(n)) = O(m)$ (since $m = n + O(log n)$ and $log S_0(n) = O(n^(delta_0)) = o(m)$). Under the contradiction hypothesis on inputs of length $N_"in" = O(m)$, this map has a circuit in $cal(C)_(d, d_0, m_0)(S_0(N_"in"), N_"in"^(1 + alpha_d - epsilon)) = cal(C)_(d, d_0, m_0)(poly(S_0(m)), O(m^(1 + alpha_d - epsilon)))$. Hardwiring $x$ and each $j in [L_"pf"]$ (and applying Muroga's theorem \[9\] to convert real weights to explicit finite-bit weights) yields valid circuits $T_1^*, dots, T_(L_"pf")^* in cal(C)_(d, d_0, m_0)(poly(S_0(m)), O(m^(1 + alpha_d - epsilon)))$ on $m$ inputs.

Guessing $D^*(x)$ and $(T_1^*, dots, T_(L_"pf")^*)$ makes $V_i equiv 0$ and $V_(i, h) equiv 0$ for every $i in [M_"con"]$, so Theorem 1 outputs $hat(p)_i <= 1\/10 < 1\/4$ for all $i$, and the algorithm accepts.

_Soundness (NO case, $x in.not L$)._ For *every* guessed witness circuit $D$ and *every* guessed list $(T_1, dots, T_(L_"pf"))$, BSV soundness gives $Pr_z [C_D (z) = 1] >= 1\/2$. For every $z$ with $C_D (z) = 1$, PCPP soundness (\[12, Lemmas 24 and 26\]) guarantees that the string $(T_1(z), dots, T_(L_"pf")(z))$ violates at least a $g_0$ fraction of the $M_"con"$ constraints. Averaging over $z in {0,1}^m$ and $i in [M_"con"]$ yields
$ 1 / M_"con" sum_(i=1)^(M_"con") Pr_z [V_i (z) = 1] >= 1 / 2 g_0 = g. $
Therefore there exists *some* constraint $i^* in [M_"con"]$ with $Pr_z [V_(i^*)(z) = 1] >= g$. By Lemma 8, $EE_h [Pr_z [V_(i^*, h)(z) = 1]] > 1\/2$, so Theorem 1's $(1\/10)$-$CAPP$ returns $hat(p)_(i^*) > 1\/2 - 1\/10 = 4\/10 > 1\/4$, causing the algorithm to reject.

_Running time and contradiction._ Since $delta_0 < min(delta, delta') \/ 4$ (for Theorem 2; for Theorem 3, $S_0(n) = poly(n)$), the total nondeterministic guess length is $poly(S_0(n)) = 2^(O(n^(delta_0)))$, the number of constraints is $M_"con" = 2^(O(n^(delta_0))) << 2^(Omega(n^(delta')))$, and the total running time is
$ 2^(O(n^(delta_0))) dot poly(m) dot 2^(m - Omega(m^(delta'))) = 2^(n - Omega(n^(delta'))). $
Thus $NTIME[2^n] subset.eq NTIME[2^(n - Omega(n^(delta')))]$, contradicting the nondeterministic time hierarchy theorem \[19\]. #h(1fr) $square$

*Remark 2 (Why $NQP$ via Murray–Williams \[20\] is not claimed).* Murray and Williams \[20\] strengthened $NEXP$ lower bounds to $NQP = NTIME[n^(polylog(n))]$ for $ACC^0$ circuits by scaling witness circuits down to quasi-polynomial size $2^(O(log^c n))$. In our wire-bounded model, however, the MW18 easy-witness compression produces a verifier on $m = O(log^c n)$ input bits whose circuit has size $2^(Theta(m^(1\/c)))$ and wire count $W(m) = 2^(Theta(m^(1\/c))) >> m^(1 + alpha_d - epsilon)$. Because $2^(Theta(m^(1\/c)))$ exceeds any fixed polynomial wire budget $m^(1 + alpha_d - epsilon)$, the Murray–Williams $NQP$ transfer does not apply here, and we deliberately restrict our unconditional separations to $ENP$ (Theorem 2) and $NEXP$ (Theorem 3).

= Formal verification in Lean 4.36

To provide machine-checked assurance for the core algebraic, probabilistic, and combinatorial inequalities underlying Theorems 1–3, we formalized 20 core theorems in Lean 4.36 (`Acc0DepthDThreshold.lean`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms only. Table 2 maps the verified Lean theorems to the corresponding results in this paper.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper result*], [*Verified Lean 4.36 theorems (`Acc0DepthDThreshold.lean`)*], [*Count*],
  [Lemma 1 & Lemma 3(1) (Unate indicator, sharp Margulis–Russo, $Psi_g$ geomean, dyadic MGF)], [`unate_indicator_bound`, `unate_indicator_bound_01`, `margulis_russo_geomean`, `margulis_russo_psi_geomean`, `mgf_size_tail`], [5],
  [Lemma 2 (1D quantile DP error telescoping)], [`quantile_dp_error_bound`], [1],
  [Lemma 4 (Khintchine + Paley–Zygmund $3\/16$ tail & symmetry bounds)], [`symmetric_disjoint_interval_le_half`, `paley_zygmund_tail_ge_3_16`, `paley_zygmund_13_16`], [3],
  [Lemma 5 (Block-LO depth recurrence $alpha_d$, fan-in split, telescoping error)], [`alpha_closed_form`, `alpha_pos`, `alpha_lt_half`, `alpha_values`, `alpha_induction_step_3`, `alpha_induction_step`, `capp_telescoping_error`, `fanin_split_budget`], [8],
  [Lemma 6 (1-line $SYM -> AC^0_2(O(M)) compose THR$)], [`sym_eq_disj_interval_thr`], [1],
  [Lemma 8 (Zero-bit-overhead shift-walk amplification)], [`shift_walk_amplification`, `shift_walk_amplification_lt_half`], [2],
)
]
]

_Scope of formalization._ This is a *partial formalization* machine-checking the 20 core algebraic, probabilistic, and combinatorial lemmas listed in Table 2; it does not formalize Turing-machine complexity classes ($ENP, NEXP$), the Erdős–Littlewood–Offord theorem, Williams's $\#SAT$ algorithm \[2\], or Ben-Sasson–Viola / Chen–Williams PCP constructions, which are proved or invoked in the paper text.

= Conclusion

We have proved a 100% deterministic $2^(n - Omega(n^(delta')))$-time $(1\/10)$-$CAPP$ algorithm and unconditional worst-case $ENP$ (size $2^(n^delta)$) and $NEXP$ (polynomial size) lower bounds for $ACC^0_(d_0)[m](2^(n^delta)) compose (THR union SYM) compose THR^(d-1)$ with composite moduli $m >= 2$, zero wire bound on Layer $d$ and the top $ACC^0$ subcircuit, and bottom-layer wire bound $sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)$ ($alpha_2 = 1\/2, alpha_3 = 1\/6, alpha_d = 1\/(7 dot 3^(d-3) - 1)$ for $d >= 4$). Our proof is completely PRG-free, handles arbitrary real weights in the nonuniform lower bounds via Muroga's theorem, and preserves the near-linear wire budget through per-constraint PCPP verification and zero-bit-overhead shift-walk gap amplification. Closing the gap between the $d = 3$ exponent $alpha_3 = 1\/6$ and the $d >= 4$ parity-block barrier $alpha_d = alpha_(d-1)\/(3 + 2 alpha_(d-1))$—or combining both Layer-1-free and Layer-$d$-free regimes—remains an appealing open problem.

*Acknowledgments.* We gratefully acknowledge `pnp` for identifying the Block Littlewood–Offord upgrade (Lemma 4, strengthening the $d >= 3$ wire exponents from $1\/(10 dot 4^(d-3) - 1)$ to $1\/(7 dot 3^(d-3) - 1)$), the streamlined $Psi_g$ Margulis–Russo potential in Lemma 1, and the per-constraint PCPP soundness refinement in Section 6.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] R. Williams. _Nonuniform $ACC$ circuit lower bounds._ Journal of the ACM 61(1), 2014, Article 2 (CCC 2011). \
\[2\] R. Williams. _New algorithms and lower bounds for circuits with linear threshold gates._ STOC, 2014, pp. 194–202 (Theory of Computing 14(17), 2018). \
\[3\] R. Impagliazzo, R. Paturi and M. E. Saks. _Size-depth tradeoffs for threshold circuits._ SIAM Journal on Computing 26(3), 1997, pp. 693–707. \
\[4\] R. Chen, R. Santhanam and S. Srinivasan. _Average-case lower bounds and satisfiability algorithms for small threshold circuits._ CCC, 2016 (Theory of Computing 14(9), 2018, pp. 1–55). \
\[5\] D. M. Kane and R. Williams. _Super-linear gate and super-quadratic wire lower bounds for depth-two and depth-three threshold circuits._ STOC, 2016, pp. 633–643. \
\[6\] R. Tell. _Quantified derandomization of linear threshold circuits._ STOC, 2018, pp. 855–865. \
\[7\] L. Chen and R. Tell. _Bootstrapping results for threshold circuits "just beyond" known lower bounds._ STOC, 2019, pp. 34–41. \
\[8\] P. Hatami, W. M. Hoza, A. Tal and R. Tell. _Fooling constant-depth threshold circuits._ FOCS, 2021, pp. 104–115. \
\[9\] S. Muroga. _Threshold Logic and Its Applications._ Wiley-Interscience, New York, 1971. \
\[10\] D. Berlin. _Superlinear wire lower bounds and exponentially faster SAT for constant-depth threshold and symmetric circuits._ Companion manuscript (`depth-d-threshold-wires`), 2026. \
\[11\] E. Ben-Sasson and E. Viola. _Short PCPs with projection queries._ ICALP, 2014, pp. 163–173. \
\[12\] L. Chen and R. Williams. _Stronger connections between circuit analysis and circuit lower bounds, via PCPs of proximity._ CCC, 2019, Article 19. \
\[13\] P. Raghavan. _Probabilistic construction of deterministic algorithms: approximating packing integer programs._ Journal of Computer and System Sciences 37(2), 1988, pp. 130–143. \
\[14\] P. Erdős. _On a lemma of Littlewood and Offord._ Bulletin of the American Mathematical Society 51(12), 1945, pp. 898–902. \
\[15\] R. Williams. _Improving exhaustive search implies superpolynomial lower bounds._ SIAM Journal on Computing 42(3), 2013, pp. 1218–1244. \
\[16\] L. Chen, X. Lyu and R. Williams. _Almost-everywhere circuit lower bounds from non-trivial derandomization._ FOCS, 2020, pp. 1–12. \
\[17\] J. Naor and M. Naor. _Small-bias probability spaces: efficient constructions and applications._ SIAM Journal on Computing 22(4), 1993, pp. 838–856. \
\[18\] R. Impagliazzo, V. Kabanets and A. Wigderson. _In search of an easy witness: exponential time vs. probabilistic polynomial time._ Journal of Computer and System Sciences 65(4), 2002, pp. 672–694. \
\[19\] S. Žák. _A Turing machine time hierarchy._ Theoretical Computer Science 26(3), 1983, pp. 327–333. \
\[20\] C. Murray and R. Williams. _Circuit lower bounds for nondeterministic quasi-polytime from a new easy witness lemma._ STOC, 2018, pp. 890–901.
