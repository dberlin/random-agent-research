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
where $d >= 2$, $d_0 >= 1$, and $m >= 2$ (an arbitrary composite modulus) are constants, the bottom $d - 1$ layers of linear threshold gates ($THR$) have total incoming wires $W = sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)$, and *zero wire bound* is imposed on Layer $d$ (which may contain up to $2^(n^delta)$ arbitrary $THR$ and $SYM$ gates with up to $2^(n^delta)$ wires) or on the top $ACC^0_(d_0)[m](2^(n^delta))$ subcircuit. The wire-exponent sequence is
$ alpha_2 = 1 / 2, quad alpha_3 = 1 / 9, quad alpha_d = alpha_(d-1) / (4 + 3 alpha_(d-1)) = 1 / (10 dot 4^(d-3) - 1) quad (d >= 4), $
yielding $W <= n^(3\/2 - epsilon)$ at $d = 2$, $n^(10\/9 - epsilon)$ at $d = 3$, $n^(40\/39 - epsilon)$ at $d = 4$, and $n^(160\/159 - epsilon)$ at $d = 5$. Our $CAPP$ algorithm runs in deterministic time $2^(n - Omega(n^(delta')))$ with additive error $1\/10$, uses *no* pseudorandom generators (relying instead on a sharp Margulis–Russo unate non-triviality lemma, a deterministic 1D quantile dynamic program with the method of conditional expectations, a deterministic partition $delta$-nonconstancy lemma for arbitrary partitions, and Williams's exact $\#SAT$ algorithm for $ACC^0 compose THR$), and respects an explicit finite-bit weight model. Combining this deterministic $CAPP$ with Ben-Sasson–Viola projection PCPs, Chen–Tell / Williams PCPP encodings (implemented via free Layer-$d$ $SYM$ gates), and a zero-bit-overhead $1\/2$-biased shift-walk gap amplification yields unconditional worst-case separations of $ENP$ (against size $2^(n^delta)$) and $NEXP$ (against polynomial size) for arbitrary real weights via Muroga's theorem. Seventeen core algebraic, probabilistic, and combinatorial lemmas are formally verified in Lean 4.36 (`Acc0DepthDThreshold.lean`, zero warnings, zero `sorry`).

= Introduction and main results

Proving superlinear wire lower bounds and nontrivial derandomization algorithms for constant-depth threshold circuits augmented with composite-modulus modular gates ($ACC^0[m]$) sits at the intersection of two landmark lines of research: Williams's algorithmic method for $ACC^0[m]$ and $ACC^0[m] compose THR$ \[1, 2\], and restriction-based wire lower bounds for constant-depth threshold circuits \[3, 4, 5, 6, 7, 8\]. While Williams \[2\] gave a deterministic $2^(n - Omega(n^(delta')))$-time exact $\#SAT$ algorithm and $NEXP \/ ENP$ lower bounds for $ACC^0[m] compose THR$ (depth $d = 1$ of threshold gates), extending deterministic $CAPP$ and $ACC^0[m]$-topped lower bounds to depth $d >= 2$ threshold circuits with superlinear wires—without losing composite moduli $m$ or determinism—has remained open.

In this paper, we establish a 100% deterministic $(1\/10)$-$CAPP$ algorithm running in time $2^(n - Omega(n^(delta')))$ and unconditional worst-case $ENP$ (size $2^(n^delta)$) and $NEXP$ (polynomial size) lower bounds for
$ cal(C)_(d, d_0, m)(S, W) := ACC^0_(d_0)[m](S) compose (THR union SYM) compose THR^(d-1) [sum_(j=1)^(d-1) W_j <= W] $
with *zero wire bound* on Layer $d$ and on the top $ACC^0_(d_0)[m](S)$ subcircuit, whenever $W <= n^(1 + alpha_d - epsilon)$ and $S = 2^(n^delta)$.

== Circuit model and explicit input-weight conventions

Let $n >= 1$ be the number of Boolean input variables $x = (x_1, dots, x_n) in {0,1}^n$.
- A _linear threshold gate_ ($THR$) of fan-in $k$ computes $g(z_1, dots, z_k) = bold(1)[sum_(i=1)^k w_i z_i >= theta]$ for weights $w_1, dots, w_k in RR$ and threshold $theta in RR$.
- A _symmetric gate_ ($SYM$) of fan-in $M$ computes $g(z_1, dots, z_M) = f(sum_(i=1)^M z_i)$ for an arbitrary Boolean function $f : {0, 1, dots, M} -> {0,1}$ (parallel wires are permitted and counted with multiplicity in $M$).
- An $ACC^0_(d_0)[m](S)$ subcircuit has depth at most $d_0$, size at most $S$, and uses unbounded fan-in $AND$, $OR$, $MOD_m$ (for a fixed constant integer $m >= 2$, possibly composite), and unary $NOT$ gates.

A circuit $C in cal(C)_(d, d_0, m)(S, W)$ has $d$ layers of threshold/symmetric gates below an $ACC^0_(d_0)[m](S)$ subcircuit:
1. *Bottom layers (Layers $1, dots, d-1$):* Arbitrary-weight $THR$ gates, with arbitrary skip connections from inputs or earlier layers (parallel wires into a $THR$ gate may always be merged by summing weights). Without loss of generality every gate in Layers $1, dots, d-1$ has fan-in at least $1$, and the total number of incoming wires across Layers $1, dots, d-1$ is $W = sum_(j=1)^(d-1) W_j$. In particular, the total number of gates in Layers $1, dots, d-1$ is at most $W$.
2. *Uncharged top threshold/symmetric layer (Layer $d$):* Up to $S$ gates, each either a $THR$ gate or a $SYM$ gate, reading arbitrary outputs of Layers $1, dots, d-1$ and input variables. *Zero wire bound* is charged to Layer $d$.
3. *Top $ACC^0_(d_0)[m](S)$ subcircuit:* An arbitrary $ACC^0_(d_0)[m]$ subcircuit of size at most $S$ reading Layer $d$, Layers $1, dots, d-1$, and inputs, computing the single output bit $C(x)$. *Zero wire bound* is charged to this subcircuit.

*Input-weight models.* We carefully distinguish the uniform algorithmic input model from the nonuniform lower-bound model:
- *Uniform finite-bit encoded model (for Theorem 1, Deterministic $CAPP$):* The input circuit $C$ is given by an explicit finite-pin description of total size at most $2^(O(n^delta))$. Every $THR$ gate in Layers $1, dots, d-1$ has explicitly encoded integer (or rational, cleared to a common denominator) weights and threshold of bit-length at most $B_("wt") <= poly(n)$ (more generally, $B_("wt") <= 2^(O(n^delta))$; our 1D quantile DP runs in deterministic time $poly(n, W, B_("wt"))$, specifically $tilde(O)(k_g^2 \/ eta dot B_("wt"))$ bit operations per gate). Every Layer-$d$ $THR$ gate has at most $2^(n^delta)$ incoming pins with explicitly encoded integer weights and threshold of bit-length $B_("wt")^((d)) <= 2^(O(n^delta))$, and every Layer-$d$ $SYM$ gate has fan-in $M <= 2^(n^delta)$ with an explicit truth table of size $M + 1$. Crucially, once restriction and literal substitution eliminate Layers $1, dots, d-1$, every surviving wire entering a Layer-$d$ $THR$ gate is a constant or a literal on the $ell <= n$ live variables $x_S$; summing coefficients of identical surviving literals collapses every Layer-$d$ $THR$ gate to fan-in at most $ell <= n$ with integer weights of bit-length at most $B_("wt")^((d)) + ceil(log_2(2^(n^delta) + 1)) = 2^(O(n^delta))$, which Williams's exact $\#SAT$ algorithm \[2\] handles directly.
- *Nonuniform arbitrary-real-weight model (for Theorems 2 and 3, $ENP$ and $NEXP$ lower bounds):* Every $THR$ gate at every layer (Layers $1, dots, d-1$ and Layer $d$) may have *arbitrary real weights* with zero bit-length bound. By Muroga's theorem \[9\], any fan-in-$k$ $THR$ gate over ${0,1}^k$ is equivalent to an integer-weight $THR$ gate of bit-length $O(k log k)$. Thus every gate in Layers $1, dots, d-1$ (fan-in $k_g <= W <= n^(3\/2)$) has equivalent integer weights of bit-length $O(W log W) = O(n^(3\/2) log n) = poly(n)$. For Layer $d$, each gate has fan-in $M <= S$ (so $M <= poly(n)$ for Theorem 3, giving $poly(n)$-bit weights immediately, and $M <= 2^(n^delta)$ for Theorem 2, giving pre-restriction integer weights of bit-length $O(M log M) = 2^(O(n^delta))$ and total circuit description size $2^(O(n^delta))$). Furthermore, *after* restriction and literal substitution eliminate Layers $1, dots, d-1$, every Layer-$d$ $THR$ gate depends only on the $ell <= n$ remaining live variables $x_S$, so by Muroga's theorem on $ell$ variables it is even semantically equivalent to an integer-weight $THR$ gate of bit-length $O(ell log ell) = O(n log n)$.

== Main theorems and comparison with prior work

Define the depth-$d$ wire-exponent sequence $alpha_d$ for $d >= 2$ by
$ alpha_2 = 1 / 2, quad alpha_3 = 1 / 9, quad alpha_d = alpha_(d-1) / (4 + 3 alpha_(d-1)) = 1 / (10 dot 4^(d-3) - 1) quad (d >= 4). $
Concretely, $alpha_2 = 1\/2$ ($W <= n^(3\/2 - epsilon)$), $alpha_3 = 1\/9$ ($W <= n^(10\/9 - epsilon)$), $alpha_4 = 1\/39$ ($W <= n^(40\/39 - epsilon)$), and $alpha_5 = 1\/159$ ($W <= n^(160\/159 - epsilon)$).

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
  [*This paper* \ *(Thms. 1–3)*], [*$ACC^0_(d_0)[m](2^(n^delta)) compose (THR union SYM) compose THR^(d-1)$* \ *(composite $m >= 2$)*], [*Layer $d$ & $ACC^0$ free*; \ $sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)$ \ ($alpha_2 = 1\/2, alpha_3 = 1\/9, alpha_4 = 1\/39, dots$)], [*100% Det.* \ *$(1\/10)$-$CAPP$* \ *$2^(n - Omega(n^(delta')))$*], [*Worst-case* \ *$ENP$ ($2^(n^delta)$)* \ *& $NEXP$ ($poly$)*],
)
]
]

== Technical overview

Our proof of Theorem 1 proceeds in four self-contained steps:
1. *Step 1 (Sharp Margulis–Russo Unate Non-Triviality, Section 2):* Under a $p$-random restriction $rho ~ cal(R)_p$, any unate function $g$ on $k$ variables fails to collapse to a constant or a single literal with probability at most $frac(2 sqrt(2), 3) p^(3\/2) k < p^(3\/2) k < sqrt(5\/3) p^(3\/2) k$.
2. *Step 2 (PRG-Free 1D Quantile DP + Method of Conditional Expectations, Section 3):* To derandomize live-set selection ($d = 2$) and balanced $B$-partition selection ($d >= 3$) in deterministic $poly(n, W, B_("wt"))$ time *without* any biased-PRG assumption, we evaluate the conditional expectations of the Margulis–Russo upper-bound potentials $Phi_g, Psi_g$ (for small fan-in $k_g <= B log n$) using a deterministic 1D quantile DP for Bernoulli-sum CDFs, combined with Raghavan's Chernoff pessimistic estimator (for large fan-in $k_g > B log n$).
3. *Step 3 (Deterministic Partition $delta$-Nonconstancy + Fan-In Split, Section 4):* For *every* partition $(S_1, dots, S_B)$ of $[n]$ and *every* $THR$ gate $g$, averaging over $b in [B]$ and $alpha in {0,1}^([n] without S_b)$ makes $g|_(S_b, alpha)$ fail to be $delta$-almost-constant with probability $O(B^(-1\/3) log(B\/delta) log log B)$, proved via Berry–Esseen (flat tail $r^* <= L$) and Khintchine + Paley–Zygmund ($13\/16 < 19\/20$) + disjoint-interval symmetry ($<= 1\/2$ for $|c| > sigma\/4$) + reverse-induction Hoeffding super-blocks (rapidly decaying tail $r^* > L$). Combining this with the fan-in split ($k_g <= B log n$ vs. $k_g > B log n$), averaging over all $b in [B]$, and deterministic $delta_0$-constancy testing reduces depth $d$ to $d - 1$ with telescoping error $< 1\/10$ and exact recurrence $alpha_2 = 1\/2$, $alpha_3 = 1\/9$, $alpha_d = alpha_(d-1)\/(4 + 3 alpha_(d-1))$ ($d >= 4$).
4. *Step 4 (Top-Layer $SYM$ Elimination + Williams Exact $\#SAT$, Section 5):* Once Layers $1, dots, d-1$ are eliminated on $ell = Omega(n^(gamma_d))$ live variables, every Layer-$d$ $SYM$ gate of fan-in $M <= 2^(n^delta)$ is replaced in one line by $f(N(x)) = or.big_(v : f(v)=1) (bold(1)[N(x) >= v] and bold(1)[N(x) <= v])$, yielding an $ACC^0_(d_0 + 2)[m](2^(O(n^delta))) compose THR$ circuit on $ell$ variables solved *exactly* in deterministic time $2^(ell - Omega(ell^(delta')))$ by Williams \[2\].

To deduce Theorems 2 and 3 (Section 6) without exceeding the near-linear wire budget $n^(1 + alpha_d - epsilon)$, we combine Ben-Sasson–Viola projection PCPs \[11\] with Chen–Tell / Williams PCPP encodings \[7, 12\] (guessing a single canonical witness circuit and placing linear PCPP parity encodings in the uncharged Layer-$d$ $SYM$ gates), and amplify any constant soundness gap $g$ to $> 1\/2$ with *zero extra input bits* via a $1\/2$-biased shift walk.

= Sharp Margulis–Russo unate non-triviality (Step 1)

A Boolean function $g : {0,1}^k -> {0,1}$ is _unate_ if it is monotone (nondecreasing or nonincreasing) in each coordinate individually; every $THR$ gate is unate. For $p in (0, 1)$, let $cal(R)_p$ denote the $p$-random restriction distribution on ${0, 1, *}^k$ that independently sets each coordinate to $*$ (live) with probability $p$, to $0$ with probability $(1-p)\/2$, and to $1$ with probability $(1-p)\/2$. Let $S(rho) = {i in [k] : rho_i = *}$ be the live set.

*Lemma 1 (Sharp Margulis–Russo unate non-triviality).* _For every unate function $g : {0,1}^k -> {0,1}$ ($k >= 1$) and every $p in (0, 1]$,_
$ Pr_(rho ~ cal(R)_p) [g|_rho "is neither constant nor a single literal"] <= (2 sqrt(2)) / 3 p^(3\/2) k < p^(3\/2) k < sqrt(5 / 3) p^(3\/2) k. $

*Proof.* Flipping negatively monotone coordinates preserves unateness and the distribution $cal(R)_p$, so assume without loss of generality that $g$ is monotone increasing.
If $k = 1$, $g|_rho$ is always constant or a single literal, so the probability is $0$.
If $k = 2$, the event requires both variables to stay live, which has probability $p^2 = (sqrt(p)\/2) dot (p^(3\/2) dot 2) <= (1\/2) p^(3\/2) k$.
Now assume $k >= 3$.
- _Case 1: $p > 1\/2$._ Then $p^(3\/2) k > (1\/2)^(3\/2) dot 3 = 3\/(2 sqrt(2))$, so the probability is at most $1 < (2 sqrt(2)\/3) p^(3\/2) k$.
- _Case 2: $p <= 1\/2$ and $p k <= 2$._ Being neither constant nor a single literal requires $|S(rho)| >= 2$, so the probability is at most $binom(k, 2) p^2 < (p^2 k^2)\/2 = (sqrt(p k)\/2) p^(3\/2) k <= (1\/sqrt(2)) p^(3\/2) k < (2 sqrt(2)\/3) p^(3\/2) k$.
- _Case 3: $p <= 1\/2$ and $p k > 2$._ The event implies $g|_rho$ is non-constant. By monotonicity, $g|_rho$ is non-constant if and only if $g(rho <- 0) = 0$ and $g(rho <- 1) = 1$, where $rho <- b$ replaces every $*$ by $b in {0,1}$. Since $rho <- 0 ~ Ber((1-p)\/2)^k$ and $rho <- 1 ~ Ber((1+p)\/2)^k$, writing $mu_t (g) = EE_(x ~ Ber(t)^k)[g(x)]$ and applying the Margulis–Russo formula gives
  $ Pr_(rho ~ cal(R)_p)[g|_rho "non-const"] = mu_((1+p)\/2)(g) - mu_((1-p)\/2)(g) = integral_((1-p)\/2)^((1+p)\/2) sum_(i=1)^k Inf_i^((t))(g) d t. $
  In the $t$-biased orthonormal Fourier basis $chi_({i})^((t))(x) = (x_i - t)\/sqrt(t(1-t))$, monotonicity gives $hat(g)^((t))({i}) = sqrt(t(1-t)) Inf_i^((t))(g)$. By Cauchy–Schwarz and Parseval's identity,
  $ sum_(i=1)^k Inf_i^((t))(g) = 1 / sqrt(t(1-t)) sum_(i=1)^k hat(g)^((t))({i}) <= sqrt(k) / sqrt(t(1-t)) sqrt(Var_t (g)) <= sqrt(k) / (2 sqrt(t(1-t))), $
  since $Var_t (g) = mu_t (g)(1 - mu_t (g)) <= 1\/4$. Substituting $t = (1 + u)\/2$ yields
  $ Pr_(rho ~ cal(R)_p)[g|_rho "non-const"] <= sqrt(k) / 2 integral_(-p)^p (d u) / sqrt(1 - u^2) = arcsin(p) sqrt(k). $
  For $p in (0, 1\/2]$, convexity of $arcsin$ gives $arcsin(p) <= (pi\/3) p$. Since $p k > 2$, we obtain
  $ arcsin(p) sqrt(k) <= pi / (3 sqrt(p k)) p^(3\/2) k < pi / (3 sqrt(2)) p^(3\/2) k < (2 sqrt(2)) / 3 p^(3\/2) k. $
Combining all cases completes the proof. #h(1fr) $square$

For depth $d >= 3$, we also need to bound the expected number of *live variables* belonging to a small-fan-in unate gate that fails to simplify. For any live set $S subset.eq [n]$ and unate (w.l.o.g. monotone) gate $g$ on variable set $I_g$ of size $k_g$, define the upper-bound potentials
$ Phi_g (S) := Pr_(alpha in {0,1}^([n] without S)) [g|_(S, alpha) "non-const"], $
$ Psi_g (S) := sum_(i in I_g) bold(1)[i in S] dot (Pr_alpha [g|_(S without {i}, alpha, x_i = 0) "non-const"] + Pr_alpha [g|_(S without {i}, alpha, x_i = 1) "non-const"]). $

*Corollary 1.1 (Expected live variables in non-trivial small-fan-in gates).* _For every unate gate $g$ of fan-in $k_g$ and every $S subset.eq [n]$,_
$ EE_(alpha in {0,1}^([n] without S)) [|I_g inter S| dot bold(1)[g|_(S, alpha) "neither const nor lit"]] <= Psi_g (S). $
_Moreover, when $S ~ Ber(p)^n$ with $p <= 1\/2$ and $k_g <= p^(-1) log n$,_
$ EE_(S ~ Ber(p)^n) [Psi_g (S)] <= (2 pi) / 3 p^(3\/2) k_g sqrt(log n) + 2 p^(3\/2) k_g = O(p^(3\/2) k_g sqrt(log n)). $

*Proof.* Fix $S$ and $alpha$. If $g|_(S, alpha)$ is neither constant nor a single literal and $i in I_g inter S$, then $g|_(S without {i}, alpha, x_i = 0)$ and $g|_(S without {i}, alpha, x_i = 1)$ cannot both be constant (otherwise $g|_(S, alpha)$ would be $0$, $1$, or the literal $x_i$ or $not x_i$). Summing over $i in I_g inter S$ and taking expectations over $alpha$ proves the pointwise inequality. For $S ~ Ber(p)^n$, independence of $bold(1)[i in S]$ from $S without {i}$ gives
$ EE_S [Psi_g (S)] = p sum_(i in I_g) (Pr_(rho ~ cal(R)_p)[g_(x_i = 0)|_rho "non-const"] + Pr_(rho ~ cal(R)_p)[g_(x_i = 1)|_rho "non-const"]). $
If $k_g <= 1\/p$, each non-constancy probability is at most $Pr[|(I_g without {i}) inter S| >= 1] <= p k_g$, giving $EE_S [Psi_g (S)] <= 2 p^2 k_g^2 = 2 sqrt(p k_g) p^(3\/2) k_g <= 2 p^(3\/2) k_g$. If $1\/p < k_g <= p^(-1) log n$, Case 3 of Lemma 1 bounds each non-constancy probability by $(pi\/3) p sqrt(k_g)$, giving $EE_S [Psi_g (S)] <= (2 pi\/3) p^2 k_g^(3\/2) = (2 pi\/3) sqrt(p k_g) p^(3\/2) k_g <= (2 pi\/3) p^(3\/2) k_g sqrt(log n)$. #h(1fr) $square$

= PRG-free 1D quantile DP and method of conditional expectations (Step 2)

To avoid any pseudorandom generator assumption, we compute conditional expectations of $Phi_g$ and $Psi_g$ deterministically via a 1D quantile dynamic program for sums of independent weighted Bernoulli random variables.

*Lemma 2 (Deterministic 1D quantile DP for Bernoulli-sum CDFs).* _Let $w_1, dots, w_k$ be explicitly given $B_("wt")$-bit integers (or rationals with common denominator), let $q_1, dots, q_k in [0, 1]$ be explicitly given rational probabilities of bit-length $O(log n)$, and let $Z_1, dots, Z_k$ be independent with $Z_r ~ Ber(q_r)$. Given any threshold $theta$ and accuracy parameter $eta in (0, 1)$, there is a deterministic algorithm running in $tilde(O)((k^2 \/ eta) dot B_("wt"))$ bit operations that outputs $hat(p) in [0, 1]$ satisfying_
$ abs(hat(p) - Pr[sum_(r=1)^k w_r Z_r >= theta]) <= eta. $

*Proof.* Set $M = ceil(k \/ eta)$ and $delta_("step") = 1 \/ M <= eta \/ k$. For $r = 0, 1, dots, k$, let $F_r (t) = Pr[sum_(j=1)^r w_j Z_j >= t]$ be the exact upper-tail CDF, which satisfies the convolution recurrence
$ F_(r+1)(t) = (1 - q_(r+1)) F_r (t) + q_(r+1) F_r (t - w_(r+1)). $
We inductively maintain a deterministic $M$-point discrete distribution $tilde(S)_r$ (each atom carrying probability mass $1\/M$, stored as $M$ sorted $(B_("wt") + ceil(log_2(k+1)))$-bit numbers) with upper-tail CDF $tilde(F)_r (t) = Pr[tilde(S)_r >= t]$. At $r = 0$, $tilde(S)_0 equiv 0$ (all $M$ atoms at $0$), so $tilde(F)_0 = F_0$. Given $tilde(S)_r$, form the exact convolution distribution $tilde(S)_r + w_(r+1) Z_(r+1)$ supported on at most $2 M$ sorted atoms (with masses $(1 - q_(r+1))\/M$ and $q_(r+1)\/M$). Partition the unit probability interval $[0, 1]$ into $M$ contiguous buckets of mass $1\/M$ each, and define $tilde(S)_(r+1)$ by replacing every bucket with its maximum support point (rounding up). For every $t in RR$, this re-quantization increases the upper-tail CDF by at most one bucket's mass $delta_("step") = 1\/M$:
$ 0 <= tilde(F)_(r+1)(t) - ((1 - q_(r+1)) tilde(F)_r (t) + q_(r+1) tilde(F)_r (t - w_(r+1))) <= delta_("step"). $
By induction on $r$ (using the triangle inequality and $q_r in [0, 1]$), for all $r$ and $t$,
$ abs(tilde(F)_r (t) - F_r (t)) <= r dot delta_("step"). $
At $r = k$, returning $hat(p) = tilde(F)_k (theta)$ achieves error at most $k \/ M <= eta$. Each of the $k$ steps merges two sorted lists of length $M$ and scans $2 M$ atoms of bit-length $O(B_("wt") + log k)$, using $O(k M (B_("wt") + log k)) = tilde(O)((k^2 \/ eta) dot B_("wt"))$ bit operations. #h(1fr) $square$

*Lemma 3 (PRG-free deterministic live-set and partition selection).* _Let $cal(G)$ be a collection of at most $W$ Layer-1 $THR$ gates on $n$ variables with total incoming wires $W = sum_(g in cal(G)) k_g$ and explicit $B_("wt")$-bit integer weights._
1. _($d = 2$ live-set selection.) For any $p in (0, 1\/2]$ with $p n >= 64$ and $p^(3\/2) W <= 1\/40$, there is a deterministic $poly(n, W, B_("wt"))$-time algorithm outputting a live set $S subset.eq [n]$ with $|S| >= (1\/2) p n$ and_
   $ sum_(g in cal(G)) Pr_(alpha in {0,1}^([n] without S)) [g|_(S, alpha) "neither const nor lit"] <= 1 / 20. $
2. _($d >= 3$ balanced $B$-partition selection.) For any integer $B >= 2$ with $n >= 32 B ln(4 B n)$, let $cal(G)_("small") = {g in cal(G) : k_g <= B log n}$ and $cal(G)_("large") = {g in cal(G) : k_g > B log n}$. There is a deterministic $poly(n, W, B_("wt"))$-time algorithm outputting a partition $[n] = S_1 union.sq dots union.sq S_B$ such that:_
   - _$|S_b| in [n\/(2 B), 2 n\/B]$ for all $b in [B]$;_
   - _$|I_g inter S_b| <= 2 k_g \/ B$ for all $g in cal(G)_("large")$ and all $b in [B]$; and_
   - _$frac(1, B) sum_(b=1)^B sum_(g in cal(G)_("small")) Psi_g (S_b) <= O(B^(-3\/2) W sqrt(log n))$._

*Proof.*
_Part 1 ($d = 2$)._ Normalize each $g in cal(G)$ to have positive weights $w_i > 0$. For any $S subset.eq [n]$, partition $cal(G)$ into $cal(G)_1 = {g : k_g <= 1\/p}$ and $cal(G)_2 = {g : k_g > 1\/p}$. Define the potential
$ Phi(S) := sum_(g in cal(G)_1) bold(1)[|I_g inter S| >= 2] + sum_(g in cal(G)_2) Phi_g (S) + exp(lambda ((1\/2) p n - |S|)), $
with $lambda = ln 2 \/ 2$. For $S ~ Ber(p)^n$, by Lemma 1 (Cases 2 and 3) we have $EE[sum_(g in cal(G)_1) bold(1)[|I_g inter S| >= 2] + sum_(g in cal(G)_2) Phi_g (S)] <= p^(3\/2) W <= 1\/40$, while the Chernoff MGF gives $EE[exp(lambda((1\/2) p n - |S|))] <= exp(-p n \/ 16) <= e^(-4) < 1\/50$, so $EE[Phi(S)] < 9\/200$.
For any partial assignment $s_1, dots, s_t in {0,1}$ (where $s_i = bold(1)[i in S]$), the conditional expectation $EE[Phi(S) | s_1, dots, s_t]$ is a sum of:
- exact $O(1)$-time combinatorial expectations for $bold(1)[|I_g inter S| >= 2]$ ($g in cal(G)_1$) and the Chernoff MGF term; and
- for each $g in cal(G)_2$, the exact difference of two Bernoulli-sum CDFs:
  $ EE[Phi_g (S) | s_1, dots, s_t] = Pr[sum_(i in I_g) w_i Z_i >= theta_g] - Pr[sum_(i in I_g) w_i Y_i >= theta_g], $
  where $Z_i = 1, Y_i = 0$ if $i <= t, s_i = 1$; $Z_i = Y_i ~ Ber(1\/2)$ if $i <= t, s_i = 0$; and $Z_i ~ Ber((1+p)\/2)$, $Y_i ~ Ber((1-p)\/2)$ independently for $i > t$.

Using Lemma 2 with per-CDF accuracy $eta_0 = 1\/(400 n W)$, we compute $EE[Phi(S) | s_1, dots, s_t]$ to additive error at most $1\/(200 n)$ in deterministic $poly(n, W, B_("wt"))$ time. Running the method of conditional expectations for $t = 1, dots, n$ (picking $s_t in {0,1}$ minimizing the estimated conditional expectation) incurs total approximation error at most $2 n dot (1\/(200 n)) = 1\/100$, yielding $S$ with $Phi(S) <= 9\/200 + 1\/100 < 1\/20$. Since $Phi(S) < 1$, we must have $|S| >= (1\/2) p n$ (else the exponential term is $>= 1$), and $sum_(g in cal(G)) Pr_alpha [g|_(S, alpha) "neither const nor lit"] <= Phi(S) <= 1\/20$.

_Part 2 ($d >= 3$)._ Consider a uniform random $B$-partition $(S_1, dots, S_B)$ assigning each $i in [n]$ independently and uniformly to a block $b(i) in [B]$. Define the combined potential
$ cal(P)(S_1, dots, S_B) := 1 / (2 C_1 B^(-3\/2) W sqrt(log n)) dot (1 / B sum_(b=1)^B sum_(g in cal(G)_("small")) Psi_g (S_b)) + R_"size" + R_"large", $
where $C_1$ is the constant in Corollary 1.1, and $R_"size", R_"large"$ are standard Raghavan Chernoff pessimistic estimators \[13\] for the bad events ${exists b : |S_b| in.not [n\/(2 B), 2 n\/B]}$ and ${exists g in cal(G)_("large"), b in [B] : |I_g inter S_b| > 2 k_g \/ B}$. Since $n\/B >= 32 ln(4 B n)$ and $k_g \/ B > log n$ for $g in cal(G)_("large")$, standard multiplicative Chernoff bounds give $EE[R_"size" + R_"large"] <= 1\/4$ (for sufficiently large $n$), while Corollary 1.1 gives $EE[cal(P)] <= 1\/2 + 1\/4 = 3\/4$.
At each step $t = 1, dots, n$, for each candidate block $b in [B]$ for variable $t$, the conditional expectations of $R_"size"$ and $R_"large"$ are exact closed-form products, and the conditional expectation of each $Psi_g (S_b)$ ($g in cal(G)_("small")$) is a sum of at most $2 k_g$ differences of Bernoulli-sum CDFs (with $q_i in {0, 1\/2, 1, (1 plus.minus 1\/B)\/2}$), computable to additive error $1\/(16 n B W)$ via Lemma 2 in deterministic $poly(n, W, B_("wt"))$ time. Choosing $b(t) in [B]$ minimizing the estimated conditional expectation for $t = 1, dots, n$ produces $(S_1, dots, S_B)$ with $cal(P)(S_1, dots, S_B) < 1$. Hence $R_"size" < 1$ and $R_"large" < 1$ (enforcing all block-size and large-gate balance inequalities), and $frac(1, B) sum_(b=1)^B sum_(g in cal(G)_("small")) Psi_g (S_b) <= 2 C_1 B^(-3\/2) W sqrt(log n)$. #h(1fr) $square$

= Deterministic partition $delta$-nonconstancy, fan-in split, and depth recurrence (Step 3)

A Boolean function $h : {0,1}^S -> {0,1}$ is _$delta$-almost-constant_ if there exists $c in {0,1}$ such that $Pr_(x in {0,1}^S)[h(x) != c] <= delta$. The key analytic engine for $d >= 3$ is that *every* partition of $[n]$ into $B$ disjoint blocks collapses *every* linear threshold gate to $delta$-almost-constant on all but an $tilde(O)(B^(-1\/3))$ fraction of blocks and external assignments.

*Lemma 4 (Deterministic partition $delta$-nonconstancy lemma).* _Let $g(x) = bold(1)[sum_(i=1)^n w_i x_i >= theta]$ be any linear threshold gate on $n$ variables, let $[n] = S_1 union.sq dots union.sq S_B$ be *any* partition into $B >= 2$ disjoint blocks, and let $delta in (0, 1\/4)$. Then_
$ 1 / B sum_(b=1)^B Pr_(alpha in {0,1}^([n] without S_b)) [g|_(S_b, alpha) "is not" delta"-almost-constant"] <= O(B^(-1\/3) log(B \/ delta) log log B). $

*Proof.* Write $g(x) = bold(1)[sum_(b=1)^B X_b >= theta']$ where $X_b = sum_(i in S_b) w_i (2 x_i - 1)$ are independent symmetric mean-$0$ Rademacher sums with variances $sigma_b^2 = Var(X_b) = sum_(i in S_b) w_i^2$ (note $2 x_i - 1 in {-1, +1}$). Relabel the blocks so that $sigma_1 >= sigma_2 >= dots >= sigma_B >= 0$, and let $T_r^2 := sum_(b=r+1)^B sigma_b^2$ be the tail variance for $0 <= r <= B$. (If $T_0 = 0$, $g$ is constant and the claim is trivial.)

For any block $b in [B]$, let $Y_(-b) = sum_(j != b) X_j$ (determined by $alpha$). By Hoeffding's inequality on $X_b$, setting $R_b := sigma_b sqrt(2 ln(1\/delta))$, we have $Pr[X_b > R_b] <= delta$ and $Pr[X_b < -R_b] <= delta$. Consequently, if $|theta' - Y_(-b)| > R_b$, then $g|_(S_b, alpha)$ is $delta$-almost-constant. Thus
$ p_b := Pr_alpha [g|_(S_b, alpha) "not" delta"-almost-const"] <= Pr[|Y_(-b) - theta'| <= R_b]. $

Set $K := ceil(B^(2\/3))$, $Delta := ceil(K ln(1 + 128 ln(200 B)))$, $s := ceil(2 ln B)$, $Delta' := ceil(K ln(1 + 128 ln(2\/delta)))$, and $L := s Delta + Delta' = O(B^(2\/3) (log B log log B + log log(2\/delta)))$. Note that if $L >= B$, the bound $1 <= L\/B$ holds trivially; assume $L < B$. Let $r^* in {0, 1, dots, B}$ be the smallest index such that $sigma_(r^* + 1)^2 <= T_(r^*)^2 \/ K$ (with $r^* = B$ if $T_r = 0$ is reached first, in which case $X_b equiv 0$ for all $b > r^*$ and $p_b = 0$).

_Case 1: $r^* <= L$._ Bound $p_b <= 1$ for $b <= r^*$ (contributing $r^* \/ B <= L \/ B$ to the average). For every $b > r^*$, condition on $X_1, dots, X_(r^*)$ and set $tilde(theta) = theta' - sum_(j=1)^(r^*) X_j$ and $Z_(-b) = sum_(j > r^*, j != b) X_j$. Then $Var(Z_(-b)) = T_(r^*)^2 - sigma_b^2 >= (1 - 1\/K) T_(r^*)^2 >= (1\/2) T_(r^*)^2$. By Khintchine's inequality, each Rademacher sum $X_j$ satisfies $EE[X_j^4] <= 3 sigma_j^4$, hence $EE[|X_j|^3] <= (EE[X_j^4])^(3\/4) <= 3^(3\/4) sigma_j^3$, and therefore
$ sum_(j > r^*, j != b) EE[|X_j|^3] <= 3^(3\/4) (max_(j > r^*) sigma_j) T_(r^*)^2 <= 3^(3\/4) T_(r^*)^3 / sqrt(K). $
By the Berry–Esseen theorem, $Z_(-b) \/ sqrt(Var(Z_(-b)))$ is within Kolmogorov distance $O(1\/sqrt(K)) = O(B^(-1\/3))$ of $cal(N)(0, 1)$, so for every $b > r^*$,
$ p_b <= Pr[|Z_(-b) - tilde(theta)| <= R_b] <= (2 R_b) / sqrt(pi T_(r^*)^2) + O(B^(-1\/3)) = O((sigma_b sqrt(ln(1\/delta))) / T_(r^*) + B^(-1\/3)). $
Averaging over $b > r^*$ and applying Cauchy–Schwarz ($sum_(b > r^*) sigma_b <= sqrt(B) T_(r^*)$) yields
$ 1 / B sum_(b=1)^B p_b <= L / B + O(sqrt(ln(1\/delta)) / sqrt(B) + B^(-1\/3)) = O(B^(-1\/3) log(B\/delta) log log B). $

_Case 2: $r^* > L$._ For every $0 <= r < L$, minimality of $r^*$ gives $sigma_(r+1)^2 > T_r^2 \/ K$, hence $T_(r+1)^2 = T_r^2 - sigma_(r+1)^2 < (1 - 1\/K) T_r^2$. Partition ${1, dots, s Delta}$ into $s$ disjoint consecutive super-blocks $U_t = sum_(j = (t-1) Delta + 1)^(t Delta) X_j$ ($1 <= t <= s$). Since $T_(t Delta)^2 <= (1 - 1\/K)^Delta T_((t-1) Delta)^2 <= e^(-Delta \/ K) T_((t-1) Delta)^2$, we have
$ sigma(U_t)^2 := Var(U_t) = T_((t-1) Delta)^2 - T_(t Delta)^2 >= (e^(Delta \/ K) - 1) T_(t Delta)^2 >= 128 ln(200 B) dot T_(t Delta)^2. $
We claim that for *every* $t in {1, dots, s}$ and *every* real $c in RR$,
$ Pr[|U_t - c| <= sigma(U_t) / 4] <= 13 / 16 < 19 / 20. $
Indeed:
- If $|c| > sigma(U_t) \/ 4$, the intervals $[c - sigma(U_t)\/4, c + sigma(U_t)\/4]$ and $[-c - sigma(U_t)\/4, -c + sigma(U_t)\/4]$ are disjoint; by symmetry ($U_t$ and $-U_t$ are identically distributed), their probabilities are equal and sum to at most $1$, so $Pr[|U_t - c| <= sigma(U_t)\/4] <= 1\/2$.
- If $|c| <= sigma(U_t) \/ 4$, then $|U_t - c| <= sigma(U_t)\/4$ implies $|U_t| <= sigma(U_t)\/2$, i.e., $U_t^2 <= sigma(U_t)^2 \/ 4$. Since $U_t$ is a Rademacher sum, Khintchine's inequality gives $EE[U_t^4] <= 3 sigma(U_t)^4$; by the Paley–Zygmund inequality applied to $U_t^2$,
  $ Pr[U_t^2 > sigma(U_t)^2 / 4] >= (1 - 1 / 4)^2 (EE[U_t^2])^2 / EE[U_t^4] >= 9 / 16 dot 1 / 3 = 3 / 16, $
  whence $Pr[|U_t - c| <= sigma(U_t)\/4] <= Pr[U_t^2 <= sigma(U_t)^2 \/ 4] <= 1 - 3\/16 = 13\/16$.

Now fix any block $b > L$ and write $W_("rem") = sum_(j > s Delta, j != b) X_j$, which has variance at most $T_(s Delta)^2$. Since $b > L = s Delta + Delta'$, we have $sigma_b^2 <= T_L^2 <= e^(-Delta' \/ K) T_(s Delta)^2 <= T_(s Delta)^2 \/ (128 ln(2\/delta))$, so $R_b = sigma_b sqrt(2 ln(1\/delta)) <= T_(s Delta)\/8 < sigma(U_t)\/8$ for all $1 <= t <= s$. Define $q_t := sup_(c in RR) Pr[|U_t + dots + U_s + W_("rem") - c| <= R_b]$ for $1 <= t <= s$, and $q_(s+1) := 1$. For each $t in {1, dots, s}$, set $Y_t := U_(t+1) + dots + U_s + W_("rem")$ (independent of $U_t$, with $Var(Y_t) <= T_(t Delta)^2$). By Hoeffding's inequality on $Y_t$,
$ Pr[|Y_t| > sigma(U_t) / 8] <= 2 exp(-sigma(U_t)^2 / (128 T_(t Delta)^2)) <= 2 exp(-ln(200 B)) = 1 / (100 B). $
For any $c in RR$, if $|U_t + Y_t - c| <= R_b$ and $|Y_t| <= sigma(U_t)\/8$, then $|U_t - c| <= sigma(U_t)\/8 + R_b <= sigma(U_t)\/4$. Conditioning on $U_t$ in this event gives
$ Pr[|U_t + Y_t - c| <= R_b] <= Pr[|U_t - c| <= sigma(U_t) / 4] dot q_(t+1) + Pr[|Y_t| > sigma(U_t) / 8] <= 13 / 16 q_(t+1) + 1 / (100 B). $
Taking the supremum over $c in RR$ gives $q_t <= (13\/16) q_(t+1) + 1\/(100 B)$. Unrolling from $t = 1$ to $s = ceil(2 ln B)$ yields
$ p_b <= q_1 <= (13 / 16)^s + 1 / (100 B) dot 16 / 3 <= B^(-2 ln(16\/13)) + 1 / (18 B) = O(B^(-1\/3)). $
Bounding $p_b <= 1$ for $b <= L$ and $p_b = O(B^(-1\/3))$ for $b > L$ gives $frac(1, B) sum_(b=1)^B p_b <= L\/B + O(B^(-1\/3)) = O(B^(-1\/3) log(B\/delta) log log B)$. #h(1fr) $square$

We now combine Lemmas 2, 3, and 4 to obtain the deterministic depth-reduction step from depth $d$ to depth $d - 1$.

*Lemma 5 (Deterministic depth-reduction step, $d >= 3$).* _Fix $d >= 3$, $epsilon > 0$, and $eta_"step" in (0, 1\/10)$. Let $C in cal(C)_(d, d_0, m)(2^(n^delta), W)$ with $W = sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)$ and explicit $B_("wt")$-bit weights on Layers $1, dots, d-1$. Set $B := floor(n^(3 alpha_d - epsilon \/ 2))$ (for $d = 3$, $B = floor(n^(1\/3 - epsilon \/ 2))$; for $d >= 4$, $B = floor(n^(3 alpha_d - epsilon \/ 2))$) and $delta_0 := eta_"step" \/ (4 W)$. In deterministic $poly(n, W, B_("wt"))$ time we can construct a partition $[n] = S_1 union.sq dots union.sq S_B$ such that, defining for each $b in [B]$ and $alpha in {0,1}^([n] without S_b)$ the simplified depth-$(d-1)$ circuit $tilde(C)_(b, alpha)$ on a live subset $S'_(b, alpha) subset.eq S_b$ by:_
1. _testing each Layer-1 gate $g in cal(G)_("large")$ ($k_g > B log n$) for $delta_0$-almost-constancy under $(S_b, alpha)$ via Lemma 2 (error $delta_0 \/ 2$): if $hat(p) <= (3\/2) delta_0$ (resp. $>= 1 - (3\/2) delta_0$), replace $g$ by $0$ (resp. $1$); otherwise kill (branch on both values of) all variables in $I_g inter S_b$;_
2. _testing each Layer-1 gate $g in cal(G)_("small")$ ($k_g <= B log n$): if $g|_(S_b, alpha)$ is $delta_0$-almost-constant (via Lemma 2), replace it by its majority constant; else if it is a single literal, substitute that literal directly into Layers $2, dots, d$; else kill (branch on both values of) all variables in $I_g inter S_b$ (and replace $g$ by its resulting constant for each branch $beta in {0,1}^(S_b without S'_(b, alpha))$);_
_there is a deterministically checkable event $"Good"(b, alpha)$ holding for at least a $1 - eta_"step" \/ 2$ fraction of pairs $(b, alpha) in [B] times {0,1}^([n] without S_b)$ such that whenever $"Good"(b, alpha)$ holds:_
- _$ell' := |S'_(b, alpha)| >= n \/ (4 B) = Omega(n^(1 - 3 alpha_d + epsilon \/ 2))$;_
- _for every branch $beta in {0,1}^(S_b without S'_(b, alpha))$, the simplified circuit $tilde(C)_(b, alpha, beta) in cal(C)_(d-1, d_0, m)(2^(n^delta), W')$ on $ell'$ variables satisfies $W' <= (ell')^(1 + alpha_(d-1) - epsilon')$ for a constant $epsilon' = epsilon'(d, epsilon) > 0$; and_
- _$abs(EE_(beta in {0,1}^(S_b without S'_(b, alpha)))[Pr_(x_(S'_(b, alpha)))[tilde(C)_(b, alpha, beta)(x_(S'_(b, alpha))) = 1]] - Pr_(x_(S_b))[C|_(S_b, alpha)(x_(S_b)) = 1]) <= 2 W delta_0 <= eta_"step" \/ 2$._

*Proof.* Run Lemma 3(2) to obtain the balanced partition $(S_1, dots, S_B)$ in deterministic $poly(n, W, B_("wt"))$ time. Observe that for every $(b, alpha)$, killing a live variable $x_i$ means averaging over $x_i in {0,1}$ (i.e., branching on both $x_i = 0$ and $x_i = 1$ in the outer CAPP enumeration over fixed variables, so that $Pr_(x_(S_b))[C|_(S_b, alpha) = 1] = EE_(beta in {0,1}^(S_b without S'))[Pr_(x_(S'))[C|_(S', alpha, beta) = 1]]$ is exact!). Thus the *only* approximation error introduced on a good $(b, alpha)$ comes from replacing at most $W$ Layer-1 gates that passed the $(3\/2) delta_0$-test by constants, each incurring error at most $(3\/2) delta_0 + delta_0 \/ 2 = 2 delta_0$, for a total error at most $2 W delta_0 = eta_"step" \/ 2$ by a union bound over Layer-1 gates.

Let $K_"kill" (b, alpha)$ be the number of live variables in $S_b$ killed in steps (1) and (2). Averaging over uniform $b in [B]$ and $alpha in {0,1}^([n] without S_b)$:
- From $cal(G)_("large")$: every $g in cal(G)_("large")$ has $|I_g inter S_b| <= 2 k_g \/ B$ (by Lemma 3(2)) and fails the $(3\/2) delta_0$-test only if $g|_(S_b, alpha)$ is not $delta_0$-almost-constant, which by Lemma 4 occurs with average probability $O(B^(-1\/3) log(B\/delta_0) log log B)$. Summing over $cal(G)_("large")$ gives
  $ EE_(b, alpha)[K_"kill"^("large")] <= sum_(g in cal(G)_("large")) (2 k_g) / B dot tilde(O)(B^(-1\/3)) = tilde(O)(W / B^(4\/3)). $
- From $cal(G)_("small")$: by Corollary 1.1 and Lemma 3(2),
  $ EE_(b, alpha)[K_"kill"^("small")] <= 1 / B sum_(b=1)^B sum_(g in cal(G)_("small")) Psi_g (S_b) = O(B^(-3\/2) W sqrt(log n)). $

Since $W <= n^(1 + alpha_d - epsilon)$ and $B = floor(n^(3 alpha_d - epsilon \/ 2))$, we have
$ W / B^(4\/3) <= O(n^(1 + alpha_d - epsilon - 4 alpha_d + (2\/3) epsilon)) = O(n^(1 - 3 alpha_d - epsilon \/ 3)) = o(n / B), $
and similarly $B^(-3\/2) W sqrt(log n) = O(n^(1 - (7\/2) alpha_d - epsilon \/ 4) sqrt(log n)) = o(n \/ B)$ (since $alpha_d > 0$). Thus $EE_(b, alpha)[K_"kill"] = o(n \/ B)$.

Now bound the remaining wires $W' = W'(b, alpha)$ in Layers $2, dots, d-1$:
- *At $d = 3$ ($alpha_3 = 1\/9$, $alpha_2 = 1\/2$):* Layers $2, dots, d-1$ consist *solely* of Layer 2, and every incoming wire $e = (g -> h)$ into Layer 2 comes from either an input variable $x_i$ (which survives only if $i in S_b$, average probability $1\/B$) or a Layer-1 $THR$ gate $g$ (which survives only if $g|_(S_b, alpha)$ is not $delta_0$-almost-constant, average probability $tilde(O)(B^(-1\/3))$ by Lemma 4). Hence
  $ EE_(b, alpha)[W'] <= tilde(O)(W_2 dot B^(-1\/3)) <= tilde(O)(n^(1 + 1\/9 - epsilon) dot n^(-1\/9 + epsilon \/ 6)) = tilde(O)(n^(1 - (5\/6) epsilon)). $
  Meanwhile, for $ell' >= n \/ (4 B) = Omega(n^(2\/3 + epsilon \/ 2))$, we have $(ell')^(1 + alpha_2) = (ell')^(3\/2) = Omega(n^(1 + (3\/4) epsilon)) >> EE[W']$.
- *At $d >= 4$ ($alpha_d = alpha_(d-1)\/(4 + 3 alpha_(d-1))$):* Without assuming any shrinkage of Wires in Layers $3, dots, d-1$, we trivially have $W' <= W <= n^(1 + alpha_d - epsilon)$. Meanwhile, for $ell' >= n \/ (4 B) = Omega(n^(1 - 3 alpha_d + epsilon \/ 2))$, the recurrence $(1 - 3 alpha_d)(1 + alpha_(d-1)) = 1 + alpha_d$ gives
  $ (ell')^(1 + alpha_(d-1)) = Omega(n^((1 - 3 alpha_d + epsilon \/ 2)(1 + alpha_(d-1)))) = Omega(n^(1 + alpha_d + (epsilon \/ 2)(1 + alpha_(d-1)))) >> n^(1 + alpha_d - epsilon) >= W'. $

Defining $"Good"(b, alpha)$ to be the event that $K_"kill"(b, alpha) <= |S_b|\/2$ and (for $d = 3$) $W'(b, alpha) <= (ell')^(3\/2 - epsilon \/ 4)$, Markov's inequality implies $Pr_(b, alpha)[not "Good"(b, alpha)] <= eta_"step" \/ 2$ for all sufficiently large $n$. #h(1fr) $square$

*Remark 1 (Why $d = 3$ achieves $alpha_3 = 1\/9$ while $d >= 4$ follows $alpha_d = alpha_(d-1)\/(4 + 3 alpha_(d-1))$: the parity-block obstruction).* At $d = 3$, every wire in Layer 2 enters from Layer 1 (a linear threshold gate on $x$), so Lemma 4 shrinks $W_2$ by $B^(-1\/3)$, giving the balance $(1 - 3 alpha_3)(1 + alpha_2) = 1$, i.e., $alpha_3 = 1\/9$. At $d >= 4$, one might hope that all wires in Layers $2, dots, d-1$ shrink by $B^(-1\/3)$, which would yield $alpha_d = alpha_(d-1)\/(3(1 + alpha_(d-1)))$ ($alpha_4 = 1\/30$). However, this fails for Layer-3+ wires: take $m = n^(1\/2)$ disjoint blocks of $B = n^(1\/10)$ variables each ($m B = n^(3\/5) << n$), compute $h_r = PARITY_B$ on each block via a depth-2 $THR compose THR$ circuit ($W_1 = m B^2 = n^(7\/10)$, $W_2 = m B = n^(3\/5)$), and wire all $m$ Layer-2 outputs into $n^(1\/2 + 1\/30 - epsilon)$ Layer-3 $THR$ gates ($W_3 = n^(31\/30 - epsilon)$). Under any balanced $B$-partition ($|S_b| = n^(9\/10)$), each block $r$ hits $S_b$ in *exact $1$* live variable with probability $approx 1\/e$, making every Layer-1 gate of $h_r$ constant or a single literal (zero variables killed) and making $h_r|_(S_b, alpha)$ a single literal (never $delta_0$-almost-constant!). Hence $Omega(W_3) = Omega(n^(31\/30 - epsilon))$ Layer-3 wires survive on $ell = n^(9\/10)$ live variables, exceeding $ell^(10\/9) = n^1$. Dropping the unjustified $B^(-1\/3)$ shrinkage on Layers $3, dots, d-1$ yields the airtight recurrence $alpha_d = alpha_(d-1)\/(4 + 3 alpha_(d-1)) = 1\/(10 dot 4^(d-3) - 1)$ for all $d >= 4$.

= Top-layer $SYM$ elimination and proof of Theorem 1 (Step 4)

Once Layers $1, dots, d-1$ have been eliminated on the surviving $ell$ live variables, the remaining circuit belongs to $ACC^0_(d_0)[m](2^(n^delta)) compose (THR union SYM)$ on $ell$ variables. A one-line reduction eliminates all Layer-$d$ $SYM$ gates.

*Lemma 6 (1-line $SYM -> AC^0_2(O(M)) compose THR$ reduction).* _Every symmetric gate $g(z_1, dots, z_M) = f(sum_(i=1)^M z_i)$ of fan-in $M$ with $N(z) := sum_(i=1)^M z_i in {0, 1, dots, M}$ is computed identically by a depth-2 $AC^0_2(O(M)) compose THR$ circuit:_
$ f(N(z)) = or.big_(v in {0, dots, M} : f(v) = 1) (bold(1)[N(z) >= v] and bold(1)[N(z) <= v]). $

*Proof.* Since $N(z) in {0, dots, M}$, the conjunction $bold(1)[N(z) >= v] and bold(1)[N(z) <= v]$ equals $1$ if and only if $N(z) = v$, and $bold(1)[N(z) <= v] = bold(1)[-N(z) >= -v]$ is a single $THR$ gate. There are at most $M + 1$ accepting values $v$, yielding $O(M)$ gates in $AC^0_2 compose THR$. #h(1fr) $square$

We combine Lemma 6 with Williams's exact counting algorithm for $ACC^0 compose THR$.

*Fact 7 (Williams STOC 2014 exact $\#SAT$ for $ACC^0 compose THR$ \[2\]).* _For every constant $d_1 >= 1$ and $m >= 2$, there exists a constant $delta_1 = delta_1(d_1, m) > 0$ such that the exact number of satisfying assignments of any $ACC^0_(d_1)[m](2^(ell^(delta_1))) compose THR$ circuit on $ell$ variables—with explicit integer $THR$ weights of bit-length at most $2^(O(ell^(delta_1)))$—can be computed deterministically in time $2^(ell - Omega(ell^(delta_1)))$._

*Proof of Theorem 1.* We prove by induction on $d >= 2$ that for every $d_0 >= 1$, $m >= 2$, $epsilon > 0$, and constant error budget $eta in (0, 1\/10]$, there exist $delta = delta(d, d_0, m, epsilon) > 0$ and $delta' = delta'(d, d_0, m, epsilon) > 0$ and a deterministic algorithm approximating $Pr_(x in {0,1}^n)[C(x) = 1]$ to within additive error $eta$ in time $2^(n - Omega(n^(delta')))$ for every $C in cal(C)_(d, d_0, m)(2^(n^delta), n^(1 + alpha_d - epsilon))$ with $B_("wt"), B_("wt")^((d)) <= 2^(O(n^delta))$.

_Base case $d = 2$ ($alpha_2 = 1\/2$, $W_1 <= n^(3\/2 - epsilon)$)._ Set $p = (40 W_1)^(-2\/3) = Omega(n^(-1 + (2\/3) epsilon))$, so $p^(3\/2) W_1 = 1\/40$ and $p n = Omega(n^((2\/3) epsilon))$. Run Lemma 3(1) in deterministic $poly(n, W_1, B_("wt"))$ time to obtain a live set $S subset.eq [n]$ of size $ell := |S| >= (1\/2) p n = Omega(n^((2\/3) epsilon))$ such that $sum_(g in L_1) Pr_alpha [g|_(S, alpha) "neither const nor lit"] <= 1\/20$ (or $<= eta$ by scaling $p$ by $eta^(2\/3)$). Enumerate *all* $2^(n - ell)$ assignments $alpha in {0,1}^([n] without S)$:
- Check in deterministic $poly(n, W_1, B_("wt"))$ time whether every Layer-1 gate $g$ collapses under $(S, alpha)$ to a constant or a single literal. (For a positive-weight $THR$ gate $g(x) = bold(1)[sum_(i in I_g inter S) w_i x_i >= tilde(theta)]$ with $w_i > 0$, $g$ is constant $1$ iff $tilde(theta) <= 0$; constant $0$ iff $sum_(i in I_g inter S) w_i < tilde(theta)$; and the single literal $x_(i^*)$ iff $i^* = op("arg max")_(i in I_g inter S) w_i$ satisfies $w_(i^*) >= tilde(theta) > sum_(i in (I_g inter S) without {i^*}) w_i$—all checkable in linear time!)
- If any Layer-1 gate fails to collapse, output $0$ for this $alpha$ (contributing at most $eta$ to the overall error by Lemma 3(1)).
- Otherwise, substitute every Layer-1 gate (constant or literal) into Layer 2 and the top $ACC^0_(d_0)[m]$ subcircuit, merge identical literals in every Layer-2 $THR$ gate (producing fan-in $<= ell$ and weight bit-length $<= B_("wt")^((2)) + O(n^delta) = 2^(O(n^delta))$), and apply Lemma 6 to every Layer-2 $SYM$ gate (fan-in $M <= 2^(n^delta)$). This yields an $ACC^0_(d_0 + 2)[m](2^(O(n^delta))) compose THR$ circuit on $ell = Omega(n^((2\/3) epsilon))$ variables. Choosing $delta << (2\/3) epsilon dot delta_1(d_0 + 2, m)$, Fact 7 computes the exact acceptance probability $Pr_(x_S)[C|_(S, alpha)(x_S) = 1]$ in deterministic time $2^(ell - Omega(ell^(delta_1)))$.
Averaging over all $2^(n - ell)$ choices of $alpha$ takes total deterministic time $2^(n - ell) dot (poly(n, 2^(O(n^delta))) + 2^(ell - Omega(ell^(delta_1)))) = 2^(n - Omega(n^(delta')))$ with $delta' = (2\/3) epsilon dot delta_1(d_0 + 2, m)$ and additive error at most $eta$.

_Inductive step $d >= 3$._ Given error budget $eta <= 1\/10$, set $eta_"step" = eta \/ (2 d)$ and run Lemma 5 to obtain the partition $[n] = S_1 union.sq dots union.sq S_B$ ($B = floor(n^(3 alpha_d - epsilon \/ 2))$). Average over all $b in [B]$ and enumerate all $alpha in {0,1}^([n] without S_b)$:
- If $not "Good"(b, alpha)$, output $0$ (contributing at most $eta_"step" \/ 2$ to the overall error).
- If $"Good"(b, alpha)$, enumerate all $beta in {0,1}^(S_b without S'_(b, alpha))$ for the killed live variables and recursively invoke the depth-$(d-1)$ $CAPP$ algorithm on $tilde(C)_(b, alpha, beta)$ (which has $ell' = Omega(n^(1 - 3 alpha_d + epsilon \/ 2))$ live variables and $W' <= (ell')^(1 + alpha_(d-1) - epsilon')$) with error budget $eta - eta_"step"$.
The total additive error is at most $eta_"step" \/ 2 + eta_"step" \/ 2 + (eta - eta_"step") = eta$, and the total deterministic runtime is
$ B dot 2^(n - |S_b|) dot 2^(|S_b| - ell') dot 2^(ell' - Omega((ell')^(delta'_(d-1)))) = 2^(n - Omega(n^(delta'_d))), $
where $delta'_d = (1 - 3 alpha_d + epsilon \/ 2) delta'_(d-1) > 0$. Setting $eta = 1\/10$ completes Theorem 1. #h(1fr) $square$

= Wire-preserving $ENP$ and $NEXP$ lower bounds (Theorems 2 and 3)

Converting Theorem 1's deterministic $(1\/10)$-$CAPP$ into worst-case $ENP$ and $NEXP$ circuit lower bounds via Williams's algorithmic method \[1, 14\] requires special care because of the *near-linear wire-budget pitfall*: a naive composition of a verifier circuit with a witness circuit $D$ of size $S = 2^(n^delta)$ or polynomial arity would introduce $>> n^(1 + alpha_d - epsilon)$ wires into Layers $1, dots, d-1$, violating the wire budget $W <= n^(1 + alpha_d - epsilon)$!

We resolve this pitfall cleanly in three steps: (A) Ben-Sasson–Viola projection PCPs \[11\] combined with Chen–Tell / Williams PCPP encodings \[7, 12\] using a single canonical witness circuit and free Layer-$d$ $SYM$ gates; (B) zero-bit-overhead gap amplification via a $1\/2$-biased shift walk; and (C) Muroga's real-to-integer weight reduction.

== Step A: Projection PCP, canonical seed verifier, and free Layer-$d$ $SYM$ encodings

Recall the succinct 3-SAT / projection PCP framework of Ben-Sasson–Viola \[11\] and Chen–Tell / Williams \[7, 12, §5\]:
- Every language $L in NTIME[2^n]$ (for $ENP$, via the standard $NTIME[2^n]$ vs. $ENP$ easy-witness / prefix-search equivalence \[14, 15\]; for $NEXP$, directly via $NTIME[2^n] subset.eq NEXP$) reduces on input $x in {0,1}^n$ to a succinct instance $phi_x$ of a 3-CNF formula on $N = 2^(n + O(log n))$ variables with $M = 2^(n + O(log n))$ clauses, where the $i$-th clause (indexed by $r in {0,1}^m$, $m = n + O(log n)$) queries $3$ variables whose indices are computable by a *projection* (each output bit is a constant or a literal of $r$) or $O(1)$-local linear map of $r$, and is checked by a constant-size predicate $V_0$.
- By the Impagliazzo–Kabanets–Wigderson (IKW) easy-witness lemma \[16\] (for $NEXP$: if $NEXP subset.eq cal(C)_(d, d_0, m)(poly(n), n^(1 + alpha_d - epsilon))$, then $NEXP subset.eq Pclass\/poly$, so every $NTIME[2^n]$ verifier has a $poly(n)$-size witness circuit; for $ENP$: if $ENP subset.eq cal(C)_(d, d_0, m)(2^(n^delta), n^(1 + alpha_d - epsilon))$, then by the $ENP$ easy-witness theorem \[14, 15\], there is a witness circuit $D$ of size $2^(n^delta)$ computable via prefix $NP$-oracle queries for the lexicographically first witness).
- Crucially, we guess *one canonical* small witness circuit $D$ (the lexicographically first small witness circuit satisfying the succinct instance $phi_x$). Because $D$ is uniquely determined by $x$, the honest PCPP proof bit $T_j("seed")$ (encoding the low-degree / linear PCPP table of the witness and verifier transcript, following \[7, 12, §5\]) is a uniform function of $(x, "seed", j)$ with seed length $m = n + O(log n)$ and proof-index length $log j = O(n^delta)$ (or $O(log n)$ for $NEXP$).
- Under the contradiction hypothesis that $ENP$ (resp. $NEXP$) has circuits in $cal(C)_(d, d_0, m)(S, W)$ with $S = 2^(n^delta)$ (resp. $poly(n)$) and $W <= n^(1 + alpha_d - epsilon)$, the multi-output witness/proof map $("seed") |-> (D("seed"_1), D("seed"_2), D("seed"_3), T_("PCPP")("seed"))$ has a circuit in $cal(C)_(d, d_0, m)(S, W)$ on $m = n + O(log n)$ input bits:
  - Its bottom $d - 1$ layers have total wires at most $O(m^(1 + alpha_d - epsilon)) = O(n^(1 + alpha_d - epsilon))$ (sharing the bottom layers across the $O(1)$ witness queries, or summing $O(1)$ shifted copies since projection queries are literal shifts!).
  - Every linear PCPP encoding parity bit in $Enc("seed")$ (a parity of up to $S$ bits) is computed by a *free Layer-$d$ $SYM$ gate* (since Layer $d$ has *zero wire bound* and allows arbitrary $SYM$ gates of fan-in $<= S$!).
  - The constant-size local PCPP verifier predicate $V_0$ is absorbed into the top $ACC^0_(d_0)[m](S)$ subcircuit (increasing $d_0$ by at most $2$ and size by a constant factor).

This yields a verifier circuit $V_x ("seed") in cal(C)_(d, d_0 + 2, m)(O(S), O(n^(1 + alpha_d - epsilon)))$ on $m = n + O(log n)$ input bits with *perfect completeness* ($x in L => Pr_("seed")[V_x("seed") = 1] = 1$) and *constant soundness gap* $g in (0, 1)$ ($x in.not L => Pr_("seed")[V_x("seed") = 1] <= 1 - g$).

== Step B: Zero-bit-overhead gap amplification via a $1\/2$-biased shift walk

Since the constant soundness gap $g$ of the PCPP verifier may satisfy $g << 1\/10$, we must amplify $g$ to $> 1\/2$ *without* increasing the number of input bits $m$ (which would shrink the exponential saving of $CAPP$) and *without* blowing up the bottom-layer wire count $W$.

*Lemma 8 (Zero-bit-overhead shift-walk gap amplification).* _Let $V : {0,1}^m -> {0,1}$ be a circuit in $cal(C)_(d, d_1, m_0)(S, W)$ such that either $Pr_z [V(z) = 1] = 1$ (YES case) or $Pr_z [V(z) = 1] <= 1 - g$ (NO case) for a constant $g in (0, 1)$. Set $t := ceil(2 ln(2) \/ g) = O(1)$, and let $H subset.eq {0,1}^m$ be an explicit $1\/2$-biased XOR sample space of size $|H| = poly(m)$ \[17\]. Define the amplified test family, indexed by $h = (h_1, dots, h_(t-1)) in H^(t-1)$, by_
$ V_h (z) := and.big_(j=0)^(t-1) V(z xor h_1 xor dots xor h_j) quad (h_0 := 0^m). $
_Then:_
1. _Each $V_h$ has the *exact same* $m$ input bits, belongs to $cal(C)_(d, d_1 + 1, m_0)(t S + 1, t W)$ (since XORing $z$ with a fixed shift $s in {0,1}^m$ merely flips input literals, preserving the wire count $W$ of each copy), and $|H|^(t-1) = poly(m)$._
2. _In the YES case, $EE_(h in H^(t-1))[Pr_z [V_h (z) = 1]] = 1$._
3. _In the NO case,_
   $ EE_(h in H^(t-1))[Pr_z [V_h (z) = 1]] <= (1 - g) (1 - g / 2)^(t - 1) <= exp(-g (t + 1) / 2) < 1 / 2. $

*Proof.* Part (1) is immediate: each shifted copy $V(z xor s_j)$ ($s_j = h_1 xor dots xor h_j$) simply replaces each input $z_i$ with $1 - z_i$ whenever $(s_j)_i = 1$ (which preserves $THR$ gates and wire counts identically), and the outer $AND_t$ adds depth $1$ and $1$ gate to the top $ACC^0$ subcircuit. Part (2) is immediate since $V equiv 1$ implies $V_h equiv 1$.

For Part (3), let $A = {z in {0,1}^m : V(z) = 1}$ have density $mu = |A|\/2^m <= 1 - g$. View the random walk $Z_0 = z, Z_1 = Z_0 xor h_1, dots, Z_(t-1) = Z_(t-2) xor h_(t-1)$ on the Cayley graph $G = ({0,1}^m, H)$. Because $H$ is a $1\/2$-biased set, every nontrivial character $chi_S$ ($S != emptyset$) of $({0,1}^m, xor)$ satisfies $|EE_(h in H)[chi_S (h)]| <= 1\/2$, so the normalized adjacency operator $M$ of $G$ has second-largest singular value $lambda <= 1\/2$. Let $P_A$ be the orthogonal projection onto $A$. By the standard expander-walk spectral norm bound ($||P_A M P_A|| <= mu + lambda (1 - mu)$),
$ EE_(h in H^(t-1))[Pr_z [V_h (z) = 1]] = (chevron.l bold(1)_A, (P_A M)^(t-1) bold(1)_A chevron.r) / 2^m <= mu (mu + lambda (1 - mu))^(t - 1). $
Since $mu <= 1 - g$ and $lambda <= 1\/2$, we have $mu + lambda(1 - mu) <= (1 - g) + (1\/2) g = 1 - g\/2$, whence
$ EE_h [Pr_z [V_h (z) = 1]] <= (1 - g)(1 - g / 2)^(t - 1) <= exp(-g) dot exp(-g (t - 1) / 2) = exp(-g (t + 1) / 2). $
For $t >= 2 ln(2) \/ g$, we have $g(t + 1)\/2 > ln 2$, so $exp(-g(t + 1)\/2) < 1\/2$. #h(1fr) $square$

== Step C: Muroga weight reduction and proofs of Theorems 2 and 3

*Proofs of Theorems 2 and 3.* Suppose for contradiction that $ENP subset.eq cal(C)_(d, d_0, m)(2^(n^delta), n^(1 + alpha_d - epsilon))$ (Theorem 2) or $NEXP subset.eq cal(C)_(d, d_0, m)(poly(n), n^(1 + alpha_d - epsilon))$ (Theorem 3) with arbitrary real weights.
By Muroga's theorem \[9\], every fan-in-$k$ $THR$ gate is equivalent to an integer-weight $THR$ gate of bit-length $O(k log k)$. Thus:
- Every gate in Layers $1, dots, d-1$ (fan-in $<= W <= n^(3\/2)$) has equivalent $O(n^(3\/2) log n) = poly(n)$-bit integer weights.
- Every Layer-$d$ $THR$ gate has fan-in $M <= S$, hence equivalent integer weights of bit-length $O(M log M) = poly(n)$ (for Theorem 3) or $2^(O(n^delta))$ (for Theorem 2), keeping the entire circuit description size $2^(O(n^delta))$ (and post-substitution bit-length $O(n log n)$ semantically on $ell$ live variables).

Take any language $L in NTIME[2^n]$ (for Theorem 3, $NTIME[2^n] subset.eq NEXP$; for Theorem 2, use the $ENP$-complete language via Williams's $NTIME[2^n]$ vs. $ENP$ transfer \[14, 15\]). On input $x in {0,1}^n$, guess the explicit finite-bit description of the canonical circuit $V_x in cal(C)_(d, d_0 + 2, m)(O(S), O(n^(1 + alpha_d - epsilon)))$ on $m = n + O(log n)$ input bits from Step A (using nondeterministic guess bits $2^(O(n^delta))$ for Theorem 2, or $poly(n)$ for Theorem 3), and apply Lemma 8 to form the $|H|^(t-1) = poly(n)$ shifted circuits $V_(x, h) in cal(C)_(d, d_0 + 3, m)(O(S), O(n^(1 + alpha_d - epsilon)))$ on $m = n + O(log n)$ bits. Note that $O(n^(1 + alpha_d - epsilon)) <= m^(1 + alpha_d - epsilon \/ 2)$ for all sufficiently large $n$.

Run Theorem 1's deterministic $(1\/10)$-$CAPP$ algorithm on each of the $poly(n)$ circuits $V_(x, h)$ (with $delta$ chosen sufficiently small relative to $delta(d, d_0 + 3, m, epsilon \/ 2)$), average the $|H|^(t-1)$ estimates, and accept iff the average is $>= 3\/4$.
- In the YES case, the true average is $1$, so the $(1\/10)$-$CAPP$ average is $>= 9\/10 > 3\/4$ (accepts).
- In the NO case, the true average is $< 1\/2$ (Lemma 8), so the $(1\/10)$-$CAPP$ average is $< 1\/2 + 1\/10 = 6\/10 < 3\/4$ (rejects).

The total running time is $2^(O(n^delta)) dot poly(n) dot 2^(m - Omega(m^(delta'))) = 2^(n - Omega(n^(delta')))$ (for $delta << delta'$), placing $NTIME[2^n] subset.eq NTIME[2^(n - Omega(n^(delta')))]$, which contradicts the nondeterministic time hierarchy theorem \[18\]. #h(1fr) $square$

*Remark 2 (Why $NQP$ via Murray–Williams \[19\] is not claimed).* Murray and Williams \[19\] strengthened $NEXP$ lower bounds to $NQP = NTIME[n^(polylog(n))]$ for $ACC^0$ circuits by scaling witness circuits down to quasi-polynomial size $2^(O(log^c n))$. In our wire-bounded model, however, the MW18 easy-witness compression produces a verifier on $m = O(log^c n)$ input bits whose circuit has size $2^(Theta(m^(1\/c)))$ and wire count $W(m) = 2^(Theta(m^(1\/c))) >> m^(1 + alpha_d - epsilon)$. Because $2^(Theta(m^(1\/c)))$ exceeds any fixed polynomial wire budget $m^(1 + alpha_d - epsilon)$, the Murray–Williams $NQP$ transfer does not apply here, and we deliberately restrict our unconditional separations to $ENP$ (Theorem 2) and $NEXP$ (Theorem 3).

= Formal verification in Lean 4.36

To provide machine-checked assurance for the core algebraic, probabilistic, and combinatorial inequalities underlying Theorems 1–3, we formalized 17 core theorems in Lean 4.36 (`Acc0DepthDThreshold.lean`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms only. Table 2 maps the verified Lean theorems to the corresponding results in this paper.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper result*], [*Verified Lean 4.36 theorems (`Acc0DepthDThreshold.lean`)*], [*Count*],
  [Lemma 1 (Unate indicator & sharp Margulis–Russo)], [`unate_indicator_bound`, `unate_indicator_bound_01`, `margulis_russo_geomean`], [3],
  [Lemma 2 (1D quantile DP error telescoping)], [`quantile_dp_error_bound`], [1],
  [Lemma 4 (Disjoint-interval symmetry & $13\/16$ Paley–Zygmund)], [`symmetric_disjoint_interval_le_half`, `paley_zygmund_tail_ge_3_16`, `paley_zygmund_13_16`], [3],
  [Lemma 5 (Depth recurrence $alpha_d$, fan-in split, telescoping error)], [`alpha_closed_form`, `alpha_pos`, `alpha_lt_one_third`, `alpha_values`, `alpha_induction_step`, `capp_telescoping_error`, `fanin_split_budget`], [7],
  [Lemma 6 (1-line $SYM -> AC^0_2(O(M)) compose THR$)], [`sym_eq_disj_interval_thr`], [1],
  [Lemma 8 (Zero-bit-overhead shift-walk amplification)], [`shift_walk_amplification`, `shift_walk_amplification_lt_half`], [2],
)
]
]

_Scope of formalization._ This is a *partial formalization* machine-checking the 17 core algebraic, probabilistic, and combinatorial lemmas listed in Table 2; it does not formalize Turing-machine complexity classes ($ENP, NEXP$), the full Berry–Esseen theorem, Williams's $\#SAT$ algorithm \[2\], or Ben-Sasson–Viola / Chen–Tell PCP constructions, which are proved or invoked in the paper text.

= Conclusion

We have proved a 100% deterministic $2^(n - Omega(n^(delta')))$-time $(1\/10)$-$CAPP$ algorithm and unconditional worst-case $ENP$ (size $2^(n^delta)$) and $NEXP$ (polynomial size) lower bounds for $ACC^0_(d_0)[m](2^(n^delta)) compose (THR union SYM) compose THR^(d-1)$ with composite moduli $m >= 2$, zero wire bound on Layer $d$ and the top $ACC^0$ subcircuit, and bottom-layer wire bound $sum_(j=1)^(d-1) W_j <= n^(1 + alpha_d - epsilon)$ ($alpha_2 = 1\/2, alpha_3 = 1\/9, alpha_d = 1\/(10 dot 4^(d-3) - 1)$ for $d >= 4$). Our proof is completely PRG-free, handles arbitrary real weights in the nonuniform lower bounds via Muroga's theorem, and preserves the near-linear wire budget through canonical PCPP encodings and zero-bit-overhead shift-walk gap amplification. Closing the gap between the $d = 3$ exponent $alpha_3 = 1\/9$ and the $d >= 4$ parity-block barrier $alpha_d = alpha_(d-1)\/(4 + 3 alpha_(d-1))$—or combining both Layer-1-free and Layer-$d$-free regimes—remains an appealing open problem.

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
\[14\] R. Williams. _Improving exhaustive search implies superpolynomial lower bounds._ SIAM Journal on Computing 42(3), 2013, pp. 1218–1244. \
\[15\] L. Chen, X. Lyu and R. Williams. _Almost-everywhere circuit lower bounds from non-trivial derandomization._ FOCS, 2020, pp. 1–12. \
\[16\] R. Impagliazzo, V. Kabanets and A. Wigderson. _In search of an easy witness: exponential time vs. probabilistic polynomial time._ Journal of Computer and System Sciences 65(4), 2002, pp. 672–694. \
\[17\] J. Naor and M. Naor. _Small-bias probability spaces: efficient constructions and applications._ SIAM Journal on Computing 22(4), 1993, pp. 838–856. \
\[18\] S. Žák. _A Turing machine time hierarchy._ Theoretical Computer Science 26(3), 1983, pp. 327–333. \
\[19\] C. Murray and R. Williams. _Circuit lower bounds for nondeterministic quasi-polytime from a new easy witness lemma._ STOC, 2018, pp. 890–901.
