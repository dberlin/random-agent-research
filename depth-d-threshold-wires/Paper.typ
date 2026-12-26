#let author = "Daniel Berlin"
#let title = "Superlinear Wire Lower Bounds and Exponentially Faster SAT for Constant-Depth Threshold and Symmetric Circuits"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)

#let THR = math.sans("THR")
#let SYM = math.sans("SYM")
#let MOD = math.sans("MOD")
#let AC = math.sans("AC")
#let MAJ = math.sans("MAJ")
#let AND = math.sans("AND")
#let OR = math.sans("OR")
#let XOR = math.sans("XOR")
#let IP = math.op("IP")
#let poly = math.op("poly")
#let rank = math.op("rank")
#let sgn = math.op("sgn")
#let conv = math.op("conv")
#let intop = math.op("int")
#let ENP = $sans("E")^(sans("NP"))$
#let RP = math.sans("RP")
#let Pclass = math.sans("P")
#let TC = math.sans("TC")
#let CAPP = math.sans("CAPP")
#let ACC = math.sans("ACC")
#let NQP = math.sans("NQP")
#let NC = math.sans("NC")
#let Circuit = math.sans("Circuit")
#let polylog = math.op("polylog")
#let supp = math.op("supp")
#let Inf = math.op("Inf")

#align(center)[#text(size: 17.5pt, weight: "bold", hyphenate: false)[Superlinear Wire Lower Bounds and Exponentially Faster \ SAT for Constant-Depth Threshold and Symmetric Circuits]

#author \ 26 December 2026]

*Abstract.* We prove superlinear wire lower bounds and exponentially faster satisfiability algorithms for general constant-depth circuits combining arbitrary-weight linear threshold gates ($THR$) and arbitrary symmetric gates ($SYM$), even with $2^(n^delta)$ free gates on the bottom layer and arbitrary interleaved $AC^0[2]$ subcircuits of size $2^(n^delta)$ between every pair of layers. For every constant depth $d >= 2$, constant $D_0 >= 1$, and $epsilon > 0$, there exist $delta = delta(d, D_0, epsilon) > 0$ and a language $L in ENP$ that cannot be $(1\/2 + exp(-n^delta))$-approximated for any sufficiently large $n$ by any depth-$d$ $(THR union SYM)$ circuit with up to $2^(n^delta)$ uncharged Layer-1 gates, free interleaved $AC^0[2]_(D_0)$ subcircuits of size $2^(n^delta)$, and total incoming wires $W <= n^(1 + 1\/(2^(d-1) - 1) - epsilon)$ across Layers $2, dots, d$. At depth $3$, $4$, and $5$ this yields $n^(4\/3 - epsilon)$, $n^(8\/7 - epsilon)$, and $n^(16\/15 - epsilon)$ wire lower bounds, respectively; at depth $3$ the proof takes five lines with zero branching, while at depth $d >= 4$ a heavy-gate indicator expansion avoids both $2^H$ union-bound and $2^H$ rank blowups. We prove by linear-programming duality that $1 + 1\/(2^(d-1) - 1)$ is exact for threshold-branching decompositions and show that naive random restrictions strictly worsen the exponent by $p^(1\/(2^(d-1)-1)) < 1$. The same framework yields: (i) a depth-independent tradeoff separating $ENP$ from arbitrary-depth circuits with $G <= n^(1-epsilon)$ internal $(THR union SYM)$ gates and $G dot W <= n^(2-epsilon)$; (ii) an $RP$-SAT algorithm running in time $2^(n - Omega(n^delta))$ with zero false positives and completeness $1 - 2^(-n^delta)$ at $W <= n^(1 + 1\/(2^(d-1)-1) - epsilon)$ wires, beating Chen–Santhanam–Srinivasan (2018) and Tell (2018) at every $d >= 3$; (iii) an $ENP$ average-case separation for depth-$d$ circuits with $2^(n^delta)$ gates per layer and fan-in product $product_(i=2)^d s_i <= n^(2-epsilon)$, extending to unbounded-base multi-scale carry-threshold gates $THR^((2^(n^delta), s_i, infinity))$; (iv) a zero-entry-bound average-case $Pclass$ separation against arbitrary real-rank-$r$ threshold compositions for $IP_2$ whenever $r(log_2 S + log_2(1\/gamma) + 2 log_2 r + O(log log n)) <= n\/4$ ($r >= 3$; $<= n\/5$ for $r = 2$), via a self-contained proof of an exact-constant Matoušek partition theorem with $c_r = O(r^2 (log r) log(r t^(1\/r)))$; (v) a 100% deterministic $CAPP$ algorithm (additive error $1\/poly(n)$) running in time $2^(n - Omega(n^(delta_d)))$ for unrestricted constant-depth $TC^0_d$ circuits ($d >= 3$) with $W <= n^(1 + alpha_d (c_2) - epsilon)$ total wires, where $alpha_d (c_2) = (c_2 - 1) \/ (c_2 (H_(d-2) - 1) - P_(d-2) + 1) = Theta((1 + sqrt(2))^(-d))$ is governed by the Pell and half Pell–Lucas numbers given any deterministic depth-$2$ $CAPP$ at wire/gate exponent $c_2 > 1$, yielding unconditional bounds of $n^(5\/4 - epsilon)$, $n^(12\/11 - epsilon)$, $n^(29\/28 - epsilon)$, and $n^(70\/69 - epsilon)$ at $d = 3, 4, 5, 6$ via Tamaki (2016) ($c_2 = 2$) and plug-in improvements at $c_2 = 5\/2$ and $c_2 = 3$; and (vi) average-case $Pclass$ wire lower bounds for unrestricted real-weight depth-$d$ threshold circuits ($THR^d$, $d >= 3$) computing Andreev's function $A(x, y)$ on $1\/2 + epsilon$ of ${plus.minus 1}^n$, requiring $Omega(epsilon^2 n^(3\/2) \/ (log n)^(5\/2))$ wires at $d = 3$, $Omega(min(epsilon^(4\/3) n^(7\/6), epsilon^(13\/8) n^(19\/16)) \/ log^2 n)$ wires at $d = 4$, and $tilde(Omega)(poly(epsilon) dot n^(1 + 1\/beta_(d-2)))$ wires for general $d >= 3$, where $beta_0 = 0, beta_1 = 2, beta_t = 2 beta_(t-1) + beta_(t-2) + 2 = H_t - 1$; and (vii) a full-depth-shift $ENP$ average-case wire lower bound for $(SYM union THR_(w_j in ZZ, |w_j| <= 2^(n^delta))) compose (THR union SYM)^(d-1)$ ($d >= 3$, where each Layer-$d$ $THR$ gate has aggregated integer weights $w_j in ZZ$ with $|w_j| <= 2^(n^delta)$ after summing repeated parallel pins, with $2^(n^delta)$ uncharged Layer-1 gates and optional $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuits between Layer 1 and Layer 2 and/or above Layer $d$), ruling out $W = sum_(j=2)^d W_j <= n^(1 + 1\/(2^(d-2) - 1) - epsilon)$ total incoming wires across Layers $2, dots, d$ (including parallel-wire multiplicities and skip connections)—yielding $n^(2 - epsilon)$ at $d = 3$, $n^(4\/3 - epsilon)$ at $d = 4$, $n^(8\/7 - epsilon)$ at $d = 5$, and $n^(16\/15 - epsilon)$ at $d = 6$, shifting Theorem 1's entire depth-$d$ hierarchy by one full layer. Key algebraic, geometric-bucketing, LP-duality, and Pell-recurrence lemmas are machine-checked in Lean 4.36 (17 verified theorems, zero `sorry`).

= Introduction and main results

Proving superlinear wire lower bounds for constant-depth threshold circuits ($sans("TC")^0$) is a central frontier in circuit complexity. For depth-$d$ circuits of arbitrary-weight linear threshold gates ($THR$), Impagliazzo, Paturi, and Saks \[1\] established a worst-case lower bound of $n^(1 + c^(-d))$ wires for parity, with $c = 1 + sqrt(2)$ (later refined by Chen, Santhanam, and Srinivasan \[2\] and Tell \[3\] to $n^(1 + c^(-d))$ for average-case hardness and non-trivial SAT algorithms). At depth $2$, Kane and Williams \[4\] proved an $Omega(n^(5\/2))$ wire lower bound for $THR compose THR$ (and $Omega(n^(3\/2))$ gates), while Chen and Tell \[5\] obtained bootstrapped superlinear lower bounds for $ENP$ at higher depths. Very recently, Zhou and Li \[6\] improved the worst-case $THR$-only parity wire lower bound to $n^(1 + 1\/((3\/5 + o(1)) 2^d))$ (i.e., $n^(1 + (5\/3 - o(1)) 2^(-d))$), and related progress on structured and restricted threshold models has been reported by Chen, Tal, and Wang \[7\] and Dev Nag \[8\].

In this paper we introduce a unified algebraic-combinatorial method based on probabilistic $bb(F)_2$-polynomials for $THR union SYM$ gates, tie-safe one-dimensional Layer-1 bucketing, dyadic fan-in and weight-bit bucketing, heavy-gate indicator expansions with zero exponential union-bound or rank blowup, exact-constant geometric partitions, and dynamic variable-deletion collapse (both with $O(log n)$-wise independent live sets for deterministic $CAPP$ and with sharp fully independent / 1-per-block restrictions for average-case $Pclass$ lower bounds). This simultaneously breaks the wire-bound and SAT barriers for general constant-depth $(THR union SYM)$ circuits with free interleaved $AC^0[2]$ subcircuits, establishes a depth-independent gate-wire tradeoff, extends to unbounded-base multi-scale carry-threshold gates, yields a sharp real-rank average-case separation in $Pclass$, gives a 100% deterministic $CAPP$ algorithm for unrestricted constant-depth $TC^0_d$ circuits with explicit Pell / Pell–Lucas wire exponents, proves new average-case $Pclass$ wire lower bounds for unrestricted $THR^d$ ($d >= 3$) via Andreev's function—surpassing both Theorem 1 and Zhou–Li \[6\] at $d = 3$ and $d = 4$—and shifts Theorem 1's entire depth-$d$ hierarchy by one full layer for top-$SYM$ and subexponential-integer-weight top-$THR$ circuits ($n^(2 - epsilon)$ at $d = 3$, $n^(4\/3 - epsilon)$ at $d = 4$, $n^(8\/7 - epsilon)$ at $d = 5$, $n^(16\/15 - epsilon)$ at $d = 6$). In addition, 17 core algebraic, bucketing, LP-duality, and Pell-recurrence lemmas are formally verified in Lean 4.36 (`CoreLemmas.lean`, zero warnings, zero `sorry`; see Section 11).

*Circuit models.* Let $n >= 1$ be the input length.
- A _linear threshold gate_ ($THR$) of fan-in $m$ computes $g(z_1, dots, z_m) = [sum_(j=1)^m w_j z_j >= theta]$ for arbitrary real weights $w_1, dots, w_m in RR$ and threshold $theta in RR$.
- A _symmetric gate_ ($SYM$) of fan-in $m$ computes $g(z_1, dots, z_m) = h(sum_(j=1)^m z_j)$ for an arbitrary function $h : {0, 1, dots, m} -> {0,1}$. A _modular gate_ ($MOD_m$) computes $h((sum_j w_j z_j) mod m)$ for $h : ZZ_m -> {0,1}$ and integer multiplicities $w_j$.
- An $AC^0[2]_(D_0)$ subcircuit of size $S_0$ is a circuit of depth at most $D_0$ and at most $S_0$ gates over unbounded fan-in $AND$, $OR$, $XOR$, and unary $sans("NOT")$.

A _depth-$d$ $(THR union SYM)$ circuit with interleaved $AC^0[2]_(D_0)$_ consists of $d$ layers of $(THR union SYM)$ gates (Layers $1, dots, d$), together with $d$ arbitrary $AC^0[2]_(D_0)$ subcircuits of size at most $S_0$: one between Layer $i$ and Layer $i+1$ for each $1 <= i <= d-1$, and one on top of Layer $d$ computing the circuit output. Skip connections from inputs or earlier layers are freely permitted. We charge *zero wires* to Layer $1$, requiring only that Layer $1$ contain at most $S_1$ gates, each of which is either (a) an arbitrary-weight $THR$ gate of unbounded fan-in reading $x_1, dots, x_n$, (b) a simple-graph $SYM$ gate (or any $SYM$ gate of fan-in at most $S_1$ with parallel wires), or (c) a $MOD_m$ gate with $m <= S_1$ and unbounded parallel wires. We measure the circuit by $W$, the total number of incoming wires to all $(THR union SYM)$ gates in Layers $2, dots, d$ (counting parallel wires into $SYM$ gates with multiplicity; parallel wires into a $THR$ gate may always be merged by summing weights). Without loss of generality, every gate in Layers $2, dots, d$ has fan-in at least $1$ (fan-in-$0$ gates are constants), so the total number of gates across Layers $2, dots, d$ is at most $W$.

*Theorem 1 (Depth-$d$ $(THR union SYM)$ wire lower bound with free interleaved $AC^0[2]$).* _For every integer $d >= 2$, constant $D_0 >= 1$, and $epsilon > 0$, there exist $delta = delta(d, D_0, epsilon) > 0$ and a language $L in ENP$ such that for all sufficiently large $n$, $L_n$ cannot be $(1\/2 + exp(-n^delta))$-approximated by any depth-$d$ $(THR union SYM)$ circuit with:_
- _at most $2^(n^delta)$ Layer-1 gates (arbitrary-weight unbounded-fan-in $THR$, $SYM$ of fan-in $<= 2^(n^delta)$, or $MOD_m$ with $m <= 2^(n^delta)$ and unbounded parallel wires), with zero wires charged to Layer 1;_
- _arbitrary interleaved $AC^0[2]_(D_0)$ subcircuits of size $<= 2^(n^delta)$ between every pair of layers and on top;_
- _total incoming wires $W <= n^(1 + 1\/(2^(d-1) - 1) - epsilon)$ across Layers $2, dots, d$._

At $d = 2, 3, 4, 5$, Theorem 1 yields wire lower bounds of $n^(2 - epsilon)$, $n^(4\/3 - epsilon)$, $n^(8\/7 - epsilon)$, and $n^(16\/15 - epsilon)$, respectively. Notably, the exponent $1 + 1\/(2^(d-1) - 1) = 1 + (2 + o(1)) 2^(-d)$ improves the $2^(-d)$ coefficient of Zhou–Li \[6\] ($n^(1 + (5\/3 - o(1)) 2^(-d))$) by a factor of $6\/5$, and applies to the strictly richer class of mixed $(THR union SYM)$ circuits with exponential Layer-1 size and free interleaved $AC^0[2]$, with inverse-exponential average-case hardness (whereas \[6\] proves worst-case hardness of parity in $Pclass$ against $THR$-only circuits). Table 1 summarizes the comparison with prior work.

#align(center)[
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 5pt,
  [*Result*], [*Gate class*], [*Wire bound (depth $d$)*], [*Hardness*], [*Class*],
  [IPS97 \[1\]], [$THR$ only], [$n^(1 + (1+sqrt(2))^(-d))$], [Worst-case], [$Pclass$ (Parity)],
  [KW16 \[4\]], [$THR compose THR$ ($d=2$)], [$Omega(n^(5\/2))$], [Average-case], [$Pclass$],
  [CSS18 \[2\], Tell18 \[3\]], [$THR$ only], [$n^(1 + c^(-d))$ ($c > 2$)], [Avg-case / SAT], [$ENP$ / $sans("ZPP")$],
  [CT19 \[5\]], [$THR$ (bootstrapped)], [$n^(1 + exp(-O(d)))$], [Average-case], [$ENP$],
  [HHTT21 \[21\]], [$THR$ only], [$n^(1 + 2^(-O(d)))$], [PRG / Det. $CAPP$], [Subexp. seed],
  [Zhou–Li 26 \[6\]], [$THR$ only], [$n^(1 + (5\/3 - o(1)) 2^(-d))$], [Worst-case], [$Pclass$ (Parity)],
  [*This paper (Thm. 1, 3)*], [*$THR union SYM$ + $AC^0[2]$*], [*$n^(1 + 1\/(2^(d-1)-1) - epsilon)$*], [*$1\/2 + exp(-n^delta)$ / $RP$-SAT*], [*$ENP$*],
  [*This paper (Thm. 6)*], [*$THR$ only (all layers)*], [*$n^(1 + alpha_d (c_2) - epsilon)$*], [*100% Det. $CAPP$*], [*$2^(n - Omega(n^(delta_d)))$*],
  [*This paper (Thm. 7)*], [*$THR$ only (all layers)*], [*$n^(3\/2)\/(log n)^(5\/2)$ ($d=3$), $n^(7\/6)\/log^2 n$ ($d=4$), $tilde(Omega)(n^(1+1\/beta_(d-2)))$*], [*Average-case*], [*$Pclass$ (Andreev)*],
  [*This paper (Thm. 8)*], [*Top $SYM \/ THR$* \ *(agg. $w_j in ZZ, |w_j| <= 2^(n^delta)$)* \ *$compose (THR union SYM)^(d-1)$*], [*$n^(1 + 1\/(2^(d-2)-1) - epsilon)$* \ *($d >= 3$, Layers $2 dots d$)*], [*$1\/2 + exp(-n^delta)$*], [*$ENP$*],
)
]

Our second theorem removes the constant-depth restriction entirely, trading off the total number of internal gates $G$ against the total wire count $W$.

*Theorem 2 (Depth-independent gate-wire tradeoff).* _For every constant $D_0 >= 1$ and $epsilon > 0$, there exist $delta = delta(D_0, epsilon) > 0$ and a language $L in ENP$ such that for all sufficiently large $n$, $L_n$ cannot be $(1\/2 + exp(-n^delta))$-approximated by any circuit of arbitrary (possibly super-constant) depth $d <= G$ consisting of up to $2^(n^delta)$ Layer-1 $(THR union SYM)$ gates (as in Theorem 1), arbitrary interleaved $AC^0[2]_(D_0)$ subcircuits of size $<= 2^(n^delta)$ before each internal gate and on top, and $G <= n^(1-epsilon)$ internal $(THR union SYM)$ gates with total incoming wires $W$ satisfying $G dot W <= n^(2 - epsilon)$._

Our third theorem turns the algebraic decomposition of Theorem 1 into a fast satisfiability algorithm with one-sided error ($RP$).

*Theorem 3 (Exponentially faster $RP$-SAT for depth-$d$ $(THR union SYM)$ circuits).* _For every integer $d >= 2$, constant $D_0 >= 1$, and $epsilon > 0$, there exists $delta = delta(d, D_0, epsilon) > 0$ and a randomized algorithm solving satisfiability for any depth-$d$ $(THR union SYM)$ circuit on $n$ variables with up to $2^(n^delta)$ Layer-1 gates, interleaved $AC^0[2]_(D_0)$ subcircuits of size $<= 2^(n^delta)$, integer $THR$ weights of bit-length at most $poly(n)$ (or more generally at most $2^(n^delta)$), and at most $W <= n^(1 + 1\/(2^(d-1)-1) - epsilon)$ incoming wires across Layers $2, dots, d$, running in time $2^(n - Omega(n^delta))$ with zero false positives (every accepting run outputs a verified satisfying assignment) and completeness at least $1 - 2^(-n^delta)$ on every satisfiable instance._

At every depth $d >= 3$, Theorem 3 strictly surpasses the wire threshold of the satisfiability algorithms of Chen–Santhanam–Srinivasan \[2\] and Tell \[3\], while simultaneously handling arbitrary $SYM$ gates and interleaved $AC^0[2]$ subcircuits.

Our fourth theorem handles circuits with up to $2^(n^delta)$ gates on *every* layer when per-layer fan-ins are bounded, and extends to *unbounded-base multi-scale carry-threshold gates*. Formally, a gate in $THR^((K, s, infinity))$ computes the final carry-out $c_K in {0,1}$ of a $K$-stage monotone $1$-bit carry automaton: starting from a fixed $c_0 in {0,1}$, for each scale $b = 0, dots, K-1$,
$ c_(b+1) = [L_b (z) >= theta_(b, c_b)], $
where $L_b (z) = sum_(j=1)^s w_(b,j) z_(b,j)$ is a real-weighted linear form on at most $s$ inputs and $theta_(b,0) >= theta_(b,1)$ are arbitrary real thresholds. In particular, this includes exact base-$beta$ comparison $[sum_(b=0)^(K-1) L_b (z) beta^b >= sum_(b=0)^(K-1) theta_b beta^b]$ for integer-valued $L_b (z), theta_b in [0, beta)$ and an *arbitrarily large* base $beta >= 2$.

*Theorem 4 (Bounded-fan-in and multi-scale carry-threshold separation).* _For every integer $d >= 2$, constant $D_0 >= 1$, and $epsilon > 0$, there exist $delta = delta(d, D_0, epsilon) > 0$ and $L in ENP$ such that for all sufficiently large $n$, $L_n$ cannot be $(1\/2 + exp(-n^delta))$-approximated by any depth-$d$ circuit with up to $2^(n^delta)$ Layer-1 gates, free interleaved $AC^0[2]_(D_0)$ subcircuits of size $<= 2^(n^delta)$, and up to $2^(n^delta)$ gates in each Layer $i in {2, dots, d}$, each gate being a $THR$, $SYM$, or multi-scale carry-threshold gate in $THR^((2^(n^delta), s_i, infinity))$ of local fan-in at most $s_i$, whenever $product_(i=2)^d s_i <= n^(2 - epsilon)$._

Finally, our fifth theorem gives an explicit average-case separation in $Pclass$ for the inner product function $IP_2 (x_1, x_2) = xor.big_(i=1)^(n\/2) x_(1,i) x_(2,i)$ against arbitrary real-rank-$r$ halfspace compositions with *zero* bound on the weights, coordinates, or bit-lengths.

*Theorem 5 (Zero-entry-bound real-rank average-case $Pclass$ separation).* _Let $n$ be even, $r >= 1$, $S >= 1$, and $gamma in (0, 1\/2)$. Let $p : {0,1}^(n\/2) -> RR^r$ be an arbitrary map. For each $x_2 in {0,1}^(n\/2)$, let $u_1 (x_2), dots, u_S (x_2) in RR^r$, $tau_1 (x_2), dots, tau_S (x_2) in RR$, and $G_(x_2) : {0,1}^S -> {0,1}$ be arbitrary, and define $h_j (x_1, x_2) = [⟨ u_j (x_2), p(x_1) ⟩ >= tau_j (x_2)]$. There exists a universal constant $C > 0$ such that for all sufficiently large $n$, whenever_
$ r (log_2 S + log_2 (1\/gamma) + 2 log_2 r + C log log n) <= cases(n \/ 4 & quad (r >= 3), n \/ 5 & quad (r = 2),) $
_or $log_2 S + 3 log_2 (1\/gamma) <= n \/ 2 - C$ (for $r = 1$), we have_
$ abs(Pr_(x_1, x_2) [G_(x_2) (h_1 (x_1, x_2), dots, h_S (x_1, x_2)) = IP_2 (x_1, x_2)] - 1/2) <= O(gamma). $

Theorem 5 is tight up to a constant factor in $r$ (since $r = n\/2$ computes $IP_2$ exactly with $S = n\/2$), requires no entry or precision bounds whatsoever, and improves upon Nisan's \[9\] communication-based threshold bounds and the geometric range-counting bounds of Ezra and Sharir \[10\]. Furthermore, derandomizing Theorem 5's exact-constant Matoušek partition and combining it with a 1D sweep-line verifier yields an unconditional almost-everywhere average-case $NQP$ separation against full-global-rank multi-scale $ACC^0 compose Circuit compose THR$ circuits (Corollary 5.1).

Our sixth theorem gives a *100% deterministic* Circuit Acceptance Probability Problem ($CAPP$) algorithm for general unrestricted constant-depth threshold circuits ($TC^0_d$, with arbitrary real weights and skip connections) at explicit Pell / Pell–Lucas superlinear wire thresholds, parameterized by any deterministic depth-$2$ $CAPP$ base algorithm.

*Theorem 6 (100% deterministic $CAPP$ for constant-depth $TC^0_d$).* _Fix any constant integer $d >= 3$, real constants $c_2 > 1$, $delta_2 > 0$, and $epsilon > 0$. Assume there is a deterministic $CAPP$ algorithm for depth-$2$ $THR compose THR$ circuits on $m$ variables with at most $m^(c_2 - epsilon')$ gates (or wires) for any $epsilon' > 0$, running in time $2^(m - Omega(m^(delta_2)))$ with additive error $1\/poly(m)$. Let $P_k$ be the Pell numbers ($P_0 = 0$, $P_1 = 1$, $P_k = 2 P_(k-1) + P_(k-2)$) and $H_k$ the half Pell–Lucas numbers ($H_0 = 1$, $H_1 = 3$, $H_k = 2 H_(k-1) + H_(k-2)$), and define_
$ alpha_d (c_2) := (c_2 - 1) / (c_2 (H_(d-2) - 1) - P_(d-2) + 1) = Theta((1 + sqrt(2))^(-d)). $
_Then there is a 100% deterministic $CAPP$ algorithm that, given any unrestricted depth-$d$ $TC^0_d$ circuit $C$ on $n$ variables with at most $W <= n^(1 + alpha_d (c_2) - epsilon)$ total wires (across all $d$ layers), approximates $Pr_(x in {0,1}^n) [C(x) = 1]$ to within additive error $1\/poly(n)$ in time $2^(n - Omega(n^(delta_d)))$, where $delta_d = (1 - S_(d-2)) delta_2 > 0$ and $S_(d-2) = (H_(d-2) - 1) alpha_d (c_2) < 1$._

Instantiating Theorem 6 with existing deterministic depth-$2$ algorithms yields both an unconditional self-contained result and sharper plug-in thresholds.

*Corollary 6.1 (Unconditional and plug-in deterministic $CAPP$ thresholds).* _For every constant $epsilon > 0$, Theorem 6 yields a 100% deterministic $CAPP$ algorithm (additive error $1\/poly(n)$, running time $2^(n - Omega(n^(delta_d)))$) for general depth-$d$ $TC^0_d$ circuits with total wires $W$ up to:_
1. _Unconditional ($c_2 = 2$, via Tamaki's deterministic $\#sans("SAT")$ algorithm for $THR compose THR$ \[20\]): $n^(5\/4 - epsilon)$ ($d = 3$), $n^(12\/11 - epsilon)$ ($d = 4$), $n^(29\/28 - epsilon)$ ($d = 5$), and $n^(70\/69 - epsilon)$ ($d = 6$)._
2. _Plug-in ($c_2 = 5\/2$, via Chen–Tal–Wang \[7\]): $n^(13\/10 - epsilon)$ ($d = 3$), $n^(31\/28 - epsilon)$ ($d = 4$), and $n^(25\/24 - epsilon)$ ($d = 5$)._
3. _Plug-in ($c_2 = 3$, via Dev Nag \[8\]): $n^(4\/3 - epsilon)$ ($d = 3$), $n^(19\/17 - epsilon)$ ($d = 4$), and $n^(23\/22 - epsilon)$ ($d = 5$)._

_Scope comparison._ Theorem 6 and Theorem 3 offer complementary tradeoffs. Theorem 3 handles mixed $(THR union SYM)$ circuits with $2^(n^delta)$ uncharged Layer-1 gates and free interleaved $AC^0[2]$ subcircuits at the larger wire exponent $1 + 1\/(2^(d-1) - 1) - epsilon$, but is a one-sided randomized ($RP$) satisfiability algorithm. Theorem 6 is $THR$-only and charges Layer-1 wires (requiring $W$ to count all $d$ layers), trading Theorem 3's larger exponent and $SYM \/ AC^0[2]$ generality for *100% deterministic $CAPP$* with explicit Pell / Pell–Lucas exponents $1 + Theta((1 + sqrt(2))^(-d))$. Compared with prior deterministic/randomized derandomization and SAT results for $TC^0_d$—specifically Chen–Santhanam–Srinivasan \[2\] (randomized/zero-error SAT), Tell \[3\] (quantified derandomization), Chen–Tell \[5\] (bootstrapped lower bounds at $n^(1 + exp(-O(d)))$), and Hatami–Hoza–Tal–Tell \[21\] (PRGs at $n^(1 + 2^(-O(d)))$ with unspecified hidden constant in the exponent)—Theorem 6 gives a fully explicit, closed-form Pell / Pell–Lucas wire exponent for 100% deterministic $CAPP$ at every constant depth $d >= 3$.

Our seventh theorem combines a sharpened exact variable-deletion lemma (for fully independent and 1-per-block random restrictions) with reverse-Markov budgeting and Kane–Williams counting on Andreev's function to obtain new average-case $Pclass$ wire lower bounds for unrestricted real-weight depth-$d$ threshold circuits ($THR^d$, $d >= 3$).

*Theorem 7 (Average-case $Pclass$ wire lower bounds for unrestricted $THR^d$, $d >= 3$).* _Let $A(x, y) in Pclass$ be Andreev's function on $n$ bits ($|x| = |y| = n\/2$, with $x$ partitioned into $r = log_2 (n\/2)$ disjoint blocks of size $n\/(2r)$). Any unrestricted real-weight depth-$d$ threshold circuit $THR^d$ ($d >= 3$, arbitrary skip connections allowed, measuring total wires $W$ across all $d$ layers) computing $A(x, y)$ on at least $1\/2 + epsilon$ of ${plus.minus 1}^n$ requires:_
- _$d = 3$: $W = Omega((epsilon^2 n^(3\/2)) / (log n)^(5\/2))$ wires._
- _$d = 4$: $W = Omega(min((epsilon^(4\/3) n^(7\/6)) / (log^2 n), (epsilon^(13\/8) n^(19\/16)) / (log^2 n)))$ wires (for constant $epsilon$ or $epsilon >= n^(-1\/14)$, this is $Omega((epsilon^(4\/3) n^(7\/6)) / (log^2 n))$)._
- _General $d >= 3$: $W = tilde(Omega)(poly(epsilon) dot n^(1 + 1\/beta_(d-2)))$ wires, where $beta_0 = 0$, $beta_1 = 2$, and $beta_t = 2 beta_(t-1) + beta_(t-2) + 2 = H_t - 1$ ($beta = 0, 2, 6, 16, 40, dots$)._

Theorem 7 is strictly complementary to Theorem 1: it beats Theorem 1 at $d = 3$ ($n^(3\/2)$ vs. $n^(4\/3 - epsilon)$) and $d = 4$ ($n^(7\/6)$ vs. $n^(8\/7 - epsilon)$), lowers the hard function from $ENP$ to $Pclass$, and beats Zhou–Li \[6\] ($n^(1.2083)$ at $d = 3$, $n^(1.1042)$ at $d = 4$) with average-case hardness; conversely, Theorem 1 overtakes Theorem 7 at all $d >= 5$ (base $2$ vs. Pell base $1 + sqrt(2)$) and handles arbitrary $SYM$ gates and interleaved $AC^0[2]$ subcircuits (see Remark 20). Moreover, Theorem 7 extends with zero loss to $(THR union SYM) compose THR^(d-1)$ (arbitrary top $THR$ or $SYM$ gate) and refines to exact layer-by-layer wire Pareto polytopes at $d = 3$ and $d = 4$ (Corollary 7.1).

Finally, our eighth theorem shows that whenever every Layer-$d$ gate is either a symmetric gate ($SYM$) or a threshold gate with subexponential aggregated integer weights ($w_j in ZZ$ with $|w_j| <= 2^(n^delta)$ after summing repeated parallel pins), dyadic fan-in and weight-bit bucketing collapses Layers $d-1$ and $d$ into a single layer of probabilistic $bb(F)_2$-degree $tilde(O)(n^delta (W_(d-1) + W_d)^(1\/2 + o(1)))$, shifting Theorem 1's entire depth-$d$ wire hierarchy by one full layer for every $d >= 3$.

*Theorem 8 (Full-depth-shift wire lower bounds for top-$SYM$ and subexponential-integer-weight top-$THR$, all $d >= 3$).* _For every constant depth $d >= 3$, $D_0 >= 1$, and $epsilon > 0$, there exist $delta = delta(d, D_0, epsilon) > 0$ and $L in ENP$ such that for all sufficiently large $n$, no depth-$d$ circuit of the form_
$ (SYM union THR_(w_j in ZZ, |w_j| <= 2^(n^delta))) compose (THR union SYM)^(d-1) $
_with:_
- _up to $2^(n^delta)$ uncharged arbitrary-real-weight Layer-1 gates (or Layer-1 $SYM \/ MOD_m$ gates as in Theorem 1);_
- _a single Layer-$d$ output gate—or, when an optional $AC^0[2]_(D_0)$ subcircuit of size $<= 2^(n^delta)$ is placed above Layer $d$, up to $2^(n^delta)$ Layer-$d$ gates—where each Layer-$d$ gate is either a $SYM$ gate or a $THR$ gate whose aggregated integer weight $w_j in ZZ$ on each distinct incoming gate or input wire (after summing repeated parallel pins) satisfies $|w_j| <= 2^(n^delta)$;_
- _optional $AC^0[2]_(D_0)$ subcircuits of size $<= 2^(n^delta)$ placed between Layer 1 and Layer 2 and/or above Layer $d$; and_
- _arbitrary skip connections, with total incoming wires $W = sum_(j=2)^d W_j$ into Layers $2, dots, d$ (explicitly including parallel-wire multiplicities and skip connections, where $W_d$ sums all incoming wires into all Layer-$d$ gates and $W_(d-1)$ sums the shared incoming wires into Layer $d-1$) satisfying_
$ W <= n^(1 + 1\/(2^(d-2) - 1) - epsilon) $
_can $(1\/2 + exp(-n^delta))$-approximate $L_n$. In particular:_
- _$d = 3$: $W = W_2 + W_3 <= n^(2 - epsilon)$ (almost quadratic wires at depth $3$);_
- _$d = 4$: $W = W_2 + W_3 + W_4 <= n^(4\/3 - epsilon)$;_
- _$d = 5$: $W = W_2 + W_3 + W_4 + W_5 <= n^(8\/7 - epsilon)$;_
- _$d = 6$: $W = W_2 + dots + W_6 <= n^(16\/15 - epsilon)$._

Theorem 8 shifts Theorem 1's entire depth-$d$ hierarchy by one full layer ($1 + 1\/(2^(d-2) - 1) - epsilon$ vs. $1 + 1\/(2^(d-1) - 1) - epsilon$), doubling the asymptotic $2^(-d)$ coefficient to $1 + (4 + o(1)) 2^(-d)$ while charging the exact same wire measure $W = sum_(j=2)^d W_j$ across Layers $2, dots, d$ (leaving only Layer 1, up to $2^(n^delta)$ gates, uncharged). As detailed in Remark 22, $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuits may be placed between Layer 1 and Layer 2 and/or above Layer $d$, but not below Layer 1 or between Layers $d-1$ and $d$.

= Probabilistic $bb(F)_2$-polynomials and Layer-1 rank

All logarithms are base $2$ unless marked $ln$. A _probabilistic $bb(F)_2$-polynomial_ of degree $D$ and error $eta$ for a Boolean function $f : {0,1}^m -> {0,1}$ is a distribution $cal(D)$ over multilinear polynomials $P in bb(F)_2 [z_1, dots, z_m]$ of total degree at most $D$ such that $Pr_(P ~ cal(D)) [P(z) != f(z)] <= eta$ for every $z in {0,1}^m$.

We rely on two classical building blocks:
1. *Razborov's polynomial for $AND$ and $OR$ \[11\]:* For every $m >= 1$ and $eta in (0, 1\/2)$, $AND_m$ and $OR_m$ have efficiently sampleable probabilistic $bb(F)_2$-polynomials of error at most $eta$ and degree $ceil(log_2 (1\/eta))$ (for $OR_m$, take $1 - product_(t=1)^r (1 - xor.big_(j=1)^m xi_(t,j) z_j)$ with independent uniform $xi_(t,j) in {0,1}$ and $r = ceil(log_2 (1\/eta))$; negate inputs and output for $AND_m$).
2. *Alman–Williams polynomial for $SYM$ \[12\]:* Every symmetric Boolean function on $m$ variables has an efficiently sampleable probabilistic $bb(F)_2$-polynomial of error at most $eta$ and degree $D_(SYM) (m, eta) = O(sqrt(m log(1\/eta)) + log(1\/eta))$.

We now give a complete, self-contained proof of the probabilistic $bb(F)_2$-degree bound for arbitrary-weight linear threshold gates.

*Lemma 8 (Probabilistic $bb(F)_2$-degree of $THR$ gates).* _Let $g(z) = [sum_(j=1)^m w_j z_j >= theta]$ be any linear threshold gate on $m >= 2$ Boolean inputs with arbitrary real weights $w_1, dots, w_m, theta in RR$, and let $eta in (0, 1\/2)$. Then $g$ has a probabilistic $bb(F)_2$-polynomial of error at most $eta$ and degree_
$ D_(THR) (m, eta) = O((log m)^(1.71) (sqrt(m) log^(3\/2) (m \/ eta) + log^2 (m \/ eta))), $
_where $1.71 > log_(3\/2) 2 = 1.7095 dots$. Moreover, if $w_1, dots, w_m, theta$ are explicitly given as $B$-bit integers ($B >= 1$), then without Muroga preprocessing there is a randomized algorithm running in time $poly(B, m, log(1\/eta))$ that samples a probabilistic $bb(F)_2$-polynomial for $g$ of error at most $eta$ and degree $O((log m)^(1.71) (sqrt(m) log^(3\/2) (B m \/ eta) + log^2 (B m \/ eta)))$._

*Proof.* We proceed in four steps.

_Step 1 (Weight reduction via Muroga's theorem \[13\])._ If $g$ is constant, degree $0$ suffices. Otherwise, the polyhedron of $(w_1, dots, w_m, theta) in RR^(m+1)$ satisfying $sum_j w_j z_j - theta >= 1$ on $g^(-1)(1)$ and $sum_j w_j z_j - theta <= -1$ on $g^(-1)(0)$ is nonempty and pointed (since the vectors $(z, -1)$ for $z in {0,1}^m$ span $RR^(m+1)$), so it contains a vertex determined by $m+1$ linearly independent equations with coefficients in ${-1, 0, 1}$. By Cramer's rule and Hadamard's inequality, each coordinate is a ratio of $(m+1) times (m+1)$ determinants of magnitude at most $(m+1)^((m+1)\/2)$; clearing the common denominator yields integer weights and threshold of magnitude at most $(m+1)^((m+1)\/2) = 2^(O(m log m))$. (If $B$-bit integer weights are already explicitly given, skip directly to sign normalization below with $B$ in place of $O(m log m)$.) Replacing any negative weight term $w_j z_j$ by $|w_j| (1 - z_j) - |w_j|$ preserves $bb(F)_2$-degree (since $1 - z_j = 1 xor z_j$ is linear) and yields $w_1, dots, w_m in {0, dots, 2^B - 1}$ with $B = O(m log m)$ (or the given bit-length $B$) and $0 < theta <= sum_(j=1)^m w_j < m 2^B$ (otherwise $g$ is constant). Set $B' = B + ceil(log_2 (m+1))$ and $A_0 = 2^(B') - theta in {1, dots, 2^(B') - 1}$. Then
$ 0 <= A_0 + sum_(j=1)^m w_j z_j < 2^(B') + 2^(B') = 2^(B'+1), $
and $g(z) = 1$ if and only if $A_0 + sum_(j=1)^m w_j z_j >= 2^(B')$, i.e., if and only if bit $B'$ of $A_0 + sum_(j=1)^m w_j z_j$ is $1$.

_Step 2 (Column-sum decomposition via Alman–Williams)._ For each bit position $b in {0, dots, B'-1}$, let $(w_j)_b, (A_0)_b in {0,1}$ denote bit $b$ of $w_j$ and $A_0$, and define the column sum
$ c_b (z) = (A_0)_b + sum_(j=1)^m (w_j)_b z_j in {0, 1, dots, m+1}. $
Write $c_b (z) = sum_(t=0)^(ell - 1) c_(b,t) (z) 2^t$ in binary, where $ell = ceil(log_2 (m+2))$. Then
$ A_0 + sum_(j=1)^m w_j z_j = sum_(b=0)^(B'-1) c_b (z) 2^b = sum_(t=0)^(ell - 1) U_t (z), $
where $U_t (z) = sum_(b=0)^(B'-1) c_(b,t) (z) 2^(b+t)$ is a $(B' + ell)$-bit integer whose $k$-th bit is $c_(k-t, t) (z)$ for $t <= k < B' + t$ and $0$ otherwise. Each bit $c_(b,t) (z)$ is a symmetric Boolean function on at most $m$ variables (the subset ${j in [m] : (w_j)_b = 1}$). There are $B' ell = O(B' log m)$ such bits. By the Alman–Williams theorem \[12\], each $c_(b,t)$ has an efficiently sampleable probabilistic $bb(F)_2$-polynomial $tilde(c)_(b,t)$ of error at most $eta_1 = eta \/ (2 B' ell)$ and degree
$ D_1 = O(sqrt(m log(1\/eta_1)) + log(1\/eta_1)) = O(sqrt(m log(B' m \/ eta)) + log(B' m \/ eta)). $
By a union bound, with probability at least $1 - eta\/2$ all $B' ell$ polynomials $tilde(c)_(b,t) (z)$ are simultaneously exact.

_Step 3 (3-to-2 carry-save adder tree)._ A single 3-to-2 carry-save adder (CSA) step replaces three nonnegative integers $X, Y, Z$ with two integers $S, C$ satisfying $X + Y + Z = S + C$, defined bitwise by
$ S_k = X_k xor Y_k xor Z_k, quad C_(k+1) = X_k Y_k xor Y_k Z_k xor Z_k X_k, quad C_0 = 0. $
Each CSA layer reduces $r >= 3$ integers to $2 floor(r\/3) + (r mod 3) <= ceil(2r\/3)$ integers and at most doubles the $bb(F)_2$-degree of every bit. Starting from the $ell = ceil(log_2 (m+2))$ integers $U_0, dots, U_(ell-1)$, we reach two nonnegative integers $X, Y$ satisfying $X + Y = A_0 + sum_(j=1)^m w_j z_j < 2^(B'+1)$ in $T = ceil(log_(3\/2) ell) + O(1)$ CSA layers. Consequently, every bit $X_k (z), Y_k (z)$ is computed by a polynomial of degree at most
$ D_2 = 2^T D_1 = O(ell^(log_(3\/2) 2)) dot D_1 = O((log m)^(1.71) (sqrt(m log(B' m \/ eta)) + log(B' m \/ eta))). $

_Step 4 (Exact-XOR mutually-exclusive CarryOut)._ Since $0 <= X + Y < 2^(B'+1)$, we have $X + Y >= 2^(B')$ if and only if bit $B'$ of $X + Y$ equals $1$. For each $k in {0, dots, B'-1}$, define the carry-generate and carry-propagate bits
$ G_k = X_k Y_k, quad P_k = X_k xor Y_k, $
which have $bb(F)_2$-degrees at most $2 D_2$ and $D_2$, respectively. For each $k in {0, dots, B'-1}$, let $E_k = G_k and and.big_(j=k+1)^(B'-1) P_j$ be the indicator that a carry is generated at position $k$ and propagated through positions $k+1, dots, B'-1$. The events $E_0, dots, E_(B'-1)$ are *pairwise mutually exclusive*: for $k_1 < k_2$, $E_(k_1)$ requires $P_(k_2) = X_(k_2) xor Y_(k_2) = 1$, whereas $E_(k_2)$ requires $G_(k_2) = X_(k_2) Y_(k_2) = 1$ (which forces $P_(k_2) = 0$). Hence the carry-in to bit $B'$ is the *exact $bb(F)_2$-sum* $xor.big_(k=0)^(B'-1) E_k$, and
$ g(z) = X_(B') xor Y_(B') xor xor.big_(k=0)^(B'-1) (G_k and and.big_(j=k+1)^(B'-1) P_j). $
Replace each conjunction $E_k$ (of at most $B'$ bits) by an independent Razborov probabilistic $AND$ polynomial $tilde(E)_k$ of error at most $eta_2 = eta \/ (2 B')$ and degree $ceil(log_2 (2 B' \/ eta)) = O(log(B' \/ eta))$ in $(G_k, P_(k+1), dots, P_(B'-1))$. Because the outer combination is an exact XOR, summing $tilde(E)_k$ over $k$ does not increase degree. Composing with $G_k$ and $P_j$ yields a polynomial of degree at most
$ O(log(B' \/ eta)) dot 2 D_2 = O((log m)^(1.71) (sqrt(m) log^(3\/2) (B' m \/ eta) + log^2 (B' m \/ eta))). $
Substituting $B' = O(m log m)$ gives the first bound; keeping explicit $B' = B + ceil(log_2(m+1))$ gives the second bound with sampling time $poly(B, m, log(1\/eta))$. By a union bound over Step 2 (error $<= eta\/2$) and the $B'$ terms $tilde(E)_k$ (each with error $<= eta\/(2B')$), the total error probability on every $z in {0,1}^m$ is at most $eta$. #h(1fr) $square$

*Lemma 9 (Interleaved $AC^0[2]_(D_0)$ composition).* _Every $AC^0[2]_(D_0)$ subcircuit of size $S_0 >= 2$ has an efficiently sampleable probabilistic $bb(F)_2$-polynomial of error at most $eta$ and degree $D_(AC) (S_0, D_0, eta) <= (ceil(log_2 (S_0 \/ eta)))^(D_0)$._

*Proof.* Replace every $AND$ and $OR$ gate by an independent Razborov polynomial of error at most $eta \/ S_0$ and degree $ceil(log_2 (S_0 \/ eta))$. Since $XOR$ and $sans("NOT")$ are linear over $bb(F)_2$, composing at most $D_0$ layers multiplies the degree by at most $ceil(log_2 (S_0 \/ eta))$ per layer, and a union bound over all $S_0$ gates bounds the total error by $eta$. #h(1fr) $square$

Next we convert any low-degree $bb(F)_2$-polynomial over Layer-1 gates into a low-$bb(F)_2$-rank matrix approximation over a balanced variable partition $x = (x_1, x_2) in {0,1}^(n\/2) times {0,1}^(n\/2)$ (with $N = 2^(n\/2)$; for odd $n$, fix one variable arbitrarily).

*Lemma 10 (Tie-safe Layer-1 1D-bucketing and exact Layer-1 $SYM \/ MOD_m$ rank).* _Let $g_1, dots, g_(S_1)$ be Layer-1 gates as in Theorem 1 on $x = (x_1, x_2) in {0,1}^(n\/2) times {0,1}^(n\/2)$, and let $B >= 2$ be an integer parameter. There exist matrices $tilde(g)_1, dots, tilde(g)_(S_1) in bb(F)_2^(N times N)$ such that:_
1. _For every Layer-1 $THR$ gate $g_i$, $rank_(bb(F)_2) (tilde(g)_i) <= B$, and for every $x_2 in {0,1}^(n\/2)$, $tilde(g)_i (x_1, x_2) = g_i (x_1, x_2)$ for all but at most $ceil(N\/B)$ choices of $x_1 in {0,1}^(n\/2)$._
2. _For every Layer-1 $SYM$ gate $g_i$ of fan-in $F <= S_1$, $tilde(g)_i = g_i$ everywhere with $rank_(bb(F)_2) (g_i) <= F + 1 <= S_1 + 1$._
3. _For every Layer-1 $MOD_m$ gate $g_i$ with $m <= S_1$ (and unbounded parallel wires), $tilde(g)_i = g_i$ everywhere with $rank_(bb(F)_2) (g_i) <= m <= S_1$._
4. _Consequently, for any multilinear $bb(F)_2$-polynomial $P$ of degree at most $D$ in $(g_1, dots, g_(S_1), x_1, dots, x_n)$, the matrix $M(x_1, x_2) = P(tilde(g)_1 (x_1, x_2), dots, tilde(g)_(S_1)(x_1, x_2), x_1, x_2)$ satisfies_
$ rank_(bb(F)_2) (M) <= ((S_1 + n + 1) dot max(B, S_1 + 1))^D, $
_and for every $x_2 in {0,1}^(n\/2)$, $M(x_1, x_2) = P(g_1, dots, g_(S_1), x_1, x_2)$ for all but at most $S_1 ceil(N\/B)$ choices of $x_1$._

*Proof.*
For (1), write $g_i (x_1, x_2) = [L_1 (x_1) + L_2 (x_2) >= theta]$ where $L_1$ depends only on $x_1$ and $L_2$ depends only on $x_2$. Sort all $N$ inputs $x_1 in {0,1}^(n\/2)$ by nondecreasing value $v_1 <= v_2 <= dots <= v_N$ of $L_1 (x_1)$, breaking ties lexicographically, and partition $[N]$ into $B$ contiguous buckets $I_1, dots, I_B$ each of size at most $ceil(N\/B)$. For any fixed $x_2$, let $k^*(x_2) = min {k in [N] : v_k >= theta - L_2 (x_2)}$ (or $N + 1$ if none exists), and let $b^*(x_2) in {1, dots, B+1}$ be the unique bucket containing $k^*(x_2)$ (with $b^*(x_2) = B+1$ when $k^*(x_2) = N+1$). Even in the presence of arbitrary ties in $L_1 (x_1)$, by minimality of $k^*(x_2)$ every $k < k^*(x_2)$ satisfies $v_k < theta - L_2 (x_2)$ and every $k >= k^*(x_2)$ satisfies $v_k >= v_(k^*(x_2)) >= theta - L_2 (x_2)$. Hence $g_i (x_1, x_2) = 0$ on every bucket $b < b^*(x_2)$ and $g_i (x_1, x_2) = 1$ on every bucket $b > b^*(x_2)$. Defining
$ tilde(g)_i (x_1, x_2) = sum_(b=1)^B [x_1 in I_b] dot [b > b^*(x_2)], $
we have $rank_(bb(F)_2) (tilde(g)_i) <= B$, and $tilde(g)_i (x_1, x_2) != g_i (x_1, x_2)$ can occur only when $x_1 in I_(b^*(x_2))$, which contains at most $ceil(N\/B)$ elements.

For (2), write $g_i (x_1, x_2) = h(s_1 (x_1) + s_2 (x_2))$ with $s_1 (x_1) in {0, dots, F}$. Then $g_i (x_1, x_2) = sum_(a=0)^F [s_1 (x_1) = a] dot h(a + s_2 (x_2))$ has exact $bb(F)_2$-rank at most $F + 1$. For (3), $g_i (x_1, x_2) = sum_(a in ZZ_m) [r_1 (x_1) = a] dot h((a + r_2 (x_2)) mod m)$ has exact $bb(F)_2$-rank at most $m$.

For (4), each input bit $x_j$ depends on $x_1$ or $x_2$ alone and has $bb(F)_2$-rank $1$. A polynomial $P$ of degree $<= D$ in $S_1 + n$ variables has at most $sum_(k=0)^D binom(S_1 + n, k) <= (S_1 + n + 1)^D$ monomials. Since $rank_(bb(F)_2) (A circle.tiny B) <= rank_(bb(F)_2) (A) dot rank_(bb(F)_2) (B)$ for the Hadamard (entrywise) product, each monomial of degree $k <= D$ has $bb(F)_2$-rank at most $(max(B, S_1 + 1))^D$, and subadditivity of rank gives the bound. The error bound follows by a union bound over the at most $S_1$ Layer-1 $THR$ gates for each fixed $x_2$. #h(1fr) $square$

To deduce almost-everywhere average-case $ENP$ lower bounds from low-$bb(F)_2$-rank matrix approximations, we invoke the extreme rigidity construction of Chen and Lyu \[14\] (building on Alman–Chen \[15\] and Chen–Lyu–Williams \[16\]).

*Fact 11 (Almost-everywhere $bb(F)_2$-rigid matrices in $ENP$ \[14, 16\]).* _For every constant $alpha in (0, 1\/2)$, there exists a language $L in ENP$ such that for all sufficiently large $n$ (viewing $L_n$ as an $N times N$ Boolean matrix with $N = 2^(n\/2)$), every matrix $M in bb(F)_2^(N times N)$ with $rank_(bb(F)_2) (M) <= 2^(n^(1-alpha))$ disagrees with $L_n$ on at least $(1\/2 - exp(-n^(2\/3 - alpha))) N^2$ entries._

= Proof of Theorem 1 and optimality analysis

We first present the five-line, zero-branching proof for $d = 3$ ($W <= n^(4\/3 - epsilon)$), and then give the general depth-$d$ heavy-gate indicator expansion with zero $2^H$ union-bound or rank blowup.

== Warmup: Depth $3$ at $n^(4\/3 - epsilon)$ wires in five lines (zero branching)

Let $C$ be a depth-$3$ $(THR union SYM)$ circuit with $S_1 <= 2^(n^delta)$ Layer-1 gates, interleaved $AC^0[2]_(D_0)$ subcircuits of size $S_0 <= 2^(n^delta)$, and total incoming wires $W <= n^(4\/3 - epsilon)$ across Layers $2$ and $3$. Set $eta = exp(-n^(delta_1))$ with $0 < delta << delta_1 << epsilon \/ D_0$.

1. *Top polynomial:* Replace every Layer-$3$ gate (fan-in $<= W$) and every gate in the two upper $AC^0[2]_(D_0)$ subcircuits (above Layer $2$ and above Layer $3$) by probabilistic $bb(F)_2$-polynomials with per-gate error $eta \/ (8 (W + S_0))$ (Lemmas 8 and 9). Composing them and reducing modulo $y_i^2 = y_i$ yields a multilinear polynomial $Q(y_1, dots, y_(G_2), z)$ in the Layer-$2$ outputs $y_i$ and Layer-$1$ outputs (and inputs) $z$, of total degree $D_3 = tilde(O)(sqrt(W) dot n^(O(D_0 delta_1)))$ and error $<= eta\/2$.
2. *Layer-2 polynomials:* Replace each Layer-$2$ gate $g_i$ (of fan-in $a_i$, with $sum_(i=1)^(G_2) a_i <= W$) and the lower interleaved $AC^0[2]_(D_0)$ subcircuit by probabilistic $bb(F)_2$-polynomials of per-gate error $eta \/ (8 (W + S_0))$, obtaining polynomials $tilde(g)_i (z)$ of degree $d_i = tilde(O)(sqrt(a_i) dot n^(O(D_0 delta_1)))$.
3. *Heavy/light split:* Partition Layer-$2$ gates into heavy gates $H = {i : a_i > sqrt(W)}$ and light gates $L = {i : a_i <= sqrt(W)}$. Since $sum_(i in H) a_i <= W$, we have $|H| < sqrt(W)$.
4. *Multilinear substitution and Cauchy–Schwarz:* Substitute $y_i <- tilde(g)_i (z)$ into $Q$. Because $Q$ is multilinear in $y_1, dots, y_(G_2)$, every heavy variable $y_i$ ($i in H$) appears *at most once* in any monomial of $Q$, while at most $D_3$ light variables (and direct $z$-inputs) appear. Therefore the total degree of $P(z) = Q(tilde(g)_1 (z), dots, tilde(g)_(G_2)(z), z)$ is at most
$ sum_(i in H) d_i + D_3 dot max(1, max_(i in L) d_i) <= tilde(O)((sqrt(|H| sum_(i in H) a_i) + sqrt(W) dot W^(1\/4)) dot n^(O(D_0 delta_1))) = tilde(O)(W^(3\/4) dot n^(O(D_0 delta_1))). $
5. *Rank and rigidity:* For $W <= n^(4\/3 - epsilon)$ and $delta, delta_1$ sufficiently small relative to $epsilon \/ D_0$, we have $deg(P) <= n^(1 - epsilon\/2)$. Averaging over the polynomial randomness gives a deterministic polynomial $P$ agreeing with $C$ on at least $1 - eta$ of inputs; applying Lemma 10 with $B = ceil(2 S_1 \/ eta) = 2^(O(n^(delta_1)))$ gives a matrix $M$ of $bb(F)_2$-rank $<= 2^(O(deg(P) dot n^(delta_1))) <= 2^(n^(1 - epsilon\/3))$ disagreeing with $C$ on at most $2 eta$ of inputs. Fact 11 completes the $d = 3$ separation. #h(1fr) $square$

== General depth $d >= 2$: Heavy-gate branching with zero $2^H$ blowup

We prove by induction on $k = 2, dots, d$ that any circuit of depth $k$ above Layer $1$ (i.e., $k-1$ layers of $THR union SYM$ gates with total incoming wires $<= W$, interleaved with $k$ subcircuits of $AC^0[2]_(D_0)$ of size $<= S_0$) admits a probabilistic $bb(F)_2$-polynomial in the Layer-$1$ outputs (and inputs) $z$ of error at most $((k-1)\/(d-1)) eta$ and degree at most $D_(AC) dot (2 Lambda)^(k-1) dot max(1, W)^(beta_k)$, where $beta_k = 1 - 1\/2^(k-1) = (2^(k-1) - 1) \/ 2^(k-1)$.

*Proof of Theorem 1.* Fix $eta in (0, 1\/2)$ and $W >= 1$ (if $W = 0$, the circuit is a composition of $d$ subcircuits of $AC^0[2]_(D_0)$ of degree $<= D_(AC)^d$). Set $D_(AC) = (ceil(log_2 (4 d (W + S_0) \/ eta)))^(D_0)$ and
$ Lambda = C_0 (log(W + 2))^(1.71) log^2 (4 d (W + S_0) \/ eta) dot D_(AC) $
for a sufficiently large universal constant $C_0 >= 1$. We induct on $k = 2, dots, d$ to show that any circuit with $k-1$ layers of $THR union SYM$ gates (total wires $<= W$) and $k$ interleaved $AC^0[2]_(D_0)$ subcircuits (each of size $<= S_0$) has a probabilistic $bb(F)_2$-polynomial $P(z)$ of error at most $((k-1)\/(d-1)) eta$ and degree at most $D_(AC) dot (2 Lambda)^(k-1) dot W^(beta_k)$.

_Base case ($k = 2$)._ Every Layer-$2$ gate has fan-in at most $W$, so by Lemmas 8 and 9, replacing every Layer-$2$ gate and both $AC^0[2]_(D_0)$ subcircuits with per-gate error $eta \/ (4 (d-1) (W + S_0))$ gives a probabilistic $bb(F)_2$-polynomial of error $<= eta \/ (d-1)$ and degree $<= D_(AC) dot Lambda dot W^(1\/2) <= D_(AC) dot (2 Lambda)^1 dot W^(beta_2)$.

_Inductive step ($k >= 3$)._ Assume the claim holds for $k - 1$ (with exponent $beta_(k-1) = 1 - 1\/2^(k-2)$). Set the Layer-$2$ fan-in threshold
$ T_2 = W^(1 - beta_(k-1)) = W^(1\/2^(k-2)). $
Partition the Layer-$2$ gates into heavy gates $H_2 = {g in L_2 : a_g > T_2}$ and light gates $L_2 backslash H_2 = {g in L_2 : a_g <= T_2}$. Since $sum_(g in H_2) a_g <= W$, we have $|H_2| <= W \/ T_2$.

Draw probabilistic $bb(F)_2$-polynomials $tilde(g) (z)$ for all Layer-$2$ gates $g in L_2$ (composed with the $AC^0[2]_(D_0)$ subcircuit between Layer $1$ and Layer $2$), each with per-gate error at most $eta \/ (4 (d-1) (W + S_0))$. For each $g in L_2$, $deg(tilde(g)) <= Lambda sqrt(a_g)$; in particular, every light gate $g in L_2 backslash H_2$ has $deg(tilde(g)) <= Lambda sqrt(T_2)$, while by Cauchy–Schwarz the heavy gates satisfy
$ sum_(g in H_2) deg(tilde(g)) <= Lambda sum_(g in H_2) sqrt(a_g) <= Lambda sqrt(|H_2| sum_(g in H_2) a_g) <= Lambda dot W / sqrt(T_2) = Lambda dot W^((1 + beta_(k-1))\/2) = Lambda dot W^(beta_k). $

For every assignment $alpha in {0,1}^(|H_2|)$ to the heavy Layer-$2$ gates, let $C_alpha$ be the residual depth-$(k-1)$ circuit (the remaining $k-2$ layers plus the upper $k-1$ interleaved $AC^0[2]_(D_0)$ subcircuits) obtained by hardwiring $g <- alpha_g$ for all $g in H_2$. By the induction hypothesis, $C_alpha$ has a probabilistic $bb(F)_2$-polynomial $tilde(C)_alpha (y_L, z)$ in the light Layer-$2$ outputs $y_L$ and Layer-$1$ outputs $z$, of error at most $((k-2)\/(d-1)) eta$ and degree at most $D_(AC) dot (2 Lambda)^(k-2) dot W^(beta_(k-1))$. Form the single combined polynomial
$ P(z) = sum_(alpha in {0,1}^(|H_2|)) (product_(g in H_2) (1 xor tilde(g)(z) xor alpha_g)) dot tilde(C)_alpha ((tilde(g)(z))_(g in L_2 backslash H_2), z). $

_Zero $2^(|H_2|)$ union-bound blowup._ Fix any input $x in {0,1}^n$ (with Layer-$1$ output vector $z = z(x)$), and let $alpha^*(x) = (g(x))_(g in H_2) in {0,1}^(|H_2|)$ be the *unique* true heavy-gate vector on $x$. Notice that $alpha^*(x)$ is deterministically fixed by $x$. Consider the two events:
- $cal(E)_1$: $tilde(g)(z(x)) = g(x)$ for *all* $g in L_2$ (including both heavy and light Layer-$2$ gates). By a union bound over $|L_2| <= W$ gates and the $S_0$ gates of the bottom interleaved $AC^0[2]_(D_0)$ subcircuit, $Pr[not cal(E)_1] <= eta \/ (d-1)$.
- $cal(E)_2$: $tilde(C)_(alpha^*(x)) ((g(x))_(g in L_2 backslash H_2), z(x)) = C_(alpha^*(x)) ((g(x))_(g in L_2 backslash H_2), z(x)) = C(x)$. By the induction hypothesis applied to the *single* circuit $C_(alpha^*(x))$, $Pr[not cal(E)_2] <= ((k-2)\/(d-1)) eta$.

Whenever $cal(E)_1 and cal(E)_2$ holds (which occurs with probability at least $1 - ((k-1)\/(d-1)) eta$, with *no* union bound over the $2^(|H_2|)$ branches $alpha$!), the product $product_(g in H_2) (1 xor tilde(g)(z) xor alpha_g)$ equals $1$ for $alpha = alpha^*(x)$ and vanishes identically for every $alpha != alpha^*(x)$, so $P(z(x)) = tilde(C)_(alpha^*(x)) ((g(x))_(g in L_2 backslash H_2), z(x)) = C(x)$.

_Zero $2^(|H_2|)$ rank blowup (degree bound)._ Because $P(z)$ is a single $bb(F)_2$-polynomial formed as a sum of summands indexed by $alpha$, its total degree is at most the maximum degree of any summand:
$ deg(P) <= sum_(g in H_2) deg(tilde(g)) + max_(alpha) deg(tilde(C)_alpha) dot max(1, max_(g in L_2 backslash H_2) deg(tilde(g))) <= Lambda W^(beta_k) + D_(AC) (2 Lambda)^(k-2) W^(beta_(k-1)) dot Lambda sqrt(T_2). $
Since $W^(beta_(k-1)) sqrt(T_2) = W^(beta_(k-1) + (1 - beta_(k-1))\/2) = W^((1 + beta_(k-1))\/2) = W^(beta_k)$ and $D_(AC) >= 1$, we obtain $deg(P) <= D_(AC) (2 Lambda)^(k-1) W^(beta_k)$, completing the induction.

_Finishing Theorem 1._ At $k = d$, we obtain a probabilistic $bb(F)_2$-polynomial $P$ of error at most $eta$ and degree at most $D_(AC) (2 Lambda)^(d-1) W^(beta_d)$. Now let $W <= n^(1 + 1\/(2^(d-1)-1) - epsilon) = n^(1\/beta_d - epsilon)$, so $W^(beta_d) <= n^(1 - beta_d epsilon)$. Choose $delta_1 = (beta_d epsilon) \/ (15 d D_0)$ and $delta = delta_1 \/ 4$, and set $eta = exp(-n^(delta_1))$. Then $D_(AC) (2 Lambda)^(d-1) <= n^(O(d D_0 delta_1)) <= n^(beta_d epsilon \/ 3)$ for large $n$, so $deg(P) <= n^(1 - 2 beta_d epsilon \/ 3)$. By averaging over the randomness of $P$, there exists a deterministic polynomial $P^*$ of degree $<= n^(1 - 2 beta_d epsilon \/ 3)$ satisfying $Pr_x [P^*(z(x)) != C(x)] <= eta$. Applying Lemma 10 with $B = ceil(2 S_1 \/ eta) = 2^(O(n^(delta_1)))$ yields a matrix $M in bb(F)_2^(N times N)$ with
$ rank_(bb(F)_2) (M) <= ((S_1 + n + 1) B)^(deg(P^*)) <= 2^(O(n^(1 - 2 beta_d epsilon \/ 3 + delta_1))) <= 2^(n^(1 - beta_d epsilon \/ 2)) $
satisfying $Pr_x [M(x) != C(x)] <= eta + S_1 ceil(N\/B) \/ N <= 2 eta = 2 exp(-n^(delta_1))$ for large $n$. Taking $alpha = min(1\/4, beta_d epsilon \/ 2)$ in Fact 11 gives $L in ENP$ whose correlation with $M$—and hence with $C$—is at most $exp(-n^(2\/3 - alpha)) + 2 exp(-n^(delta_1)) <= exp(-n^delta)$ for all sufficiently large $n$. #h(1fr) $square$

== LP-duality optimality and random-restriction non-improvement

*Proposition 12 (LP-duality optimality of $1 + 1\/(2^(d-1)-1)$).* _In any heavy-gate threshold branching scheme with fan-in thresholds $T_k = W^(alpha_k)$ ($alpha_k in [0, 1]$ for $k = 2, dots, d-1$) across Layers $2, dots, d-1$, the minimum achievable degree exponent $beta_d^*$ is exactly $1 - 1\/2^(d-1)$, yielding the exact wire exponent $1\/beta_d^* = 1 + 1\/(2^(d-1)-1)$._

*Proof.* At Layer $k in {2, dots, d-1}$, heavy gates have fan-in $> W^(alpha_k)$ (so $|H_k| <= W^(1 - alpha_k)$) and by Cauchy–Schwarz contribute degree $W^(1 - alpha_k \/ 2)$ in Layer-$(k-1)$ outputs; composing with light gates of Layers $2, dots, k-1$ (degrees $W^(alpha_2 \/ 2), dots, W^(alpha_(k-1) \/ 2)$) yields degree exponent $1 + frac(1, 2) sum_(j=2)^(k-1) alpha_j - frac(1, 2) alpha_k$. Layer $d$ contributes $frac(1, 2) + frac(1, 2) sum_(j=2)^(d-1) alpha_j$. Thus $beta_d^*$ is the value of the linear program:
$ min_(alpha_2, dots, alpha_(d-1) >= 0) beta quad "subject to" quad cases(1 + frac(1, 2) sum_(j=2)^(k-1) alpha_j - frac(1, 2) alpha_k <= beta & quad (2 <= k <= d-1), frac(1, 2) + frac(1, 2) sum_(j=2)^(d-1) alpha_j <= beta.) $
The primal solution $alpha_k = 2^(-(d-k))$ ($2 <= k <= d-1$) makes every constraint tight with value $beta = 1 - 2^(1-d)$. For the dual, assign weights $y_k = 2^(1-k)$ for $2 <= k <= d-1$ and $y_d = 2^(2-d)$. Then $y_k >= 0$, $sum_(k=2)^d y_k = (1 - 2^(2-d)) + 2^(2-d) = 1$, and for every $j in {2, dots, d-1}$ the coefficient of $alpha_j$ in the dual combination is $-frac(1, 2) y_j + frac(1, 2) sum_(k=j+1)^d y_k = -2^(-j) + 2^(-j) = 0$. The dual objective equals $sum_(k=2)^(d-1) y_k + frac(1, 2) y_d = (1 - 2^(2-d)) + 2^(1-d) = 1 - 2^(1-d)$, certifying optimality by strong LP duality. #h(1fr) $square$

*Remark 13 (Random-restriction non-improvement).* Applying a random restriction keeping each variable alive with probability $p in (0, 1)$ reduces the input length to $n' approx p n$. Even under the optimistic assumption that the wire count in Layers $2, dots, d$ shrinks linearly to $W' = p W$, applying Theorem 1 on the $n'$ surviving variables requires $p W <= (p n)^(1 + 1\/(2^(d-1)-1) - epsilon)$, i.e.,
$ W <= p^(1\/(2^(d-1)-1) - epsilon) dot n^(1 + 1\/(2^(d-1)-1) - epsilon). $
Because $p^(1\/(2^(d-1)-1)) < 1$ for every $p < 1$, naive random restrictions strictly *worsen* the wire bound unless they eliminate wires superlinearly in $p$.

= Proof of Theorem 2 (depth-independent tradeoff $G dot W <= n^(2-epsilon)$)

*Proof of Theorem 2.* Let $g_1, dots, g_G$ be the internal $(THR union SYM)$ gates listed in topological order, with fan-ins $a_1, dots, a_G$ satisfying $sum_(i=1)^G a_i = W$, $G <= n^(1-epsilon)$, and $G dot W <= n^(2-epsilon)$. Let $eta = exp(-n^(delta_1))$ with $0 < delta << delta_1 << epsilon \/ D_0$.

For each $i in [G]$, draw a single probabilistic $bb(F)_2$-polynomial $tilde(g)_i$ for gate $g_i$ (as a function of its direct inputs) of error at most $eta \/ (4 G)$ and degree $D_i <= Lambda_0 max(1, sqrt(a_i))$ (Lemma 8), where $Lambda_0 = O((log(W+2))^(1.71) log^2 (G W \/ eta))$. Similarly, for every gate in all $G + 1$ interleaved $AC^0[2]_(D_0)$ subcircuits (at most $(G+1) S_0$ gates in total), draw a single probabilistic $bb(F)_2$-polynomial of error at most $eta \/ (4 (G+1) S_0)$, giving degree $D_(AC) <= (ceil(log_2 (4(G+1) S_0 \/ eta)))^(D_0)$ (Lemma 9).

For any fixed assignment $alpha = (alpha_1, dots, alpha_G) in {0,1}^G$ to the internal gates, hardwire $g_1 <- alpha_1, dots, g_G <- alpha_G$ in the interleaved $AC^0[2]_(D_0)$ subcircuits. For each $i in [G]$, let $tilde(g)_(i, alpha) (z)$ denote $tilde(g)_i$ composed with the hardwired $AC^0[2]_(D_0)$ subcircuit feeding $g_i$ (which depends only on Layer-$1$ outputs $z$ and the constants $alpha_1, dots, alpha_(i-1)$), and let $tilde(C)_("top", alpha) (z)$ denote the hardwired top $AC^0[2]_(D_0)$ subcircuit. Define the single polynomial
$ P(z) = sum_(alpha in {0,1}^G) (product_(i=1)^G (1 xor tilde(g)_(i, alpha) (z) xor alpha_i)) dot tilde(C)_("top", alpha) (z). $

_Correctness with zero $2^G$ union-bound blowup._ Fix any input $x in {0,1}^n$ with Layer-$1$ vector $z = z(x)$, and let $alpha^*(x) = (g_1 (x), dots, g_G (x)) in {0,1}^G$ be the unique true execution trace. Let $cal(E)(x)$ be the event that on the *true* trace $alpha^*(x)$, every interleaved $AC^0[2]_(D_0)$ polynomial and every internal gate polynomial $tilde(g)_i$ evaluates correctly. By a union bound over the $G$ internal gates and $(G+1) S_0$ interleaved gates (not over $2^G$!), $Pr[cal(E)(x)] >= 1 - eta \/ 2$.

We claim that whenever $cal(E)(x)$ holds, $P(z(x)) = C(x)$. Indeed, for $alpha = alpha^*(x)$, every factor $1 xor tilde(g)_(i, alpha^*) (z) xor alpha_i^*$ equals $1$, and $tilde(C)_("top", alpha^*) (z) = C(x)$. For *any* $alpha != alpha^*(x)$, let $j = min {i in [G] : alpha_i != alpha_i^*(x)}$ be the first index in topological order where $alpha$ disagrees with $alpha^*(x)$. Because $alpha_1 = alpha_1^*(x), dots, alpha_(j-1) = alpha_(j-1)^*(x)$, every gate in the $AC^0[2]_(D_0)$ subcircuit feeding $g_j$ receives the exact same inputs under $alpha$ as on the true trace $alpha^*(x)$. Since we reused the *same* drawn polynomials, under $cal(E)(x)$ we have $tilde(g)_(j, alpha) (z) = tilde(g)_(j, alpha^*) (z) = alpha_j^*(x) != alpha_j$, so factor $j$ is $0$ and the entire summand for $alpha$ vanishes!

_Degree and rank._ By Cauchy–Schwarz and $G <= n^(1-epsilon)$, $G W <= n^(2-epsilon)$,
$ deg(P) <= D_(AC) (1 + sum_(i=1)^G D_i) <= D_(AC) (1 + Lambda_0 (G + sum_(i=1)^G sqrt(a_i))) <= D_(AC) (1 + Lambda_0 (G + sqrt(G W))) <= n^(1 - epsilon \/ 3) $
for $delta, delta_1$ sufficiently small relative to $epsilon \/ D_0$. Averaging over the randomness of $P$, applying Lemma 10 with $B = ceil(2 S_1 \/ eta)$, and invoking Fact 11 yields the claimed $ENP$ average-case separation. #h(1fr) $square$

= Proof of Theorem 3 ($2^(n - Omega(n^delta))$ $RP$-SAT algorithm)

Let $C$ be a depth-$d$ $(THR union SYM)$ circuit on $n$ variables satisfying the hypotheses of Theorem 1 with $W <= n^(1 + 1\/(2^(d-1)-1) - epsilon) = n^(1\/beta_d - epsilon)$. Partition the inputs into $x = (x_1, x_2) in {0,1}^(n\/2) times {0,1}^(n\/2)$ with $N = 2^(n\/2)$ (if $n$ is odd, run the algorithm twice for $x_n in {0,1}$). Let $S = {(x_1, x_2) : C(x_1, x_2) = 1}$ be the set of satisfying assignments.

Choose $delta_0 = (beta_d epsilon) \/ (20 d D_0)$, $delta = delta_0 \/ 4$, and set $k' = floor(n^(delta_0))$ (assuming $k'$ is even, so $a = k' \/ 2$ is an integer) and $k = 2 k'$. We present an $RP$ algorithm running in time $O(2^(n - k'\/2)) = 2^(n - Omega(n^(delta_0)))$ with zero false positives and completeness at least $1 - 2^(-n^delta)$.

== Step 1: 20-sample verification for dense $|S| >= N^2 \/ 2^k$

Draw $T_0 = 20 dot n^delta dot 2^k$ independent uniformly random inputs $x^((1)), dots, x^((T_0)) in {0,1}^n$ and evaluate $C(x^((t)))$ directly on each. If any evaluation returns $1$, output `SAT` together with that witness. Since $k = 2 n^(delta_0) << n$, this step takes time $O(T_0 dot poly(2^(n^delta))) << 2^(n - k')$. If $|S| >= N^2 \/ 2^k$, the probability that all $T_0$ samples miss $S$ is at most $(1 - 2^(-k))^(T_0) <= exp(-20 n^delta) < 2^(-n^delta)$.

== Step 2: Tie-safe deterministic boundary-triple sweep

Set $B = 6 S_1 dot 2^k = 2^(O(n^(delta_0)))$. For each Layer-$1$ $THR$ gate $g_i (x_1, x_2) = [L_(i,1)(x_1) + L_(i,2)(x_2) >= theta_i]$:
1. Evaluate $L_(i,1)(x_1)$ for all $x_1 in {0,1}^(n\/2)$ and sort them in nondecreasing order $v_1 <= dots <= v_N$ in time $O(N log N)$, breaking ties lexicographically, and partition $[N]$ into $B$ contiguous buckets $I_1^((i)), dots, I_B^((i))$ of size at most $ceil(N\/B)$.
2. For each $x_2 in {0,1}^(n\/2)$, find $k_i^*(x_2) = min {j in [N] : v_j >= theta_i - L_(i,2)(x_2)}$ by binary search in time $O(log N)$, and let $b_i^*(x_2)$ be its bucket index.
3. Directly evaluate $C(x_1, x_2)$ on every $x_1$ in the boundary triple $I_(b_i^*(x_2)-1)^((i)) union I_(b_i^*(x_2))^((i)) union I_(b_i^*(x_2)+1)^((i))$ (ignoring out-of-range indices). If any evaluation returns $1$, output `SAT` with that witness.

Call a pair $(x_1, x_2)$ _straddling_ if it is visited during Step 2 for at least one Layer-$1$ $THR$ gate. By Lemma 10(1), every non-straddling pair $(x_1, x_2)$ satisfies $tilde(g)_i (x_1, x_2) = g_i (x_1, x_2)$ *exactly* for all $i in [S_1]$ (even with arbitrary ties in $L_(i,1)$). The total number of straddling pairs across all $S_1$ gates is at most
$ 3 S_1 N ceil(N\/B) <= (3 S_1 N^2) / B + 3 S_1 N <= N^2 / (2 dot 2^k) + 3 S_1 N <= N^2 / 2^k, $
so Step 2 runs deterministically in time $O(S_1 N log N + (N^2 \/ 2^k) dot poly(2^(n^delta))) << 2^(n - k')$. If Step 2 does not accept, then every $(x_1^*, x_2^*) in S$ is guaranteed to be non-straddling.

== Step 3: Formal $bb(F)_2$-ring $cal(R)$ construction of $U, V$ in $O(N^(1.01))$ time

We now perform $R_("rep") = ceil(10 n^delta)$ independent trials for the sparse case $1 <= |S| <= N^2 \/ 2^k$. In each trial:

1. *Explicit polynomial in the formal $bb(F)_2$-ring $cal(R)$:* Set $eta = 2^(-3 k')$. Sample the probabilistic $bb(F)_2$-polynomial $P(z_1, dots, z_(S_1), x)$ of Theorem 1 using the explicit integer-weight sampler of Lemma 8 (with no Muroga preprocessing; since the weight bit-length is $B_("wt") <= 2^(n^delta)$, $log(B_("wt") W \/ eta) = O(n^(delta_0))$ and every gate polynomial is sampled in time $poly(2^(n^delta), n)$, yielding degree $D <= n^(1 - 2 beta_d epsilon \/ 3)$ and error $<= eta$). Compute $P$ explicitly inside the formal multilinear $bb(F)_2$-algebra
$ cal(R) = bb(F)_2 [z_1, dots, z_(S_1), x_1, dots, x_n] \/ ({z_i^2 - z_i, x_j^2 - x_j} + frak(m)^(D+1)). $
Because every summand in Theorem 1 has degree at most $D$, no terms are lost to truncation by $frak(m)^(D+1)$. The number of basis monomials in $cal(R)$ is $M_D <= (S_1 + n + 1)^D = 2^(O(n^(1 - 2 beta_d epsilon \/ 3 + delta))) = 2^(o(n))$. Moreover, at each branching level $j in {2, dots, d-1}$, the number of heavy gates is $|H_j| <= W \/ T_j = W^(beta_(d-j+1)) <= n^(1 - beta_d epsilon)$, so the total number of branches across the recursion is at most $2^(sum_(j=2)^(d-1) |H_j|) = 2^(O(n^(1 - beta_d epsilon))) = 2^(o(n))$. Hence computing the exact coefficient vector of $P in cal(R)$ takes time $2^(o(n)) << N^(0.01)$.

2. *Factored matrices $U, V$:* Write each Layer-$1$ approximation from Lemma 10 as $tilde(g)_i (x_1, x_2) = sum_(b=1)^(B_0) u_(i,b) (x_1) v_(i,b) (x_2)$, where $B_0 = max(B, S_1 + 1) = 2^(O(n^(delta_0)))$. Expanding every nonzero monomial $c_T = 1$ of $P$ (of degree $t <= D$) over $vec(b) in [B_0]^t$ expresses $P(tilde(g)_1, dots, tilde(g)_(S_1), x_1, x_2) = (U V)_(x_1, x_2)$ over $bb(F)_2$ for explicit matrices $U in bb(F)_2^(N times R)$ and $V in bb(F)_2^(R times N)$ of rank
$ R <= M_D dot B_0^D = 2^(O(D dot n^(delta_0))) = 2^(O(n^(1 - beta_d epsilon \/ 2))) = 2^(o(n)) << N^(0.01). $
Each entry of $U$ and $V$ is a product of at most $D$ precomputed bits, so constructing $U$ and $V$ takes time $O(N R D) = O(N^(1.01))$.

== Step 4: Coppersmith rectangular matrix multiplication mod 2 and block verification

Partition $X_1 = {0,1}^(n\/2)$ into $N_1 = N \/ 2^a$ blocks $A_1, dots, A_(N_1)$ of size $2^a$ (where $a = k' \/ 2$), and $X_2 = {0,1}^(n\/2)$ into $N_1$ blocks $B_1, dots, B_(N_1)$ of size $2^a$. Draw independent uniform random bits $xi_(x_1), zeta_(x_2) in {0,1}$ for all $x_1 in X_1$ and $x_2 in X_2$. Form the compressed matrices $tilde(U) in bb(F)_2^(N_1 times R)$ and $tilde(V) in bb(F)_2^(R times N_1)$ by
$ tilde(U)_(i, r) = xor.big_(x_1 in A_i) xi_(x_1) U_(x_1, r), quad tilde(V)_(r, j) = xor.big_(x_2 in B_j) zeta_(x_2) V_(r, x_2), $
in time $O(N R) = O(N^(1.01))$. Compute the product $W_0 = tilde(U) tilde(V) in bb(F)_2^(N_1 times N_1)$ via Coppersmith's rectangular matrix multiplication algorithm \[17\] (working directly over $bb(F)_2$, or multiplying over $ZZ$ and reducing modulo $2$; since $R <= N_1^(0.01)$, this runs in bit-time $O(N_1^2 poly(n)) = O(2^(n - k') poly(n))$). Observe that
$ (W_0)_(i, j) = xor.big_(x_1 in A_i) xor.big_(x_2 in B_j) xi_(x_1) zeta_(x_2) (U V)_(x_1, x_2). $

Let $Z = {(i, j) in [N_1]^2 : (W_0)_(i, j) = 1}$. If $|Z| > 3 N^2 \/ 2^k$, abort this trial. Otherwise, iterate over all $(i, j) in Z$ and all $(x_1, x_2) in A_i times B_j$, evaluating $C(x_1, x_2)$ directly; if any returns $1$, output `SAT` with that witness. Since $|A_i times B_j| = 2^(2a) = 2^(k')$, verification takes time at most
$ |Z| dot 2^(k') dot poly(2^(n^delta)) <= (3 N^2 \/ 2^(2 k')) dot 2^(k') dot poly(2^(n^delta)) = O(2^(n - k' \/ 2)). $
If none of the $R_("rep")$ trials finds a witness, output `UNSAT`.

_Proof of soundness, completeness, and running time._ Every `SAT` output is backed by a verified witness $C(x) = 1$, so false positives are impossible. The total running time across all steps and $R_("rep") = O(n^delta)$ trials is $O(n^delta (2^(n - k') poly(n) + 2^(n - k'\/2))) = 2^(n - Omega(n^(delta_0)))$.

For completeness, suppose $S != emptyset$. If $|S| >= N^2 \/ 2^k$, Step 1 accepts with probability $>= 1 - 2^(-n^delta)$. Otherwise $1 <= |S| <= N^2 \/ 2^k$. If any $(x_1^*, x_2^*) in S$ is straddling, Step 2 accepts deterministically. Otherwise, fix a non-straddling witness $(x_1^*, x_2^*) in S$ and let $(i^*, j^*)$ be the block with $(x_1^*, x_2^*) in A_(i^*) times B_(j^*)$. In any single trial of Steps 3–4:
- Let $E_("poly") = {(x_1, x_2) : P(z(x_1, x_2), x_1, x_2) != C(x_1, x_2)}$. Since $bb(E)[|E_("poly")|] <= eta N^2 = N^2 \/ 2^(3 k')$, Markov's inequality gives $Pr[|E_("poly")| > N^2 \/ 2^k] <= 2^(-k')$.
- Whenever $|E_("poly")| <= N^2 \/ 2^k$, every block $(i, j) in Z$ must contain at least one element of $S$, at least one straddling pair, or at least one element of $E_("poly")$, so $|Z| <= |S| + N^2 \/ 2^k + N^2 \/ 2^k <= 3 N^2 \/ 2^k$ (the trial does not abort).
- With probability at least $1 - eta$, $(x_1^*, x_2^*) in.not E_("poly")$. Since $(x_1^*, x_2^*)$ is non-straddling, $(U V)_(x_1^*, x_2^*) = C(x_1^*, x_2^*) = 1$, so the matrix $U V$ restricted to $A_(i^*) times B_(j^*)$ is nonzero. Conditioning on all $xi_(x_1)$ ($x_1 != x_1^*$) and $zeta_(x_2)$ ($x_2 != x_2^*$), $(W_0)_(i^*, j^*)$ has the form $xi_(x_1^*) zeta_(x_2^*) xor c_1 xi_(x_1^*) xor c_2 zeta_(x_2^*) xor c_3$, which equals $1$ for at least $1$ of the $4$ choices of $(xi_(x_1^*), zeta_(x_2^*)) in {0,1}^2$, hence $Pr[(i^*, j^*) in Z | (x_1^*, x_2^*) in.not E_("poly")] >= 1\/4$.

Thus each trial succeeds with probability at least $1\/4 - eta - 2^(-k') >= 1\/5$ for large $n$. Across $R_("rep") = ceil(10 n^delta)$ independent trials, the failure probability is at most $(4\/5)^(10 n^delta) < 2^(-n^delta)$. #h(1fr) $square$

= Proof of Theorem 4 (bounded fan-in and multi-scale carry-threshold gates)

We first bound the probabilistic $bb(F)_2$-degree of any unbounded-base multi-scale carry-threshold gate in $THR^((K, s, infinity))$ independently of the base $beta$.

*Lemma 14 (Probabilistic $bb(F)_2$-degree of $THR^((K, s, infinity))$).* _Every gate $g in THR^((K, s, infinity))$ ($K >= 1$, $s >= 1$) has a probabilistic $bb(F)_2$-polynomial of error at most $eta in (0, 1\/2)$ and degree_
$ O((log(s + 1))^(1.71) (sqrt(s) log^(3\/2) (K s \/ eta) + log^2 (K s \/ eta)) dot log(K \/ eta)). $

*Proof.* By definition, $g$ computes $c_K$ from a fixed $c_0 in {0,1}$ via $c_(b+1) = [L_b (z) >= theta_(b, c_b)]$ ($b = 0, dots, K-1$), where $L_b (z)$ is a real-weighted linear form on at most $s$ inputs and $theta_(b,0) >= theta_(b,1)$. For each stage $b in {0, dots, K-1}$, define the local generate and propagate indicators
$ G_b (z) = [L_b (z) >= theta_(b,0)], quad P_b (z) = [theta_(b,1) <= L_b (z) < theta_(b,0)] = [L_b (z) >= theta_(b,1)] and (1 xor [L_b (z) >= theta_(b,0)]). $
Because $theta_(b,0) >= theta_(b,1)$, we have $G_b (z) and P_b (z) = 0$ identically, and $c_(b+1) = 1$ if $G_b = 1$, $c_(b+1) = c_b$ if $P_b = 1$, and $c_(b+1) = 0$ otherwise. Unrolling this monotone 1-bit carry automaton from $b = 0$ to $K-1$, the $K+1$ events
$ F_b = G_b and and.big_(j=b+1)^(K-1) P_j quad (0 <= b <= K-1), quad F_(-1) = c_0 and and.big_(j=0)^(K-1) P_j $
are *pairwise mutually exclusive* (since $G_b and P_b = 0$). Hence
$ c_K (z) = F_(-1) xor xor.big_(b=0)^(K-1) F_b. $
By Lemma 8 (or degree $1$ when $s = 1$), each of the $2K$ threshold predicates $[L_b (z) >= theta_(b,0)]$ and $[L_b (z) >= theta_(b,1)]$ (of fan-in $<= s$) has a probabilistic $bb(F)_2$-polynomial of error at most $eta \/ (4 K)$ and degree $D_"loc" = O((log(s+1))^(1.71) (sqrt(s) log^(3\/2) (K s \/ eta) + log^2 (K s \/ eta)))$, so $G_b$ and $P_b$ have degree at most $2 D_"loc"$. Replace each conjunction $F_b$ (of at most $K$ bits) by a Razborov $AND$ polynomial of error at most $eta \/ (4(K+1))$ and degree $ceil(log_2 (4(K+1) \/ eta)) = O(log(K\/eta))$. Because the outer sum is an exact XOR, the total degree is at most $O(D_"loc" dot log(K\/eta))$, and a union bound over all $2K$ local thresholds and $K+1$ conjunctions bounds the error by $eta$. #h(1fr) $square$

*Proof of Theorem 4.* Set $eta = exp(-n^(delta_1))$ with $0 < delta << delta_1 << epsilon \/ (d D_0)$. Each gate in Layer $i in {2, dots, d}$ (whether $THR$, $SYM$, or $THR^((2^(n^delta), s_i, infinity))$) has a probabilistic $bb(F)_2$-polynomial of error at most $eta \/ (4 d dot 2^(n^delta))$ and degree $tilde(O)(sqrt(s_i) dot n^(O(delta_1)))$ by Lemmas 8 and 14. Composing Layers $2, dots, d$ and all $d$ interleaved $AC^0[2]_(D_0)$ subcircuits (each of degree $n^(O(D_0 delta_1))$ by Lemma 9) yields a probabilistic $bb(F)_2$-polynomial of error $<= eta$ and degree
$ D <= tilde(O)(sqrt(product_(i=2)^d s_i) dot n^(O(d D_0 delta_1))) <= n^(1 - epsilon \/ 3), $
since $product_(i=2)^d s_i <= n^(2 - epsilon)$. Averaging over the randomness, applying Lemma 10 with $B = ceil(2 S_1 \/ eta)$, and invoking Fact 11 gives the claimed almost-everywhere $ENP$ average-case separation. #h(1fr) $square$

= Proof of Theorem 5 (exact-constant Matoušek partition and $IP_2$ separation)

We first give a complete, self-contained, seven-step proof of an exact-constant Matoušek partition theorem \[18\] with explicit dimension dependence $c_r = O(r^2 (log r) log(r t^(1\/r)))$ via open-simplex bottom-vertex triangulations.

Say a hyperplane $H = {y in RR^r : ⟨ u, y ⟩ = tau}$ _cuts_ a subset $Q subset.eq RR^r$ if the halfspace indicator $[⟨ u, y ⟩ >= tau]$ is not constant on $Q$.

*Theorem 15 (Exact-constant Matoušek partition).* _Let $P subset.eq RR^r$ be a finite multiset of $N$ points ($2 <= r <= N$) and let $1 <= t <= N$ be an integer. There exists a partition $P = P_1 union.sq dots union.sq P_m$ with $m <= 2t$ parts, each of size $|P_i| <= ceil(N\/t)$, such that every hyperplane $H subset.eq RR^r$ cuts at most_
$ kappa(H) <= r log_2 ((e N) / r) + 1 + c_r dot t^(1 - 1\/r) $
_parts, where $c_r = O(r^2 (log r) log(r t^(1\/r)))$._

*Proof.* We proceed in seven self-contained steps.

_Step 1 (General position and halfspace perturbation)._ For any halfspace $h = {y : ⟨ u, y ⟩ >= tau}$, choosing $delta_0 > 0$ smaller than the minimum positive value of $tau - ⟨ u, y ⟩$ over $y in P$ ensures $h inter P = {y in P : ⟨ u, y ⟩ > tau - delta_0}$ with the boundary hyperplane disjoint from $P$. By an infinitesimal symbolic perturbation of $P$ (separating duplicate points while preserving all strict inequalities for every combinatorially distinct halfspace on $P$), we may assume $P$ is a set of $N$ distinct points in general position and consider only hyperplanes avoiding $P$.

_Step 2 (Bottom-vertex triangulation (BVT) simplex count)._ Let $L$ be any set of $m$ hyperplanes in $RR^r$ in general position, enclosed inside a large bounding $r$-simplex $Delta_0$ containing $P$ (adding $r+1$ bounding hyperplanes, for $M = m + r + 1$ hyperplanes in total). The _bottom-vertex triangulation_ (BVT) of the bounded cells of an arrangement $cal(A)$ inductively triangulates every bounded $k$-face $F$ by coning from the lexicographically lowest vertex $v$ of $F$ to all $(k-1)$-simplices in the BVT of all facets of $F$ not containing $v$. Let $T_k (M)$ be the maximum number of open $k$-simplices in the BVT of all bounded cells of an arrangement of $M$ hyperplanes in $RR^k$ in general position. For $k = 1$, $M$ points on a line determine at most $M - 1 <= M$ bounded open intervals, so $T_1 (M) <= M$. For $k >= 2$, each of the $M$ hyperplanes is intersected by the remaining $M - 1$ hyperplanes, yielding at most $T_(k-1)(M - 1)$ bounded open $(k-1)$-simplices in its BVT; each such $(k-1)$-simplex is incident to at most $2$ bounded cells of $cal(A)$, and each cell cones it from its unique bottom vertex at most once. Therefore $T_k (M) <= 2 M dot T_(k-1)(M - 1)$, and by induction $T_k (M) <= 2^(k-1) M^k$. In particular, for $M = m + r + 1$,
$ T_r (m + r + 1) <= 2^(r-1) (m + r + 1)^r. $
Every point of $P$ (by general position) lies in a unique open $r$-simplex $Delta$ of the BVT.

_Step 3 (Open-simplex BVT range $R_"open" (Delta)$ and its exact VC-dimension)._ Let $cal(H)$ be a finite set of hyperplanes in $RR^r$. For any open $r$-simplex $Delta = intop(conv{v_0, dots, v_r})$, define the _open-simplex crossing range_
$ R_"open" (Delta) = {H in cal(H) : H inter Delta != emptyset}. $
Crucially, because $Delta$ is *open*, if $Delta$ is a BVT simplex of a subset $L subset.eq cal(H)$, then $L inter R_"open" (Delta) = emptyset$ (even though facets of $Delta$ lie on hyperplanes of $L$). Moreover, $H = {y : ⟨ u_H, y ⟩ = tau_H}$ belongs to $R_"open" (Delta)$ if and only if $min_i ⟨ u_H, v_i ⟩ < tau_H < max_i ⟨ u_H, v_i ⟩$, which is a Boolean function of the $2(r+1)$ halfspace predicates $[⟨ u_H, v_i ⟩ > tau_H]$ and $[⟨ u_H, v_i ⟩ < tau_H]$ ($0 <= i <= r$) in dual space $RR^(r+1)$. Each homogeneous halfspace family in $RR^(r+1)$ has VC-dimension $r + 1$, so by Sauer–Shelah it induces at most $(e k \/ (r+1))^(r+1)$ subsets on any set of $k >= r + 1$ hyperplanes. Across all $r + 1$ vertices (each determining a ternary sign in ${-1, 0, +1}$ via two halfspaces), the number of distinct ranges $R_"open" (Delta)$ on $k$ hyperplanes is at most $(e k \/ (r+1))^(2(r+1)^2)$. For $k = C_1 r^2 log_2 r$ (with a universal constant $C_1$, e.g. $C_1 = 60$), $(e k \/ (r+1))^(2(r+1)^2) < 2^k$ for all $r >= 2$. Hence the VC-dimension of $(cal(H), {R_"open" (Delta)})$ is $D_"simp" = O(r^2 log r)$.

_Step 4 (Exact-constant $(1\/s)$-cutting via Haussler–Welzl $epsilon$-nets)._ Let $cal(H)$ be any finite set of hyperplanes with nonnegative weights $w : cal(H) -> RR_(>= 0)$ of total weight $W(cal(H)) > 0$, and let $s >= 2$. By the Haussler–Welzl $epsilon$-net theorem \[19\] (with $epsilon = 1\/s$ and VC-dimension $D_"simp" = O(r^2 log r)$), there exists a sample $L subset.eq cal(H)$ of size
$ m = ceil(C_2 D_"simp" dot s ln s) = O(r^2 (log r) dot s log s) $
such that every open $r$-simplex $Delta$ with $L inter R_"open" (Delta) = emptyset$ satisfies $w(R_"open" (Delta)) <= W(cal(H)) \/ s$. Taking the BVT of $cal(A)(L)$ from Step 2 partitions $RR^r$ (up to a measure-zero $(r-1)$-skeleton avoiding $P$) into at most $T_r (m + r + 1) <= 2^(r-1) (m + r + 1)^r <= (C_3 r^2 (log r) dot s log s)^r$ open $r$-simplices, each crossed by weight at most $W(cal(H)) \/ s$.

_Step 5 (Single heavy-part extraction)._ If $N < 2t$, partitioning $P$ into $N < 2t$ singletons already satisfies the theorem with $kappa(H) = 0$. Assume $N >= 2t$ and set $k_1 = ceil(N\/t) >= 2$. Let $P' subset.eq P$ be any remaining subset of size $N' >= 2 k_1$. Choose the largest integer $s >= 1$ such that $(C_3 r^2 (log r) dot s log(s + 2))^r <= N' \/ (2 k_1)$. Since $N' \/ (2 k_1) <= N \/ (2 N \/ t) = t \/ 2 <= t$, we have $log(s + 2) = O(log(r t^(1\/r)))$ and hence
$ 1 / s <= alpha_r dot ((2 k_1) / N')^(1\/r), quad alpha_r = O(r^2 (log r) log(r t^(1\/r))). $
(If the right-hand side exceeds $1$, take the trivial cutting $s = 1$ with one simplex $Delta_0$.) By Step 4 and the pigeonhole principle, at least one open $r$-simplex $Delta$ of the BVT contains at least $N' \/ T_r (m + r + 1) >= 2 k_1 >= k_1$ points of $P'$. Pick any subset $Q subset.eq P' inter Delta$ of size exactly $k_1$. Because $Delta$ is convex and open, any hyperplane $H in cal(H)$ that cuts $Q$ must intersect $Delta$ (i.e., $H in R_"open" (Delta)$), so its total crossing weight satisfies
$ w(Q) := sum_(H in cal(H) : H "cuts" Q) w(H) <= W(cal(H)) / s <= alpha_r dot ((2 k_1) / N')^(1\/r) dot W(cal(H)). $

_Step 6 (Multiplicative weights over all combinatorially distinct hyperplanes)._ Let $cal(H)$ be a set containing one representative hyperplane (avoiding $P$) for each combinatorially distinct halfspace partition of $P$. By Harding's theorem / Sauer–Shelah (using $r <= N$), $M := |cal(H)| <= 2 sum_(i=0)^r binom(N, i) <= 2 (e N \/ r)^r$, so $log_2 M <= r log_2 ((e N) \/ r) + 1$. Initialize weights $w_0 (H) = 1$ for all $H in cal(H)$ (so $W_0 = M$). Set $P^((1)) = P$ and repeat for rounds $i = 1, 2, dots, R$ as long as $N_i := |P^((i))| = N - (i-1) k_1 >= 2 k_1$:
- Apply Step 5 to $P^((i))$ and weights $w_(i-1)$ to extract a part $P_i subset.eq P^((i))$ of size $k_1$ with crossing weight $w_(i-1) (P_i) <= alpha_r ((2 k_1) \/ N_i)^(1\/r) W_(i-1)$, and set $P^((i+1)) = P^((i)) backslash P_i$.
- Update $w_i (H) = 2 w_(i-1) (H)$ if $H$ cuts $P_i$, and $w_i (H) = w_(i-1) (H)$ otherwise.

Since $N >= N_R + (R-1) k_1 >= (R+1) k_1 >= (R+1) N \/ t$, the loop terminates after $R <= t - 1$ rounds with strictly fewer than $2 k_1 = 2 ceil(N\/t)$ remaining points, which we place into at most $2$ final parts of size $<= ceil(N\/t)$ (giving $m <= R + 2 <= t + 1 <= 2t$ parts in total for all $t >= 1$).

_Step 7 (Crossing-number bound)._ For each round $i in {1, dots, R}$, we have $N_i = N_R + (R - i) k_1 >= (R - i + 2) k_1$, so $(2 k_1) \/ N_i <= 2 \/ (R - i + 2)$ and
$ W_i = W_(i-1) + w_(i-1) (P_i) <= (1 + 2^(1\/r) alpha_r (R - i + 2)^(-1\/r)) W_(i-1) <= exp(2 alpha_r (R - i + 2)^(-1\/r)) W_(i-1). $
Multiplying over $i = 1, dots, R$ (with $j = R - i + 2$ ranging over ${2, dots, R+1} subset.eq {2, dots, t}$) gives
$ W_R <= M dot exp(2 alpha_r sum_(j=2)^t j^(-1\/r)) <= M dot exp(2 alpha_r integral_1^t x^(-1\/r) d x) <= M dot exp(4 alpha_r t^(1 - 1\/r)), $
using $1 - 1\/r >= 1\/2$ for $r >= 2$. For any $H in cal(H)$ cutting $kappa'(H)$ of the parts $P_1, dots, P_R$, we have $2^(kappa'(H)) = w_R (H) <= W_R$. Taking base-$2$ logarithms and adding at most $2$ for the final remainder parts gives
$ kappa(H) <= log_2 M + (4 / (ln 2)) alpha_r t^(1 - 1\/r) + 2 <= r log_2 ((e N) / r) + 1 + c_r t^(1 - 1\/r), $
with $c_r = O(alpha_r) = O(r^2 (log r) log(r t^(1\/r)))$. Since every hyperplane avoiding $P$ has the same cut behavior on $P$ as its representative in $cal(H)$, the bound holds for all hyperplanes in $RR^r$. #h(1fr) $square$

*Proof of Theorem 5.* Let $N = 2^(n\/2)$ and $f(x_1, x_2) = G_(x_2) (h_1 (x_1, x_2), dots, h_S (x_1, x_2))$.

_Case $r = 1$._ Sort $P = {p(x_1) : x_1 in {0,1}^(n\/2)} subset.eq RR$ and partition it into $t = ceil(S \/ gamma)$ contiguous intervals $P_1, dots, P_t$ of size $<= ceil(N\/t)$. Each threshold $h_j (dot, x_2)$ cuts at most $1$ interval, so at most $S$ intervals are cut by any $h_j$. Defining $tilde(f)(x_1, x_2)$ to equal the constant value of $f(dot, x_2)$ on each uncut interval (and $0$ on cut intervals), we have $Pr[f != tilde(f)] <= S ceil(N\/t) \/ N <= gamma + S \/ N$. By Lindsey's lemma for the $N times N$ Hadamard matrix $(-1)^(IP_2 (x_1, x_2))$ (spectral norm $sqrt(N)$) and Cauchy–Schwarz,
$ abs(bb(E)_(x_1, x_2) [(-1)^(IP_2 (x_1, x_2) xor tilde(f)(x_1, x_2))]) <= 1 / N^2 sum_(i=1)^t sqrt(N) sqrt(|P_i|) sqrt(N) <= sqrt(t / N). $
Since $log_2 S + 3 log_2 (1\/gamma) <= n\/2 - C$, we have $t \/ N <= 2 S \/ (gamma N) <= O(gamma^2)$, so $|Pr[f = IP_2] - 1\/2| <= O(gamma)$.

_Case $r >= 2$._ Apply Theorem 15 to $P = {p(x_1) : x_1 in {0,1}^(n\/2)} subset.eq RR^r$ with parameter
$ t = max(ceil(((2 S c_r) / gamma)^r), ceil((2 S (r log_2 ((e N) \/ r) + 1)) / gamma)), $
where $c_r = C_0 r^2 (log_2 r) log_2 (r t^(1\/r) + 2)$ (choosing $t$ as the least integer satisfying both lower bounds; we verify below that $t <= N$). We obtain a partition ${0,1}^(n\/2) = P_1 union.sq dots union.sq P_m$ with $m <= 2t$ and $|P_i| <= ceil(N\/t)$ such that every hyperplane cuts at most $kappa <= r log_2 ((e N)\/r) + 1 + c_r t^(1 - 1\/r)$ parts.

For every fixed $x_2 in {0,1}^(n\/2)$, at most $S dot kappa$ parts $P_i$ are cut by any of $h_1 (dot, x_2), dots, h_S (dot, x_2)$. On every uncut part $P_i$, all $S$ halfspaces—and hence $f(x_1, x_2)$—are constant in $x_1$, equal to some bit $c_i (x_2)$. Define $tilde(f)(x_1, x_2) = c_i (x_2)$ on uncut parts and $0$ on cut parts. Then
$ Pr_(x_1, x_2) [f(x_1, x_2) != tilde(f)(x_1, x_2)] <= (S dot kappa dot ceil(N\/t)) / N <= (2 S dot kappa) / t <= (2 S (r log_2 ((e N)\/r) + 1)) / t + (2 S c_r) / t^(1\/r) <= 2 gamma. $
By Lindsey's lemma and Cauchy–Schwarz,
$ abs(Pr_(x_1, x_2) [tilde(f) = IP_2] - 1/2) <= 1 / (2 N^2) sum_(i=1)^m N sqrt(|P_i|) <= 1 / 2 sqrt(m / N) <= sqrt(t / (2 N)). $
It remains to verify that $t <= gamma^2 N$ (which also ensures $t <= N$). Let $A = r (log_2 S + log_2 (1\/gamma) + 2 log_2 r + C log log n)$, so $A <= n\/4$ for $r >= 3$ and $A <= n\/5$ for $r = 2$ (and in particular $r <= n$).
- On the second branch of $t$, $log_2 t <= log_2 S + log_2 (1\/gamma) + log_2 (r n) + O(1)$. Since $r >= 2$, we have $log_2 S + 3 log_2 (1\/gamma) <= frac(3, 2) A <= frac(3, 8) n$, while $log_2 (r n) + O(1) <= 2 log_2 n + O(1) < n\/8$ for large $n$, giving $log_2 t + 2 log_2 (1\/gamma) <= n\/2$.
- On the first branch of $t$, $log_2 t <= r (log_2 S + log_2 (1\/gamma) + log_2 c_r + 2)$. Writing $log_2 (r t^(1\/r) + 2) <= (log_2 r + 1) + (frac(1, r) log_2 t + 1)$ and using $log_2 (a + b) <= log_2 a + log_2 b + 1$ for $a, b >= 1$ together with the elementary inequality $log_2 u <= frac(1, 10) u + 3$ (valid for all $u >= 1$, as $frac(1, 10) u + 3 - log_2 u$ attains its minimum $frac(1, ln 2) + 3 - log_2 (10 \/ ln 2) > 0.59$ at $u = 10 \/ ln 2$), we obtain
$ log_2 log_2 (r t^(1\/r) + 2) <= log_2 (log_2 r + 1) + frac(1, 10 r) log_2 t + 5. $
Substituting into $log_2 c_r <= 2 log_2 r + log_2 log_2 r + log_2 log_2 (r t^(1\/r) + 2) + O(1)$ and moving $frac(1, 10) log_2 t$ to the left-hand side yields
$ frac(9, 10) log_2 t <= r (log_2 S + log_2 (1\/gamma) + 2 log_2 r + 2 log_2 log_2 (r + 2) + O(1)) <= A, $
for a sufficiently large universal constant $C > 0$, whence $log_2 t <= frac(10, 9) A$. For $r >= 3$, $2 log_2 (1\/gamma) <= frac(2, 3) A$, so $log_2 t + 2 log_2 (1\/gamma) <= (frac(10, 9) + frac(2, 3)) A = frac(16, 9) A <= frac(4, 9) n < n\/2$. For $r = 2$, $2 log_2 (1\/gamma) <= A$, so $log_2 t + 2 log_2 (1\/gamma) <= frac(19, 9) A <= frac(19, 45) n < n\/2$.

In all cases $log_2 t <= n\/2 - 2 log_2 (1\/gamma)$, so $sqrt(t \/ (2 N)) <= gamma$, and therefore
$ abs(Pr_(x_1, x_2) [f(x_1, x_2) = IP_2 (x_1, x_2)] - 1/2) <= 2 gamma + gamma = 3 gamma. $
This completes the proof. #h(1fr) $square$

*Corollary 5.1 (Unconditional Multi-Scale Full-Global-Rank $NQP$ Separation).* _For every constant $d_0 >= 1$ and $a, b >= 1$, there is a language $L in NQP$ that cannot be $(1\/2 + 2^(-log^a n))$-approximated on almost all input lengths by_
$ cal(C)_(d_0, a, b) := ACC^0_(d_0)[2^(log^a n)] compose Circuit[2^(log^a n)] compose THR^(("per-scale rank " R_0 <= log^b n, quad K <= 2^(log^a n) " scales")), $
_where bottom-$THR$ weights have bit-length at most $2^(polylog n)$ and each scale has projection-closed global real rank at most $R_0$._

*Proof sketch.* On $ell = log^c n$ input bits (choosing $c > 4((c_0 d_1 + 3) a + 2 b)$, where $d_1 = O(d_0)$ and $c_0$ are the Beigel–Tarui depth/exponent constants), split the inputs evenly into $x = (x_1, x_2) in {0,1}^(ell\/2) times {0,1}^(ell\/2)$. For each of the $K <= 2^(log^a n)$ scales of real rank $R_0 <= log^b n$, apply Theorem 15’s exact-constant Matoušek partition to $P = {p(x_1)} subset.eq RR^(R_0)$, derandomized deterministically via Chazelle–Matoušek \[22\] deterministic $epsilon$-nets for range spaces of VC-dimension $O(R_0^2 log R_0)$, and evaluate all remaining cut parts via a 1D sweep-line verifier on each bottom-$THR$ gate. Combine the resulting low-fan-in part indicators with an Ajtai approximate counter, the Beigel–Tarui $SYM compose AND$ transformation on the $ACC^0_(d_0)[2^(log^a n)] compose Circuit[2^(log^a n)]$ top subcircuit, and Coppersmith's fast rectangular matrix multiplication \[17\] to obtain a deterministic $gamma$-$CAPP$ algorithm ($gamma = 2^(-ell^(a\/c))$) running in time $2^(ell - Omega(ell^(a\/c)))$. Plugging this non-trivial deterministic $CAPP$ algorithm into the derandomization-to-lower-bounds pipeline of Murray–Williams \[23\] (worst-case), Chen–Ren \[24\] (strong average-case), and Chen–Lyu–Williams \[16\] (almost-everywhere average-case) yields worst-case, strong average-case, and almost-everywhere average-case $NQP$ separations against $cal(C)_(d_0, a, b)$. Two scope remarks are in order: (i) the single-scale case $K = 1$ is already ruled out by $IP_2 in NC^1$ via Theorem 5, whereas $cal(C)_(d_0, a, b)$ has full global rank $n$ and contains $IP_2$ (using $K = n\/2$ rank-$1$ scales), strictly generalizing Williams \[25\], Murray–Williams \[23\], Chen–Ren \[24\], and Chen–Lyu–Williams \[16\]; and (ii) the $2^(polylog n)$ weight bit-length and projection-closed global-rank hypotheses are required by the Easy Witness Lemma \[23\] and the Ben-Sasson–Viola \[26\] projection-query PCP. #h(1fr) $square$

= Proof of Theorem 6 (100% deterministic $CAPP$ for depth-$d$ $TC^0_d$)

Let $C$ be a general unrestricted depth-$d$ $TC^0_d$ circuit on $n$ variables ($d >= 3$) with arbitrary real weights, skip connections permitted, and total incoming wires $W = sum_(ell=1)^d W_ell <= n^(1 + alpha_d (c_2) - epsilon)$ across all $d$ layers (merging parallel wires into each $THR$ gate by summing weights, and eliminating fan-in-$0$ constant gates).

*Restriction model and Hoeffding certificate.* Fix $p in (0, 1\/2]$ (rounding $p$ down to the nearest power of $2$, which changes $p$ by at most a factor of $2$) and $k = ceil(C_0 log_2 n)$ for a sufficiently large constant $C_0 >= 10$. Let $cal(D)_p$ be an explicit $k$-wise independent distribution over subsets $L subset.eq [m]$ ($m <= n$) with marginal $Pr[i in L] = p$ for every $i in [m]$; using standard $k$-wise independent polynomial hash families over $bb(F)_(2^r)$ ($r = ceil(log_2 (2 n))$), the sample space has size $R = |cal(D)_p| <= (2 n)^k = n^(O(log n)) = 2^(O(log^2 n))$ and is deterministically enumerable in time $n^(O(log n))$. Given $L ~ cal(D)_p$, draw an independent *truly uniform* assignment $pi in {0,1}^([m] backslash L)$.

For any $THR$ gate $g(x) = [sum_(i=1)^d w_i x_i >= theta]$ of fan-in $d <= n$ with nonzero real weights $w_1, dots, w_d in RR backslash {0}$, rewrite $x_i = (1 + y_i)\/2$ with $y_i in {-1, +1\}$ so that $g|_(L, pi) (y_L) = [sum_(i in L inter supp(g)) w_i y_i >= t_"eff" (g; L, pi)]$, where
$ t_"eff" (g; L, pi) := (2 theta - sum_(i=1)^d w_i) - sum_(i in supp(g) backslash L) w_i y_i. $
Let $N_g = |L inter supp(g)|$ and set $K = sqrt(2 ln(2 n^c))$ with $c = 4$. Define the _Hoeffding-certificate failure event_ $E_g$ as follows:
- If $N_g = 0$: $g|_(L, pi)$ is constant ($0$ error), and $E_g$ does not occur.
- If $N_g = 1$ (say $L inter supp(g) = {i^*}$): check explicitly and exactly whether $|t_"eff" (g; L, pi)| > |w_(i^*)|$. If so, $g|_(L, pi)$ is constant with *zero error* and $E_g$ does not occur; otherwise $E_g$ occurs (and $g|_(L, pi)$ reduces with zero error to a single literal $x_(i^*)$ or $not x_(i^*)$, or is constant in the boundary equality case).
- If $N_g >= 2$: let $E_g$ be the event $|t_"eff" (g; L, pi)| <= K sqrt(sum_(i in L inter supp(g)) w_i^2)$. Whenever $not E_g$ holds, Hoeffding's inequality for uniform $y_L in {-1, +1}^L$ yields
$ Pr_(y_L) [g|_(L, pi) (y_L) != [t_"eff" (g; L, pi) <= 0]] <= 2 exp(- t_"eff"^2 / (2 sum_(i in L inter supp(g)) w_i^2)) <= 2 e^(-K^2 \/ 2) = n^(-c). $

We first establish two self-contained probabilistic lemmas for $L ~ cal(D)_p$ and truly uniform $pi$.

*Lemma 16 ($O(log n)$-wise independent LTF Hoeffding-certificate Restriction Lemma).* _For every $THR$ gate $g$ of fan-in $d <= n$ with arbitrary real weights, every $p in (0, 1\/2]$, and $L ~ cal(D)_p$ ($k = ceil(C_0 log_2 n)$) with independent uniform $pi$,_
$ Pr_(L, pi) [E_g] <= O(K k sqrt(p)) + n^(-Omega(C_0)) = tilde(O)(sqrt(p)). $

*Proof.* Assume $p <= 1\/(4 k)$ (otherwise $Pr[E_g] <= 1 < 2 sqrt(k p)$ holds trivially). Relabel $supp(g) = [d]$ so that $|w_1| >= |w_2| >= dots >= |w_d| > 0$. Note first a 3-line $k$-wise independent moment bound: for any weights $a_1, dots, a_m in [0, 1]$ with $mu = sum_(i=1)^m a_i p$, letting $I_i = bold(1)[i in L]$ and $X = sum_(i=1)^m a_i I_i$, $k$-wise independence makes $bb(E)[X^k]$ identical to that of fully independent $tilde(I)_i ~ sans("Bernoulli")(p)$; since $a_i^r <= a_i$ for $r >= 1$, expanding in Stirling numbers of the second kind $S(k, j)$ (with Bell number $B_k = sum_(j=1)^k S(k, j) <= k^k$) gives
$ bb(E)[X^k] <= sum_(j=1)^k S(k, j) mu^j <= (k max(1, mu))^k, quad Pr[X >= 2 k max(1, mu)] <= 2^(-k). $

Define the _critical index_ $r^* in {0, 1, dots, d}$ as the smallest $r >= 0$ satisfying $w_(r+1)^2 <= p sum_(i=r+1)^d w_i^2$ (or $r^* = d$ if none exists), and split $[d]$ into $H = {1, dots, r^*}$ and $R = {r^* + 1, dots, d}$.

_Case 1: $L inter H = emptyset$ (so $L subset.eq R$)._ If $R = emptyset$, then $N_g = 0$ and $E_g$ cannot occur. Otherwise let $sigma_R^2 = sum_(i in R) w_i^2$. By definition of $r^*$, $a_i := w_i^2 \/ (p sigma_R^2) in [0, 1]$ for all $i in R$, with $sum_(i in R) a_i p = 1$. By the $k$-th moment bound above, $Z := sum_(i in L) w_i^2 = (p sigma_R^2) sum_(i in R) a_i I_i$ satisfies $Pr[Z > 2 k p sigma_R^2] <= 2^(-k)$. Whenever $Z <= 2 k p sigma_R^2 <= frac(1, 2) sigma_R^2$, we have $sigma_(R backslash L)^2 = sigma_R^2 - Z >= frac(1, 2) sigma_R^2$ and $max_(i in R backslash L) |w_i| <= sqrt(2 p) sigma_(R backslash L)$. Conditioning on $L$ and $y_H$, the truly uniform Rademacher sum $sum_(i in R backslash L) w_i y_i$ has Lyapunov ratio $sum_(i in R backslash L) |w_i|^3 \/ sigma_(R backslash L)^3 <= sqrt(2 p)$, while the target interval has width at most $2 K sqrt(Z) <= 4 K sqrt(k p) sigma_(R backslash L)$. By the Berry–Esseen theorem,
$ Pr_(pi) [E_g | L, y_H] <= (4 K sqrt(k p)) / sqrt(2 pi) + 2 C_("BE") sqrt(2 p) = O(K sqrt(k p)), $
so $Pr[E_g and (L inter H = emptyset)] <= 2^(-k) + O(K sqrt(k p))$.

_Case 2: $L inter H != emptyset$._ Let $r = min(L inter H) in {1, dots, r^*}$, and set $R_0 = ceil(4 k \/ p) + 1$.
- _Tail $r > R_0$:_ Conditioned on $r in L$, the indicators $I_1, dots, I_(r-1)$ are $(k-1)$-wise independent with marginal $p$ and $mu = (r - 1) p >= 4 k >= 8 t$, where $t = floor((k - 1)\/2)$. Letting $S = sum_(i=1)^(r-1) I_i$, $(k-1)$-wise independence equates $bb(E)[(S - mu)^(2t)]$ with the $(2t)$-th central moment of $tilde(S) ~ sans("Bin")(r - 1, p)$. Integrating Bernstein's tail $Pr[|tilde(S) - mu| >= u] <= 2 exp(-u^2 \/ (2(mu + u\/3)))$ over $u <= 3 mu$ and $u > 3 mu$ yields $bb(E)[(tilde(S) - mu)^(2t)] <= 2 (4 t mu)^t + 2 (4 t)^(2t)$, hence
$ Pr[S = 0 | r in L] <= (bb(E)[(S - mu)^(2t)]) / mu^(2t) <= 2 ((4 t) / mu)^t + 2 ((4 t) / mu)^(2t) <= 4 dot 2^(-t) = n^(-Omega(C_0)). $
Summing over $r in (R_0, r^*]$ contributes at most $d dot n^(-Omega(C_0)) = n^(-Omega(C_0))$.
- _Head $1 <= r <= min(r^*, R_0)$:_ Since $r <= r^*$, we have $w_r^2 > p sum_(i=r)^d w_i^2$, so $sum_(i=r+1)^d (w_i^2 \/ w_r^2) p < 1$ with $w_i^2 \/ w_r^2 in [0, 1]$ for all $i > r$. Conditioned on $r in L$, the remaining indicators $(I_i)_(i > r)$ are $(k-1)$-wise independent, so the $(k-1)$-th moment bound gives $Pr[sum_(i in L, i > r) w_i^2 > 2(k-1) w_r^2 | r in L] <= 2^(-(k-1))$. On the complementary event, $sum_(i in L) w_i^2 <= 2 k w_r^2$, so the target interval has width at most $2 K sqrt(2 k) |w_r|$ (which also dominates the $N_g = 1$ width $2 |w_r|$). Because $r = min(L inter H)$, all $r - 1$ variables $y_1, dots, y_(r-1)$ are fixed, truly uniform, and satisfy $|w_i| >= |w_r|$. Conditioning on $L$ and $(y_i)_(i > r, i in.not L)$, cover the target interval by at most $ceil(2 K sqrt(2 k))$ subintervals of width $< 2 |w_r|$; on each subinterval the preimage in ${-1, +1}^(r-1)$ is an antichain (after sign-flipping so $w_i > 0$), so by Erdős–Littlewood–Offord (Sperner's theorem) $Pr_(pi) [E_g | L] <= ceil(2 K sqrt(2 k)) \/ sqrt(r)$. Summing over $1 <= r <= R_0$:
$ sum_(r=1)^(R_0) Pr[r in L] dot (2^(-(k-1)) + (ceil(2 K sqrt(2 k))) / sqrt(r)) <= R_0 p dot 2^(-(k-1)) + O(K sqrt(k)) dot 2 p sqrt(R_0) = O(K k sqrt(p)) + n^(-Omega(C_0)). $

Combining Cases 1 and 2 gives $Pr_(L, pi) [E_g] <= O(K k sqrt(p)) + n^(-Omega(C_0)) = tilde(O)(sqrt(p))$. #h(1fr) $square$

*Lemma 17 (Self-contained 6-line Erdős–Littlewood–Offord Variable-Deletion Lemma).* _Under the hypotheses of Lemma 16, for every $THR$ gate $g$ of fan-in $d <= n$,_
$ bb(E)_(L, pi) [N_g bold(1)[E_g and N_g >= 2]] <= O(K k^(3\/2) d p^(3\/2)) + d n^(-Omega(C_0)) = tilde(O)(d p^(3\/2)). $

*Proof.* We analyze the three fan-in regimes directly:
1. _Small fan-in ($d <= 1\/sqrt(p)$):_ Dropping $E_g$ and using only $2$-wise independence of $L$,
$ bb(E)[N_g bold(1)[E_g and N_g >= 2]] <= sum_(i=1)^d sum_(j != i) Pr[i, j in L] = d(d - 1) p^2 <= d^2 p^2 <= d p^(3\/2). $
2. _Medium fan-in ($1\/sqrt(p) < d < 1\/p$):_ Since $mu = d p < 1$, the $k$-th moment bound of Lemma 16 gives $Pr[N_g > 2 k] <= 2^(-k)$. Relabel $supp(g) = [d]$ so $|w_1| >= dots >= |w_d| > 0$, and let $r = min(L inter [d])$. Whenever $2 <= N_g <= 2 k$, we have $sum_(i in L inter [d]) w_i^2 <= 2 k w_r^2$, all $r - 1$ fixed variables $y_1, dots, y_(r-1)$ satisfy $|w_i| >= |w_r|$, and Erdős–Littlewood–Offord gives $Pr_(pi) [E_g | L] <= ceil(2 K sqrt(2 k)) \/ sqrt(r)$. Meanwhile, $2$-wise independence yields $Pr_L [r = min(L inter [d]) and N_g >= 2] <= sum_(j=r+1)^d Pr[r, j in L] <= d p^2$. Summing over $r = 1, dots, d$ and using $sqrt(d) < 1\/sqrt(p)$ gives
$ bb(E)[N_g bold(1)[E_g and N_g >= 2]] &<= d dot 2^(-k) + 2 k sum_(r=1)^d d p^2 dot (ceil(2 K sqrt(2 k))) / sqrt(r) \
&<= d dot 2^(-k) + O(K k^(3\/2)) d^(3\/2) p^2 <= d dot 2^(-k) + O(K k^(3\/2) d p^(3\/2)). $
3. _Large fan-in ($d >= 1\/p$):_ Since $mu = d p >= 1$, the $k$-th moment bound gives $Pr[N_g > 2 k d p] <= 2^(-k)$, so by Lemma 16,
$ bb(E)[N_g bold(1)[E_g and N_g >= 2]] <= 2 k d p dot Pr[E_g] + d dot 2^(-k) <= O(K k^2 d p^(3\/2)) + d n^(-Omega(C_0)). $
In all three regimes the expectation is bounded by $tilde(O)(d p^(3\/2))$. #h(1fr) $square$

Next we solve the stage-by-stage exponent recurrence exactly in terms of the Pell and half Pell–Lucas numbers.

*Lemma 18 (Exact Pell / Pell–Lucas recurrence and strict positivity of $1 - S_(d-2)$).* _Let $P_k$ ($P_0 = 0, P_1 = 1, P_k = 2 P_(k-1) + P_(k-2)$) and $H_k$ ($H_0 = 1, H_1 = 3, H_k = 2 H_(k-1) + H_(k-2)$). For any $tilde(alpha) > 0$, define $q_1 = 2 tilde(alpha)$, $S_1 = q_1$, and for $j >= 2$,_
$ q_j = 2 tilde(alpha) + 2 S_(j-1) - q_(j-1), quad S_j = S_(j-1) + q_j. $
_Then for every $j >= 1$: (i) $H_j = P_j + P_(j+1) = 3 P_j + P_(j-1)$; (ii) $q_j = 2 P_j tilde(alpha)$ and $S_j = (H_j - 1) tilde(alpha)$; (iii) for any $d >= 3$ and $c_2 > 1$, the unique solution $tilde(alpha) = alpha_d (c_2)$ to $1 - (P_(d-2) - 1) tilde(alpha) = c_2 (1 - (H_(d-2) - 1) tilde(alpha))$ is_
$ alpha_d (c_2) = (c_2 - 1) / (c_2 (H_(d-2) - 1) - P_(d-2) + 1) = Theta((1 + sqrt(2))^(-d)), $
_and satisfies $1 - (H_(d-2) - 1) alpha_d (c_2) = P_(d-1) \/ (c_2 (H_(d-2) - 1) - P_(d-2) + 1) > 0$._

*Proof.* For (i), $P_0 + P_1 = 1 = H_0$ and $P_1 + P_2 = 3 = H_1$; since both sides satisfy $a_k = 2 a_(k-1) + a_(k-2)$, $H_j = P_j + P_(j+1)$ holds for all $j >= 0$, and substituting $P_(j+1) = 2 P_j + P_(j-1)$ gives $H_j = 3 P_j + P_(j-1)$ for $j >= 1$. For (ii), $q_1 = 2 P_1 tilde(alpha)$ and $S_1 = 2 tilde(alpha) = (H_1 - 1) tilde(alpha)$; inductively,
$ q_j = 2 tilde(alpha) + 2(H_(j-1) - 1) tilde(alpha) - 2 P_(j-1) tilde(alpha) = 2(H_(j-1) - P_(j-1)) tilde(alpha) = 2 P_j tilde(alpha), $
and $S_j = (H_(j-1) - 1 + 2 P_j) tilde(alpha) = (H_j - 1) tilde(alpha)$ since $H_j - H_(j-1) = P_(j+1) - P_(j-1) = 2 P_j$. For (iii), solving $1 - (P_(d-2) - 1) tilde(alpha) = c_2 (1 - (H_(d-2) - 1) tilde(alpha))$ immediately yields $alpha_d (c_2)$, and
$ 1 - (H_(d-2) - 1) alpha_d (c_2) &= (c_2 (H_(d-2) - 1) - P_(d-2) + 1 - (c_2 - 1)(H_(d-2) - 1)) / (c_2 (H_(d-2) - 1) - P_(d-2) + 1) \
&= (H_(d-2) - P_(d-2)) / (c_2 (H_(d-2) - 1) - P_(d-2) + 1) = P_(d-1) / (c_2 (H_(d-2) - 1) - P_(d-2) + 1) > 0, $
since $P_(d-1) >= 2$ and the denominator equals $(c_2 - 1)(H_(d-2) - 1) + P_(d-1) > 0$. Finally, Binet's formulas $P_k = ((1+sqrt(2))^k - (1-sqrt(2))^k) \/ (2 sqrt(2))$ and $H_k = ((1+sqrt(2))^(k+1) + (1-sqrt(2))^(k+1)) \/ 2$ give $alpha_d (c_2) = Theta((1 + sqrt(2))^(-d))$. #h(1fr) $square$

*Proof of Theorem 6.* Set $alpha = alpha_d (c_2) - epsilon$, $eta_0 = epsilon \/ 4$, $gamma_0 = epsilon \/ 16$, and $tilde(alpha) = alpha + eta_0 = alpha_d (c_2) - frac(3, 4) epsilon > 0$ (assuming $epsilon < alpha_d (c_2)$, else $W <= n$ and the circuit is already sublinear in wires; if $alpha <= 0$, any small $tilde(alpha) > 0$ suffices). Define $q_j = 2 P_j tilde(alpha)$, $p_j = n^(-q_j)$ (rounded down to a power of $2$), and $S_j = (H_j - 1) tilde(alpha)$ for $j = 1, dots, d - 2$. By Lemma 18(iii), since $tilde(alpha) < alpha_d (c_2)$, we have $1 - S_(d-2) > 1 - (H_(d-2) - 1) alpha_d (c_2) > 0$.

_Dynamic Variable-Deletion Collapse._ We recursively compute an approximation $tilde(mu)(C^((j-1)))$ to $Pr_(x in {0,1}^(m_(j-1))) [C^((j-1))(x) = 1]$ for $j = 1, dots, d - 2$, starting at $j = 1$ with $C^((0)) = C$ and $m_0 = n$. At stage $j$, we are given a depth-$(d - j + 1)$ circuit $C^((j-1))$ on $m_(j-1) = Theta(n^(1 - S_(j-1)))$ variables whose bottom layer (Layer $j$) has incoming wires $W_j^((j-1)) <= tilde(O)(n^(1 + alpha - P_(j-1) tilde(alpha) + gamma_0 bold(1)[j >= 2]))$ and higher layers have $W_ell^((j-1)) <= W <= n^(1 + alpha)$.

1. Deterministically enumerate all $L_j in cal(D)_(p_j)$ ($R_j = |cal(D)_(p_j)| <= n^(O(log n))$) and all truly uniform assignments $pi_j in {0,1}^([m_(j-1)] backslash L_j)$. Notice the exact identity
$ Pr_x [C^((j-1))(x) = 1] = bb(E)_(L_j ~ cal(D)_(p_j)) bb(E)_(pi_j in {0,1}^([m_(j-1)] backslash L_j)) [Pr_(y in {0,1}^(L_j)) [C^((j-1))|_(L_j, pi_j) (y) = 1]]. $
2. For each pair $(L_j, pi_j)$, inspect every bottom-layer gate $g$ of $C^((j-1))$:
   - If $N_g = 0$: fold the constant $g|_(L_j, pi_j)$ into all outgoing wires ($0$ error).
   - If $N_g = 1$ (live variable $i^*$): perform the *explicit exact constancy check* $|t_"eff" (g; L_j, pi_j)| > |w_(i^*) (g)|$. If true, fold the exact constant into all outgoing wires ($0$ error); otherwise replace $g$ by the exact literal $x_(i^*)$ or $not x_(i^*)$ in all outgoing wires ($0$ error), merging parallel wires into $THR$ gates by summing weights.
   - If $N_g >= 2$: test the Hoeffding certificate $|t_"eff" (g; L_j, pi_j)| > K sqrt(sum_(i in L_j inter supp(g)) w_i (g)^2)$ ($K = sqrt(2 ln(2 n^4))$). If it holds ($not E_g$), replace $g$ by the constant $[t_"eff" <= 0]$ (error $<= n^(-4)$ on uniform $y in {0,1}^(L_j)$). Otherwise ($E_g and N_g >= 2$), add all $N_g$ live variables of $g$ to the deleted set $B_j (L_j, pi_j) subset.eq L_j$.
3. Call $(L_j, pi_j)$ _good_ if: (a) $|L_j| in [frac(1, 2) p_j m_(j-1), 2 p_j m_(j-1)]$; (b) $|B_j (L_j, pi_j)| <= frac(1, 4) p_j m_(j-1)$; and (c) the number of surviving wires entering Layer $j + 1$ (from Layer-$j$ gates with $E_g$ and from surviving input skip wires) satisfies $W_(j+1)^((j)) <= n^(gamma_0) dot C_1 K k W_(j+1) sqrt(p_j)$. If $(L_j, pi_j)$ is not good, return $0$ for this branch without recursing.
4. For every good $(L_j, pi_j)$, deterministically brute-force over all truly uniform assignments $pi'_j in {0,1}^(B_j (L_j, pi_j))$. Under $pi'_j$, every gate $g$ with $E_g and N_g >= 2$ becomes a constant ($0$ error), and every surviving $N_g = 1$ literal either becomes constant (if in $B_j$) or remains a single input variable in $L_j backslash B_j$. Thus Layer $j$ is *completely eliminated*, producing a depth-$(d - j)$ circuit $C^((j))$ on $m_j = |L_j| - |B_j| in [frac(1, 4) p_j m_(j-1), 2 p_j m_(j-1)] = Theta(n^(1 - S_j))$ live variables with $W_(j+1)^((j)) <= tilde(O)(n^(1 + alpha - P_j tilde(alpha) + gamma_0))$ incoming wires to its bottom layer. Recurse on $C^((j))$ and average the returned values over all $pi'_j$, $pi_j$, and $L_j$.
5. _Base case ($j = d - 2$, depth-$2$ leaves):_ At each surviving leaf $ell$, $C^((d-2))$ is a depth-$2$ $THR compose THR$ circuit on $m_(d-2) (ell) = Theta(n^(1 - S_(d-2)))$ variables with a single output gate (Layer $d$) and bottom-layer (Layer $d - 1$) wire count
$ W_(d-1)^((d-2)) <= tilde(O)(n^(1 + alpha - P_(d-2) tilde(alpha) + gamma_0)) = tilde(O)(n^(1 - (P_(d-2) - 1) tilde(alpha) - eta_0 + gamma_0)). $
Since fan-in-$0$ constant gates are eliminated and parallel wires into the single Layer-$d$ output gate merge by summing weights, the residual depth-$2$ circuit has at most $W_(d-1)^((d-2)) + 1$ gates and at most $2 W_(d-1)^((d-2)) + m_(d-2)$ wires. By Lemma 18(iii) and $tilde(alpha) = alpha_d (c_2) - frac(3, 4) epsilon$,
$ c_2 (1 - S_(d-2)) - (1 - (P_(d-2) - 1) tilde(alpha)) = (c_2 (H_(d-2) - 1) - P_(d-2) + 1) dot frac(3, 4) epsilon > 0, $
so for a small constant $epsilon' > 0$ and all sufficiently large $n$, both the gate count and wire count of $C^((d-2))$ are at most $m_(d-2) (ell)^(c_2 - epsilon')$. Invoke the deterministic depth-$2$ $CAPP$ algorithm on $C^((d-2))$ in time $2^(m_(d-2) (ell) - Omega(m_(d-2) (ell)^(delta_2)))$ with additive error $1\/poly(m_(d-2) (ell)) = 1\/poly(n)$.

_Exact $|B_j|$ leaf-count cancellation and running time._ At stage $j$, for each fixed $L_j in cal(D)_(p_j)$ and each good $(L_j, pi_j)$, we branch over $2^(m_(j-1) - |L_j|)$ choices of $pi_j$ and $2^(|B_j|)$ choices of $pi'_j$, yielding child nodes with $m_j = |L_j| - |B_j|$ variables. Crucially, the number of branches per child variable count cancels $|B_j|$ *exactly*:
$ 2^(m_(j-1) - |L_j|) dot 2^(|B_j|) = 2^(m_(j-1) - (|L_j| - |B_j|)) = 2^(m_(j-1) - m_j). $
Equivalently, for any fixed tuple $(L_1, dots, L_(d-2)) in cal(D)_(p_1) times dots times cal(D)_(p_(d-2))$, the surviving depth-$(d-2)$ leaves $ell in cal(L)$ correspond to pairwise disjoint subcubes of ${0,1}^n$ of dimension $m_(d-2) (ell)$, so
$ sum_(ell in cal(L)) 2^(m_(d-2) (ell)) <= 2^n. $
Since every leaf satisfies $m_(d-2) (ell) = Theta(n^(1 - S_(d-2)))$, the total deterministic running time over all $product_(j=1)^(d-2) R_j <= n^(O(d log n)) = 2^(O(d log^2 n))$ choices of $(L_1, dots, L_(d-2))$ is at most
$ 2^(O(d log^2 n)) dot sum_(ell in cal(L)) 2^(m_(d-2) (ell) - Omega(n^((1 - S_(d-2)) delta_2))) <= 2^(O(d log^2 n)) dot 2^(n - Omega(n^((1 - S_(d-2)) delta_2))) = 2^(n - Omega(n^(delta_d))), $
where $delta_d = (1 - S_(d-2)) delta_2 > 0$.

_Error analysis._ At each stage $j in {1, dots, d - 2}$:
- Condition (a) fails with probability at most $2^(-k) <= n^(-C_0)$ by the $k$-wise independent Chernoff bound.
- For condition (b), Lemma 17 and Lemma 18(i) ($3 P_j + P_(j-1) = H_j$) give
$ bb(E)[|B_j|] <= tilde(O)(W_j^((j-1)) p_j^(3\/2)) <= tilde(O)(n^(1 + alpha - (P_(j-1) + 3 P_j) tilde(alpha) + gamma_0)) = tilde(O)(n^(1 - S_j - eta_0 + gamma_0)) = tilde(O)(n^(1 - S_j - 3 epsilon \/ 16)). $
By Markov's inequality, $Pr[|B_j| > frac(1, 4) p_j m_(j-1)] <= tilde(O)(n^(-3 epsilon \/ 16)) <= n^(-epsilon \/ 8)$ for large $n$.
- For condition (c), every Layer-$j$ gate $g$ becomes non-constant (including the exact $N_g = 1$ test) with probability $Pr[E_g] <= O(K k sqrt(p_j)) + n^(-Omega(C_0))$ by Lemma 16, while each input skip wire survives with probability $p_j <= sqrt(p_j)$; thus $bb(E)[W_(j+1)^((j))] <= C_1 K k W_(j+1) sqrt(p_j)$, and Markov's inequality bounds the failure probability of (c) by $n^(-gamma_0) = n^(-epsilon \/ 16)$.
- For good pairs $(L_j, pi_j)$, the exact $N_g = 0$ and $N_g = 1$ checks incur $0$ error, while the at most $W <= n^2$ Hoeffding certificates ($N_g >= 2$, $not E_g$) incur total average error at most $W dot n^(-4) <= n^(-2)$ over uniform $y in {0,1}^(L_j)$ (hence also averaged over $pi'_j$ and $y' in {0,1}^(L_j backslash B_j)$).

Summing across all $d - 2$ stages and the $1\/poly(n)$ base-case error at the leaves yields total additive error $O(d n^(-epsilon \/ 16)) + 1\/poly(n) = 1\/poly(n)$. This proves Theorem 6. #h(1fr) $square$

*Proof of Corollary 6.1.* Evaluating $P_1, P_2, P_3, P_4 = 1, 2, 5, 12$ and $H_1, H_2, H_3, H_4 = 3, 7, 17, 41$ in $alpha_d (c_2) = (c_2 - 1) \/ (c_2 (H_(d-2) - 1) - P_(d-2) + 1)$ gives:
- For $c_2 = 2$ (Tamaki's deterministic $\#sans("SAT")$ algorithm \[20\], which handles $m^(2 - epsilon')$ gates in time $2^(m - Omega(m^(delta_2)))$): $alpha_3 (2) = 1\/4$, $alpha_4 (2) = 1\/11$, $alpha_5 (2) = 1\/28$, $alpha_6 (2) = 1\/69$, yielding $n^(5\/4 - epsilon)$, $n^(12\/11 - epsilon)$, $n^(29\/28 - epsilon)$, $n^(70\/69 - epsilon)$.
- For $c_2 = 5\/2$ (Chen–Tal–Wang \[7\]): $alpha_3 (5\/2) = 3\/10$, $alpha_4 (5\/2) = 3\/28$, $alpha_5 (5\/2) = 1\/24$, yielding $n^(13\/10 - epsilon)$, $n^(31\/28 - epsilon)$, $n^(25\/24 - epsilon)$.
- For $c_2 = 3$ (Dev Nag \[8\]): $alpha_3 (3) = 1\/3$, $alpha_4 (3) = 2\/17$, $alpha_5 (3) = 1\/22$, yielding $n^(4\/3 - epsilon)$, $n^(19\/17 - epsilon)$, $n^(23\/22 - epsilon)$. #h(1fr) $square$

= Proof of Theorem 7 (Average-case $Pclass$ wire lower bounds for $THR^d$)

We now adapt the variable-deletion collapse of Section 8 from $O(log n)$-wise independent restrictions (Lemma 17) to fully independent and 1-per-block random restrictions, sharpening the $tilde(O)(d_g p^(3\/2))$ expectation to the exact bound $O(d_g p^(3\/2) sqrt(log(1\/delta)))$ with zero extraneous logarithmic factors.

For any LTF $g : {plus.minus 1}^(d_g) -> {plus.minus 1}$ of fan-in $d_g$, any random restriction $rho$ (keeping a random live subset $U subset.eq [d_g]$ and fixing $[d_g] backslash U$ to independent uniform bits $rho^("fixed") in {plus.minus 1}^([d_g] backslash U)$), and any $delta in (0, 1\/4]$, let $N_g = |U inter supp(g)|$ and let $E_g (delta)$ be the event that $g|_rho$ is *not* $delta$-close to a constant on uniform $x_U in {plus.minus 1}^U$, i.e., $min_(b in {plus.minus 1}) Pr_(x_U) [g|_rho (x_U) != b] > delta$.

*Lemma 19 (Exact Variable-Deletion Lemma: fully independent and 1-per-block).* _Let $g : {plus.minus 1}^(d_g) -> {plus.minus 1}$ be an arbitrary real-weight LTF of fan-in $d_g >= 1$, and let $delta in (0, 1\/4]$._
1. _If $rho$ is a fully independent $p$-random restriction ($p in (0, 1\/2]$), then_
$ bb(E)_rho [N_g dot bold(1)[E_g (delta) and N_g >= 2]] <= O(d_g p^(3\/2) sqrt(log(1\/delta))). $
2. _If the variables are partitioned into disjoint blocks $J_1, dots, J_r$ each of exact size $m >= 2$ (with $q := 1\/m$), and $pi$ is a 1-per-block random restriction (picking one uniform surviving variable $u_j in J_j$ independently per block and fixing all other variables independently and uniformly in ${plus.minus 1}$), then_
$ bb(E)_pi [N_g dot bold(1)[E_g (delta) and N_g >= 2]] <= O(d_g q^(3\/2) sqrt(log(1\/delta))), $
_and in particular $Pr_pi [E_g (delta) and N_g >= 2] <= O(d_g q^(3\/2) sqrt(log(1\/delta)))$._

*Proof.* By linearity of expectation over $i in [d_g]$,
$ bb(E)_rho [N_g dot bold(1)[E_g (delta) and N_g >= 2]] = sum_(i=1)^(d_g) Pr_rho [i in U and E_g (delta) and N_(g, -i) >= 1], $
where $N_(g, -i) := |(U backslash {i}) inter supp(g)|$. Fix any coordinate $i in [d_g]$, let $g_i^+ := g|_(x_i = +1)$ and $g_i^- := g|_(x_i = -1)$ (both LTFs on $[d_g] backslash {i}$), and condition on $i in U$ (which occurs with probability $p$ in Part 1 and $q = 1\/m$ in Part 2). Observe that if both $g_i^+ |_(rho_(-i))$ and $g_i^- |_(rho_(-i))$ were $delta$-close to the *same* constant $b in {plus.minus 1}$ on $x_(U backslash {i})$, then $g|_rho$ would be $delta$-close to $b$ on $x_U$, contradicting $E_g (delta)$. Therefore, whenever $i in U$ and $E_g (delta)$ hold, at least one of the following two cases occurs:

- _Case A ($E_(g_i^+)(delta) or E_(g_i^-)(delta)$):_ At least one of $g_i^+ |_(rho_(-i))$ or $g_i^- |_(rho_(-i))$ is not $delta$-close to any constant. In Part 1, $rho_(-i)$ is a fully independent $p$-random restriction on $[d_g] backslash {i}$, so by the Kane–Williams / Chen–Santhanam–Srinivasan LTF restriction lemma \[4, 2\], $Pr_(rho_(-i)) [E_(g_i^+)(delta) or E_(g_i^-)(delta) | i in U] <= O(sqrt(p log(1\/delta)))$. Summing $p dot O(sqrt(p log(1\/delta)))$ over $i in [d_g]$ contributes $O(d_g p^(3\/2) sqrt(log(1\/delta)))$. In Part 2, conditioning on $i in U$ (say $i in J_a$) fixes all variables in $J_a backslash {i}$ independently and uniformly while leaving a 1-per-block restriction on the remaining $r - 1$ blocks of exact size $m$; applying the Kane–Williams 1-per-block LTF restriction lemma \[4\] for each fixing of $J_a backslash {i}$ gives $Pr_(pi_(-i)) [E_(g_i^+)(delta) or E_(g_i^-)(delta) | i in U] <= O(sqrt(q log(1\/delta)))$, contributing $O(d_g q^(3\/2) sqrt(log(1\/delta)))$.

- _Case B (opposite constants):_ Let $F_i$ be the event (depending only on $rho_(-i)$) that $g_i^+ |_(rho_(-i))$ and $g_i^- |_(rho_(-i))$ are $delta$-close to *opposite* constants. For every $rho_(-i) in F_i$ and independent uniform $x_(U backslash {i})$, a union bound gives $Pr_(x_(U backslash {i})) [g_i^+ |_(rho_(-i)) (x_(U backslash {i})) != g_i^- |_(rho_(-i)) (x_(U backslash {i}))] >= 1 - 2 delta$. Crucially, for *every* fixed live set $U_(-i) = U backslash {i}$ (whether in Part 1 or Part 2), the combined assignment $z_(-i) := (rho_(-i)^("fixed"), x_(U_(-i)))$ is *pointwise exact uniform* on ${plus.minus 1}^([d_g] backslash {i})$. Hence, conditioned on any fixed $U_(-i)$ with $|U_(-i) inter supp(g)| >= 1$,
$ Inf_i (g) = Pr_(z_(-i)) [g_i^+ (z_(-i)) != g_i^- (z_(-i))] >= (1 - 2 delta) dot Pr_(rho_(-i)^("fixed")) [F_i | U_(-i)]. $
Averaging over $U_(-i)$ weighted by $bold(1)[N_(g, -i) >= 1]$ yields
$ Pr_(rho_(-i)) [F_i and N_(g, -i) >= 1 | i in U] <= (Inf_i (g)) / (1 - 2 delta) dot Pr[N_(g, -i) >= 1 | i in U]. $
In both Part 1 and Part 2, $Pr[N_(g, -i) >= 1 | i in U] <= min(1, d_g p) <= sqrt(d_g p)$ (with $q$ in place of $p$ in Part 2). Since every LTF is unate, its total influence satisfies $I(g) = sum_(i=1)^(d_g) Inf_i (g) <= sqrt(d_g)$. Summing over $i in [d_g]$ (using $1 - 2 delta >= 1\/2$) contributes
$ sum_(i=1)^(d_g) p dot (Inf_i (g)) / (1 - 2 delta) dot sqrt(d_g p) <= 2 p dot I(g) dot sqrt(d_g p) <= 2 d_g p^(3\/2) $
(and $2 d_g q^(3\/2)$ in Part 2).

Combining Cases A and B establishes both parts (and $bold(1)[E_g (delta) and N_g >= 2] <= frac(1, 2) N_g bold(1)[E_g (delta) and N_g >= 2]$ gives the probability bound in Part 2). #h(1fr) $square$

*Proof of Theorem 7.* Let $n$ be a power of $2$ (for general $n$, restrict to the largest power of $2$ at most $n\/2$, changing constants by at most a factor of $2$), with $|x| = |y| = n\/2$, $r = log_2 (n\/2)$, and $x$ partitioned into $r$ disjoint blocks $I_1, dots, I_r$ of size $m_0 = n\/(2r)$. Recall $A(x, y) = y(xor.big_(i in I_1) x_i, dots, xor.big_(i in I_r) x_i)$, where $xor.big_(i in I_j) x_i = product_(i in I_j) x_i in {plus.minus 1}$. Let $C(x, y)$ be an unrestricted depth-$d$ $THR^d$ circuit ($d >= 3$) with $W$ total incoming wires across all $d$ layers satisfying $Pr_(x, y) [C(x, y) = A(x, y)] >= 1\/2 + epsilon$.

First note the trivial $y$-read lower bound: $C$ reads at most $W$ distinct bits of $y$, whereas for uniform $x in {plus.minus 1}^(n\/2)$ the block-parity index $u(x) = (xor.big_(i in I_1) x_i, dots, xor.big_(i in I_r) x_i)$ is uniform on ${plus.minus 1}^r$. Whenever $u(x)$ indexes a bit of $y$ not read by $C$, $A(x, y)$ is uniform and independent of $C(x, y)$, so $1\/2 + epsilon <= 1\/2 + W\/(n\/2)$, i.e., $W >= epsilon n \/ 2$. Hence we may assume $W <= n^2$ and $epsilon$ is large enough that our target lower bound $W_("max")(n, epsilon)$ exceeds $epsilon n \/ 2$ (in particular $epsilon >= n^(-1)$, so $log(n\/epsilon) = O(log n)$ and $epsilon^2 n >> log^2 n + log(2\/epsilon)$). Suppose for contradiction that $W <= W_("max")(n, epsilon) =: k n$, where $k = k_("max")(n, epsilon)$ is the target wire-per-input budget chosen below (defining all restriction probabilities $p_t$ in terms of $k$ rather than $W\/n$ automatically handles arbitrarily small $W <= k n$).

_Step 0 (Fixing $y in cal(Y)_("good")$)._ By averaging over $y in {plus.minus 1}^(n\/2)$, the set $cal(Y)_("good") := {y in {plus.minus 1}^(n\/2) : Pr_x [C(x, y) = A(x, y)] >= 1\/2 + epsilon\/2}$ satisfies $|cal(Y)_("good")| >= (epsilon\/2) 2^(n\/2)$. Fix any $y in cal(Y)_("good")$ and hardwire $y$ into $C$, obtaining a depth-$d$ $THR^d$ circuit $C_y (x)$ on $n\/2$ variables with at most $W <= k n$ wires and $Pr_x [C_y (x) = A(x, y)] >= 1\/2 + epsilon\/2$. Set $delta_t := epsilon \/ (100 d W)$ for $t = 1, dots, d - 1$, so $log(1\/delta_t) = O(log n)$.

_Step 1 (Iterative variable-deletion collapse, $t = 1, dots, d - 2$)._ Set $V_0 = [n\/2]$, $C^((0)) = C_y$, and $W_1^("surv") = W <= k n$. For each stage $t = 1, dots, d - 2$, given surviving variables $V_(t-1)$ (with $|I_j inter V_(t-1)| >= m_(t-1)$ for all $j in [r]$ under the good event $G_(t-1)$) and depth-$(d - t + 1)$ circuit $C^((t-1))$ with bottom-layer wires $W_t^("surv")$:
1. Apply an independent $p_t$-random restriction $rho_t$ to $V_(t-1)$, producing live set $U_t subset.eq V_(t-1)$.
2. For each bottom-layer gate $g$ of $C^((t-1))$: if $not E_g (delta_t)$, replace $g$ by its nearest constant $b_g in {plus.minus 1}$ (incurring error $<= delta_t$ on uniform $x_(U_t)$); if $E_g (delta_t)$ and $N_g = 1$, fold the exact literal $plus.minus x_i$ into higher layers ($0$ error); if $E_g (delta_t)$ and $N_g >= 2$, add all $N_g$ surviving variables of $g$ to the deletion set $B_t subset.eq U_t$.
3. Fix all variables in $B_t$ using independent uniform bits $z^((t))_(B_t) in {plus.minus 1}^(B_t)$, and set $V_t := U_t backslash B_t$. Because $B_t$ depends only on $rho_t$ and $z^((t))_(B_t)$ is independent uniform, conditioned on $rho_t$ the pair $(z^((t))_(B_t), x_(V_t))$ has *exact uniform* marginal on ${plus.minus 1}^(U_t)$, and the expected replacement error across all $not E_g (delta_t)$ gates is at most $W delta_t = epsilon \/ (100 d)$. Every gate with $E_g (delta_t) and N_g >= 2$ becomes constant ($0$ error), completely eliminating Layer $t$ and leaving a depth-$(d - t)$ circuit $C^((t))$ on $V_t$.

At stage $t$, define the good event $G_t$ as the intersection of three bounds:
- _(Block size)_ $|I_j inter U_t| >= frac(1, 2) p_t m_(t-1)$ for all $j in [r]$. Provided $p_t m_(t-1) >= C_0 log(r\/epsilon)$, Chernoff + union bound over $r = log_2 (n\/2)$ blocks bounds the failure probability by $epsilon \/ (100 d)$.
- _(Deleted variables)_ $|B_t| <= frac(1, 4) p_t m_(t-1)$. By Lemma 19(1), $bb(E)[|B_t|] <= O(W_t^("surv") p_t^(3\/2) sqrt(log n))$, so by Markov's inequality this holds with failure probability $<= epsilon \/ (100 d)$ provided
$ (C_1 d) / epsilon dot W_t^("surv") p_t^(3\/2) sqrt(log n) <= 1 / 4 p_t m_(t-1) <==> sqrt(p_t) <= (c_1 epsilon m_(t-1)) / (d W_t^("surv") sqrt(log n)). $
Combined with the block-size bound, every block satisfies $|I_j inter V_t| >= |I_j inter U_t| - |B_t| >= frac(1, 4) p_t m_(t-1) =: m_t$.
- _(Surviving Layer-$(t+1)$ wires)_ Every wire from a Layer-$t$ gate into Layer $t + 1$ survives only if $E_g (delta_t)$ holds (probability $O(sqrt(p_t log n))$ by KW16/CSS16 \[4, 2\]), while every skip wire entering Layer $t + 1$ from an earlier Layer $a < t$ (or directly from inputs) represents a single variable that survives step $t$ with probability at most $p_t <= sqrt(p_t)$. Hence $bb(E)[W_(t+1)^("surv") | cal(F)_(t-1)] <= O(W sqrt(p_t log n)) <= O(k n sqrt(p_t log n))$, and by Markov's inequality $W_(t+1)^("surv") <= (C_2 d \/ epsilon) k n sqrt(p_t log n)$ fails with probability at most $epsilon \/ (100 d)$.

_Step 2 (Exact block-truncation and 1-per-block step $d - 1$)._ Under $G_1 and dots and G_(d-2)$, every block satisfies $|I_j inter V_(d-2)| >= m_(d-2)$. Fix the excess $|I_j inter V_(d-2)| - m_(d-2)$ variables in each block to independent uniform bits $tau$ so that every surviving block $J_j subset.eq I_j inter V_(d-2)$ has *exact* size $m_(d-2)$ ($q := 1\/m_(d-2)$). Apply a 1-per-block random restriction $pi$ to $J_1, dots, J_r$, leaving one surviving variable $u_j in J_j$ per block (so $u = (u_1, dots, u_r) in {plus.minus 1}^r$). Replace every Layer-$(d-1)$ gate $g$ with $not E_g (delta_(d-1))$ by its nearest constant (expected error $<= W delta_(d-1) = epsilon \/ (100 d)$) and fold every $N_g = 1$ literal into the top Layer-$d$ gate ($0$ error). Let $C'' (u)$ be the resulting depth-$2$ LTF circuit on $r$ variables, and let $S''$ be its number of surviving non-literal bottom gates (those with $E_g (delta_(d-1)) and N_g >= 2$). By Lemma 19(2),
$ bb(E)_pi [S'' | G_1, dots, G_(d-2)] <= O(W_(d-1)^("surv") q^(3\/2) sqrt(log n)), $
so the final good event $G_(d-1) := {S'' <= S_("max")}$ with $S_("max") := (C_3 \/ epsilon) W_(d-1)^("surv") m_(d-2)^(-3\/2) sqrt(log n)$ fails with probability at most $epsilon \/ 100$.

_Step 3 ($epsilon\/100$ reverse-Markov budgeting and counting; zero encoding of $B_t$)._ Let $R = (rho_1, z^((1))_(B_1), dots, rho_(d-2), z^((d-2))_(B_(d-2)), tau, pi)$ denote all random choices, and let $G = G_1 and dots and G_(d-1)$. By a union bound, $Pr[not G] <= 3 (d - 2) dot epsilon\/(100 d) + epsilon\/100 <= 4 epsilon \/ 100 = epsilon \/ 25$. Because every fixed variable is independent and uniform, $(R, u)$ induces the *exact uniform* distribution on $x in {plus.minus 1}^(n\/2)$, and for each block $j in [r]$ the product of fixed bits in $I_j$ yields a sign $c_j in {plus.minus 1}$ (determined by $R$) such that $A(x, y) = y(c_1 u_1, dots, c_r u_r)$. Let $Z(R) := Pr_u [C''(u) = y(c_1 u_1, dots, c_r u_r)] in [0, 1]$. Since the total expected replacement error across steps $1, dots, d - 1$ is at most $(d - 1) epsilon \/ (100 d) < epsilon \/ 100$,
$ 1 / 2 + (49 epsilon) / 100 <= bb(E)_R [Z(R)] <= Pr[not G] + (1 / 2 + epsilon / 4) + Pr[G and (Z(R) >= 1 / 2 + epsilon / 4)], $
which gives $Pr[G and (Z(R) >= 1\/2 + epsilon\/4)] >= 49 epsilon\/100 - epsilon\/25 - epsilon\/4 = epsilon\/5 > 0$.

Therefore, for *every* $y in cal(Y)_("good")$, there exists a deterministic realization of $R$ satisfying $G$ and $Z(R) >= 1\/2 + epsilon\/4$. Absorbing the sign flips $c_1, dots, c_r in {plus.minus 1}$ directly into the inputs of $C''$ (requiring *zero* encoding of $B_t$, $rho_t$, or $c$) yields a depth-$2$ LTF circuit $tilde(C)_y$ on $r$ variables with at most $S_("max")$ bottom LTF gates (plus $r$ direct input wires into the top LTF gate) satisfying $Pr_(v in {plus.minus 1}^r) [tilde(C)_y (v) = y(v)] >= 1\/2 + epsilon\/4$.

By Schläfli's / Sauer–Shelah halfspace-counting bound on $2^r$ points, there are at most $2^(r^2 + 1)$ distinct LTFs on $r$ variables and at most $2^((S_("max") + r) r + 1)$ choices for the top LTF on the $2^r$ points in $RR^(S_("max") + r)$, giving at most $2^(O(S_("max") r^2 + r^2))$ distinct functions computable by such depth-$2$ circuits. On the other hand, by Hoeffding's inequality, each fixed Boolean function on ${plus.minus 1}^r$ $(1\/2 + epsilon\/4)$-approximates at most $2^(n\/2) exp(-epsilon^2 n \/ 16) = 2^(n\/2 - Omega(epsilon^2 n))$ truth tables $y in {plus.minus 1}^(n\/2)$. Covering $|cal(Y)_("good")| >= (epsilon\/2) 2^(n\/2)$ therefore requires $O(S_("max") r^2 + r^2) + log_2 (2\/epsilon) >= Omega(epsilon^2 n)$, yielding a contradiction whenever
$ S_("max") < c' (epsilon^2 n) / (log^2 n). $

_Step 4 (Exact parameter verification for $d = 3$, $d = 4$, and general $d >= 3$)._
- _Depth $d = 3$:_ Here $t = 1$ with $m_0 = n\/(2r) = Theta(n\/log n)$, $W_1^("surv") <= k n$. Setting $p_1 = c_1^2 epsilon^2 \/ (k^2 log^3 n)$ (so $p_1 <= 1\/2$ whenever $k n >= epsilon n \/ 2$ and $k <= c epsilon^2 sqrt(n) \/ (log n)^(5\/2)$) satisfies the $|B_1|$ bound and gives $m_1 = Theta(p_1 n \/ log n) = Theta(epsilon^2 n \/ (k^2 log^4 n))$ and $W_2^("surv") <= O(k n sqrt(p_1 log n) \/ epsilon) = O(n \/ log n)$. At step $2$,
$ S_("max") = O((W_2^("surv") sqrt(log n)) / (epsilon m_1^(3\/2))) = O((k^3 (log n)^(11\/2)) / (epsilon^4 sqrt(n))). $
Setting $k = c (epsilon^2 sqrt(n)) \/ (log n)^(5\/2)$ for a small constant $c > 0$ gives $m_1 = Omega((log n)\/epsilon^2) >> log(r\/epsilon)$ and $S_("max") < c' epsilon^2 n \/ log^2 n$, yielding a contradiction. Thus $W = Omega(epsilon^2 n^(3\/2) \/ (log n)^(5\/2))$.

- _Depth $d = 4$:_ Here $t = 1, 2$. As above, $p_1 = Theta(epsilon^2 \/ (k^2 log^3 n))$, $m_1 = Theta(epsilon^2 n \/ (k^2 log^4 n))$, and $W_2^("surv") = O(n \/ log n)$. At $t = 2$, setting $p_2 = Theta(epsilon^2 m_1 \/ (W_2^("surv") sqrt(log n)))^2 = Theta(epsilon^6 \/ (k^4 log^7 n))$ satisfies the $|B_2|$ bound and gives $m_2 = Theta(p_2 m_1) = Theta(epsilon^8 n \/ (k^6 log^(11) n))$ and $W_3^("surv") = O(k n sqrt(p_2 log n) \/ epsilon) = O(epsilon^2 n \/ (k log^3 n))$. Then:
  1. The Chernoff block-size requirement $m_2 >= C_0 log(r\/epsilon)$ (taking $C_0 log(r\/epsilon) = O(log n)$) holds whenever $k <= c_1 epsilon^(4\/3) n^(1\/6) \/ log^2 n$.
  2. At step $3$, $S_("max") = O((W_3^("surv") sqrt(log n)) \/ (epsilon m_2^(3\/2))) = O((k^8 log^(14) n) \/ (epsilon^(11) sqrt(n)))$, which is $< c' epsilon^2 n \/ log^2 n$ whenever $k <= c_2 epsilon^(13\/8) n^(3\/16) \/ log^2 n$.
  Taking $k = min(c_1 epsilon^(4\/3) n^(1\/6), c_2 epsilon^(13\/8) n^(3\/16)) \/ log^2 n$ satisfies $p_1, p_2 <= 1\/2$ (whenever $k n >= epsilon n \/ 2$) and yields a contradiction. Thus $W = Omega(min(epsilon^(4\/3) n^(7\/6), epsilon^(13\/8) n^(19\/16)) \/ log^2 n)$.

- _General depth $d >= 3$:_ Tracking the exponent of $k$ at each stage $t = 1, dots, d - 2$ (suppressing $poly(log n, 1\/epsilon)$ factors), write $p_t approx k^(-a_t)$ and $m_t approx n dot k^(-beta_t)$ with $beta_0 = 0$ and $beta_t = beta_(t-1) + a_t$. At $t = 1$, $a_1 = 2$ and $beta_1 = 2$. At $t >= 2$, we have $W_t^("surv") approx k n dot k^(-a_(t-1)\/2)$ and the $|B_t|$ condition $sqrt(p_t) approx m_(t-1) \/ W_t^("surv") approx k^(-beta_(t-1) - 1 + a_(t-1)\/2)$ yields
$ a_t = 2 beta_(t-1) - a_(t-1) + 2 = beta_(t-1) + beta_(t-2) + 2, quad beta_t = beta_(t-1) + a_t = 2 beta_(t-1) + beta_(t-2) + 2. $
By Lemma 18, $beta_t = H_t - 1$ for all $t >= 0$ ($0, 2, 6, 16, 40, dots$). After step $d - 2$, the block-size condition $m_(d-2) >= C_0 log(r\/epsilon)$ requires $k <= tilde(O)(poly(epsilon) dot n^(1\/beta_(d-2)))$, while the counting condition $S_("max") approx W_(d-1)^("surv") m_(d-2)^(-3\/2) approx n^(-1\/2) k^(1 - a_(d-2)\/2 + frac(3, 2) beta_(d-2)) < c' epsilon^2 n \/ log^2 n$ requires $k <= tilde(O)(poly(epsilon) dot n^(3\/(3 beta_(d-2) - a_(d-2) + 2)))$. For $d = 3$ ($a_1 = 2$) the two exponents coincide at $1\/2$; for all $d >= 4$ we have $a_(d-2) >= 4 > 2$, so $3\/(3 beta_(d-2) - a_(d-2) + 2) > 1\/beta_(d-2)$. Hence taking $k = tilde(Theta)(poly(epsilon) dot n^(1\/beta_(d-2)))$ satisfies all constraints and produces a contradiction, establishing $W = tilde(Omega)(poly(epsilon) dot n^(1 + 1\/beta_(d-2)))$. #h(1fr) $square$

*Corollary 7.1 (Exact Layer-by-Layer Pareto Polytopes & Top-$SYM$ Extension).* _Theorem 7 extends with *zero loss* (identical exponents, $epsilon$-dependence, and polylogarithmic factors) to $(THR union SYM) compose THR^(d-1)$ (an arbitrary top $THR$ or $SYM$ gate). Moreover, letting $W_j$ denote the number of wires entering Layer $j$ (with skip connections counted in their destination layer):_
- _At $d = 3$: $(1\/2 + epsilon)$-approximating $A(x, y)$ is impossible whenever $W_1 <= tilde(O)(n^(3\/2))$, $W_2 <= tilde(O)(epsilon^2 n^(5\/2))$, and $W_1^2 W_2 <= tilde(O)(epsilon^2 n^(9\/2))$ (strictly unifying Kane–Williams's \[4\] $W_2 = tilde(Omega)(epsilon^2 n^(5\/2))$ at $W_1 = O(n)$ and Theorem 7’s $W = tilde(Omega)(n^(3\/2))$ at $W_1 = W_2$, with a hard vertical wall at $W_1 = tilde(Theta)(n^(3\/2))$ where $n_1 -> 1$)._
- _At $d = 4$: in the non-trivial regime ($W_1 > n$, $W_1 W_2 > n^2$), $(1\/2 + epsilon)$-approximating $A(x, y)$ is impossible whenever $W_1^4 W_2^2 <= tilde(O)(n^7)$ and $W_1^5 W_2^2 W_3 <= tilde(O)(epsilon^2 n^(19\/2))$ (so even at $W_1 = W_2 = tilde(Theta)(n^(7\/6))$, $W_3$ is ruled out all the way up to $tilde(O)(epsilon^2 n^(4\/3))$)._

*Proof.* For the top-$SYM$ extension, Steps 0–2 of Theorem 7 never inspect the top gate; in Step 3, a top $SYM$ gate on $S'' + r$ Boolean inputs is determined by its value on ${0, 1, dots, S'' + r\}$, giving at most $2^(S'' + r + 1)$ choices, which is strictly dominated by the $2^(O(S_("max") r^2 + r^2)) = 2^(O(S_("max") log^2 n))$ count for the bottom $THR$ gates, so every bound transfers with zero loss. For the layer-by-layer Pareto polytopes, set $p_0 = 1$ and parameterize Step $t in {1, dots, d - 2}$ by $p_t = min(1\/2, tilde(Theta)(p_(t-1) n^2 \/ W_t^2))$, which satisfies the $|B_t|$ deletion budget $sqrt(p_t) <= tilde(Theta)(m_(t-1) \/ W_t^("surv"))$ with $m_t = tilde(Theta)(p_t m_(t-1))$ and $W_(t+1)^("surv") <= tilde(O)(W_(t+1) sqrt(p_t))$. At $d = 3$, $m_1 = tilde(Theta)(min(n, n^3 \/ W_1^2)) >= tilde(Omega)(1)$ gives $W_1 <= tilde(O)(n^(3\/2))$, while $S_("max") = tilde(O)(W_2^("surv") m_1^(-3\/2)) <= tilde(O)(epsilon^2 n)$ gives $W_2 <= tilde(O)(epsilon^2 n^(5\/2))$ (for $W_1 <= n$) and $W_1^2 W_2 <= tilde(O)(epsilon^2 n^(9\/2))$ (for $W_1 > n$). At $d = 4$ with $W_1 > n$ and $W_1 W_2 > n^2$, we have $p_1 = tilde(Theta)(n^2 \/ W_1^2)$ and $p_2 = tilde(Theta)(n^4 \/ (W_1^2 W_2^2))$, yielding $m_2 = tilde(Theta)(n^7 \/ (W_1^4 W_2^2))$ and $W_3^("surv") = tilde(O)(W_3 n^2 \/ (W_1 W_2))$. Requiring $m_2 >= tilde(Omega)(1)$ gives $W_1^4 W_2^2 <= tilde(O)(n^7)$, and requiring $S_("max") = tilde(O)(W_3^("surv") m_2^(-3\/2)) = tilde(O)(W_1^5 W_2^2 W_3 n^(-17\/2)) <= tilde(O)(epsilon^2 n)$ gives $W_1^5 W_2^2 W_3 <= tilde(O)(epsilon^2 n^(19\/2))$. #h(1fr) $square$

*Remark 20 (Complementarity between Theorem 1 and Theorem 7).* Theorems 1 and 7 occupy strictly complementary regimes:
- _Shallow depths ($d = 3, 4$) and complexity class $Pclass$:_ Theorem 7 (and Corollary 7.1, which extends to $(THR union SYM) compose THR^(d-1)$ and refines to exact layer-by-layer Pareto polytopes) improves Theorem 1 at $d = 3$ ($n^(3\/2) \/ (log n)^(5\/2)$ vs. $n^(4\/3 - epsilon)$) and $d = 4$ ($n^(7\/6) \/ log^2 n$ vs. $n^(8\/7 - epsilon)$), lowers the hard function from $ENP$ to $Pclass$ (Andreev's function), and beats Zhou–Li \[6\] ($n^(1.2083)$ at $d = 3$, $n^(1.1042)$ at $d = 4$) with average-case hardness.
- _Higher depths ($d >= 5$) and richer gate classes ($SYM + AC^0[2]$):_ Theorem 1 overtakes Theorem 7 at every $d >= 5$ (at $d = 5$: $n^(16\/15 - epsilon) approx n^(1.0667)$ vs. $n^(17\/16) = n^(1.0625)$; asymptotically base $2$ vs. Pell base $1 + sqrt(2)$), charges zero wires to $2^(n^delta)$ Layer-1 gates, and allows arbitrary $SYM$ gates at every layer and interleaved $AC^0[2]$ subcircuits. The latter is provably impossible for Andreev's function: $A(x, y)$ is computable in $THR^2 compose SYM$ with only $O(n log n)$ wires (Layer 1 computes the $r$ block parities via $r$ $XOR$ gates of total fan-in $n\/2$; Layer 2 computes the $n\/2$ indicators $[u(x) = v and y(v) = 1]$ via $AND$ gates of fan-in $r + 1$; Layer 3 outputs their $OR$).

= Proof of Theorem 8 (Full-depth-shift wire lower bounds)

The key mechanism behind Theorem 8 is a dyadic fan-in and weight-bit bucketing lemma that collapses the top two layers (Layers $d-1$ and $d$) into a single probabilistic $bb(F)_2$-polynomial of degree $O(M) dot (W_(d-1) + W_d)^(1\/2 + o(1)) (log(1\/gamma))^(3\/2)$ in the outputs of Layers $1, dots, d-2$, avoiding the $sqrt(W_(d-1)) dot sqrt(W_d)$ multiplicative blowup of a naive two-layer composition.

*Lemma 21 (Dyadic fan-in and weight-bit bucketing on Layers $d-1, d$).* _Let $g_("top")$ be a Layer-$d$ gate that is either a $SYM$ gate or a $THR$ gate whose aggregated integer weight $w_j in ZZ$ on each distinct incoming gate or skip wire (after summing repeated parallel pins) satisfies $|w_j| <= 2^(n^delta)$ (with arbitrary real threshold $theta$), fed by Layer-$(d-1)$ $(THR union SYM)$ gates $g_1, dots, g_m$ of fan-ins $k_(d-1, 1), dots, k_(d-1, m) >= 1$ with $sum_(j=1)^m k_(d-1, j) <= W_(d-1)$ together with arbitrary skip wires from inputs or Layers $1, dots, d-2$, such that the total number of incoming wires into $g_("top")$ (counting parallel-wire multiplicities and skip connections) is at most $W_d$ (with $1 <= W_(d-1) + W_d <= poly(n)$). For every $gamma in (0, 1\/2)$, there exists a probabilistic $bb(F)_2$-polynomial $Q_("top")$ in the inputs to Layer $d-1$ (and skip inputs to Layer $d$) with pointwise error at most $(W_(d-1) + M) gamma$ and total degree at most_
$ D_("top", d-1) = O(M) dot (W_(d-1) + W_d)^(1\/2 + o(1)) (log(1\/gamma))^(3\/2), $
_where $M = O(log^3 n)$ for top $SYM$ ($O(log^2 n)$ when Layer-$(d-1)$ wires have multiplicity $1$) and $M = O(Q log^2 n) = O(n^delta log^2 n)$ (with $Q = floor(n^delta) + 1$) for top $THR_(w_j in ZZ, |w_j| <= 2^(n^delta))$._

*Proof.* First, we bound the probabilistic $bb(F)_2$-degree of each Layer-$(d-1)$ gate $g_j$ (of fan-in $k = k_(d-1, j)$) at error at most $gamma$. By Srinivasan \[27\], every arbitrary real-weight linear threshold function on $k$ variables has a constant-error (error $<= 1\/6$) probabilistic $bb(F)_2$-polynomial of degree $O(k^(1\/2 + o(1)))$. Applying elementary majority amplification $MAJ_t$ over $t = ceil(36 ln(1\/gamma))$ independent draws—whose exact multilinear $bb(F)_2$-polynomial has degree at most $t$ and whose error probability by Hoeffding's inequality is at most $exp(-2 t (1\/2 - 1\/6)^2) = exp(-2 t \/ 9) <= gamma$—yields a probabilistic $bb(F)_2$-polynomial $tilde(g)_j$ for every $THR$ gate $g_j$ of error $<= gamma$ and degree $O(k^(1\/2 + o(1)) log(1\/gamma))$. (Our self-contained Lemma 8 gives $O(k^(1\/2) (log k)^(1.71) log^(3\/2)(k\/gamma))$, which likewise suffices up to a $sqrt(log(1\/gamma))$ factor.) For every $SYM$ gate $g_j$, Alman–Williams \[12\] gives a probabilistic $bb(F)_2$-polynomial of error $<= gamma$ and degree $O(sqrt(k log(1\/gamma)) + log(1\/gamma)) <= O(k^(1\/2 + o(1)) log(1\/gamma))$.

Next, treat each skip wire into $g_("top")$ from an input or Layer $1, dots, d-2$ as a fan-in-$1$ identity wire (of exact $bb(F)_2$-degree $1$ and error $0$): for a top $SYM$ gate, a skip wire entering Layer $d$ with parallel multiplicity $mu$ is treated as $mu$ fan-in-$1$ wires (each counted in $W_d$); for a top $THR$ gate, parallel pins from the same skip wire (or Layer-$(d-1)$ gate) are summed into its single aggregated integer weight $w_j in ZZ$ with $|w_j| <= 2^(n^delta)$ (contributing at most $1$ wire to $W_d$). Partition all incoming items (the distinct Layer-$(d-1)$ gates $g_1, dots, g_m$ and these fan-in-$1$ skip wires) into $L = ceil(log_2 (W_(d-1) + W_d + 1)) = O(log n)$ dyadic fan-in buckets
$ B_ell = {j : k_j in [2^ell, 2^(ell + 1))} quad (0 <= ell <= L - 1), $
where $k_j = k_(d-1, j)$ for Layer-$(d-1)$ gates and $k_j = 1$ for skip wires. Then $B_0$ contains at most $W_(d-1) + W_d$ items (all fan-in-$1$ Layer-$(d-1)$ gates plus all fan-in-$1$ skip wires), and every $B_ell$ ($ell >= 1$) contains only Layer-$(d-1)$ gates of fan-in $>= 2^ell$, so $m_ell := |B_ell| <= (W_(d-1) + W_d) \/ 2^ell$ for every $0 <= ell <= L - 1$.
- _Top $THR_(w_j in ZZ, |w_j| <= 2^(n^delta))$:_ Write each aggregated integer weight $w_j in ZZ$ (after summing repeated parallel pins) as $w_j = w_j^+ - w_j^-$ with $w_j^+, w_j^- in {0, 1, dots, 2^(n^delta)}$, and expand each in binary using $Q = floor(n^delta) + 1$ bits: $w_j^s = sum_(q=0)^(Q-1) (w_j^s)_q 2^q$ for $s in {+, -}$. Define the double-buckets
$ B_(ell, q, s) = {j in B_ell : (w_j^s)_q = 1} quad (0 <= ell < L, quad 0 <= q < Q, quad s in {+, -}), $
each of size $m_(ell, q, s) := |B_(ell, q, s)| <= m_ell <= (W_(d-1) + W_d) \/ 2^ell$. Then
$ sum_j w_j g_j = sum_(ell=0)^(L-1) sum_(q=0)^(Q-1) 2^q (sum_(j in B_(ell, q, +)) g_j - sum_(j in B_(ell, q, -)) g_j) $
is completely determined by the binary digits $b_(ell, q, s, r)$ ($0 <= r <= floor(log_2 m_ell)$) of every bucket sum $sum_(j in B_(ell, q, s)) g_j$. The total number of binary bits across all double-buckets is
$ M = 2 Q sum_(ell=0)^(L-1) (floor(log_2 m_ell) + 1) = O(Q log^2 n) = O(n^delta log^2 n). $
- _Top $SYM$:_ Skip wires with multiplicity $mu$ are already expanded into $mu$ fan-in-$1$ wires in $B_0$ (with weight $1$ each). Each distinct Layer-$(d-1)$ gate $g_j$ enters $g_("top")$ with some integer multiplicity $mu_j in {1, dots, W_d}$; expanding $mu_j = sum_(q=0)^(Q'-1) (mu_j)_q 2^q$ over $Q' = ceil(log_2 (W_d + 1)) = O(log n)$ bit-slices (or simply taking $Q' = 1$ when all $mu_j = 1$) gives double-buckets $B_(ell, q) = {j in B_ell : (mu_j)_q = 1}$ of size $m_(ell, q) <= m_ell <= (W_(d-1) + W_d) \/ 2^ell$, and $M = Q' sum_(ell=0)^(L-1) (floor(log_2 m_ell) + 1) = O(log^3 n)$ total binary bits ($O(log^2 n)$ when $Q' = 1$).

Each binary digit $b_(ell, q, s, r)$ (or $b_(ell, q, r)$) is a symmetric Boolean function on $m_(ell, q, s) <= m_ell$ variables. By Alman–Williams \[12\], it has a probabilistic $bb(F)_2$-polynomial of error $<= gamma$ and degree $O(sqrt(m_ell log(1\/gamma)) + log(1\/gamma))$ (and whenever $m_ell < log(1\/gamma)$, exact multilinear interpolation gives degree $<= m_ell < sqrt(m_ell log(1\/gamma))$ with zero error), so in all cases its degree is $O(sqrt(m_ell log(1\/gamma)))$. Composing this polynomial with the polynomials $tilde(g)_j$ for $j in B_(ell, q, s)$ (each of degree $O((2^(ell+1))^(1\/2 + o(1)) log(1\/gamma))$, or degree $1$ for skip wires in $B_0$) cancels $2^(-ell\/2)$ against $2^(ell\/2)$ and yields a polynomial $tilde(b)_(ell, q, s, r)$ of degree
$ O(sqrt((W_(d-1) + W_d) / 2^ell dot log(1\/gamma)) dot (2^(ell+1))^(1\/2 + o(1)) log(1\/gamma)) = O((W_(d-1) + W_d)^(1\/2 + o(1)) (log(1\/gamma))^(3\/2)). $

Finally, since $g_("top")$ is a deterministic Boolean function of these $M$ binary bits, exact multilinear interpolation over $bb(F)_2$ expresses $g_("top")$ as an exact polynomial of degree at most $M$ in those $M$ bits. Substituting $tilde(b)_(ell, q, s, r)$ multiplies the degree by at most $M$, giving total degree
$ D_("top", d-1) = O(M) dot (W_(d-1) + W_d)^(1\/2 + o(1)) (log(1\/gamma))^(3\/2). $
By a union bound over the at most $m <= W_(d-1)$ Layer-$(d-1)$ gate polynomials (skip wires have error $0$) and $M$ bucket-sum bit polynomials (reusing the same drawn $tilde(g)_j$ across all buckets containing $j$), the pointwise error on every input is at most $(W_(d-1) + M) gamma$. #h(1fr) $square$

*Proof of Theorem 8.* Let $C$ be a depth-$d$ circuit ($d >= 3$) of the form $(SYM union THR_(w_j in ZZ, |w_j| <= 2^(n^delta))) compose (THR union SYM)^(d-1)$ (where each Layer-$d$ $THR$ gate has aggregated integer weights $w_j in ZZ$ with $|w_j| <= 2^(n^delta)$ after summing repeated parallel pins) with $S_1 <= 2^(n^delta)$ Layer-1 gates, $S_d$ Layer-$d$ gates ($S_d = 1$ for a single output gate, or $S_d <= 2^(n^delta)$ when an optional $AC^0[2]_(D_0)$ subcircuit of size $S_0 <= 2^(n^delta)$ is placed above Layer $d$), optional $AC^0[2]_(D_0)$ subcircuits of size $S_0 <= 2^(n^delta)$ between Layer 1 and Layer 2 and/or above Layer $d$, and total incoming wires $W = sum_(j=2)^d W_j <= n^(1 + 1\/(2^(d-2) - 1) - epsilon)$ into Layers $2, dots, d$ (including parallel-wire multiplicities and skip connections). (Without loss of generality $W >= 1$, since $W = 0$ leaves only the $AC^0[2]_(D_0)$ subcircuits and Layer-1 gates; Lemma 21 directly accounts for all skip connections and parallel-wire multiplicities entering Layer $d$ via $W_d$.) Set $beta := 1 - 2^(-(d-2))$, so $W <= n^(1\/beta - epsilon)$ and $W^beta <= n^(1 - beta epsilon)$. Choose $delta_1 > 0$ sufficiently small relative to $(beta epsilon) \/ (d D_0)$, set $delta = delta_1 \/ 4$, and set $gamma = exp(-n^(delta_1))$. Let $D_(AC) = (ceil(log_2 (S_0 \/ gamma)))^(D_0) = O(n^(D_0 delta_1))$ be the degree of each optional $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuit at per-gate error $gamma$ (Lemma 9).

_Case $d = 3$ ($W = W_2 + W_3 <= n^(2 - epsilon)$)._ Here Layer $d - 1$ is Layer $2$ and Layer $d - 2$ is Layer $1$, so there are no intermediate layers to split. Applying Lemma 21 to each of the $S_d$ Layer-$3$ gates (reusing the same at most $W_2$ drawn Layer-$2$ gate polynomials across all $S_d$ Layer-$3$ gates), and composing with the optional $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuits between Layer $1$ and Layer $2$ and above Layer $3$, yields a probabilistic $bb(F)_2$-polynomial $P(z)$ in the Layer-1 outputs $z$ of error at most $(W_2 + S_d M + 2 S_0) gamma$ and total degree
$ deg(P) <= D_(AC)^2 dot O(M) dot (W_2 + W_3)^(1\/2 + o(1)) (log(1\/gamma))^(3\/2) = W^(1\/2 + o(1)) dot n^(O(D_0 delta_1)). $
Since $W = W_2 + W_3 <= n^(2 - epsilon)$ and $delta_1 << epsilon \/ D_0$, we obtain $deg(P) <= n^(1 - epsilon\/3)$.

_Case $d >= 4$ (Recursive heavy-light splitting on Layers $2, dots, d-2$)._ For each intermediate layer $j in {2, dots, d-2}$, set the uniform fan-in threshold
$ tau_j = W^(t_j) >= 1, quad t_j = 2^(j-1) / 2^(d-2) = 2^(j - d + 1), $
and partition Layer $j$ into _heavy_ gates $H_j = {g in L_j : k_(j, g) > tau_j}$ and _light_ gates $L_j backslash H_j = {g in L_j : k_(j, g) <= tau_j}$. Since $sum_(g in H_j) k_(j, g) <= W_j <= W$, the number of heavy gates in Layer $j$ satisfies
$ |H_j| <= W_j / tau_j <= W^(1 - t_j) <= W^(1 - 2^(-(d-3))) <= W^(1 - 2^(-(d-2))). $

Draw a single probabilistic $bb(F)_2$-polynomial (at pointwise error $<= gamma$) for each gate $g$ in Layers $2, dots, d-2$ (degree $O(k_(j, g)^(1\/2 + o(1)) log(1\/gamma))$ by Srinivasan \[27\] + $MAJ_t$ amplification / Alman–Williams \[12\]), for each of the $S_d$ Layer-$d$ gates via Lemma 21 (reusing the same $<= W_(d-1)$ drawn Layer-$(d-1)$ gate polynomials across all $S_d$ Layer-$d$ gates, plus at most $S_d M$ bucket-sum bit polynomials), and for every gate in the optional $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuits (at most $2 S_0$ gates).

For every assignment $a = (a^((2)), dots, a^((d-2))) in {0,1}^(sum_(j=2)^(d-2) |H_j|)$ to the heavy gates across Layers $2, dots, d-2$:
- Inductively substitute the drawn light-gate polynomials of Layers $2, dots, j-1$ and the hardwired bits $a^((2)), dots, a^((j-1))$ into each heavy gate $g in H_j$, obtaining a polynomial $tilde(g)_(a^((2)), dots, a^((j-1))) (z)$ in the Layer-1 outputs $z$ (composed with the optional Layer-1-to-2 $AC^0[2]_(D_0)$ subcircuit), and define the Layer-$j$ heavy-gate indicator product
$ I^((j))_(a^((2)), dots, a^((j))) (z) = product_(g in H_j) (1 xor tilde(g)_(a^((2)), dots, a^((j-1))) (z) xor a^((j))_g). $
- Similarly, substitute the hardwired heavy-gate bits $a^((2)), dots, a^((d-2))$ and the drawn light-gate polynomials of Layers $2, dots, d-2$ into the Lemma 21 polynomial(s) $Q_("top", 1), dots, Q_("top", S_d)$ (and compose with the optional top $AC^0[2]_(D_0)$ subcircuit when $S_d > 1$ or present), obtaining $tilde(Q)_("top", a^((2)), dots, a^((d-2))) (z)$.

Form the single combined $bb(F)_2$-polynomial
$ P(z) = sum_(a^((2)), dots, a^((d-2))) (product_(j=2)^(d-2) I^((j))_(a^((2)), dots, a^((j))) (z)) dot tilde(Q)_("top", a^((2)), dots, a^((d-2))) (z). $

_Error analysis (zero $2^(sum |H_j|)$ union-bound blowup)._ Fix any input $x in {0,1}^n$ with Layer-1 output vector $z = z(x)$, and let $a^*(x) = (a^(*(2))(x), dots, a^(*(d-2))(x))$ be the unique true heavy-gate trajectory on $x$. Let $cal(E)(x)$ be the event that *along the single true trajectory $a^*(x)$*, all at most $W$ gate polynomials in Layers $2, dots, d-1$, all at most $S_d M$ bucket-sum bit polynomials in Lemma 21, and all at most $2 S_0$ gates in the optional $AC^0[2]_(D_0)$ subcircuits evaluate correctly on their true inputs. By a union bound (with *no* union bound over the $2^(sum_(j=2)^(d-2) |H_j|)$ branches!),
$ Pr[not cal(E)(x)] <= (W + S_d M + 2 S_0) gamma. $
Whenever $cal(E)(x)$ holds: (i) for $a = a^*(x)$, every indicator $I^((j))_(a^(*(2)), dots, a^(*(j))) (z)$ equals $1$ and $tilde(Q)_("top", a^*) (z) = C(x)$; and (ii) for every off-trajectory assignment $a != a^*(x)$, letting $j_0 in {2, dots, d-2}$ be the first layer where $a^((j_0)) != a^(*(j_0))(x)$, every light gate in Layers $2, dots, j_0 - 1$ and every heavy gate in Layer $j_0$ receives the exact same inputs as on the true trajectory $a^*(x)$. Because we reused the same drawn gate polynomials, under $cal(E)(x)$ we have $tilde(g)_(a^((2)), dots, a^((j_0 - 1))) (z) = a^(*(j_0))_g (x)$ for all $g in H_(j_0)$, so any $g in H_(j_0)$ with $a^((j_0))_g != a^(*(j_0))_g (x)$ forces $I^((j_0))_(a^((2)), dots, a^((j_0))) (z) = 0$ identically! Hence all off-trajectory indicators vanish identically, and $P(z(x)) = C(x)$.

_Degree bound (uniform and asymmetric product forms)._ Because $P(z)$ is a sum of branch polynomials, its total degree is at most the maximum degree of any summand. Every light gate in Layer $i in {2, dots, d-2}$ has fan-in $<= tau_i = W^(t_i)$, hence degree $O(tau_i^(1\/2 + o(1)) log(1\/gamma))$ in Layer-$(i-1)$ outputs. At each Layer $j in {2, dots, d-2}$, by Cauchy–Schwarz the heavy gates in $H_j$ have total degree in Layer-$(j-1)$ outputs at most
$ sum_(g in H_j) O(k_(j, g)^(1\/2 + o(1)) log(1\/gamma)) <= O(sqrt(|H_j| W_j) dot W^(o(1)) log(1\/gamma)) <= O(W^(1 - t_j \/ 2 + o(1)) log(1\/gamma)). $
Composing with the light gates of Layers $2, dots, j-1$ multiplies this by $product_(i=2)^(j-1) O(tau_i^(1\/2 + o(1)) log(1\/gamma))$, yielding an exponent of
$ 1 - t_j / 2 + 1 / 2 sum_(i=2)^(j-1) t_i = 1 - 2^(j-1) / 2^(d-1) + (2^(j-1) - 2) / 2^(d-1) = 1 - 2^(-(d-2)). $
Hence $D_("heavy") (j) := deg(I^((j))_(a^((2)), dots, a^((j)))) <= D_(AC) dot W^(1 - 2^(-(d-2)) + o(1)) (log(1\/gamma))^(j - 1)$. Similarly, composing each $Q_("top", r)$ (degree $O(M) dot (W_(d-1) + W_d)^(1\/2 + o(1)) (log(1\/gamma))^(3\/2)$ by Lemma 21) with the light gates of Layers $2, dots, d-2$ and the optional top $AC^0[2]_(D_0)$ subcircuit gives exponent
$ 1 / 2 + 1 / 2 sum_(i=2)^(d-2) t_i = 1 / 2 + (2^(d-2) - 2) / 2^(d-1) = 1 - 2^(-(d-2)), $
so $D_("top") := deg(tilde(Q)_("top", a)) <= D_(AC)^2 dot O(M) dot W^(1 - 2^(-(d-2)) + o(1)) (log(1\/gamma))^(d - 3\/2)$. (More generally, tuning $tau_j$ to the individual layer wire counts $W_2, dots, W_(d-2)$ and $W_(d-1) + W_d$ refines both $D_("heavy") (j)$ and $D_("top")$ to the asymmetric product form $tilde(O)(product_(j=2)^(d-2) W_j^(1\/2^(j-1)) dot (W_(d-1) + W_d)^(1\/2^(d-2)))$, whose exponents sum to $1 - 2^(-(d-2))$.) Summing across $j = 2, dots, d-2$ and $D_("top")$ gives
$ deg(P) <= W^(1 - 2^(-(d-2)) + o(1)) dot n^(O(D_0 delta_1)). $

_Deterministic $bb(F)_2$-rank and Chen–Lyu rigidity (all $d >= 3$)._ In both $d = 3$ and $d >= 4$, since $W <= n^(1\/beta - epsilon)$ and $delta_1 << (beta epsilon) \/ (d D_0)$, we have $deg(P) <= n^(1 - 2 beta epsilon \/ 3)$ and total pointwise error $eta := (W + S_d M + 2 S_0) gamma <= exp(-n^(delta_1) \/ 2)$ (since $S_d <= 2^(n^delta)$ and $delta = delta_1 \/ 4$). Averaging over the randomness of $P$ gives a deterministic polynomial $P^*$ of degree $<= n^(1 - 2 beta epsilon \/ 3)$ agreeing with $C$ on at least $1 - eta$ of inputs. Applying Lemma 10 with $B = ceil(2 S_1 \/ eta) = 2^(O(n^(delta_1)))$ yields a deterministic matrix $M_0 in bb(F)_2^(N times N)$ ($N = 2^(n\/2)$, so $log_2 N = n\/2$) disagreeing with $C$ on at most $2 eta$ of inputs and having $bb(F)_2$-rank
$ rank_(bb(F)_2) (M_0) <= ((S_1 + n + 1) max(B, S_1 + 1))^(deg(P^*)) <= 2^(W^(1 - 2^(-(d-2))) dot n^(O(D_0 delta_1) + o(1))) <= 2^((log_2 N)^(1 - epsilon')), $
where $epsilon' = beta epsilon \/ 2 > 0$. Invoking Chen–Lyu rigidity (Fact 11) with $alpha = min(1\/4, epsilon')$ yields a language $L in ENP$ whose correlation with $M_0$—and hence with $C$—is at most $exp(-n^(2\/3 - alpha)) + 2 eta <= exp(-n^delta)$ for all sufficiently large $n$. #h(1fr) $square$

*Remark 22 (Valid $AC^0[2]_(D_0)$ placements and Layer-$d$ gate count in Theorem 8).* In Theorem 8, $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuits may be placed freely *between Layer 1 and Layer 2* (where Lemma 9 multiplies the final degree in Layer-1 outputs by $D_(AC) = n^(O(D_0 delta_1))$) and/or *above Layer $d$* (multiplying $D_("top")$ by $D_(AC)$, while allowing up to $S_d <= 2^(n^delta)$ Layer-$d$ gates whose total incoming wires including parallel-wire multiplicities and skip connections are summed in $W_d$, sharing the Layer-$(d-1)$ wires summed in $W_(d-1)$). They are *not* permitted *below Layer 1* (which would destroy the additive $L_1 (x_1) + L_2 (x_2)$ structure needed for Lemma 10's tie-safe 1D bucketing) or *between Layers $d-1$ and $d$* (which would break the direct bucket-sum decomposition of Lemma 21).

= Formal verification in Lean 4.36

To provide machine-checked assurance for the core algebraic, combinatorial, geometric-bucketing, LP-duality, and recurrence arguments underlying Theorems 1–8, we formalized 17 key theorems in Lean 4.36 (`CoreLemmas.lean`), which compiles cleanly with zero warnings, zero `sorry`, and standard axioms only. Table 2 maps the verified Lean theorems to the corresponding results in this paper.

#align(center)[
#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 5pt,
  [*Paper result*], [*Verified Lean 4.36 theorems (`CoreLemmas.lean`)*], [*Count*],
  [Proposition 12 (LP-duality optimality)], [`prop10_lp_wire_bound`, `prop10_lp_attainment`], [2],
  [Lemma 18 (Pell / half Pell–Lucas recurrence & $d = 3 dots 6$ values)], [`halfPellLucas_eq_pell_add`, `halfPellLucas_eq_pell`, `pell_sum_identity`, `remaining_live_exponent_pos`, `pellAlpha_concrete_values`], [5],
  [Lemma 8, Step 4 (Exact-XOR mutually-exclusive CarryOut)], [`carryEvent_pairwise_disjoint`, `lower_carry_iff_exists`, `carryOut_all_events_disjoint`, `carryOut_zmod2_eq_indicator`, `carryOut_zmod2_of_lt`], [5],
  [Lemma 10 (Layer-1 $SYM \/ MOD_m$ $bb(F)_2$-rank & tie-safe 1D-bucketing)], [`layer1_sym_f2_factorization`, `layer1_sym_f2_factorization_image`, `layer1_mod_f2_factorization`, `at_most_one_straddling_block`, `tie_safe_bucketing_error_bound`], [5],
)
]

= Conclusion

We have presented a unified suite of eight main theorems advancing wire lower bounds, satisfiability, and derandomization for constant-depth threshold and symmetric circuits. On the algebraic side, probabilistic $bb(F)_2$-polynomials combined with tie-safe Layer-1 bucketing and zero-blowup heavy-gate indicator expansions yield $n^(1 + 1\/(2^(d-1)-1) - epsilon)$ average-case $ENP$ lower bounds and $2^(n - Omega(n^delta))$ $RP$-SAT algorithms for mixed $(THR union SYM)$ circuits with free interleaved $AC^0[2]$ (Theorems 1 and 3), depth-independent gate-wire tradeoffs (Theorem 2), multi-scale carry-threshold separations (Theorem 4), and—via dyadic fan-in and weight-bit bucketing on the top two layers—a full-depth-shift $ENP$ average-case wire lower bound of $n^(1 + 1\/(2^(d-2)-1) - epsilon)$ for $(SYM union THR_(w_j in ZZ, |w_j| <= 2^(n^delta))) compose (THR union SYM)^(d-1)$ at every $d >= 3$, reaching $n^(2 - epsilon)$ at $d = 3$ and $n^(4\/3 - epsilon)$ at $d = 4$ (Theorem 8), while exact-constant Matoušek partitions give zero-entry-bound real-rank $Pclass$ separations for $IP_2$ (Theorem 5). On the restriction side, dynamic variable-deletion collapse yields both 100% deterministic $CAPP$ for unrestricted $TC^0_d$ at explicit Pell / half Pell–Lucas wire exponents (Theorem 6) and new average-case $Pclass$ wire lower bounds for unrestricted $THR^d$ via Andreev's function—reaching $Omega(epsilon^2 n^(3\/2) \/ (log n)^(5\/2))$ at $d = 3$ and $Omega(epsilon^(4\/3) n^(7\/6) \/ log^2 n)$ at $d = 4$ (Theorem 7). Together, Theorems 1, 7, and 8 exhibit a sharp depth-and-basis complementarity: variable-deletion collapse leads at $d = 3, 4$ in $Pclass$ against unrestricted-weight $THR$-only circuits, while $bb(F)_2$-rank heavy-gate branching overtakes at all $d >= 5$, extends to arbitrary $SYM$ gates and interleaved $AC^0[2]$, and shifts by a full layer at every $d >= 3$ whenever the top gate is $SYM$ or has subexponential aggregated integer weights ($w_j in ZZ$, $|w_j| <= 2^(n^delta)$ after summing repeated parallel pins).

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] R. Impagliazzo, R. Paturi and M. E. Saks. _Size-depth tradeoffs for threshold circuits._ SIAM Journal on Computing 26(3), 1997, pp. 693–707. \
\[2\] R. Chen, R. Santhanam and S. Srinivasan. _Average-case lower bounds and satisfiability algorithms for small threshold circuits._ Theory of Computing 14(9), 2018, pp. 1–55. \
\[3\] R. Tell. _Quantified derandomization of linear threshold circuits._ STOC, 2018, pp. 855–865. \
\[4\] D. M. Kane and R. Williams. _Super-linear gate and super-quadratic wire lower bounds for depth-two and depth-three threshold circuits._ STOC, 2016, pp. 633–643. \
\[5\] L. Chen and R. Tell. _Bootstrapping results for threshold circuits "just beyond" known lower bounds._ STOC, 2019, pp. 34–41. \
\[6\] H. Zhou and J. Li. _Improved wire lower bounds for constant-depth threshold circuits computing parity._ Preprint, December 2026. \
\[7\] L. Chen, A. Tal and Y. Wang. _New lower bounds for structured threshold circuits._ STOC, 2026. \
\[8\] D. Nag. _On wire complexity of shallow threshold circuits._ ECCC Report TR26-167, 2026. \
\[9\] N. Nisan. _The communication complexity of threshold gates._ In Combinatorics, Paul Erdős is Eighty, Vol. 1, Bolyai Society Mathematical Studies, 1993, pp. 301–315. \
\[10\] E. Ezra and M. Sharir. _On the union of fat wedges and separating a collection of segments by a line._ Computational Geometry 60, 2017, pp. 1–12. \
\[11\] A. A. Razborov. _Lower bounds on the size of bounded depth circuits over a complete basis with logical addition._ Mathematical Notes 41(4), 1987, pp. 333–338. \
\[12\] J. Alman and R. Williams. _Probabilistic polynomials and Hamming nearest neighbors._ FOCS, 2015, pp. 136–145. \
\[13\] S. Muroga. _Threshold Logic and Its Applications._ Wiley-Interscience, New York, 1971. \
\[14\] L. Chen and X. Lyu. _Inverse-exponential correlation bounds and extremely rigid matrices from a new derandomized XOR lemma._ STOC, 2021, pp. 761–771. \
\[15\] J. Alman and L. Chen. _Efficient construction of rigid matrices using an NP oracle._ FOCS, 2019, pp. 1034–1055 (SIAM J. Comput. 2025). \
\[16\] L. Chen, X. Lyu and R. Williams. _Almost-everywhere circuit lower bounds from non-trivial derandomization._ FOCS, 2020, pp. 1–12. \
\[17\] D. Coppersmith. _Rapid multiplication of rectangular matrices._ SIAM Journal on Computing 11(3), 1982, pp. 467–471. \
\[18\] J. Matoušek. _Efficient partition trees._ Discrete & Computational Geometry 8(3), 1992, pp. 315–334. \
\[19\] D. Haussler and E. Welzl. _$epsilon$-nets and simplex range queries._ Discrete & Computational Geometry 2(2), 1987, pp. 127–151. \
\[20\] S. Tamaki. _A satisfiability algorithm for depth two circuits with a sub-quadratic number of symmetric and threshold gates._ ECCC Report TR16-100, 2016. \
\[21\] P. Hatami, W. M. Hoza, A. Tal and R. Tell. _Fooling constant-depth threshold circuits._ FOCS, 2021. \
\[22\] B. Chazelle and J. Matoušek. _On linear-time deterministic algorithms for optimization problems in fixed dimension._ Journal of Algorithms 21(3), 1996, pp. 579–597. \
\[23\] C. Murray and R. Williams. _Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for NP and NQP._ STOC, 2018, pp. 890–901. \
\[24\] L. Chen and H. Ren. _Strong average-case circuit lower bounds from non-trivial derandomization._ STOC, 2020 (SIAM Journal on Computing 51(3), 2022, pp. 115–173). \
\[25\] R. Williams. _Nonuniform ACC circuit lower bounds._ Journal of the ACM 61(1), 2014, Article 2. \
\[26\] E. Ben-Sasson and E. Viola. _Short PCPs with projection queries._ ICALP, 2014, pp. 163–173. \
\[27\] S. Srinivasan. _On improved degree lower bounds for polynomial approximation._ FSTTCS, LIPIcs Vol. 24, 2013, pp. 201–212.
