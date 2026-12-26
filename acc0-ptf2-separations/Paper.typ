#let author = "Daniel Berlin"
#let title = "Unconditional Circuit Lower Bounds for ACC⁰ ∘ PTF₂ and Constant-Depth Threshold Circuits with Polynomial Cross-Rank"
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
#let SYM = math.sans("SYM")
#let PTF = math.sans("PTF")
#let AND = math.sans("AND")
#let OR = math.sans("OR")
#let XOR = math.sans("XOR")
#let NOT = math.sans("NOT")
#let MOD = math.sans("MOD")
#let NQP = math.sans("NQP")
#let NEXP = math.sans("NEXP")
#let ENP = $sans("E")^(sans("NP"))$
#let CAPP = math.sans("CAPP")
#let Pclass = math.sans("P")
#let rank = math.op("rank")
#let poly = math.op("poly")
#let polylog = math.op("polylog")
#let intop = math.op("int")
#let conv = math.op("conv")
#let Err = math.op("Err")
#let sign = math.op("sgn")
#let QPNP = $sans("QP")^(sans("NP"))$
#let PRG = math.sans("PRG")
#let nnz = math.op("nnz")
#let det = math.op("det")

#align(center)[
  #text(size: 16.5pt, weight: "bold", hyphenate: false)[
    Unconditional Circuit Lower Bounds for $ACC^0 compose PTF_2$ and \
    Constant-Depth Threshold Circuits with Polynomial Cross-Rank
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.4em)

*Abstract.* Extending Williams's breakthrough separations of $NEXP$ and $NQP$ from $ACC^0 compose THR$ to *quadratic* threshold gates ($ACC^0 compose PTF_2$) has remained an open frontier because degree-$2$ polynomial threshold functions possess $Omega(n^2)$ dense monomials and do not admit one-dimensional linear-form reductions. We establish five unconditional circuit lower bounds and deterministic derandomization algorithms that break this barrier:

1. *Unconditional worst-case $NQP$ separation against $ACC^0 compose PTF_2$ and $ACC^0 compose PTF_k$ (Theorem 1).* For all constants $a, b, d_0, m >= 1$,
$ NQP subset.not ACC^0_(d_0)[m](2^(log^a n)) compose PTF_2^("per-gate symmetric matrix rank" <= log^b n,\; "integer bit-length" <= 2^(log^a n)). $
The same worst-case separation holds for $PTF_k$ gates of per-gate real Waring rank $R$ with $(k-1) R <= log^b n$, real CP rank $R$ with $(2^k - 2) R <= log^b n$, or real Tucker rank $R$ with $binom(R + k - 1, k - 1) - 1 <= log^b n$. Every bottom gate may use a *distinct* dense $Omega(n^2)$-monomial quadratic form, with full global rank $n$ across the layer and zero margin; even *two* symmetric rank-$2$ gates (cross-rank $1$) already compute exact $n$-bit integer multiplication verification $A dot B = C$.

2. *Unified $ENP$ full-depth-shift wire vs. cross-rank tradeoff (Theorem 2).* For every constant $d >= 3$, $D_0 >= 1$, $alpha in [0, 1)$, and $epsilon > 0$, there exist $delta > 0$ and $L in ENP$ that cannot be $(1\/2 + exp(-n^delta))$-approximated on almost all input lengths by completely unrestricted arbitrary-real-weight depth-$d$ $(THR union SYM)^(d-1) compose PTF_2^("cross-rank" <= n^alpha)$ circuits (measured with respect to a single common balanced bipartition $(x_1, x_2)$ shared by all bottom gates) with $2^(n^delta)$ uncharged Layer-1 gates (arbitrary real weights, zero margin, arbitrary full-rank intra-block quadratic forms $Q_1(x_1), Q_2(x_2)$), optional $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuits between Layer $i$ and Layer $i+1$ for $1 <= i <= d-2$ and above Layer $d$ (with $1$ Layer-$d$ output gate, or up to $2^(n^delta)$ Layer-$d$ gates when an $AC^0[2]_(D_0)$ subcircuit is placed above Layer $d$), and Layers $2, dots, d$ total incoming wire count $W = sum_(j=2)^d W_j <= n^((1-alpha)(1 + 1\/(2^(d-2)-1)) - epsilon)$—reaching *almost-quadratic* $n^(2(1-alpha) - epsilon)$ wires at $d = 3$, $n^((4\/3)(1-alpha) - epsilon)$ at $d = 4$, and $n^((8\/7)(1-alpha) - epsilon)$ at $d = 5$, and preserving the full depth-shifted $n^(1 + 1\/(2^(d-2)-1) - epsilon)$ wire lower bound whenever $r_0 <= n^(beta_(d-1) epsilon \/ 4)$ ($beta_(d-1) := 1 - 2^(-(d-2))$).

3. *High cross-rank $r_0 = n^(1-epsilon')$ for $ENP$ vs. $AC^0[2] compose PTF_2$ (Theorem 3).* For every constant $D_0 >= 1$ and $epsilon' > 0$, there exist $delta > 0$ and $L in ENP$ that cannot be $(1\/2 + exp(-n^delta))$-approximated on almost all input lengths by $AC^0[2]_(D_0)[2^(n^delta)] compose PTF_2^("cross-rank" <= n^(1-epsilon'))$ (with respect to a common balanced bipartition) with arbitrary real weights, zero margin, arbitrary full-rank $Q_1(x_1), Q_2(x_2)$, and $2^(n^delta)$ bottom gates.

4. *100% Deterministic $CAPP$ at polynomial rank $ell^alpha$ (Theorem 4).* Replacing the nondeterministic simplex verifier with an asymmetric variable split $(ell_1, ell_2) = (ell - k - ell^beta, ell^beta)$ ($beta = (1 - alpha) \/ 2$), a deterministic greedy hitting-set $(1\/r)$-cutting over canonical simplices of the actual shifted query hyperplanes, exact power-of-$2$ multiplicative weights, and Simulation of Simplicity yields a *100% deterministic* $2^(ell - Omega(ell^delta))$-time constant-error ($(1\/10)$)-$CAPP$ algorithm for $ACC^0_(d_0)[m](2^(ell^delta)) compose PTF_2^("rank" <= ell^alpha,\; "bit-len" <= 2^(ell^delta))$ for every $alpha in (0, 1\/3)$ (noting honestly that upgrading from constant-error $(1\/10)$-$CAPP$ to $1\/S$-error strong average-case $NQP \/ ENP$ transfers or $PRG$s remains open).

5. *Hybrid low-rank + sub-quadratic $ell^(2-epsilon)$-sparse $PTF_2$ deterministic $CAPP$ (Theorem 5).* Absorbing diagonal terms $x_i^2 = x_i$ into the linear part (so the sparse component $S_g$ is strictly zero-diagonal) and combining a Matching-Rank Lemma ($rank(S) <= 2 tau(G) <= 4 nu(G)$) with a deterministic scan over a $2 h_0$-wise independent hash family (directly testing restricted matrix rank via Gaussian elimination) and Theorem 4 yields a 100% deterministic $2^(ell - Omega(ell^delta))$-time $(1\/10)$-$CAPP$ algorithm for $ACC^0_(d_0)[m](2^(ell^delta)) compose PTF_2^(M_g = L_g + S_g,\; rank(L_g) <= ell^(alpha_0),\; nnz(S_g) <= ell^(2-epsilon))$, simultaneously handling $2^(ell^delta)$ *completely different* sub-quadratic sparse graphs (leaping from SSTT15's $O(n)$ sparsity to $n^(2-epsilon)$).

A partial formalization of the paper's core algebraic and combinatorial lemmas (halfspace lift, tie-safe convexity soundness, shrunk-simplex interior crossing, projection rank, Waring cross-rank, wire-rank exponent tradeoff, and vertex-cover rank) is machine-checked in Lean 4.36 (`Acc0Ptf2.lean`, 9 verified theorems, zero `sorry`, zero warnings), while the geometric cutting, algorithmic, and complexity-theoretic reductions are proved on paper.

= Introduction and main results

A central milestone of modern circuit complexity is Williams's algorithmic method \[1, 2\], which established $NEXP subset.not ACC^0$ and $NEXP subset.not ACC^0 compose THR$. Subsequent breakthroughs strengthened these separations to $NQP subset.not ACC^0 compose THR$ in the worst case (Murray and Williams \[3\]) and to strong average-case hardness $1\/2 + 2^(-log^a n)$ (Chen and Ren \[4, 5\]), while Chen, Lyu, and Williams \[6\] and Chen and Lyu \[7\] established almost-everywhere average-case $ENP$ separations against $ACC^0 compose THR$ and low-$bb(F)_2$-rank approximations.

Despite this progress, lifting these lower bounds from linear threshold gates ($THR = PTF_1$) to *quadratic* polynomial threshold gates ($PTF_2$) has remained a formidable open problem. Unlike a linear threshold gate $g(x_1, x_2) = [L_1(x_1) + L_2(x_2) >= theta]$—which decomposes additively across any bipartition $(x_1, x_2)$ and admits one-dimensional sorting or sweep-line bucketing—a quadratic threshold gate
$ g(x) = [x^T M_g x + w_g^T x + theta_g >= 0] $
contains up to $binom(n, 2)$ bilinear cross-monomials $x_(1,i) x_(2,j)$. Prior non-trivial algorithms for $PTF_2$ (such as Sakai, Seto, Tamaki, and Teruyama \[8\]) required either small fan-in, low total weight, or restricted polynomial structure, and did not yield $NQP$ separations against $ACC^0 compose PTF_2$ with exponential weights and dense $Omega(n^2)$-monomial quadratic forms.

In this paper, we resolve this frontier for $PTF_2$ (and higher-degree $PTF_k$) gates of bounded per-gate matrix rank or cross-partition rank, obtaining both an unconditional $NQP$ separation against $ACC^0 compose PTF_2$ (Theorem 1) and polynomial-cross-rank $ENP$ separations with *arbitrary real weights*, *zero margin*, and *arbitrary full-rank intra-block quadratic forms* (Theorems 2 and 3).

== Circuit models and rank measures

Let $n >= 1$ be the input length.
- A _degree-$2$ polynomial threshold gate_ ($PTF_2$) computes $g(x) = [x^T M_g x + w_g^T x + theta_g >= 0]$ on $x in {0, 1}^n$, where $M_g in RR^(n times n)$ is a symmetric matrix, $w_g in RR^n$, and $theta_g in RR$. Its _per-gate symmetric matrix rank_ is $rank(M_g)$. When $M_g, w_g, theta_g$ are integers, its _integer bit-length_ is $max(ceil(log_2(2 + norm(M_g)_infinity)), ceil(log_2(2 + norm(w_g)_infinity)), ceil(log_2(2 + |theta_g|)))$.
- Given a *single common balanced bipartition* $x = (x_1, x_2) in {0,1}^(n_1) times {0,1}^(n_2)$ ($n_1 = floor(n\/2)$, $n_2 = ceil(n\/2)$) shared by all bottom gates of the circuit, write any $PTF_2$ gate as
$ g(x_1, x_2) = [Q_(g,1)(x_1) + x_1^T A_g x_2 + Q_(g,2)(x_2) >= 0], $
where $Q_(g,1)(x_1)$ and $Q_(g,2)(x_2)$ are arbitrary quadratic forms on $x_1$ and $x_2$ alone (including linear and constant terms) and $A_g in RR^(n_1 times n_2)$ is the off-diagonal cross-interaction matrix. We call $rank(A_g)$ the _cross-rank_ of $g$ (with respect to the common bipartition $(x_1, x_2)$). Note that $rank(A_g) <= rank(M_g)$ for *every* bipartition, while $Q_(g,1)$ and $Q_(g,2)$ can have full rank $floor(n\/2)$ even when $rank(A_g) = 0$ or $1$.
- A _degree-$k$ polynomial threshold gate_ ($PTF_k$) computes $g(x) = [p_g(x) >= 0]$ for a degree-$k$ polynomial $p_g : {0,1}^n -> RR$. We measure its structured complexity by three standard tensor ranks:
  1. _Waring rank_ $R$: $p_g(x) = theta_g + sum_(s=1)^R c_s (ell_s(x))^(k_s)$ with $k_s <= k$ and affine forms $ell_s(x)$;
  2. _CP (Candecomp/Parafac) rank_ $R$: $p_g(x) = theta_g + sum_(s=1)^R c_s product_(j=1)^(k_s) ell_(s,j)(x)$ with $k_s <= k$;
  3. _Tucker rank_ $R$: $p_g(x) = q_g(L_1(x), dots, L_R(x))$ where $q_g$ is an arbitrary degree-$k$ polynomial in $R$ affine forms $L_1, dots, L_R$.
- An $ACC^0_(d_0)[m](S)$ circuit has depth at most $d_0$, size at most $S$, and unbounded fan-in $AND$, $OR$, $NOT$, and $MOD_m$ gates. An $AC^0[2]_(D_0)[S_0]$ circuit has depth at most $D_0$, size at most $S_0$, and unbounded fan-in $AND$, $OR$, $XOR$, and $NOT$ gates.
- A _depth-$d$ $(THR union SYM)^(d-1) compose PTF_2$ circuit with optional $AC^0[2]_(D_0)[S_0]$ subcircuits_ ($d >= 3$) consists of a bottom layer (Layer $1$) of $PTF_2$ gates, $d-1$ upper layers (Layers $2, dots, d$) of completely unrestricted arbitrary-real-weight linear threshold ($THR$) and arbitrary symmetric ($SYM$) gates, and optional $AC^0[2]_(D_0)[S_0]$ subcircuits placed between Layer $i$ and Layer $i+1$ for each $1 <= i <= d-2$ and/or above Layer $d$ (with a single Layer-$d$ output gate, or up to $S_d <= S_0$ Layer-$d$ gates when an $AC^0[2]_(D_0)[S_0]$ subcircuit is placed above Layer $d$). Arbitrary skip connections from inputs or earlier layers and parallel-wire multiplicities are allowed. We charge *zero wires* to Layer $1$, measuring only the total incoming wires $W = sum_(j=2)^d W_j$ into Layers $2, dots, d$ (explicitly counting skip connections and parallel-wire multiplicities).

== Main theorems

*Theorem 1 (Unconditional worst-case $NQP$ separation against $ACC^0 compose PTF_2$ and $ACC^0 compose PTF_k$).* _For all constants $a, b, d_0, m >= 1$,_
$ NQP subset.not ACC^0_(d_0)[m](2^(log^a n)) compose PTF_2^("per-gate symmetric matrix rank" <= log^b n,\; "integer bit-length" <= 2^(log^a n)). $
_The identical worst-case $NQP$ separation holds for $ACC^0_(d_0)[m](2^(log^a n)) compose PTF_k$ whenever each bottom $PTF_k$ gate has integer coefficients of bit-length $<= 2^(log^a n)$ and satisfies either (even over $RR$):_
- _Waring rank $R$ with $(k - 1) R <= log^b n$;_
- _CP rank $R$ with $(2^k - 2) R <= log^b n$; or_
- _Tucker rank $R$ with $binom(R + k - 1, k - 1) - 1 <= log^b n$._

*Remark (Honest boundary on strong average-case $NQP$).* Because our $CAPP$ algorithm uses Ajtai's constant-depth approximate counter (which achieves constant additive error $1\/20$, yielding $(1\/10)$-$CAPP$), Theorem 1 invokes Murray–Williams \[3\] for a worst-case $NQP$ separation. Upgrading Theorem 1 to strong average-case $1\/2 + 2^(-log^a n)$ hardness via Chen–Ren \[4, 5\] would require $1\/S$-error (rather than constant-error) $CAPP$, which remains open.

*Why Theorem 1 genuinely advances Williams (2014) and Murray–Williams (2018).*
First, the rank bound is *per-gate*, not global: a circuit of size $S = 2^(log^a n)$ may contain $S$ bottom $PTF_2$ gates with *completely distinct* quadratic forms $M_1, dots, M_S$, spanning *full global rank $n$* across the layer, with *zero margin* and *dense $Omega(n^2)$ nonzero quadratic monomials* per gate.
Second, even *constant rank* ($1$ or $2$) already strictly transcends linear threshold gates and computes fundamental nonlinear arithmetic primitives. Consider *exact $n$-bit integer multiplication verification* $A dot B = C$ (with $4 | n$), where $A = sum_(i=0)^(n\/4 - 1) 2^i a_i$ ($n\/4$ bits), $B = sum_(j=0)^(n\/4 - 1) 2^j b_j$ ($n\/4$ bits), and $C = sum_(k=0)^(n\/2 - 1) 2^k c_k = C_("low") + 2^(n\/4) C_("high")$ ($n\/2$ bits, split evenly into $n\/4$-bit halves $c_("low")$ and $c_("high")$, for $n\/4 + n\/4 + n\/2 = n$ total input bits). The quadratic polynomial
$ P(a, b, c) = A dot B - C = sum_(i, j) 2^(i+j) a_i b_j - sum_(k=0)^(n\/2 - 1) 2^k c_k $
has symmetric matrix $M = frac(1, 2)(u v^T + v u^T)$ of rank $2$ (and cross-rank $1$ across the *balanced* bipartition $(a, c_("low"))$ vs. $(b, c_("high"))$, with $Omega(n^2)$ dense monomials and bit-length $O(n)$), so $A dot B = C$ is computed via the double inequality $P(a, b, c) >= 0$ and $-P(a, b, c) >= 0$—the $AND$ of *two* symmetric rank-$2$ $PTF_2$ gates $[P(a, b, c) >= 0] and [-P(a, b, c) >= 0]$! Likewise, any threshold of a squared linear form $[(sum_(i=1)^n w_i x_i)^2 >= theta]$ has symmetric matrix $w w^T$ of rank $1$ yet $binom(n, 2)$ nonzero quadratic terms.

Our second and third theorems remove both the integer bit-length restriction and the intra-block rank restriction completely, yielding *almost-everywhere* strong average-case lower bounds in $ENP$ against *polynomial* cross-rank $r_0 = n^alpha$ and $r_0 = n^(1 - epsilon')$ (measured with respect to a single common balanced bipartition $(x_1, x_2)$ shared by all bottom gates).

*Theorem 2 (Unified $ENP$ full-depth-shift wire vs. cross-rank tradeoff).* _For every constant integer $d >= 3$, constant $D_0 >= 1$, real $alpha in [0, 1)$, and $epsilon > 0$, there exist $delta = delta(d, D_0, alpha, epsilon) > 0$ and a language $L in ENP$ such that for all sufficiently large $n$, $L_n$ cannot be $(1\/2 + exp(-n^delta))$-approximated by any completely unrestricted arbitrary-real-weight depth-$d$ $(THR union SYM)^(d-1) compose PTF_2$ circuit with:_
- _up to $2^(n^delta)$ uncharged Layer-1 $PTF_2$ gates of cross-rank $<= n^alpha$ with respect to the common balanced bipartition $(x_1, x_2)$ (with arbitrary real weights, zero margin, and arbitrary full-rank intra-block quadratic forms $Q_(g,1)(x_1), Q_(g,2)(x_2)$);_
- _a single Layer-$d$ output gate—or, when an optional $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuit is placed above Layer $d$, up to $2^(n^delta)$ Layer-$d$ gates—and optional $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuits between Layer $i$ and Layer $i+1$ for every $1 <= i <= d-2$ and/or above Layer $d$;_
- _arbitrary skip connections and parallel-wire multiplicities, with total incoming wires $W = sum_(j=2)^d W_j <= n^((1 - alpha)(1 + 1\/(2^(d-2) - 1)) - epsilon)$ across Layers $2, dots, d$._
_In particular, this achieves almost-quadratic $W = W_2 + W_3 <= n^(2(1 - alpha) - epsilon)$ wires at $d = 3$ (which also subsumes $d = 2$ at the same threshold), $W <= n^((4\/3)(1 - alpha) - epsilon)$ at $d = 4$, and $W <= n^((8\/7)(1 - alpha) - epsilon)$ at $d = 5$. Setting $beta_(d-1) := 1 - 2^(-(d-2))$, whenever the cross-rank satisfies $r_0 <= n^(beta_(d-1) epsilon \/ 4)$, the circuit preserves the full depth-shifted $W <= n^(1 + 1\/(2^(d-2)-1) - epsilon)$ superlinear wire lower bound ($n^(2-epsilon)$ at $d=3$, $n^(4\/3 - epsilon)$ at $d=4$, $n^(8\/7 - epsilon)$ at $d=5$)._

*Theorem 3 (High cross-rank $r_0 = n^(1-epsilon')$ for $ENP$ vs. $AC^0[2] compose PTF_2$).* _For every constant $D_0 >= 1$ and $epsilon' > 0$, there exist $delta = delta(D_0, epsilon') > 0$ and a language $L in ENP$ such that for all sufficiently large $n$, $L_n$ cannot be $(1\/2 + exp(-n^delta))$-approximated by any $AC^0[2]_(D_0)[2^(n^delta)] compose PTF_2$ circuit with up to $2^(n^delta)$ bottom $PTF_2$ gates of cross-rank $<= n^(1-epsilon')$ with respect to the common balanced bipartition $(x_1, x_2)$, arbitrary real weights, zero margin, and arbitrary full-rank intra-block quadratic forms $Q_(g,1)(x_1), Q_(g,2)(x_2)$._

Our fourth and fifth theorems completely derandomize the geometric partitioning engine of Theorem 1, replacing Merlin's nondeterministic witness with a *100% deterministic* $CAPP$ algorithm at *polynomial* per-gate rank $ell^alpha$ ($alpha in (0, 1\/3)$) and extending it to hybrid low-rank plus sub-quadratic $ell^(2 - epsilon)$-sparse $PTF_2$ gates.

*Theorem 4 (100% Deterministic $CAPP$ at polynomial rank $ell^alpha$).* _For every constant $d_0, m >= 1$ and $alpha in (0, 1\/3)$, there exists $delta = delta(d_0, m, alpha) > 0$ such that there is a 100% deterministic algorithm that, given any circuit $C in ACC^0_(d_0)[m](2^(ell^delta)) compose PTF_2$ on $ell$ inputs where each bottom gate has per-gate symmetric matrix rank $<= ell^alpha$ and integer bit-length $<= 2^(ell^delta)$, approximates $Pr_(x in {0,1}^ell) [C(x) = 1]$ to within constant additive error $1\/10$ in deterministic time $2^(ell - Omega(ell^delta))$._
_Remark (Honest boundary on lower-bound transfers):_ Plugging Theorem 4's deterministic $(1\/10)$-$CAPP$ algorithm into Murray–Williams \[3, Theorem 1.2\] immediately recovers Theorem 1's worst-case $NQP$ separation without nondeterminism. By contrast, Williams's $NEXP$ transfer \[2\] requires exact SAT/counting rather than constant-error $CAPP$, and upgrading to Chen–Lyu–Williams \[6\] almost-everywhere strong average-case ($1\/2 + 2^(-n^epsilon)$) $ENP \/ QPNP$ lower bounds or $PRG$s would require $1\/S$-error (rather than constant-error $1\/10$) $CAPP$, which remains open.

*Theorem 5 (100% Deterministic $CAPP$ for hybrid low-rank + sub-quadratic $ell^(2-epsilon)$-sparse $PTF_2$).* _For every constant $d_0, m >= 1$ and $epsilon in (0, 1)$, there exist $alpha_0 = alpha_0(d_0, m, epsilon) > 0$ and $delta = delta(d_0, m, epsilon) > 0$ and a 100% deterministic algorithm that, given any circuit $C in ACC^0_(d_0)[m](2^(ell^delta)) compose PTF_2$ on $ell$ inputs where each bottom gate $g$ (after absorbing diagonal terms $x_i^2 = x_i$ into the linear vector $w_g$) has symmetric matrix $M_g = L_g + S_g$ with $rank(L_g) <= ell^(alpha_0)$, $S_g$ strictly zero-diagonal with $nnz(S_g) <= ell^(2 - epsilon)$ (a *completely different* sparse graph per gate across all $2^(ell^delta)$ gates), and integer bit-length $<= 2^(ell^delta)$, approximates $Pr_(x in {0,1}^ell) [C(x) = 1]$ to within constant additive error $1\/10$ in deterministic time $2^(ell - Omega(ell^delta))$. Moreover, the algorithm does not require access to the decomposition $(L_g, S_g)$: it directly tests the restricted matrix rank on each candidate variable subset._

Theorem 5 leaps from the $O(n)$-sparsity barrier of Sakai–Seto–Tamaki–Teruyama \[8\] all the way to *sub-quadratic* $n^(2 - epsilon)$ sparsity, simultaneously across $2^(n^delta)$ distinct sparse graphs plus a polynomial-rank dense component. Moreover, replacing each sparse graph by the $2$-shadow of a degree-$k$ hypergraph yields a sharp sub-quadratic sparsity threshold for *all* constant degrees $k >= 2$:

*Corollary 5.1 (Sharp $ell^(2 - epsilon)$ sparsity threshold for all constant degrees $k >= 2$).* _For every constant $k >= 2$, $d_0, m >= 1$, and $epsilon in (0, 1)$, there exist $alpha_0, delta > 0$ and a 100% deterministic $2^(ell - Omega(ell^delta))$-time $(1\/10)$-$CAPP$ algorithm for $ACC^0_(d_0)[m](2^(ell^delta)) compose PTF_k$ where each bottom gate is a sum of a CP-rank $<= ell^(alpha_0)$ degree-$k$ polynomial and at most $ell^(2 - epsilon)$ arbitrary monomials of degree $<= k$ (distinct across all $2^(ell^delta)$ gates), with integer bit-length $<= 2^(ell^delta)$. Furthermore, the $ell^(2 - epsilon)$ threshold is provably sharp for every $k >= 3$: homogeneous $PTF_k$ gates with at most $ell^2 \/ 2$ monomials already embed unrestricted dense $ACC^0 compose PTF_2$ via multiplying by $product_(t=1)^(k-2) x_t$._

We note honestly that transferring Theorem 5 and Corollary 5.1's deterministic $CAPP$ algorithms to circuit lower bounds for $ENP$ or $NQP$ requires $O(1)$-fanout PCP / projection queries, because general $1$-local projections can replicate variables and blow up sparsity.

Table 1 compares our results with prior separations for $ACC^0 compose THR$, $PTF_2$, and $ENP$ threshold circuits.

#block(breakable: false)[
#set text(size: 8.8pt)
#align(center)[
#table(
  columns: (14%, 21%, 22%, 18%, 25%),
  stroke: 0.45pt,
  inset: 4pt,
  [*Reference*], [*Circuit class*], [*Bottom gate degree / rank*], [*Weights / margin*], [*Hard class & hardness*],
  [Williams 14 \[2\]], [$ACC^0 compose THR$], [deg $1$ (linear)], [Arbitrary real], [$NEXP$, worst-case],
  [SSTT15 \[8\]], [$PTF_2$ (single / small)], [deg $2$, bounded weight/deg], [Small integer], [SAT algorithm],
  [MW18 \[3\]], [$ACC^0 compose THR$], [deg $1$ (linear)], [Arbitrary real], [$NQP$, worst-case],
  [CR20/22 \[4, 5\]], [$ACC^0 compose THR$], [deg $1$ (linear)], [Arbitrary real], [$NQP$, $1\/2 + 2^(-log^a n)$],
  [CLW20 \[6\], CL21 \[7\]], [$ACC^0 compose THR$, $TC^0$], [deg $1$ (linear)], [Arbitrary real], [$ENP$, a.e. $1\/2 + 2^(-n^delta)$],
  [*Theorem 1*], [*$ACC^0 compose PTF_2 \/ PTF_k$*], [*deg $2$ (rank $<= log^b n$), deg $k$*], [*Int. bit-len $<= 2^(log^a n)$, 0 margin*], [*$NQP$, worst-case*],
  [*Theorem 2*], [*$(THR union SYM)^(d-1) compose PTF_2$ + $AC^0[2]$ ($d >= 3$)*], [*deg $2$, cross-rank $<= n^alpha$, full $Q_1, Q_2$*], [*Arbitrary real, 0 margin*], [*$ENP$, a.e. $1\/2 + e^(-n^delta)$, \ $W <= n^((1-alpha)(1 + 1\/(2^(d-2)-1)) - epsilon)$*],
  [*Theorem 3*], [*$AC^0[2] compose PTF_2$*], [*deg $2$, cross-rank $<= n^(1-epsilon')$, full $Q_1, Q_2$*], [*Arbitrary real, 0 margin*], [*$ENP$, a.e. $1\/2 + e^(-n^delta)$*],
  [*Theorem 4*], [*$ACC^0 compose PTF_2$*], [*deg $2$, rank $<= ell^alpha$ ($alpha < 1\/3$)*], [*Int. bit-len $<= 2^(ell^delta)$, 0 margin*], [*100% Det. $(1\/10)$-$CAPP$ in $2^(ell - Omega(ell^delta))$*],
  [*Theorem 5*], [*$ACC^0 compose PTF_2$ (hybrid)*], [*$M_g = L_g + S_g$, $rank(L_g) <= n^(alpha_0)$, $nnz(S_g) <= n^(2-epsilon)$*], [*Int. bit-len $<= 2^(n^delta)$, 0 margin*], [*100% Det. $(1\/10)$-$CAPP$ in $2^(ell - Omega(ell^delta))$*],
)
]
]

= Cross-partition halfspace lift, rational factorization, and projection closure

We begin by establishing the algebraic core shared by all three theorems: lifting a rank-$r_0$ quadratic threshold gate to a linear halfspace in $RR^(r_0 + 1)$, controlling exact rational bit-lengths via Cramer's rule and Hadamard's inequality, proving projection closure under $1$-local projections, and bounding the cross-rank of Waring-, CP-, and Tucker-structured $PTF_k$ gates.

*Lemma 1 (Cross-partition halfspace lift in $RR^(r_0 + 1)$).* _Let $x = (x_1, x_2) in RR^(n_1) times RR^(n_2)$, let $A_g = U_g V_g^T in RR^(n_1 times n_2)$ with $U_g in RR^(n_1 times r_0)$ and $V_g in RR^(n_2 times r_0)$, and let $f_g : RR^(n_1) -> RR$ and $h_g : RR^(n_2) -> RR$ be arbitrary functions. Define the lifted feature maps $Phi_g : RR^(n_1) -> RR^(r_0 + 1)$ and $Psi_g : RR^(n_2) -> RR^(r_0 + 1)$ by_
$ Phi_g(x_1) := (f_g(x_1), U_g^T x_1), quad Psi_g(x_2) := (1, V_g^T x_2). $
_Then for all $(x_1, x_2) in RR^(n_1) times RR^(n_2)$,_
$ f_g(x_1) + x_1^T (U_g V_g^T) x_2 + h_g(x_2) = ⟨ Phi_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2). $
_Consequently, the $PTF_2$ gate $g(x_1, x_2) = [f_g(x_1) + x_1^T A_g x_2 + h_g(x_2) >= 0]$ is identically equal to the $(r_0 + 1)$-dimensional halfspace indicator $[⟨ Phi_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2) >= 0]$._

*Proof.* Expanding the inner product in $RR^(r_0 + 1)$ gives
$ ⟨ Phi_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2) = f_g(x_1) dot 1 + ⟨ U_g^T x_1, V_g^T x_2 ⟩ + h_g(x_2) = f_g(x_1) + x_1^T (U_g V_g^T) x_2 + h_g(x_2). $
This identity is formally verified in Lean 4.36 (`Acc0Ptf2.cross_partition_halfspace_lift`). #h(1fr) $square$

Notice how Lemma 1 absorbs the *entire* intra-block quadratic form $f_g(x_1) = Q_(g,1)(x_1)$ into a single extra coordinate of $Phi_g(x_1)$, while $h_g(x_2) = Q_(g,2)(x_2)$ becomes the affine threshold offset of the hyperplane defined by $x_2$. Thus $Q_(g,1)$ and $Q_(g,2)$ can have arbitrary full rank without increasing the geometric dimension $d_0 := r_0 + 1$.

For Theorem 1, we require an *explicit, deterministic, polynomial-time rational factorization* $A_g = U_g V_g^T$ with tightly bounded bit-length so that all subsequent geometric verification can run in exact rational arithmetic over $QQ$.

*Lemma 2 (Exact rational rank factorization and bit-length).* _Let $A_g in ZZ^(n_1 times n_2)$ be an integer matrix of rank $r_0 >= 1$ whose entries have bit-length at most $B$ (i.e., $|(A_g)_(i,j)| <= 2^B$). Then in deterministic time $poly(n_1, n_2, B)$, one can compute an integer matrix $U_g in ZZ^(n_1 times r_0)$, an integer matrix $tilde(V)_g in ZZ^(n_2 times r_0)$, and a nonzero integer $Delta_g in ZZ backslash {0}$ such that $A_g = U_g (Delta_g^(-1) tilde(V)_g)^T$, where:_
1. _Every entry of $U_g$ is an entry of $A_g$ (bit-length $<= B$);_
2. _$|Delta_g| <= r_0^(r_0 \/ 2) 2^(r_0 B)$ and every entry of $tilde(V)_g$ has magnitude at most $r_0^(r_0 \/ 2) 2^(r_0 B)$;_
3. _Scaling the entire gate inequality by $|Delta_g|$ (or working over $QQ$ with common denominator $Delta_g$) yields integer-valued lifted points $tilde(Phi)_g(x_1) in ZZ^(r_0 + 1)$ and integer hyperplane coefficients $(tilde(Psi)_g(x_2), tilde(h)_g(x_2)) in ZZ^(r_0 + 2)$ of bit-length at most_
$ B_P = O(r_0 B + r_0 log r_0 + log(n_1 + n_2)) = O(r_0 B + log n). $

*Proof.* Perform fraction-free Gaussian elimination (Bareiss's algorithm) on $A_g$ to identify a set of $r_0$ linearly independent rows $R subset [n_1]$ and $r_0$ linearly independent columns $C subset [n_2]$ such that the $r_0 times r_0$ submatrix $M_0 = (A_g)_(R, C)$ is nonsingular. Set $U_g := (A_g)_(:, C) in ZZ^(n_1 times r_0)$. Because every column of $A_g$ lies in the column space of $U_g$ and the restriction to rows $R$ is an isomorphism on this $r_0$-dimensional subspace, we have the exact identity
$ A_g = U_g M_0^(-1) (A_g)_(R, :). $
Set $Delta_g := det(M_0) in ZZ backslash {0}$ and $tilde(V)_g^T := op("adj")(M_0) (A_g)_(R, :) in ZZ^(r_0 times n_2)$, where $op("adj")(M_0) = Delta_g M_0^(-1)$ is the classical adjugate matrix. By Cramer's rule, each entry of $tilde(V)_g^T$ is the determinant of an $r_0 times r_0$ matrix whose columns are columns of $A_g$ (hence entries of magnitude $<= 2^B$). By Hadamard's inequality, every $r_0 times r_0$ minor of $A_g$ has absolute value at most $(sqrt(r_0) dot 2^B)^(r_0) = r_0^(r_0 \/ 2) 2^(r_0 B)$. Thus both $|Delta_g|$ and $norm(tilde(V)_g)_infinity$ have bit-length at most $r_0 B + frac(1, 2) r_0 log_2 r_0 + 1$.

Now for any $x_1 in {0, 1}^(n_1)$ and $x_2 in {0, 1}^(n_2)$, write $Q_(g,1)(x_1)$ and $Q_(g,2)(x_2)$ with integer coefficients of bit-length $<= B$. Then $|Q_(g,1)(x_1)|, |Q_(g,2)(x_2)| <= (n_1 + n_2 + 1)^2 2^B$, $|(U_g^T x_1)_j| <= n_1 2^B$, and $|(tilde(V)_g^T x_2)_j| <= n_2 r_0^(r_0 \/ 2) 2^(r_0 B)$. Multiplying the inequality by $sign(Delta_g) Delta_g = |Delta_g| > 0$ preserves the threshold predicate identically and yields integer coordinates $tilde(Phi)_g(x_1) = (Q_(g,1)(x_1), U_g^T x_1)$ and $tilde(Psi)_g(x_2) = (|Delta_g|, sign(Delta_g) tilde(V)_g^T x_2)$ with offset $tilde(h)_g(x_2) = |Delta_g| Q_(g,2)(x_2)$, all of bit-length $B_P = O(r_0 B + r_0 log r_0 + log n)$. #h(1fr) $square$

Next, to invoke the Murray–Williams \[3\] framework (which reduces $NQP$ witnesses via Ben-Sasson–Viola \[9\] $1$-local projections), we verify that our circuit class is strictly closed under $1$-local projections.

*Lemma 3 (Closure under $1$-local projections).* _Let $g(y) = [y^T M_g y + w_g^T y + theta_g >= 0]$ be a $PTF_2$ gate on $m$ inputs with symmetric matrix $M_g in ZZ^(m times m)$ of rank $r_0$ and integer bit-length at most $B$. Let $y = P r + c$ be any $1$-local projection from $r in {0, 1}^ell$ to $y in {0, 1}^m$ (each coordinate $y_i$ is either a constant $0, 1$, a variable $r_(j(i))$, or its negation $1 - r_(j(i))$, so $P in {-1, 0, 1}^(m times ell)$ has at most one nonzero entry per row and $c in {0, 1}^m$). Then the projected gate $g'(r) := g(P r + c)$ is a $PTF_2$ gate on $r in {0, 1}^ell$ with symmetric matrix $M'_g = P^T M_g P$ satisfying:_
1. $rank(M'_g) <= rank(M_g) = r_0$;
2. _The integer bit-length of $(M'_g, w'_g, theta'_g)$ is at most $B + 2 ceil(log_2(m + 1)) + 3$._

*Proof.* Substituting $y = P r + c$ gives
$ (P r + c)^T M_g (P r + c) + w_g^T (P r + c) + theta_g = r^T (P^T M_g P) r + (w_g^T P + 2 c^T M_g P) r + (c^T M_g c + w_g^T c + theta_g). $
Clearly $M'_g = P^T M_g P$ is symmetric and integer-valued, and by submultiplicativity of matrix rank (`Acc0Ptf2.projection_rank_bound`), $rank(P^T M_g P) <= rank(P^T M_g) <= rank(M_g) = r_0$. Because each column of $P$ has at most $m$ nonzero entries in ${-1, 1}$, every entry of $P^T M_g P$ is a sum of at most $m^2$ signed entries of $M_g$ (magnitude $<= m^2 2^B$), every entry of $w'_g = P^T w_g + 2 P^T M_g c$ has magnitude $<= (2 m^2 + m) 2^B$, and $|theta'_g| <= (m^2 + m + 1) 2^B$. Thus the bit-length increases by at most $2 ceil(log_2(m + 1)) + 3$. #h(1fr) $square$

Finally, we lift higher-degree structured $PTF_k$ gates to linear halfspaces via exact cross-rank bounds.

*Lemma 4 (Cross-rank bounds and rational mixed flattening factorization for structured $PTF_k$).* _Let $x = (x_1, x_2) in {0,1}^(n_1) times {0,1}^(n_2)$ be any bipartition and let $g(x) = [p_g(x) >= 0]$ be a $PTF_k$ gate ($k >= 2$) whose multilinear polynomial $p_g in ZZ[x_1, x_2]$ has integer coefficients of bit-length at most $B$. Suppose that over $RR$ (not necessarily over $QQ$), $p_g$ has:_
1. _Waring rank $R$, setting $r_0 := (k - 1) R$;_
2. _CP rank $R$, setting $r_0 := (2^k - 2) R$; or_
3. _Tucker rank $R$, setting $r_0 := binom(R + k - 1, k - 1) - 1$._
_Then the integer mixed flattening matrix $A_g^("mix") in ZZ^(M_1 times M_2)$ of $p_g$ (indexed by nonempty multilinear monomials $x_1^alpha$ and $x_2^beta$ with $1 <= |alpha|, |beta| <= k - 1$, $M_1, M_2 <= n^k$) satisfies $rank_(QQ)(A_g^("mix")) = rank_(RR)(A_g^("mix")) <= r_0$. Consequently, applying Lemma 2 deterministically in time $poly(n^k, B)$ to $A_g^("mix")$ yields an **exact rational** cross-partition halfspace lift $p_g(x_1, x_2) = f_g(x_1) + ⟨ u_g(x_1), v_g(x_2) ⟩ + h_g(x_2)$ in $QQ^(r_0 + 1)$ with common denominator $D_g = |Delta_g| in ZZ_(>0)$ and cleared-denominator integer coordinates of bit-length $B_P = O(r_0 B + r_0 log r_0 + k log n)$, without requiring the Waring/CP/Tucker decomposition itself to be rational or explicitly given. Moreover, all three rank measures are non-increasing under $1$-local projections $y = P r + c$ (since affine forms compose to affine forms)._

*Proof.* Separate $p_g(x_1, x_2) = f_g(x_1) + p_g^("mix")(x_1, x_2) + h_g(x_2)$, where $f_g$ collects pure-$x_1$ monomials, $h_g$ collects pure-$x_2$ monomials and the constant term, and $p_g^("mix")(x_1, x_2) = sum_(alpha, beta) (A_g^("mix"))_(alpha, beta) x_1^alpha x_2^beta$ collects all mixed monomials ($1 <= |alpha|, |beta|$ and $|alpha| + |beta| <= k$). We first bound $rank_(RR)(A_g^("mix")) <= r_0$ from the real decomposition:

For (1), each summand $c_s (ell_s(x))^(k_s)$ splits as $c_s (a_s(x_1) + b_s(x_2))^(k_s)$ where $a_s$ is linear in $x_1$ and $b_s$ is affine in $x_2$. By the binomial theorem (`Acc0Ptf2.waring_cross_rank_bound`),
$ (a_s + b_s)^(k_s) - a_s^(k_s) - b_s^(k_s) = sum_(j=1)^(k_s - 1) binom(k_s, j) a_s^j b_s^(k_s - j), $
which contributes at most $k_s - 1 <= k - 1$ rank-$1$ matrices to $A_g^("mix")$ (after reducing $x_i^2 = x_i$ multilinearily on ${0, 1}^n$), giving $rank_(RR)(A_g^("mix")) <= (k - 1) R$.

For (2), each rank-$1$ tensor $c_s product_(j=1)^(k_s) (a_(s,j)(x_1) + b_(s,j)(x_2))$ expands over subsets $I subset.eq [k_s]$ into $2^(k_s)$ products. The empty subset $I = emptyset$ depends only on $x_2$ and the full subset $I = [k_s]$ depends only on $x_1$, leaving at most $2^(k_s) - 2 <= 2^k - 2$ rank-$1$ cross-terms per summand and $rank_(RR)(A_g^("mix")) <= (2^k - 2) R$.

For (3), write $L_j(x_1, x_2) = A_j(x_1) + B_j(x_2)$ for $j = 1, dots, R$. Expanding the degree-$k$ polynomial $q_g(A_1 + B_1, dots, A_R + B_R)$ in powers of $A_1, dots, A_R$ gives
$ q_g(A + B) = q_g(0 + B) + sum_(|alpha| = k) c_alpha A^alpha + sum_(1 <= |alpha| <= k - 1) A^alpha dot r_alpha(B), $
where the pure-$B$ term $q_g(B)$ and degree-$k$ pure-$A$ terms contribute zero to $A_g^("mix")$. The remaining multi-indices $alpha in NN^R$ satisfy $1 <= |alpha| <= k - 1$, whose count is exactly $binom(R + k - 1, k - 1) - 1$, giving $rank_(RR)(A_g^("mix")) <= binom(R + k - 1, k - 1) - 1$.

Finally, because matrix rank is invariant under the field extension $QQ subset.eq RR$, we have $rank_(QQ)(A_g^("mix")) = rank_(RR)(A_g^("mix")) <= r_0$. Applying Lemma 2 deterministically to the integer matrix $A_g^("mix") in ZZ^(M_1 times M_2)$ (of entry bit-length $<= B$ and dimensions $M_1, M_2 <= n^k$) produces an exact rational factorization $A_g^("mix") = U_g (Delta_g^(-1) tilde(V)_g)^T$ in time $poly(n^k, B)$ with common denominator $D_g = |Delta_g|$ and cleared-denominator integer lifted coordinates of bit-length $B_P = O(r_0 B + r_0 log r_0 + k log n)$. #h(1fr) $square$

= Exact-constant Matoušek simplicial partition and tie-safe shrunk-simplex verifier

A critical subtlety in high-dimensional computational geometry is that standard textbook statements of Matoušek's simplicial partition theorem \[10\] hide unspecified dimension-dependent factors $C(d_0)$ (often $d_0^(O(d_0))$ or $d_0!$ if one triangulates a bounding hypercube). Because our dimension $d_0 = r_0 + 1$ grows with $n$—polylogarithmically in Theorem 1 ($d_0 <= log^b n + 1$) and polynomially in Theorem 4 ($d_0 <= ell^alpha + 1$)—we *must* keep every dependence on $d_0$ completely explicit and polynomial in $d_0$.

We achieve this by (i) ensuring *strict general position and strict margin* via a half-grid shift plus Vandermonde moment-curve perturbation (eliminating repeated or collinear points completely with zero error), (ii) bounding all points inside a *single rational bounding simplex* $Delta_0 subset RR^(d_0)$ (so zero hypercube-triangulation $d_0!$ blowup ever occurs), (iii) applying a self-contained multiplicative-weights + cutting construction with explicit $O(d_0^2 (log d_0) log(d_0 t^(1\/d_0)))$ constant, and (iv) verifying the resulting partition over $QQ$ using *shrunk closed simplices* $Delta'_(g,p) subset intop(Delta_(g,p))$ that are 100% tie-safe.

== Exact-constant Matoušek simplicial partition inside a single bounding simplex

Let $P subset RR^(d_0)$ be a finite point set of size $N_1 = |P|$ ($d_0 >= 2$) whose coordinates lie in $[-M_0, M_0]$ (for Theorem 1, $M_0 <= 2^(B_P)$). Define the *single bounding simplex*
$ Delta_0 := { q in RR^(d_0) : q_j >= -M_0 - 1 " for all " j in [d_0], quad sum_(j=1)^(d_0) q_j <= d_0 (M_0 + 1) + 1 }. $
Every point $q in [-M_0, M_0]^(d_0)$ lies strictly in the interior $intop(Delta_0)$, and $Delta_0$ has exactly $d_0 + 1$ vertices with integer coordinates of bit-length $B_P + O(log d_0)$.

*Proposition 6 (Exact-constant Matoušek simplicial partition in strict general position).* _Let $d_0 >= 2$, $S' >= 1$, and $t >= 2$ satisfy $t^(1\/d_0) >= 2 C_3 d_0^2 (log_2 d_0) log_2(d_0 t^(1\/d_0))$. For each $g in [S']$, let $P_g = {p_(g,1), dots, p_(g, N_1)} subset intop(Delta_0) subset RR^(d_0)$ be a set of $N_1 >= 2 d_0$ distinct points in **strict general position** (no $d_0 + 1$ points lie on a common hyperplane), and let $H_g$ be a finite multiset of $|H_g| = N_2 >= 2$ query hyperplanes in $RR^(d_0)$ such that no $h in H_g$ passes through any point of $P_g$. Then for each $g in [S']$, there exists a partition of $P_g$ into $t$ subsets $P_(g,1), dots, P_(g,t)$ together with $t$ closed simplices $Delta_(g,1), dots, Delta_(g,t) subset.eq Delta_0$ such that:_
1. _For every $p in [t]$, $P_(g,p) subset.eq Delta_(g,p)$ (closed-simplex assignment, breaking any internal diagonal ties arbitrarily) and $|P_(g,p)| <= ceil(2 N_1 \/ t)$;_
2. _Every hyperplane $h in H_g$ strictly separates the vertices of at most $kappa$ simplices among $Delta_(g,1), dots, Delta_(g,t)$, where_
$ kappa <= c_(d_0)(t) dot t^(1 - 1\/d_0) + log_2(N_2) + 1, quad c_(d_0)(t) = C_1 d_0^2 (log_2 d_0) log_2(d_0 t^(1\/d_0)) $
_for an absolute constant $C_1 > 0$ independent of $d_0, N_1, N_2, t, S'$;_
3. _Consequently, for every fixed choice of hyperplanes $(h_g)_(g in [S'])$ with $h_g in H_g$ (one per gate), the fraction of indices $i in [N_1]$ for which at least one gate $g in [S']$ has $p_(g,i) in P_(g,p)$ with $h_g$ strictly separating $Delta_(g,p)$ is at most_
$ Err <= (2 S' (log_2(N_2) + 1)) / t + 4 S' c_(d_0)(t) dot t^(-1\/d_0). $

*Proof.* Fix a gate $g in [S']$ and drop the subscript $g$. We construct the $t$ pairs $(P_p, Delta_p)$ iteratively using Matoušek's multiplicative-weights cutting scheme \[10\] restricted to the single bounding simplex $Delta_0$.

_Step 1 (Weighting the actual query hyperplanes directly)._ We take the test family to be the actual query multiset $cal(T) := H_g$ itself, of size $|cal(T)| = N_2$ (crucially, we do *not* collapse sample-equivalent hyperplanes into a single representative, because two hyperplanes inducing the same bipartition of $P_g$ can nevertheless cross different enclosing simplices $Delta_p$). By hypothesis, no $h in cal(T)$ passes through any point of $P_g$.

_Step 2 (Exact-constant $(1\/r)$-cutting inside $Delta_0$ via full-flag canonical triangulation)._ Given any positive weight distribution $w$ on $cal(T) = H_g$ (total weight $W = sum_(h in cal(T)) w(h)$) and a cutting parameter $r >= 2$, sample a random subset $R subset.eq cal(T)$ of size $m = ceil(C_0 d_0^2 (log_2 d_0) r log_2(d_0 r))$ i.i.d. proportional to $w$, and form the canonical bottom-vertex triangulation $cal(K)(R)$ of the arrangement $cal(A)(R)$ clipped to $Delta_0$ (Clarkson \[11\], Chazelle–Friedman \[12\]). In the arrangement of $m' = m + d_0 + 1$ hyperplanes (from $R union partial Delta_0$), each $d_0$-simplex of the canonical bottom-vertex triangulation $cal(K)(R)$ corresponds to a full flag of faces $(F_0 subset F_1 subset dots subset F_(d_0))$, whose count is bounded by
$ M(r) <= d_0! dot 2^(d_0) binom(m + d_0 + 1, d_0) <= (2 e (m + d_0 + 1))^(d_0) = (O(m + d_0))^(d_0) <= (C_3 d_0^2 (log_2 d_0) r log_2(d_0 r))^(d_0). $
Because the closed simplices of $cal(K)(R)$ cover $Delta_0$, we assign each point $p in P$ to a *closed simplex* $Delta in cal(K)(R)$ containing $p$ (internal diagonal ties on triangulation facets are possible and broken arbitrarily). Crucially, since no query hyperplane $h in cal(T)$ passes through any point of $P$, whenever $h$ does not strictly separate the vertices of $Delta$, either $h(v) >= 0$ for all vertices $v$ of $Delta$ (so $h(p) >= 0$, hence $h(p) > 0$, for every assigned $p in P inter Delta$) or $h(v) <= 0$ for all vertices $v$ of $Delta$ (so $h(p) <= 0$ by convexity, hence $h(p) < 0$ strictly by the non-incidence / query margin!). By standard $epsilon$-net / Clarkson sampling bounds for regions defined by at most $d_0 (d_0 + 1)$ hyperplanes (VC-dimension $O(d_0^2 log d_0)$), with probability at least $1\/2$ every simplex $Delta in cal(K)(R)$ is strictly separated by hyperplanes of $cal(T)$ of total $w$-weight at most $W \/ r$.

_Step 3 (Iterative multiplicative-weights peeling)._ Initialize uniform weights $w_1(h) = 1$ for all $h in cal(T)$, and let $P_("rem") <- P$ be the unassigned points. Set the target part size $s := ceil(N_1 \/ t)$. While $|P_("rem")| >= 2 s (2 C_3 d_0^2 (log_2 d_0) log_2(2 d_0))^(d_0)$, choose the largest integer $r_j >= 2$ such that $M(r_j) <= |P_("rem")| \/ (2 s)$, giving $r_j >= Omega((|P_("rem")| \/ (2 s))^(1\/d_0) \/ (d_0^2 (log_2 d_0) log_2(d_0 t^(1\/d_0))))$. By the pigeonhole principle, since $cal(K)(R_j)$ has at most $|P_("rem")| \/ (2 s)$ closed simplices covering $Delta_0$ and each point of $P_("rem")$ is assigned to one closed simplex of $cal(K)(R_j)$, there exists a closed simplex $Delta_j in cal(K)(R_j)$ assigned at least $2 s > s$ points of $P_("rem")$. Select any $s$ such points $P_j subset P_("rem") inter Delta_j$, remove $P_j$ from $P_("rem")$, and double the weight $w(h) <- 2 w(h)$ of every hyperplane $h in cal(T)$ that strictly separates $Delta_j$. Once $|P_("rem")| < 2 s (2 C_3 d_0^2 (log_2 d_0) log_2(2 d_0))^(d_0)$, partition the remaining points arbitrarily into parts of size $<= s$ each enclosed in $Delta_0$ (using $r_j = 1$); because $t^(1\/d_0) >= 2 C_3 d_0^2 (log_2 d_0) log_2(d_0 t^(1\/d_0))$, the number of such endgame parts is at most $2 (2 C_3 d_0^2 (log_2 d_0) log_2(2 d_0))^(d_0) <= O(d_0^2 (log_2 d_0) log_2(2 d_0)) dot t^(1 - 1\/d_0)$.

_Step 4 (Potential-function analysis and both error terms)._ At each main-loop step $j$, $W_(j+1) <= W_j (1 + 1 \/ r_j)$ with $|P_("rem")| >= (t - j) s$, so $1 \/ r_j = O(d_0^2 (log_2 d_0) log_2(d_0 t^(1\/d_0)) dot (t - j)^(-1\/d_0))$. Summing $1 \/ r_j$ over the main loop via $sum_(u=1)^t u^(-1\/d_0) <= 2 t^(1 - 1\/d_0)$ and adding at most $O(d_0^2 (log_2 d_0) log_2(2 d_0)) dot t^(1 - 1\/d_0)$ for the endgame steps yields
$ sum_(j=1)^t 1 / r_j <= c_(d_0)(t) dot t^(1 - 1\/d_0) / (ln 2), quad W_(t+1) <= |cal(T)| dot exp(sum_(j=1)^t 1 / r_j) <= N_2 dot 2^(c_(d_0)(t) t^(1 - 1\/d_0)). $
If a query hyperplane $h in H_g = cal(T)$ crosses $kappa$ simplices among $Delta_1, dots, Delta_t$, its final weight is $2^kappa <= W_(t+1)$; taking base-$2$ logarithms gives
$ kappa <= log_2(N_2) + c_(d_0)(t) t^(1 - 1\/d_0). $
Each crossed simplex contains at most $ceil(2 N_1 \/ t)$ points, so taking a union bound over all $S'$ gates gives the claimed error bound. #h(1fr) $square$

*Remark (Why strict general position is essential—and how integer weights guarantee it with zero error).* Without strict general position, Proposition 6 fails: if $P_g$ consists of $N_1$ repeated copies of $0$ (or $N_1$ collinear points on $H = {z_1 = 0}$), then any hyperplane $h in H_g$ passing through $0$ strictly separates every open simplex containing $0$, forcing $Err = 1$. For integer-weighted $PTF_2$ gates (Theorems 1 and 4), the following exact moment-curve perturbation eliminates repeated points, coplanarities, and boundary hits *simultaneously with zero sign error*.

*Lemma 6a (Exact general-position moment-curve perturbation for integer-weighted $PTF_2$).* _After Lemma 2's exact rational factorization $A_g = U_g V_g^T$ with common denominator $D_g := |Delta_g| in ZZ_(>0)$ ($log_2 D_g = O(r_0 B + r_0 log r_0)$), let $Phi_g(x_1) in QQ^(d_0)$ and $(Psi_g(x_2), h_g(x_2)) in QQ^(d_0 + 1)$ be the lifted points and hyperplanes (with $d_0 = r_0 + 1$). Assign each $x_1 in {0, 1}^(n_1)$ a distinct integer identifier $op("id")(x_1) in {1, dots, N_1}$, define the moment-curve vector $mu(x_1) := (op("id")(x_1), op("id")(x_1)^2, dots, op("id")(x_1)^(d_0)) in ZZ^(d_0)$, and set_
$ M_g := ceil(4 D_g dot d_0 dot N_1^(d_0) dot max_(x_2) norm(Psi_g(x_2))_infinity). $
_Then:_
1. _(Strict margin via half-grid shift)_ _For every $(x_1, x_2)$, $⟨ Phi_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2)$ is an integer multiple of $1 \/ D_g$. Hence_
$ ⟨ Phi_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2) >= 0 <==> ⟨ Phi_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2) + 1 / (2 D_g) > 0, $
_so every shifted query hyperplane $H'_g(x_2) := {z in RR^(d_0) : ⟨ z, Psi_g(x_2) ⟩ + h_g(x_2) + 1 \/ (2 D_g) = 0}$ has strict margin $>= 1 \/ (2 D_g)$ from every $Phi_g(x_1)$._
2. _(Zero-error sign preservation)_ _For every rational $delta in (0, 1 \/ M_g]$, the perturbed points $tilde(Phi)_g(x_1) := Phi_g(x_1) + delta dot mu(x_1)$ satisfy $|⟨ tilde(Phi)_g(x_1) - Phi_g(x_1), Psi_g(x_2) ⟩| <= 1 \/ (4 D_g)$, so $⟨ tilde(Phi)_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2) + 1 \/ (2 D_g)$ has the exact same strict sign (and strict margin $>= 1 \/ (4 D_g)$ from $0$) as $⟨ Phi_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2) + 1 \/ (2 D_g)$ on all pairs $(x_1, x_2)$._
3. _(Explicit rational general-position witness)_ _Among the $N_1^(d_0 + 1) + 1$ explicit rational values_
$ delta in { 1 / (M_g + j) : 0 <= j <= N_1^(d_0 + 1) } $
_(each of bit-length $O(d_0 log N_1 + r_0 B) = O(d_0 ell + r_0 B)$), at least one $delta_(g, 0)$ places all $N_1$ perturbed points $tilde(Phi)_g(x_1)$ in **100% strict general position** (all distinct, no $d_0 + 1$ coplanar) with strict margin $>= 1 \/ (4 D_g)$ from every shifted hyperplane $H'_g(x_2)$._

*Proof.* Parts (1) and (2) are immediate from $⟨ Phi_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2) in frac(1, D_g) ZZ$ and the bound $delta |⟨ mu(x_1), Psi_g(x_2) ⟩| <= (1 \/ M_g) dot d_0 N_1^(d_0) max_(x_2) norm(Psi_g(x_2))_infinity <= 1 \/ (4 D_g)$. For (3), consider any $(d_0 + 1)$-tuple of distinct inputs $x^((0)), dots, x^((d_0)) in {0, 1}^(n_1)$. The affine-independence determinant
$ Q(delta) := det mat(Phi_g(x^((0))) + delta mu(x^((0))), dots, Phi_g(x^((d_0))) + delta mu(x^((d_0))); 1, dots, 1) $
is a polynomial in $delta$ of degree at most $d_0$ whose $delta^(d_0)$-coefficient is the Vandermonde determinant $det([mu(x^((i))); 1]_(i=0)^(d_0)) = plus.minus product_(0 <= i < j <= d_0) (op("id")(x^((j))) - op("id")(x^((i)))) != 0$. Hence $Q(delta)$ is not identically zero and has at most $d_0$ roots. Summing over all $binom(N_1, d_0 + 1)$ tuples yields at most $d_0 binom(N_1, d_0 + 1) < N_1^(d_0 + 1)$ forbidden values of $delta$ in total. By the pigeonhole principle, at least one $delta_(g, 0) in {1 \/ (M_g + j) : 0 <= j <= N_1^(d_0 + 1)}$ avoids every root, placing all $N_1$ points in strict general position. #h(1fr) $square$

== Tie-safe simplex containment verifier and shrunk closed simplices

In Theorem 1, Merlin provides the simplicial partitions $(P_(g,p), Delta'_(g,p))$ and Arthur must *deterministically verify* that the partition is sound (zero false acceptance of an inaccurate estimate) while preserving 100% completeness on the honest Matoušek partition. A subtle hazard in exact arithmetic is *boundary ties*: if a hyperplane $h_g$ touches a vertex $v$ of $Delta_(g,p)$ with $f(v) = 0$ while $f(u) < 0$ on another vertex $u$, then $h_g$ does not *strictly* separate $Delta_(g,p)$, yet $g$ is not constant on $Delta_(g,p)$!

We eliminate this hazard completely with two machine-checked lemmas: (i) an exact convexity verifier over $QQ$ (`all >= 0` $==>$ constant $1$; `all < 0` strictly $==>$ constant $0$; else `CROSSED`), and (ii) contracting each Matoušek simplex $Delta_(g,p)$ toward its centroid by $1 - lambda_min \/ 2$ into a *shrunk closed simplex* $Delta'_(g,p) subset intop(Delta_(g,p))$ so that even boundary-touching hyperplanes on $Delta'_(g,p)$ strictly separate $Delta_(g,p)$!

*Lemma 5 (Tie-safe simplex containment & vertex-crossing verifier).* _Let $Delta' = conv(v_0, dots, v_(d_0)) subset RR^(d_0)$ be a closed simplex and let $f(q) = ⟨ a, q ⟩ + c$ be an affine functional on $RR^(d_0)$. For any point $q = sum_(j=0)^(d_0) lambda_j v_j in Delta'$ (with $lambda_j >= 0$ and $sum_(j=0)^(d_0) lambda_j = 1$):_
1. _If $f(v_j) >= 0$ for all $j in {0, dots, d_0}$, then $f(q) >= 0$ (so $[f(q) >= 0] = 1$ identically on $Delta'$)._
2. _If $f(v_j) < 0$ strictly for all $j in {0, dots, d_0}$, then $f(q) < 0$ (so $[f(q) >= 0] = 0$ identically on $Delta'$)._
3. _Otherwise (there exist $i_0, j_0$ with $f(v_(i_0)) < 0 <= f(v_(j_0))$), the verifier classifies $(Delta', f)$ as `CROSSED`._

*Proof.* By linearity, $f(q) = sum_(j=0)^(d_0) lambda_j f(v_j)$. In case (1), every term $lambda_j f(v_j) >= 0$, so $f(q) >= 0$. In case (2), since $sum_j lambda_j = 1$ and $lambda_j >= 0$, at least one $lambda_(i_0) > 0$, making $lambda_(i_0) f(v_(i_0)) < 0$ while all other terms are $<= 0$, so $f(q) < 0$. Both branches are formally verified in Lean 4.36 (`Acc0Ptf2.simplex_verifier_sound_ge0`, `Acc0Ptf2.simplex_verifier_sound_lt0`). #h(1fr) $square$

*Lemma 6 (Shrunk closed simplex strict interior crossing).* _Let $Delta = conv(v_0, dots, v_(d_0)) subset RR^(d_0)$ be a simplex with centroid $overline(v) = frac(1, d_0 + 1) sum_(m=0)^(d_0) v_m$. For any $epsilon in (0, 1)$, define the shrunk closed simplex $Delta' = conv(v'_0, dots, v'_(d_0))$ by_
$ v'_j := (1 - epsilon) v_j + epsilon overline(v) quad (j = 0, dots, d_0). $
_Then:_
1. _Every point $q = sum_(j=0)^(d_0) lambda_j v_j in intop(Delta)$ with $min_j lambda_j >= lambda_min > 0$ lies in $Delta'$ whenever $epsilon = lambda_min \/ 2$ (with strictly nonnegative rational barycentric coordinates $lambda'_j = (lambda_j - epsilon \/ (d_0 + 1)) \/ (1 - epsilon) >= 0$ summing to $1$)._
2. _For any affine functional $f(q) = ⟨ a, q ⟩ + c$, if the verifier marks $(Delta', f)$ as `CROSSED`—i.e., $exists i_0, f(v'_(i_0)) < 0$ and $exists j_0, f(v'_(j_0)) >= 0$ (including exact boundary ties $f(v'_(j_0)) = 0$)—then $f$ strictly separates the vertices of $Delta$: there exist $i, k in {0, dots, d_0}$ such that $f(v_i) < 0$ and $f(v_k) > 0$ strictly._

*Proof.* For (1), check directly that
$ sum_(j=0)^(d_0) lambda'_j v'_j = sum_(j=0)^(d_0) ((lambda_j - epsilon \/ (d_0 + 1)) / (1 - epsilon)) ((1 - epsilon) v_j + epsilon overline(v)) = sum_(j=0)^(d_0) lambda_j v_j - epsilon overline(v) + epsilon overline(v) = q, $
$sum_j lambda'_j = 1$, and $lambda'_j >= (lambda_min - lambda_min \/ (2(d_0 + 1))) \/ (1 - lambda_min \/ 2) > 0$.

For (2), by affineness of $f$, $f(v'_j) = (1 - epsilon) f(v_j) + epsilon overline(f)$ where $overline(f) = frac(1, d_0 + 1) sum_(m=0)^(d_0) f(v_m)$. First, if $f(v_m) >= 0$ for all $m$, then $overline(f) >= 0$ and $f(v'_(i_0)) >= 0$, contradicting $f(v'_(i_0)) < 0$; hence $exists i, f(v_i) < 0$. Second, suppose for contradiction that $f(v_m) <= 0$ for all $m$. Combined with $f(v_i) < 0$, this forces the average $overline(f) < 0$ strictly. Since $1 - epsilon > 0$, $f(v_(j_0)) <= 0$, and $epsilon > 0$, we obtain
$ f(v'_(j_0)) = (1 - epsilon) f(v_(j_0)) + epsilon overline(f) <= epsilon overline(f) < 0, $
contradicting $f(v'_(j_0)) >= 0$. Therefore $exists k, f(v_k) > 0$ strictly. Part (2) is formally verified in Lean 4.36 (`Acc0Ptf2.shrunk_simplex_strict_interior_crossing`). #h(1fr) $square$

== Explicit Cramer/Hadamard vertex bit-length bound

To guarantee that Arthur's deterministic rational verifier runs in time $poly(d_0, B_v)$ per vertex check, we bound the exact bit-length $B_v$ of the rational vertices of every shrunk simplex $Delta'_(g,p)$ constructed by Proposition 6 and Lemma 6.

*Lemma 7 (Cramer/Hadamard vertex bit-length bound).* _In Proposition 6 applied to the moment-curve perturbed rational points $tilde(P)_g = {tilde(Phi)_g(x_1)} subset QQ^(d_0) inter intop(Delta_0)$ and actual shifted query hyperplanes $H'_g = {H'_g(x_2)}$ of Lemma 6a (whose cleared-denominator integer representations have coordinate bit-length $B_(tilde(P)) = O(d_0 ell + r_0 B)$), every vertex of every shrunk closed simplex $Delta'_(g,p)$ and every barycentric certificate $lambda'(x_1) in QQ_(>= 0)^(d_0 + 1)$ can be represented as rational numbers whose numerators and denominators have bit-length at most_
$ B_v = O(d_0^3 B_(tilde(P)) + d_0^2 log t). $
_In Proposition 7 (where $d_0 <= ell^alpha + 1$, $B_(tilde(P)) = O(d_0 ell + r_0 2^(ell^(delta')))$, and $log t = O(ell^(alpha + delta))$), this satisfies $B_v = 2^(O(ell^(delta')))$._

*Proof.* Write $B_0 := B_(tilde(P))$ for the cleared-denominator integer coordinate bit-length of $tilde(P)_g$ and $H'_g$, and trace the bit-length through the three layers of determinant computation using Hadamard's inequality:
1. _Vertices of cutting simplices $Delta_(g,p)$:_ Each hyperplane $h in cal(T) = H'_g$ (and each facet of $Delta_0$) already has cleared-denominator integer coefficients of bit-length $B_h = O(B_0)$. Each vertex of a bottom-vertex simplex in $cal(K)(R_j)$ is the unique intersection of $d_0$ hyperplanes from $R_j union partial Delta_0$. By Cramer's rule, its coordinates are ratios of $d_0 times d_0$ determinants of entries of bit-length $B_h$, so each vertex coordinate of $Delta_(g,p)$ is a rational number of bit-length $B_("vert") = O(d_0 B_0 + d_0 log d_0)$.
2. _Minimum positive barycentric coordinate $lambda_min$:_ For any point $q in P_(g,p) subset intop(Delta_(g,p))$, its barycentric coordinates $lambda_0, dots, lambda_(d_0) > 0$ are the unique solution to the $(d_0 + 1) times (d_0 + 1)$ linear system $[V; bold(1)^T] lambda = [q; 1]$, where the columns of $V$ are the rational vertices of $Delta_(g,p)$. Clearing the at most $d_0 + 1$ vertex denominators (each of bit-length $B_("vert")$) scales each column by an integer of bit-length $B_("vert")$, yielding an integer matrix of entry bit-length $O(B_("vert"))$. By Cramer's rule and Hadamard's inequality, each strictly positive barycentric coordinate $lambda_j$ has numerator $>= 1$ and denominator of bit-length at most $O(d_0 B_("vert") + d_0 log d_0) = O(d_0^2 B_0 + d_0^2 log d_0)$. Thus we may choose the rational shrinking parameter $epsilon = 2^(-B_("sh"))$ with $B_("sh") = O(d_0^2 B_0 + d_0^2 log d_0 + log t)$ so that $0 < epsilon <= lambda_min \/ 2$.
3. _Shrunk vertices $v'_j$ and shrunk barycentric certificates $lambda'_j$:_ Computing $v'_j = (1 - epsilon) v_j + epsilon overline(v)$ adds at most $O(B_("sh") + log d_0)$ to the vertex bit-length, giving $B'_("vert") = O(d_0^2 B_0 + d_0^2 log d_0 + log t)$, and solving for $lambda'_j$ multiplies by at most one factor of $d_0$, yielding total bit-length $B_v = O(d_0^3 B_0 + d_0^2 log t)$. #h(1fr) $square$

= Proof of Theorem 1: Unconditional worst-case $NQP$ separation against $ACC^0 compose PTF_2$ and $ACC^0 compose PTF_k$

We now assemble Lemmas 1–7 with Beigel–Tarui \[13\], Ajtai's approximate counter \[14\], and Coppersmith's rectangular matrix multiplication \[15\] to design a *verifiable nondeterministic $CAPP$ algorithm* for $ACC^0 compose PTF_2$ saving $Omega(ell^delta)$ bits on $ell$-bit inputs of size $2^(ell^(delta'))$ and rank $ell^alpha$, and then plug it directly into Murray–Williams \[3\].

== Verifiable nondeterministic $CAPP$ algorithm

*Proposition 7 (Fast verifiable nondeterministic constant-error $CAPP$ for $ACC^0 compose PTF_2$).* _Fix constants $d_0', m >= 1$ and $alpha in (0, 1)$. There exist constants $delta_0 = delta_0(d_0', m, alpha) > 0$ and $delta = delta(d_0', m, alpha) > 0$ and a nondeterministic algorithm $cal(A)$ that, given any circuit $C in ACC^0_(d_0')[m](S) compose PTF_2^(r_0, B)$ on $ell$ inputs with $S <= 2^(ell^(delta_0))$, per-gate symmetric matrix rank $r_0 <= ell^alpha$, and integer bit-length $B <= 2^(ell^(delta_0))$, runs in time $2^(ell - Omega(ell^delta))$ and satisfies:_
1. _(Soundness)_ _Every accepting computation path outputs a rational number $hat(p) in [0, 1]$ such that $|hat(p) - Pr_(x in {0,1}^ell) [C(x) = 1]| <= 1\/10$;_
2. _(Completeness)_ _There exists at least one accepting computation path._

*Proof.* Choose $delta > delta_0 > 0$ sufficiently small relative to $(1 - alpha)$ and $(d_0', m)$ (specified below), and set the batching parameter $k := ceil(ell^delta)$. Assume without loss of generality that $ell - k$ is even (otherwise fix one variable and average the two halves), and split the $ell$ input variables into $z in {0, 1}^k$ and $(x_1, x_2) in {0, 1}^((ell - k)\/2) times {0, 1}^((ell - k)\/2)$, writing $N_1 = N_2 = 2^((ell - k)\/2)$.

_Step 1 (Batching $2^k$ copies via Ajtai's constant-error approximate counter)._ For each $z in {0, 1}^k$, let $C_z(x_1, x_2) := C(x_1, x_2, z)$ be the circuit obtained by hardwiring $z$. Hardwiring $z$ into a $PTF_2$ gate absorbs $z$-terms into the linear/constant part and never increases the symmetric matrix rank $r_0$ or bit-length by more than $+ O(log ell)$. Combine the $2^k$ circuits ${C_z}_(z in {0, 1}^k)$ using Ajtai's constant-depth $AC^0$ approximate counter \[14\] (see also \[3\]): for the *constant* additive error parameter $eta_1 := 1\/20$, there is a uniform $AC^0$ circuit of depth $O(1)$ and size $poly(2^k) = 2^(O(ell^delta))$ that, given the $2^k$ bits $(C_z(x_1, x_2))_(z in {0, 1}^k)$, outputs an integer $tilde(Sigma)(x_1, x_2) in {0, dots, 2^k}$ (represented in binary by $k + 1$ output bits $Y_0, dots, Y_k$) satisfying
$ |tilde(Sigma)(x_1, x_2) - sum_(z in {0,1}^k) C_z(x_1, x_2)| <= (1 / 20) dot 2^k $
for *every* $(x_1, x_2)$. Each output bit $Y_j(x_1, x_2)$ ($0 <= j <= k$) is computed by an $ACC^0_(d_0' + O(1))[m]$ circuit of size $S' = 2^(O(ell^delta))$ on top of at most $S' <= 2^(O(ell^delta))$ bottom $PTF_2$ gates (each of symmetric matrix rank $<= r_0 <= ell^alpha$ and bit-length $B' = B + O(log ell) <= 2^(O(ell^(delta_0)))$).

_Step 2 (Beigel–Tarui transformation)._ Apply the Beigel–Tarui theorem \[13\] to the $ACC^0_(d_0' + O(1))[m](S')$ top part of each output bit $Y_j$. This transforms each $Y_j(x_1, x_2)$ into a $SYM compose AND_D$ circuit
$ Y_j(x_1, x_2) = h_j (sum_(u=1)^M T_(j, u)(x_1, x_2)), $
where $h_j : {0, dots, M} -> {0, 1}$ is a symmetric predicate (computable in $poly(M)$ time), $M <= 2^(ell^(c_1 delta))$, and each $T_(j, u)$ is an $AND$ of at most $D <= ell^(c_1 delta)$ bottom $PTF_2$ gates (for a constant $c_1 = c_1(d_0', m)$). We choose $delta > 0$ small enough that $alpha + (c_1 + 2) delta < 1$ (and $delta_0 = delta \/ 2$).

_Step 3 (Cross-partition halfspace lift, rational factorization, and general-position perturbation)._ For every distinct bottom $PTF_2$ gate $g in [S']$ (at most $S' = 2^(O(ell^delta))$ gates), apply Lemma 2 in deterministic time $poly(ell, B')$ to obtain the exact rational factorization $A_g = U_g V_g^T$ with common denominator $D_g = |Delta_g| in ZZ_(>0)$ ($log_2 D_g = O(r_0 B' + r_0 log r_0)$), and apply Lemma 1 to lift $g(x_1, x_2)$ into $RR^(d_0)$ ($d_0 = r_0 + 1 <= ell^alpha + 1$). By Lemma 6a, shifting each query hyperplane offset by $+ 1 \/ (2 D_g)$ yields $f'_(g, x_2)(z) := ⟨ Psi_g(x_2), z ⟩ + h_g(x_2) + 1 \/ (2 D_g)$ with strict margin $>= 1 \/ (2 D_g)$ from every $Phi_g(x_1)$, and for *any* rational $delta_(g, 0) in (0, 1 \/ M_g]$, the moment-curve perturbed points $tilde(Phi)_g(x_1) := Phi_g(x_1) + delta_(g, 0) mu(x_1)$ preserve the exact strict sign of $f'_(g, x_2)$ on all $(x_1, x_2)$ with zero error (and coordinate bit-length $B_(tilde(P)) = O(d_0 ell + r_0 B')$).

_Step 4 (Nondeterministic Matoušek partition and deterministic rational verification)._ Set the crossing-error budget $eta_2 := 1\/20$ and the partition parameter $t$ with explicit $log S'$ and $log ell$ slack by
$ log_2 t := ceil( d_0 dot (log_2(320 S') + 4 log_2(d_0 ell log_2(320 S')) + C_4) ) = O(ell^(alpha + delta)), $
where $C_4$ is a sufficiently large universal constant. With this choice of $t$, $t^(1\/d_0) >= 320 S' (d_0 ell log_2(320 S'))^4 2^(C_4)$ and $log_2(d_0 t^(1\/d_0)) = O(log_2(320 S') + log_2(d_0 ell))$, so both error terms in Proposition 6 (even for $d_0 = 2$) satisfy
$ (2 S' (log_2(N_2) + 1)) / t + 4 S' c_(d_0)(t) dot t^(-1\/d_0) <= 1 / 40 + 1 / 40 = 1 / 20. $
(Indeed, since $d_0 >= 2$, $t >= (320 S')^2 ell^8 2^(2 C_4)$ makes the first term $2 S' (ell + 1) \/ t << 1\/40$, and the explicit $4 log_2(d_0 ell log_2(320 S'))$ slack absorbs $c_(d_0)(t) = O(d_0^2 (log_2 d_0)(log_2 S' + log_2(d_0 ell)))$ into $<= 1\/40$.)

Merlin guesses, for each gate $g in [S']$:
- a rational perturbation parameter $delta_(g, 0) = 1 \/ (M_g + j_g)$ with $0 <= j_g <= N_1^(d_0 + 1)$ (bit-length $O(d_0 ell + r_0 B')$);
- $t$ closed rational simplices $Delta_(g,1), dots, Delta_(g,t)$ (specified by $(d_0 + 1)$ vertices in $QQ^(d_0)$ of bit-length $<= B_v$);
- a partition $P_(g,1), dots, P_(g,t)$ of ${0, 1}^((ell - k)\/2)$ with $|P_(g,p)| <= ceil(2 N_1 \/ t)$ for all $p in [t]$;
- for every $x_1 in P_(g,p)$, a rational barycentric certificate $lambda(x_1) in QQ_(>= 0)^(d_0 + 1)$ of bit-length $<= B_v$.

Arthur deterministically verifies in exact arithmetic over $QQ$:
1. _Perturbation bound, partition, and closed-simplex containment:_ For each gate $g$, Arthur verifies $0 < delta_(g, 0) <= 1 \/ M_g$ (which alone guarantees exact sign preservation and strict query margin $|f'_(g, x_2)(tilde(Phi)_g(x_1))| >= 1 \/ (4 D_g) > 0$ on all $(x_1, x_2)$ by Lemma 6a(2); Arthur does *not* need to verify general position for soundness!). Every $x_1 in {0, 1}^((ell - k)\/2)$ appears in exactly one $P_(g,p)$, $|P_(g,p)| <= ceil(2 N_1 \/ t)$, $lambda_j(x_1) >= 0$, $sum_j lambda_j(x_1) = 1$, and $sum_j lambda_j(x_1) v_(g,p,j) = tilde(Phi)_g(x_1)$.
2. _Vertex-crossing table (margin-aware closed-simplex rule):_ For every gate $g in [S']$, simplex $p in [t]$, and $x_2 in {0, 1}^((ell - k)\/2)$, Arthur evaluates the shifted affine functional $f'_(g, x_2)(v_(g,p,j)) = ⟨ Psi_g(x_2), v_(g,p,j) ⟩ + h_g(x_2) + 1 \/ (2 D_g)$ at all $d_0 + 1$ vertices $j = 0, dots, d_0$, and assigns label
$ sigma(g, p, x_2) := cases(1 & "if " forall j,\, f'_(g, x_2)(v_(g,p,j)) >= 0, 0 & "if " forall j,\, f'_(g, x_2)(v_(g,p,j)) <= 0, sans("CROSSED") & "otherwise.") $
3. _Global crossing budget:_ Arthur computes the total number of crossed pairs
$ E_("cross") := sum_(g=1)^(S') sum_(x_2 in {0,1}^((ell - k)\/2)) sum_(p : sigma(g,p,x_2) = sans("CROSSED")) |P_(g,p)| $
and *rejects* unless $E_("cross") <= (1\/20) N_1 N_2$.

By Lemma 5(1) (applied to $f'_(g, x_2)$ and to $-f'_(g, x_2)$) and the strict query margin $|f'_(g, x_2)(tilde(Phi)_g(x_1))| >= 1 \/ (4 D_g) > 0$ of Lemma 6a(2), whenever $forall j, f'_(g, x_2)(v_(g,p,j)) >= 0$ we have $f'_(g, x_2)(tilde(Phi)_g(x_1)) > 0$, and whenever $forall j, f'_(g, x_2)(v_(g,p,j)) <= 0$ we have $f'_(g, x_2)(tilde(Phi)_g(x_1)) <= 0$ and hence $f'_(g, x_2)(tilde(Phi)_g(x_1)) < 0$ strictly! Thus whenever $sigma(g, p, x_2) in {0, 1}$, we have $g(x_1, x_2) = [f'_(g, x_2)(tilde(Phi)_g(x_1)) >= 0] = sigma(g, p, x_2)$ *for every* $x_1 in P_(g,p)$ with zero error (100% tie-safe, even under internal diagonal ties), and `CROSSED` occurs iff $f'_(g, x_2)$ strictly separates the vertices of $Delta_(g,p)$. Therefore, if Arthur does not reject, the fraction of pairs $(x_1, x_2)$ for which *any* gate $g in [S']$ is marked `CROSSED` is at most $E_("cross") \/ (N_1 N_2) <= 1\/20$.

_Step 5 (Coppersmith rectangular matrix multiplication)._ For each output bit $j in {0, dots, k}$, we evaluate the approximate sum $hat(S)_j(x_1, x_2) = sum_(u=1)^M hat(T)_(j, u)(x_1, x_2)$ simultaneously for all $(x_1, x_2) in {0, 1}^((ell - k)\/2) times {0, 1}^((ell - k)\/2)$, where each `CROSSED` label is treated as $0$ (say). Each $AND_D$ gate $T_(j, u)$ depends on $D$ bottom gates $(g_1, dots, g_D)$. Index the inner dimension by pairs $(u, (p_1, dots, p_D)) in [M] times [t]^D$, of total size
$ R_("mat") := M dot t^D = 2^(ell^(c_1 delta) + D log_2 t) = 2^(O(ell^(alpha + (c_1 + 1) delta))). $
Define two $0$-$1$ matrices $A_j in {0, 1}^(N_1 times R_("mat"))$ and $B_j in {0, 1}^(R_("mat") times N_2)$ by:
- $(A_j)_(x_1,\, (u, p_1, dots, p_D)) := 1$ iff $x_1 in P_(g_1, p_1) inter dots inter P_(g_D, p_D)$;
- $(B_j)_((u, p_1, dots, p_D),\, x_2) := 1$ iff $sigma(g_r, p_r, x_2) = 1$ for all $r in [D]$.

Because each $x_1$ belongs to a unique simplex $P_(g_r, p_r)$ for every gate $g_r$, the $(x_1, x_2)$ entry of the matrix product $C_j := A_j B_j$ equals $hat(S)_j(x_1, x_2) in {0, dots, M}$, whose integer entries have bit-length $ceil(log_2(M + 1)) = O(ell^(c_1 delta)) = O(D)$. Moreover, since $alpha + (c_1 + 1) delta < 1$, we have $R_("mat") = 2^(o(ell)) << 2^(0.085 (ell - k)) = N_1^(0.17)$, so Coppersmith's rectangular matrix multiplication algorithm \[15\] (which multiplies $N times N^(0.172)$ by $N^(0.172) times N$ in $O(N^2 log^2 N)$ arithmetic operations) computes $C_j = A_j B_j$ in time
$ tilde(O)(N_1^2 dot poly(D, log M)) = tilde(O)(2^(ell - k) dot poly(ell)). $
For every $(x_1, x_2)$ that is not crossed by any gate $g in [S']$, we have $hat(S)_j(x_1, x_2) = sum_(u=1)^M T_(j, u)(x_1, x_2)$ *identically*, hence $h_j(hat(S)_j(x_1, x_2)) = Y_j(x_1, x_2)$ for all $j in {0, dots, k}$. Arthur reads off the approximate batch sum $hat(Sigma)(x_1, x_2) = sum_(j=0)^k 2^j h_j(hat(S)_j(x_1, x_2))$ for every $(x_1, x_2)$ and outputs
$ hat(p) := 1 / (2^k N_1 N_2) sum_(x_1, x_2) min(2^k, hat(Sigma)(x_1, x_2)). $

_Step 6 (Soundness, completeness, and running time)._
- _Soundness:_ On the at least $(1 - 1\/20) N_1 N_2$ uncrossed pairs $(x_1, x_2)$, $hat(Sigma)(x_1, x_2) = tilde(Sigma)(x_1, x_2)$ agrees with $sum_z C_z(x_1, x_2)$ within $(1\/20) 2^k$. On the at most $(1\/20) N_1 N_2$ crossed pairs, the error is at most $2^k$. Hence
$ |hat(p) - Pr_(x in {0,1}^ell) [C(x) = 1]| <= 1 / 20 + 1 / 20 = 1 / 10. $
- _Completeness:_ By Lemma 6a(3), there exists a rational $delta_(g, 0) in {1 \/ (M_g + j) : 0 <= j <= N_1^(d_0 + 1)}$ placing all $N_1$ perturbed points $tilde(Phi)_g(x_1)$ in strict general position with strict margin $>= 1 \/ (4 D_g)$ from every shifted hyperplane $H'_g(x_2)$. By Proposition 6 (applied directly to the actual shifted query hyperplanes $H'_g$ with closed-simplex assignment), there exists a Matoušek partition $(P_(g,p), Delta_(g,p))$ with $P_(g,p) subset.eq Delta_(g,p)$ whose strict-crossing error is at most $1\/20$. Because `CROSSED` in Step 4 occurs iff $f'_(g, x_2)$ strictly separates the vertices of $Delta_(g,p)$, we immediately have $E_("cross") <= (1\/20) N_1 N_2$. By Lemma 7, all vertices and barycentric certificates have bit-length $<= B_v = 2^(O(ell^(delta_0)))$, so this witness passes Arthur's verification.
- _Running time:_ Verification in Step 4 takes time
$ O(S' (N_1 + t N_2) dot poly(d_0, B_v)) = 2^(O(ell^(alpha + delta))) dot 2^((ell - k)\/2) << 2^(ell - k) $
(since $alpha + delta < 1$, giving $2^(O(ell^(alpha + delta))) = 2^(o(ell))$), and Step 5 takes $(k + 1) dot tilde(O)(2^(ell - k) dot poly(ell)) = 2^(ell - Omega(ell^delta))$. #h(1fr) $square$

== Completing Theorem 1 (worst-case $NQP$ separation and $PTF_k$)

*Proof of Theorem 1.*
Fix constants $a, b, d_0, m >= 1$, and let $cal(C) = ACC^0_(d_0)[m](2^(log^a n)) compose PTF_2^(log^b n, 2^(log^a n))$.
1. _Worst-case $NQP$ separation via Murray–Williams \[3, Theorem 1.2\]:_ By Murray and Williams \[3, Theorem 1.2\], to prove $NQP subset.not cal(C)$, it suffices that (a) $cal(C)$ is closed under $1$-local projections and $AC^0$ top composition, and (b) on the MW18 PCP verifier input length $ell = log^c n$ (for a sufficiently large constant $c = c(a, b, d_0, m)$), the resulting evaluator circuit class admits a verifiable nondeterministic constant-error ($(1\/10)$)-$CAPP$ algorithm running in time $2^(ell - Omega(ell^delta))$ (saving $Omega(ell^delta)$ bits on $ell$-bit inputs). Specifically, under the assumption $NQP subset.eq cal(C)$, MW18 Theorem 1.2 guesses succinct witness circuits of size $2^(O(log^(a^3) n))$ (operating on witness-index length $O(log^(a^3) n)$, hence with per-gate symmetric matrix rank $<= O(log^(a^3 b) n)$ and integer bit-length $<= 2^(O(log^(a^3) n))$) and composes them with the Ben-Sasson–Viola \[9\] $1$-local projection verifier to obtain an evaluator circuit on $ell = log^c n$ bits of size $2^(O(log^(a^4) n))$, per-gate rank $<= O(log^(a^3 b) n)$ (non-increasing under $1$-local projections by Lemma 3), and integer bit-length $<= 2^(O(log^(a^4) n))$. Applying Proposition 7 with $alpha = 1\/4$ yields constants $delta_0, delta > 0$ (depending only on $d_0, m$) with running time $2^(ell - Omega(ell^delta))$ for circuits of size $<= 2^(ell^(delta_0))$, per-gate rank $<= ell^(1\/4)$, and integer bit-length $<= 2^(ell^(delta_0))$. Explicitly enlarging $c$ to $c > max(a^4 \/ delta_0, 4 a^3 b) + 1$ in the MW18 Theorem 1.2 reduction on $ell = log^c n$ bits ensures that for all sufficiently large $n$:
   - evaluator circuit size is $2^(O(log^(a^4) n)) = 2^(O(ell^(a^4 \/ c))) <= 2^(ell^(delta_0))$,
   - per-gate symmetric matrix rank (both of guessed witness circuits and of the projected evaluator gates) is $<= O(log^(a^3 b) n) = O(ell^(a^3 b \/ c)) <= ell^(1\/4)$,
   - integer bit-length is $2^(O(log^(a^4) n)) + O(log ell) <= 2^(ell^(delta_0))$.
   Thus Proposition 7 satisfies Murray–Williams \[3, Theorem 1.2\] verbatim, yielding $NQP subset.not cal(C)$ in the worst case.
2. _Extension to $ACC^0 compose PTF_k$:_ By Lemma 4, every $PTF_k$ gate with integer coefficients of bit-length $<= 2^(O(log^(a^4) n))$ and real Waring rank $R$ with $(k-1) R <= O(log^(a^3 b) n)$, real CP rank $R$ with $(2^k - 2) R <= O(log^(a^3 b) n)$, or real Tucker rank $R$ with $binom(R + k - 1, k - 1) - 1 <= O(log^(a^3 b) n)$ has integer mixed flattening matrix $A_g^("mix")$ of rational rank $r_0 <= O(log^(a^3 b) n) = O(ell^(a^3 b \/ c)) <= ell^(1\/4)$. Applying Lemma 2 deterministically to $A_g^("mix")$ (in time $poly(ell^k, B')$) produces an exact rational halfspace lift in $QQ^(r_0 + 1)$ with common denominator $D_g = |Delta_g|$ and cleared-denominator integer coordinate bit-length $B_P = O(r_0 B' + r_0 log r_0 + k log ell) = 2^(O(ell^(delta_0)))$, and all three rank classes are closed under $1$-local projections. Running Proposition 7 verbatim on these lifted points and hyperplanes yields the identical worst-case $NQP$ separation via Murray–Williams \[3, Theorem 1.2\]. #h(1fr) $square$

= Proof of Theorems 2 and 3: $ENP$ separations with polynomial cross-rank

We now move from $NQP$ to *almost-everywhere* strong average-case separations in $ENP$ against circuits with *polynomial* cross-rank ($r_0 = n^alpha$ in Theorem 2 and $r_0 = n^(1 - epsilon')$ in Theorem 3), *arbitrary real weights*, *zero margin*, and *arbitrary full-rank intra-block quadratic forms* $Q_(g,1)(x_1), Q_(g,2)(x_2)$. Because $ENP$ lower bounds via $bb(F)_2$-rigidity \[6, 7\] require *non-uniform* low-$bb(F)_2$-rank approximations, we bypass Matoušek simplicial partitions entirely via a clean, completely partition-free *Sauer–Shelah row-sampling* argument that handles ties, repeated points, collinearities, and arbitrary real weights natively with zero perturbation and zero bit-length bounds.

== Real-weight Layer-1 $PTF_2$ low-$bb(F)_2$-rank approximation via Sauer–Shelah row sampling

*Lemma 8 (Real-weight Layer-1 $PTF_2$ Sauer–Shelah $bb(F)_2$-rank approximation).* _Let $x = (x_1, x_2) in {0, 1}^(n_1) times {0, 1}^(n_2)$ ($N_1 = 2^(n_1), N_2 = 2^(n_2)$) be a **single common balanced bipartition**, and let $g_1, dots, g_(S_1)$ be $PTF_2$ gates on $x$ each having arbitrary real weights, zero margin, arbitrary full-rank intra-block quadratic forms $Q_(g,1)(x_1), Q_(g,2)(x_2)$, and cross-rank at most $r_0 >= 1$ with respect to this common bipartition $(x_1, x_2)$. For any error parameter $eta in (0, 1\/2)$, there exist Boolean matrices $tilde(g)_1, dots, tilde(g)_(S_1) in bb(F)_2^(N_1 times N_2)$ such that:_
1. _For every $g in [S_1]$, $rank_(bb(F)_2)(tilde(g)_g) <= K$, where_
$ K <= (m + 1)^(r_0 + 2), quad m := ceil((S_1 / eta) ln(2 N_2^2)) = O((S_1 / eta) n), $
_so $log_2 K <= C_5 (r_0 + 2) dot (log_2(S_1 \/ eta) + log_2 n + 1)$ for an absolute constant $C_5 > 0$;_
2. _For every $x_2 in {0, 1}^(n_2)$, we have $tilde(g)_g(x_1, x_2) = g_g(x_1, x_2)$ simultaneously for all $g in [S_1]$ on all but at most $eta N_1$ choices of $x_1 in {0, 1}^(n_1)$._
3. _Consequently, for any multilinear $bb(F)_2$-polynomial $P$ of degree at most $D$ in $(g_1, dots, g_(S_1), x_1, dots, x_n)$, the matrix $M(x_1, x_2) := P(tilde(g)_1(x_1, x_2), dots, tilde(g)_(S_1)(x_1, x_2), x_1, x_2)$ satisfies_
$ rank_(bb(F)_2)(M) <= ((S_1 + n + 1) dot K)^D $
_and disagrees with $P(g_1, dots, g_(S_1), x_1, x_2)$ on at most an $eta$ fraction of inputs $(x_1, x_2) in {0, 1}^n$._

*Proof.* Fix a gate $g in [S_1]$. By Lemma 1, $g$ lifts over $RR$ (with no bit-length or general-position assumption!) to the closed halfspace indicator
$ g(x_1, x_2) = [⟨ Phi_g(x_1), Psi_g(x_2) ⟩ + h_g(x_2) >= 0] $
in $RR^(r_0 + 1)$. Sample $m := ceil((S_1 \/ eta) ln(2 N_2^2)) = O((S_1 \/ eta) n)$ rows $R_g = (x_1^((1)), dots, x_1^((m)))$ independently and uniformly at random from ${0, 1}^(n_1)$. For any pair of columns $x_2, x'_2 in {0, 1}^(n_2)$ whose normalized Hamming distance exceeds $eta \/ S_1$ (i.e., $Pr_(x_1)[g(x_1, x_2) != g(x_1, x'_2)] > eta \/ S_1$), the probability that *none* of the $m$ sampled rows separates $x_2$ from $x'_2$ is strictly less than
$ (1 - eta / S_1)^m <= exp(- m dot eta / S_1) <= 1 / (2 N_2^2). $
Taking a union bound over all $binom(N_2, 2) < N_2^2$ unordered pairs ${x_2, x'_2}$, with probability strictly greater than $1\/2$ there exists a deterministic row sample $R_g = (x_1^((1)), dots, x_1^((m)))$ that separates *every* pair of columns at normalized Hamming distance $> eta \/ S_1$.

Define the sampled signature of each column $x_2 in {0, 1}^(n_2)$ by
$ op("sig")_g(x_2) := (g(x_1^((1)), x_2), dots, g(x_1^((m)), x_2)) in {0, 1}^m. $
For each distinct signature $s$ attained by at least one column, choose one representative $x_2^*(s) in {0, 1}^(n_2)$ with $op("sig")_g(x_2^*(s)) = s$, and define the approximating matrix $tilde(g)_g in bb(F)_2^(N_1 times N_2)$ by replacing every column $x_2$ with its representative column:
$ tilde(g)_g(x_1, x_2) := g(x_1, x_2^*(op("sig")_g(x_2))). $
Because $x_2$ and $x_2^*(op("sig")_g(x_2))$ agree on all $m$ rows of $R_g$, the separating property of $R_g$ guarantees $Pr_(x_1)[tilde(g)_g(x_1, x_2) != g(x_1, x_2)] <= eta \/ S_1$ for *every* $x_2 in {0, 1}^(n_2)$. Taking a union bound over all $S_1$ gates yields (2).

For (1), each signature $op("sig")_g(x_2)$ is the indicator vector of a closed halfspace in $RR^(r_0 + 1)$ evaluated on the $m$ points $Phi_g(x_1^((1))), dots, Phi_g(x_1^((m))) in RR^(r_0 + 1)$ (handling exact boundary ties, repeated points, and collinearities natively!). Because closed halfspaces in $RR^(r_0 + 1)$ have VC-dimension at most $r_0 + 2$, the Sauer–Shelah lemma implies that the number of distinct signatures—and hence the number of distinct columns of $tilde(g)_g$—is at most
$ sum_(j=0)^(r_0 + 2) binom(m, j) <= (m + 1)^(r_0 + 2) =: K. $
Hence $rank_(bb(F)_2)(tilde(g)_g) <= K <= (m + 1)^(r_0 + 2)$.

For (3), each input bit $x_i$ has $bb(F)_2$-rank $1$. A multilinear polynomial $P$ of degree $<= D$ in $S_1 + n$ variables has at most $sum_(j=0)^D binom(S_1 + n, j) <= (S_1 + n + 1)^D$ monomials. By submultiplicativity of $bb(F)_2$-rank under Hadamard products ($rank(A circle.tiny B) <= rank(A) rank(B)$) and subadditivity under $bb(F)_2$-sums, $rank_(bb(F)_2)(M) <= ((S_1 + n + 1) K)^D$. #h(1fr) $square$

== Dyadic-bucketed 3-to-2 CSA + exact-XOR CarryOut and full-depth-shift probabilistic $bb(F)_2$-polynomials

To achieve the full depth-shift $W <= n^((1 - alpha)(1 + 1\/(2^(d-2)-1)) - epsilon)$ in Theorem 2 (including almost-quadratic $W_2 + W_3 <= n^(2(1 - alpha) - epsilon)$ wires at $d = 3$ for *completely unrestricted arbitrary-real-weight* $(THR union SYM)^2 compose PTF_2$), we combine two ingredients:
1. *Dyadic-bucketed 3-to-2 carry-save adder (CSA) trees with exact-XOR mutually-exclusive CarryOut (Lemma 9a)*, which collapse Layers $d - 1$ and $d$ simultaneously into a single probabilistic $bb(F)_2$-polynomial of degree $O((log n)^(5.13) (W_(d-1) + W_d)^(1\/2) (log(n\/gamma))^(7\/2))$ with *zero weight restriction* on any gate;
2. *Recursive heavy-light splitting on Layers $2, dots, d - 2$ (Lemma 9)* with zero $2^(sum |H_j|)$ union-bound or degree blowup, paired with almost-everywhere $bb(F)_2$-rigid matrices in $ENP$ (Fact 10 \[6, 7\]).

*Lemma 9a (Dyadic-bucketed 3-to-2 CSA + exact-XOR CarryOut on Layers $d-1, d$).* _Let $g_("top")$ be a Layer-$d$ gate that is either a completely unrestricted arbitrary-real-weight $THR$ gate (zero weight bound) or an arbitrary $SYM$ gate, fed by Layer-$(d-1)$ $(THR union SYM)$ gates $g_1, dots, g_(m_0)$ of fan-ins $k_(d-1, 1), dots, k_(d-1, m_0) >= 1$ with $sum_(j=1)^(m_0) k_(d-1, j) <= W_(d-1)$ together with arbitrary skip wires from inputs or Layers $1, dots, d-2$, such that the total number of incoming wires into $g_("top")$ (counting parallel-wire multiplicities and skip connections) is at most $W_d$ (with $0 <= W_(d-1) + W_d <= poly(n)$). For every $gamma in (0, 1\/2)$, there exists a probabilistic $bb(F)_2$-polynomial $Q_("top")$ in the inputs to Layer $d-1$ (and skip inputs to Layer $d$) with pointwise error at most $(W_(d-1) + M') gamma$ and total degree at most_
$ D_("top", d-1) = O((log n)^(5.13) (W_(d-1) + W_d)^(1\/2) (log(n\/gamma))^(7\/2)), $
_where $M' = O(W_d log^3 n) = poly(n)$ (and $M' = O(log^3 n)$ for top $SYM$). In particular, specializing to a single $THR$ gate on $m >= 2$ inputs (all fan-in-$1$ wires in a single bucket $B_0$) yields a self-contained probabilistic $bb(F)_2$-polynomial of error $<= gamma$ and degree $O((log m)^(1.71) (sqrt(m) (log(m\/gamma))^(3\/2) + (log(m\/gamma))^2))$._

*Proof.* If $W_(d-1) + W_d = 0$ (or $g_("top")$ has $0$ incoming wires or is constant), output that constant (degree $0$, error $0$). Otherwise $1 <= W_(d-1) + W_d <= poly(n)$.

_Case 1: Completely unrestricted arbitrary-real-weight top $THR$._
1. _Existential Muroga normalization and sign flip._ Merge any parallel wires from the same Layer-$(d-1)$ gate or skip input into a single aggregated real weight $w_j in RR$, leaving $m <= W_d$ distinct incoming items $g_1, dots, g_m$ (treating each skip wire as a fan-in-$1$ identity wire of exact degree $1$ and error $0$). By Muroga's theorem \[24\], $g_("top")$ is equivalent to $[sum_(j=1)^m w'_j g_j >= theta']$ with integers $|w'_j|, |theta'| <= (m+1)^((m+1)\/2)$. Flip every negative weight by setting $g'_j := 1 xor g_j$ and $w''_j := |w'_j|$ whenever $w'_j < 0$ (and $g'_j := g_j, w''_j := w'_j$ otherwise), updating $theta'' := theta' + sum_(j : w'_j < 0) |w'_j|$; since $1 xor g_j$ is linear over $bb(F)_2$, $g'_j$ has the exact same degree and error as $g_j$. Now $w''_j in {0, dots, 2^B - 1}$ with $B = O(W_d log(W_d + 2)) = O(W_d log n)$. If $theta'' <= 0$ or $theta'' > sum_(j=1)^m w''_j$, then $g_("top")$ is constant (degree $0$, error $0$). Otherwise $1 <= theta'' <= sum_(j=1)^m w''_j < m 2^B$. Set $B' := B + ceil(log_2(m+1)) = O(W_d log n)$ and $A_0 := 2^(B') - theta'' in {1, dots, 2^(B') - 1}$. Then $0 <= A_0 + sum_(j=1)^m w''_j g'_j < 2^(B'+1)$, and $g_("top") = 1$ iff bit $B'$ of $A_0 + sum_(j=1)^m w''_j g'_j$ is $1$.
2. _Dyadic fan-in bucketing into $K = O(log^2 n)$ integers (independent of $B$)._ Partition the $m$ incoming items into $L = ceil(log_2(W_(d-1) + W_d + 1)) = O(log n)$ dyadic fan-in buckets
$ B_ell = {j in [m] : k_j in [2^ell, 2^(ell + 1))} quad (0 <= ell <= L - 1), $
where $k_j = k_(d-1, j)$ for Layer-$(d-1)$ gates and $k_j = 1$ for skip wires. Every $B_ell$ satisfies $m_ell := |B_ell| <= (W_(d-1) + W_d) \/ 2^ell$. For each bucket $ell$ with $m_ell >= 1$ and bit position $b in {0, dots, B-1}$, set $B_(ell, b) := {j in B_ell : (w''_j)_b = 1}$ ($|B_(ell, b)| <= m_ell$) and expand the column sum in binary using $r_ell := floor(log_2 m_ell) + 1 <= O(log n)$ bits:
$ s_(ell, b)(g') := sum_(j in B_(ell, b)) g'_j = sum_(t=0)^(r_ell - 1) s_(ell, b, t)(g') 2^t, quad s_(ell, b, t)(g') in {0, 1}. $
Assemble $U_(ell, t)(g') := sum_(b=0)^(B-1) s_(ell, b, t)(g') 2^(b+t) < 2^(B')$, so $A_0 + sum_(j=1)^m w''_j g'_j = A_0 + sum_(ell : m_ell >= 1) sum_(t=0)^(r_ell - 1) U_(ell, t)(g')$. The total number of integers in this sum is $K = 1 + sum_(ell : m_ell >= 1) r_ell = O(log^2 n)$ (completely independent of $B$!), while the total number of bucket-sum bits $s_(ell, b, t)$ is $M_("bits") = O(B log^2 n) = O(W_d log^3 n)$.
3. _Layer-$(d-1)$ and bucket-sum substitution._ Draw a single probabilistic $bb(F)_2$-polynomial $tilde(g)_j$ at pointwise error $<= gamma$ for each Layer-$(d-1)$ gate $g_j$ of fan-in $k_j$ (reused across all buckets and bit positions; skip wires have degree $1$ and error $0$): by the single-gate specialization of Steps 1, 2, 4, 5 (for $THR$, where $L = 1$ and $K = O(log k_j)$ gives $2^T = O((log k_j)^(1.71))$) and Alman–Williams \[22\] (for $SYM$), every gate in $B_ell$ ($k_j < 2^(ell+1)$) has degree $O((log n)^(1.71) (sqrt(2^(ell+1)) (log(n\/gamma))^(3\/2) + (log(n\/gamma))^2))$. Each bucket-sum bit $s_(ell, b, t)$ is a symmetric Boolean function on $|B_(ell, b)| <= m_ell$ variables, admitting a probabilistic $bb(F)_2$-polynomial of error $<= gamma$ and degree $O(sqrt(m_ell log(1\/gamma)))$ via Alman–Williams \[22\] (using exact multilinear interpolation of degree $<= m_ell < sqrt(m_ell log(1\/gamma))$ with error $0$ whenever $m_ell < log(1\/gamma)$). Substituting $tilde(g)'_j$ cancels $2^(-ell\/2)$ against $2^(ell\/2)$ (and uses $2^(-ell\/2) <= 1$ on the $(log(n\/gamma))^2$ term), yielding degree
$ D_1 = O((log n)^(1.71) (W_(d-1) + W_d)^(1\/2) (log(n\/gamma))^(5\/2)). $
4. _3-to-2 CSA tree on the $K = O(log^2 n)$ integers._ Each 3-to-2 carry-save adder step replaces three nonnegative integers $(X, Y, Z)$ by $(S, C)$ with $S_k = X_k xor Y_k xor Z_k$, $C_(k+1) = X_k Y_k xor Y_k Z_k xor Z_k X_k$, $C_0 = 0$, preserving $X + Y + Z = S + C$ and at most doubling the $bb(F)_2$-degree of every bit. Applying $T = ceil(log_(3\/2) K) + O(1)$ CSA layers reduces $A_0$ and ${U_(ell, t)}$ to two nonnegative integers $X, Y in [0, 2^(B'+1))$ with $X + Y = A_0 + sum_(j=1)^m w''_j g'_j$ and bit-degree
$ D_2 = 2^T D_1 = O(K^(log_(3\/2) 2) D_1) = O((log n)^(5.13) (W_(d-1) + W_d)^(1\/2) (log(n\/gamma))^(5\/2)), $
since $2 log_(3\/2) 2 < 3.42$ and $1.71 + 3.42 = 5.13$.
5. _Exact-XOR mutually-exclusive CarryOut._ Since $0 <= X + Y < 2^(B'+1)$, bit $B'$ of $X + Y$ is
$ g_("top") = X_(B') xor Y_(B') xor xor.big_(k=0)^(B'-1) E_k, quad E_k = G_k and and.big_(j=k+1)^(B'-1) P_j, $
where $G_k = X_k Y_k$ (degree $<= 2 D_2$) and $P_k = X_k xor Y_k$ (degree $<= D_2$). The carry events $E_0, dots, E_(B'-1)$ are pairwise mutually exclusive (for $k_1 < k_2$, $E_(k_1)$ requires $P_(k_2) = 1$ whereas $E_(k_2)$ requires $G_(k_2) = 1$, forcing $P_(k_2) = 0$), so their disjunction equals their exact $bb(F)_2$-sum! Replacing each $E_k$ by an independent Razborov $AND$ polynomial \[16\] of error $<= gamma$ and degree $ceil(log_2(1\/gamma))$ does not increase degree across the outer XOR, giving total degree $O(D_2 log(1\/gamma)) = O((log n)^(5.13) (W_(d-1) + W_d)^(1\/2) (log(n\/gamma))^(7\/2))$ and union-bound error $<= (W_(d-1) + M') gamma$ with $M' = M_("bits") + B' = O(W_d log^3 n)$.

_Case 2: Arbitrary top $SYM$._ Treat each skip wire with multiplicity $mu$ as $mu$ fan-in-$1$ wires in $B_0$ (weight $1$ each), and expand each distinct Layer-$(d-1)$ gate's integer multiplicity $mu_j in {1, dots, W_d}$ in binary using $Q' = ceil(log_2(W_d + 1)) = O(log n)$ bits. Applying Steps 2–4 with $B = Q' = O(log n)$ (and no $A_0$) reduces the $K' = O(log^2 n)$ integers $U_(ell, t)$ via $T = ceil(log_(3\/2) K') + O(1)$ CSA layers to two $Q'$-bit integers $X, Y in {0, dots, W_d}$ with $X + Y = sum_j mu_j g_j$, bit-degree $<= D_2$, and error $<= (W_(d-1) + M') gamma$ ($M' = Q' K' = O(log^3 n)$). Since $g_("top") = h(X + Y)$ is a Boolean function of the $2 Q' = O(log n)$ bits of $(X, Y)$, exact multilinear interpolation in those $2 Q'$ bits multiplies the degree by at most $2 Q' = O(log n)$ with zero additional error, yielding total degree $O(D_2 log n) <= O((log n)^(5.13) (W_(d-1) + W_d)^(1\/2) (log(n\/gamma))^(7\/2))$. #h(1fr) $square$

*Lemma 9 (Full-depth-shift probabilistic $bb(F)_2$-polynomial reduction for Layers $2, dots, d$).* _Let $d >= 3$, $D_0 >= 1$, $S_0 >= 2$, $W = sum_(j=2)^d W_j >= 0$, $W_+ := max(1, W) <= poly(n)$, and $gamma in (0, 1\/2)$. Every completely unrestricted arbitrary-real-weight depth-$d$ $(THR union SYM)^(d-1)$ subcircuit (Layers $2, dots, d$, with $S_d = 1$ Layer-$d$ output gate—or up to $S_d <= S_0$ Layer-$d$ gates when an optional $AC^0[2]_(D_0)[S_0]$ subcircuit is placed above Layer $d$—and optional $AC^0[2]_(D_0)[S_0]$ subcircuits between Layer $i$ and Layer $i+1$ for $1 <= i <= d-2$ and/or above Layer $d$, arbitrary skip connections, and total incoming wires $<= W$ into Layers $2, dots, d$) admits a probabilistic $bb(F)_2$-polynomial $P(z)$ in the Layer-1 outputs (and inputs) $z$ with pointwise error at most $(W + S_d M' + (d-1) S_0) gamma$ (where $M' = O(W_d log^3 n) = poly(n)$) and total degree:_
- _for all $W >= 0$ (uniformly in $W_+ := max(1, W)$):_
$ D_("top") <= D_(AC)^(d-1) dot W_+^(beta_(d-1)) dot (C_0 (log n)^(5.13) (log(n\/gamma))^(7\/2))^(d - 2), quad beta_(d-1) := 1 - 2^(-(d - 2)), $
_where $D_(AC) := (ceil(log_2(1\/gamma)))^(D_0)$;_
- _for $W = 0$ (single $AC^0[2]_(D_0)[S_0]$ circuit on top of Layer $1$, at total error $eta$): $D_("top") <= (ceil(log_2(S_0 \/ eta)))^(D_0)$._

*Proof.* For $W = 0$, every gate in Layers $2, dots, d$ has fan-in $0$ (constant), leaving only the at most $d - 1$ optional $AC^0[2]_(D_0)[S_0]$ subcircuits (each replaced by independent Razborov polynomials \[16\] at per-gate error $gamma$, giving degree $<= D_(AC)^(d-1)$ and error $<= (d-1) S_0 gamma$; for a single top $AC^0[2]_(D_0)[S_0]$ circuit at total error $eta$, taking per-gate error $eta \/ S_0$ gives degree $<= (ceil(log_2(S_0 \/ eta)))^(D_0)$).

Now assume $W >= 1$ (so $W_+ = W$).
- _Case $d = 3$ ($beta_2 = 1\/2$):_ Here Layer $d - 1$ is Layer $2$ and there are no intermediate layers $2, dots, d - 2$. Apply Lemma 9a to each of the $S_3$ Layer-$3$ gates (reusing the same at most $W_2$ drawn Layer-$2$ gate polynomials across all $S_3$ Layer-$3$ gates), and compose with the optional $AC^0[2]_(D_0)[S_0]$ subcircuits between Layer $1$ and Layer $2$ and/or above Layer $3$ (at per-gate error $gamma$). This gives error $<= (W_2 + S_3 M' + 2 S_0) gamma$ and degree $<= D_(AC)^2 dot O((log n)^(5.13) (W_2 + W_3)^(1\/2) (log(n\/gamma))^(7\/2))$.
- _Case $d >= 4$ (Recursive heavy-light splitting on Layers $2, dots, d - 2$):_ For each intermediate layer $j in {2, dots, d - 2}$, set the fan-in threshold $tau_j := W^(t_j) >= 1$ with $t_j := 2^(j-1) \/ 2^(d-2) = 2^(j - d + 1)$, and partition Layer $j$ into heavy gates $H_j = {g in L_j : k_(j, g) > tau_j}$ ($|H_j| <= W_j \/ tau_j <= W^(1 - t_j)$) and light gates $L_j backslash H_j$ ($k_(j, g) <= tau_j$). Draw a single probabilistic $bb(F)_2$-polynomial at pointwise error $<= gamma$ for each gate in Layers $2, dots, d - 2$ (using Lemma 9a's single-gate bound and Alman–Williams \[22\]), for each of the $S_d$ Layer-$d$ gates via Lemma 9a (reusing the same $<= W_(d-1)$ drawn Layer-$(d-1)$ gate polynomials across all $S_d$ Layer-$d$ gates), and for each gate in the at most $d - 1$ optional $AC^0[2]_(D_0)[S_0]$ subcircuits. For each heavy-gate assignment $a = (a^((2)), dots, a^((d-2))) in {0, 1}^(sum_(j=2)^(d-2) |H_j|)$, inductively substitute the drawn light-gate polynomials of Layers $2, dots, j - 1$, the hardwired heavy-gate bits $a^((2)), dots, a^((j-1))$, and the intervening $AC^0[2]_(D_0)$ polynomials into each heavy gate $g in H_j$ to form $I^((j))_(a^((2)), dots, a^((j))) (z) = product_(g in H_j) (1 xor tilde(g)_(a^((2)), dots, a^((j-1))) (z) xor a^((j))_g)$, and likewise substitute into $Q_("top", 1), dots, Q_("top", S_d)$ (composed with the optional top $AC^0[2]_(D_0)$ subcircuit) to form $tilde(Q)_("top", a) (z)$. Define
$ P(z) := sum_(a^((2)), dots, a^((d-2))) (product_(j=2)^(d-2) I^((j))_(a^((2)), dots, a^((j))) (z)) dot tilde(Q)_("top", a^((2)), dots, a^((d-2))) (z). $
On any fixed input $x$, let $a^*(x)$ be the unique true heavy-gate trajectory. Whenever all at most $W$ gate polynomials in Layers $2, dots, d - 1$, all at most $S_d M'$ bucket-sum and CarryOut polynomials, and all at most $(d - 1) S_0$ gates in the optional $AC^0[2]_(D_0)$ subcircuits evaluate correctly *along the single true trajectory $a^*(x)$* (which fails with probability $<= (W + S_d M' + (d - 1) S_0) gamma$, incurring zero $2^(sum |H_j|)$ union-bound blowup!), every off-trajectory branch $a != a^*(x)$ vanishes at its first disagreeing layer $j_0$ while the true branch $a^*(x)$ equals $C(x)$. For the degree bound, $deg(P)$ is the max degree over summands: by Cauchy–Schwarz, $sum_(g in H_j) k_(j, g)^(1\/2) <= sqrt(|H_j| W_j) <= W^(1 - t_j \/ 2)$, and composing with the light gates of Layers $2, dots, j - 1$ (fan-in $<= tau_i$) yields exponent
$ 1 - t_j / 2 + 1 / 2 sum_(i=2)^(j-1) t_i = 1 - 2^(j-1) / 2^(d-1) + (2^(j-1) - 2) / 2^(d-1) = 1 - 2^(-(d-2)) = beta_(d-1), $
while composing $Q_("top", r)$ (exponent $1\/2$ in $W_(d-1) + W_d <= W$) with the light gates of Layers $2, dots, d - 2$ yields the identical exponent
$ 1 / 2 + 1 / 2 sum_(i=2)^(d-2) t_i = 1 / 2 + (2^(d-2) - 2) / 2^(d-1) = 1 - 2^(-(d-2)) = beta_(d-1). $
Collecting the polylogarithmic and $D_(AC)^(d-1)$ factors across the at most $d - 2$ composition steps yields the claimed degree bound. #h(1fr) $square$

*Fact 10 (Almost-everywhere $bb(F)_2$-rigid matrices in $ENP$ \[6, 7\]).* _For every constant $gamma_("rig") in (0, 1\/2)$, there exists a language $L in ENP$ such that for all sufficiently large $n$ (viewing $L_n$ as an $N_1 times N_2$ Boolean matrix with $N_1 = 2^(floor(n\/2)), N_2 = 2^(ceil(n\/2))$, so $log_2 N_1 = floor(n\/2)$), every matrix $M in bb(F)_2^(N_1 times N_2)$ with $rank_(bb(F)_2)(M) <= 2^((log_2 N_1)^(1 - gamma_("rig")))$ disagrees with $L_n$ on at least $(1\/2 - exp(-(log_2 N_1)^(2 gamma_("rig") \/ 3))) N_1 N_2$ entries \[7, Theorem 1.5\]._

== Proof of Theorem 2 (unified full-depth-shift wire vs. cross-rank tradeoff)

*Proof of Theorem 2.* Fix $d >= 3$, $D_0 >= 1$, $alpha in [0, 1)$, and $epsilon > 0$. Set $k := d - 1 >= 2$ and let $beta_(d-1) := 1 - 2^(-(d - 2)) = 1 - 2^(1 - k) in [1\/2, 1)$, so that $1 \/ beta_(d-1) = 1 + 1 \/ (2^(d - 2) - 1)$ (`Acc0Ptf2.beta_d_reciprocal_identity` applied at $k = d - 1$). Without loss of generality, replace $epsilon$ by $min(epsilon, (1 - alpha) \/ (2 beta_(d-1)))$ (which only strengthens the wire bound and guarantees $(1 - alpha)(1 + 1\/(2^(d-2)-1)) - epsilon > 0$). Let $C$ be any circuit in the class of Theorem 2 with $S_1 <= 2^(n^delta)$ Layer-1 $PTF_2$ gates of cross-rank $r_0 <= n^alpha$, optional $AC^0[2]_(D_0)[S_0]$ subcircuits with $S_0 <= 2^(n^delta)$ (between Layer $i$ and Layer $i+1$ for $1 <= i <= d-2$ and/or above Layer $d$), $S_d <= 2^(n^delta)$ Layer-$d$ gates ($S_d = 1$ if no top $AC^0[2]_(D_0)$ subcircuit is present), and Layers $2, dots, d$ wire count $W = sum_(j=2)^d W_j <= n^((1 - alpha)(1 + 1\/(2^(d - 2) - 1)) - epsilon)$. Setting $W_+ := max(1, W)$, we still have
$ W_+ <= n^((1 - alpha)(1 + 1\/(2^(d - 2) - 1)) - epsilon) $
even when $W = 0$. By our machine-checked exponent tradeoff (`Acc0Ptf2.theorem2_wire_rank_tradeoff` applied at $k = d - 1 >= 2$) to $W_+$,
$ W_+^(beta_(d-1)) dot n^alpha <= n^(1 - beta_(d-1) epsilon). $
Set $delta_1 := (beta_(d-1) epsilon) \/ (20 d D_0)$, $delta := delta_1 \/ 4$, $gamma := exp(-n^(delta_1))$, and $eta := exp(-n^(delta_1) \/ 2)$.

1. _Upper layers (PEER26 dyadic CSA + recursive heavy-light splitting):_ Apply Lemma 9 with per-gate error $gamma = exp(-n^(delta_1))$. Because $W <= n^2$, $S_d <= 2^(n^delta)$, $M' = O(W_d log^3 n) = poly(n)$, $S_0 <= 2^(n^delta)$, and $delta = delta_1 \/ 4$, the total pointwise error satisfies $(W + S_d M' + (d - 1) S_0) gamma <= exp(-n^(delta_1) \/ 2) = eta$ for all sufficiently large $n$. Moreover, $D_(AC)^(d-1) = O(n^((d-1) D_0 delta_1))$ and $(log(n\/gamma))^((7\/2)(d-2)) = O(n^(O(d delta_1)))$, so with $delta_1 = (beta_(d-1) epsilon) \/ (20 d D_0)$ (for $d >= 3, D_0 >= 1$) we obtain a probabilistic $bb(F)_2$-polynomial $P$ in the Layer-1 outputs $z$ of total degree
$ D_("top") <= D_(AC)^(d-1) dot W_+^(beta_(d-1)) dot (C_0 (log n)^(5.13) (log(n\/gamma))^(7\/2))^(d - 2) <= n^(beta_(d-1) epsilon \/ 4) dot W_+^(beta_(d-1)) $
for all sufficiently large $n$. By averaging over the randomness of $P$, there exists a deterministic multilinear $bb(F)_2$-polynomial $P^*$ of degree $<= D_("top")$ satisfying $Pr_x [P^*(z(x)) != C(x)] <= eta$.

2. _Layer-1 Sauer–Shelah $bb(F)_2$-rank approximation:_ Apply Lemma 8 to the $S_1 <= 2^(n^delta)$ Layer-1 $PTF_2$ gates (cross-rank $r_0 <= n^alpha$) with error $eta = exp(-n^(delta_1) \/ 2)$. This produces a matrix $M in bb(F)_2^(N_1 times N_2)$ disagreeing with $P^*(z(x))$ on at most an $eta$ fraction of inputs, and hence disagreeing with $C$ on at most $2 eta = 2 exp(-n^(delta_1) \/ 2)$ of inputs, with
$ log_2 rank_(bb(F)_2)(M) <= D_("top") dot (log_2(S_1 + n + 1) + log_2 K) <= D_("top") dot O(n^alpha dot n^(delta_1)). $
Substituting $D_("top") <= n^(beta_(d-1) epsilon \/ 4) W_+^(beta_(d-1))$ and $W_+^(beta_(d-1)) n^alpha <= n^(1 - beta_(d-1) epsilon)$ yields
$ log_2 rank_(bb(F)_2)(M) <= O(n^(1 - beta_(d-1) epsilon + beta_(d-1) epsilon \/ 4 + delta_1)) <= n^(1 - beta_(d-1) epsilon \/ 2) <= (log_2 N_1)^(1 - gamma_("rig")) $
for all sufficiently large $n$, where $gamma_("rig") := min(1\/4, beta_(d-1) epsilon \/ 3) < beta_(d-1) epsilon \/ 2$ and $log_2 N_1 = floor(n\/2)$.

3. _Rigidity contradiction:_ Applying Fact 10 with $gamma_("rig") = min(1\/4, beta_(d-1) epsilon \/ 3)$ (noting $delta = beta_(d-1) epsilon \/ (80 d D_0) < 2 gamma_("rig") \/ 3$, since $beta_(d-1) epsilon <= 1\/2$ implies $2 gamma_("rig") \/ 3 = 2 beta_(d-1) epsilon \/ 9$) yields a language $L in ENP$ such that for all sufficiently large $n$,
$ Pr_x [C(x) = L_n(x)] <= 1 / 2 + exp(-(log_2 N_1)^(2 gamma_("rig") \/ 3)) + 2 exp(-n^(delta_1) \/ 2) <= 1 / 2 + exp(-n^delta). $

4. _Preserving the full depth-shifted wire bound at $r_0 <= n^(beta_(d-1) epsilon \/ 4)$:_ When $alpha = beta_(d-1) epsilon \/ 4$, we have $(1 - alpha)(1 + 1\/(2^(d-2)-1)) = 1 + 1\/(2^(d-2)-1) - epsilon \/ 4$. Replacing $epsilon$ by $3 epsilon \/ 4$ in the argument above preserves the full depth-shifted wire bound $W <= n^(1 + 1\/(2^(d-2)-1) - epsilon)$ whenever $r_0 <= n^(beta_(d-1) epsilon \/ 4)$. #h(1fr) $square$

*Remark (Valid $AC^0[2]_(D_0)$ placements, $d = 2$, and interleaved Layers $d-1, d$).* In Theorem 2, $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuits may be placed freely between Layer $i$ and Layer $i+1$ for every $1 <= i <= d-2$ and above Layer $d$, but not below Layer $1$ (which would destroy the cross-rank $<= n^alpha$ halfspace lift) or between Layers $d-1$ and $d$ (which would disrupt the direct dyadic bucket-sum decomposition of Lemma 9a). Note that the $d = 2$ case ($(THR union SYM) compose PTF_2$) is subsumed as a special case of $d = 3$ at the same $W <= n^(2(1-alpha) - epsilon)$ threshold, while if an $AC^0[2]_(D_0)[2^(n^delta)]$ subcircuit is also placed between Layers $d-1$ and $d$, standard heavy-light splitting on all $d - 1$ upper layers still yields the unshifted bound $W <= n^((1-alpha)(1 + 1\/(2^(d-1)-1)) - epsilon)$.

== Proof of Theorem 3 (high cross-rank $r_0 = n^(1 - epsilon')$ for $ENP$ vs. $AC^0[2] compose PTF_2$)

*Proof of Theorem 3.* Fix $D_0 >= 1$ and $epsilon' > 0$. Without loss of generality cap $epsilon' < 1$ (replacing $epsilon'$ by $min(epsilon', 1\/2)$ only strengthens the cross-rank bound $n^(1 - epsilon')$, and ensures $n^(1 - epsilon') >= 1$ so $r_0 + 2 = O(n^(1 - epsilon'))$ and $1 - epsilon' \/ 2 > 1\/2$). Set $delta_1 := epsilon' \/ (4 D_0 + 8)$, $delta := delta_1 \/ 4$, and $eta := exp(-n^(delta_1))$. Let $C$ be any $AC^0[2]_(D_0)[S_0] compose PTF_2$ circuit with $S_0, S_1 <= 2^(n^delta)$ and bottom cross-rank $r_0 <= n^(1 - epsilon')$.

1. Apply Lemma 9 (the $W = 0$ case, i.e., Razborov–Smolensky \[16\]) to the top $AC^0[2]_(D_0)[S_0]$ circuit with error $eta$, and fix the randomness by averaging to obtain a deterministic multilinear $bb(F)_2$-polynomial $P^*$ in the Layer-1 $PTF_2$ outputs of degree
$ D_("top") <= (ceil(log_2(S_0 \/ eta)))^(D_0) <= O(n^(D_0 delta_1)) $
agreeing with $C$ on at least $1 - eta$ of inputs.

2. Apply Lemma 8 to the $S_1 <= 2^(n^delta)$ bottom $PTF_2$ gates (cross-rank $r_0 <= n^(1 - epsilon')$) with error $eta$. This yields a matrix $M in bb(F)_2^(N_1 times N_2)$ agreeing with $C$ on at least $1 - 2 eta$ of inputs and satisfying
$ log_2 rank_(bb(F)_2)(M) <= D_("top") dot (log_2(S_1 + n + 1) + C_5 (r_0 + 2)(log_2(S_1 \/ eta) + log_2 n + 1)) $
$ <= O(n^(D_0 delta_1) dot n^(1 - epsilon') dot n^(delta_1)) = O(n^(1 - epsilon' + (D_0 + 1) delta_1)) <= n^(1 - epsilon' \/ 2) <= (log_2 N_1)^(1 - gamma) $
for all sufficiently large $n$ (since $(D_0 + 1) delta_1 < epsilon' \/ 4$, taking $gamma := min(1\/4, epsilon' \/ 3) < epsilon' \/ 2$ with $log_2 N_1 = floor(n\/2)$).

3. Applying Fact 10 with $gamma = min(1\/4, epsilon' \/ 3)$ (noting $delta = epsilon' \/ (16 D_0 + 32) < 2 gamma \/ 3$) produces $L in ENP$ that cannot be $(1\/2 + exp(-n^delta))$-approximated by $C$ for any sufficiently large $n$. #h(1fr) $square$

= Proof of Theorem 4: 100% Deterministic $CAPP$ at polynomial rank $ell^alpha$

In Proposition 7, Merlin supplied the Matoušek simplicial partition and Arthur deterministically verified it. We now eliminate Merlin completely—constructing the simplicial partition *100% deterministically*—even at *polynomial* per-gate rank $r_0 <= ell^alpha$ for every $alpha in (0, 1\/3)$. The key algorithmic insight is an *asymmetric variable split* $(ell_1, ell_2) = (ell - k - floor(ell^beta), floor(ell^beta))$ with $beta = (1 - alpha)\/2$, which keeps the number of query hyperplanes $N_2 = 2^(ell_2)$ small enough that an exact deterministic greedy hitting-set $(1\/r)$-cutting over all canonical simplices runs in time $2^(O(ell^((1 + 3 alpha)\/2))) << 2^(ell - k)$, while point location on $N_1 = 2^(ell_1)$ points and blocked Coppersmith rectangular matrix multiplication both run in time $2^(ell - Omega(ell^(2 delta)))$.

== Deterministic $(1\/r)$-cutting via greedy hitting set on canonical simplices

Let $P_g = {Phi_g(x_1)} subset QQ^d inter intop(Delta_0)$ ($|P_g| = N_1$) and $H'_g = {H'_g(x_2)}$ ($|H'_g| = N_2$) be the lifted points and shifted query hyperplanes (strict margin $>= 1 \/ (2 D_g)$ by Lemma 6a(1)) in dimension $d = r_0 + 1 >= 2$. We resolve all degeneracies deterministically via *Simulation of Simplicity* \[20\] combined with symbolic moment-curve perturbation $tilde(Phi)_g(x_1) = Phi_g(x_1) + epsilon_0 mu(x_1)$ ($epsilon_0 -> 0^+$): by Lemma 6a(2)–(3), every strict sign of $H'_g(x_2)$ on $tilde(Phi)_g(x_1)$ is preserved with zero error, all $N_1$ points lie in strict general position, and every $(d+1) times (d+1)$ orientation determinant in $epsilon_0$ is evaluated deterministically in $poly(d, B_P, ell)$ time via $d + 1$ exact integer determinants.

*Lemma 11 (Deterministic Matoušek partition via greedy hitting set on canonical simplices).* _Given $P_g subset QQ^d inter intop(Delta_0)$ ($|P_g| = N_1$), shifted query hyperplanes $H'_g$ ($|H'_g| = N_2$, strict margin $>= 1\/(2 D_g)$), and a partition parameter $t >= 2$ satisfying $t^(1\/d) >= 2 C_7 d^2 log_2(N_2 + d + 2)$, one can **deterministically** construct a partition $(P_(g,1), dots, P_(g,t))$ of $P_g$ and $t$ closed simplices $(Delta_(g,1), dots, Delta_(g,t))$ (under symbolic Simulation of Simplicity) such that:_
1. _$|P_(g,p)| <= ceil(2 N_1 \/ t)$ and $P_(g,p) subset.eq Delta_(g,p)$ (closed-simplex assignment) for every $p in [t]$;_
2. _Every hyperplane $h in H'_g$ crosses at most_
$ kappa <= C_8 d^2 (log_2(N_2 + d + 2)) dot t^(1 - 1\/d) + log_2(N_2) + 1 $
_simplices among $Delta_(g,1), dots, Delta_(g,t)$;_
3. _The deterministic running time separates cleanly into cutting construction (independent of $N_1$) plus point location (linear in $N_1$):_
$ T_("det") = O(t dot (N_2 + d + 1)^(d(d+1)) dot N_2 dot d^2 t^(1\/d) log(N_2) dot poly(d, t, B_P, ell)) + O(t^2 dot N_1 dot poly(d, B_P, ell)). $

*Proof.* We run Matoušek's multiplicative-weights peeling loop directly on the actual shifted query hyperplanes $H'_g$ with *exact power-of-$2$ integer weights* $w(h) = 2^(kappa_j(h))$ (initialized to $w_1(h) = 1$, total weight $W_j = sum_(h in H'_g) w_j(h)$).
At round $j$ of the peeling loop, we need a deterministic subset $R_j subset.eq H'_g$ of size $m_j$ such that every simplex $Delta$ in the canonical bottom-vertex triangulation $cal(K)(R_j)$ clipped to $Delta_0$ has crossing weight $w_j(K(Delta)) <= W_j \/ r_j$, where $K(Delta) := {h in H'_g : h " crosses " Delta}$ is the exact simplex conflict set (testing all $d+1$ vertices of $Delta$ against $h$ directly).
Every simplex $Delta$ that can ever appear in $cal(K)(R)$ for any $R subset.eq H'_g$ is uniquely determined by at most $d(d+1)$ defining hyperplanes from $H'_g union partial Delta_0$ (each of its $d+1$ vertices is the intersection of $d$ hyperplanes). Hence the explicit family of all candidate canonical simplices has size at most
$ M_("cand") <= (N_2 + d + 1)^(d(d+1)). $
For each candidate simplex $Delta$, we deterministically compute its exact integer crossing weight $w_j(K(Delta)) = sum_(h in K(Delta)) w_j(h)$ in time $O(N_2 dot poly(d, t, B_P, ell))$ (each $w_j(h) = 2^(kappa_j(h))$ has bit-length $<= t$) and collect the family $cal(F)_j := {K(Delta) : r_j dot w_j(K(Delta)) > W_j}$ of all *bad* conflict sets ($|cal(F)_j| <= M_("cand")$).

We now construct a hitting set $R_j subset.eq H'_g$ for $cal(F)_j$ by the **deterministic greedy hitting-set algorithm**: maintain the set $cal(U) subset.eq cal(F)_j$ of currently unhit bad conflict sets (initially $cal(U) = cal(F)_j$). While $cal(U) != emptyset$, observe by exact integer double-counting that
$ sum_(h in H'_g) w_j(h) dot |{K in cal(U) : h in K}| = sum_(K in cal(U)) w_j(K) > |cal(U)| dot W_j / r_j. $
Dividing by $W_j = sum_(h in H'_g) w_j(h)$, there necessarily exists a hyperplane $h^* in H'_g$ hitting strictly more than $|cal(U)| \/ r_j$ sets in $cal(U)$. Selecting the $h^* in H'_g$ that maximizes $|{K in cal(U) : h^* in K}|$ reduces $|cal(U)|$ by at least a factor of $(1 - 1\/r_j)$ per step. After at most
$ m_j := ceil(r_j ln(M_("cand") + 1)) <= r_j d(d + 1) ln(N_2 + d + 2) + 1 = O(d^2 r_j log_2(N_2 + d + 2)) $
steps, $|cal(U)| < M_("cand") (1 - 1\/r_j)^(m_j) < 1$, so $cal(U) = emptyset$ and $R_j$ hits every bad conflict set in $cal(F)_j$! Consequently, no simplex $Delta in cal(K)(R_j)$ can lie in $cal(F)_j$ (since no hyperplane of $R_j$ crosses any simplex of $cal(K)(R_j)$), proving $w_j(K(Delta)) <= W_j \/ r_j$ for every $Delta in cal(K)(R_j)$.

In the arrangement of $m_j + d + 1$ hyperplanes (from $R_j union partial Delta_0$), each $d$-simplex of the canonical bottom-vertex triangulation $cal(K)(R_j)$ corresponds to a full flag of faces, so the number of simplices inside $Delta_0$ is at most $M(r_j) <= d! dot 2^d binom(m_j + d + 1, d) <= (O(m_j + d))^d <= (C_7 d^2 r_j log_2(N_2 + d + 2))^d$. Choosing the largest $r_j >= 2$ with $M(r_j) <= |P_("rem")| \/ (2 s) <= t$, we assign each remaining point of $P_("rem")$ to a *closed simplex* of $cal(K)(R_j)$ containing it (breaking any internal diagonal ties arbitrarily; because every shifted query hyperplane $h in H'_g$ has strict margin $>= 1 \/ (4 D_g)$ from every assigned point, all vertices $<= 0$ implies every assigned point is strictly negative, while all vertices $>= 0$ implies strictly positive, so `CROSSED` occurs iff $h$ strictly separates the vertices of $Delta$). Locating all remaining points of $P_("rem")$ inside the at most $t$ simplices of $cal(K)(R_j)$ takes time $O(t dot N_1 dot poly(d, B_P, ell))$ per round (total $O(t^2 N_1 poly(d, B_P, ell))$ over $t$ rounds). Peeling $s = ceil(N_1 \/ t)$ points from a heavy simplex $Delta_j$ and doubling $w(h) <- 2 w(h)$ for every $h in K(Delta_j)$ yields $W_(t+1) <= N_2 exp(sum_(j=1)^t 1\/r_j)$, giving the claimed crossing bound $kappa <= C_8 d^2 (log_2(N_2 + d + 2)) t^(1 - 1\/d) + log_2(N_2) + 1$ and the claimed deterministic running time. #h(1fr) $square$

*Proof of Theorem 4.* Fix $d_0, m >= 1$ and $alpha in (0, 1\/3)$, and set
$ beta := (1 - alpha) / 2. $
Observe that $beta - alpha = (1 - 3 alpha) \/ 2 > 0$ and $2 alpha + beta = (1 + 3 alpha) \/ 2 < 1$. Choose $delta > 0$ sufficiently small relative to $(1 - 3 alpha)$ and $(d_0, m)$ so that the Beigel–Tarui parameters satisfy $M <= 2^(ell^(c_1 delta))$ and $D <= ell^(c_1 delta)$ with
$ alpha + (c_1 + 3) delta < beta. $
Let $C in ACC^0_(d_0)[m](2^(ell^delta)) compose PTF_2$ have per-gate symmetric matrix rank $r_0 <= ell^alpha$ and integer bit-length $B <= 2^(ell^delta)$.

1. _Batching & Beigel–Tarui:_ Batch $k = ceil(ell^(2 delta))$ variables using Ajtai's constant-depth $AC^0$ approximate counter \[14\] with *constant* additive error $eta_1 = 1\/20$ (size $poly(2^k) = 2^(O(ell^(2 delta)))$), and apply Beigel–Tarui to obtain $SYM compose AND_D$ with $M <= 2^(ell^(c_1 delta))$ and $D <= ell^(c_1 delta)$ over $S' <= 2^(O(ell^(2 delta)))$ bottom $PTF_2$ gates on $ell - k$ variables.
2. _Asymmetric variable split & deterministic Matoušek partition:_ Split the remaining $ell - k$ variables asymmetrically into $x_1 in {0, 1}^(ell_1)$ and $x_2 in {0, 1}^(ell_2)$, where
$ ell_2 := floor(ell^beta), quad ell_1 := ell - k - ell_2, quad N_1 = 2^(ell_1), quad N_2 = 2^(ell_2). $
Lift each gate $g in [S']$ into $RR^d$ ($d = r_0 + 1 <= ell^alpha + 1$) via Lemmas 1 and 2 ($B_P = 2^(O(ell^delta))$) and shift each query hyperplane by $+ 1\/(2 D_g)$ via Lemma 6a(1). Set $t$ by
$ log_2 t := ceil( d dot (log_2(320 S') + 4 log_2(d ell) + C_9) ) = O(ell^(alpha + 2 delta)). $
By Lemma 11, the total crossing error across all $S'$ gates is at most $1\/20$, and the deterministic partition construction takes time:
- _Cutting construction:_ $S' dot t dot (N_2 + d + 1)^(d(d+1)) dot poly(N_2, t, d, B_P, ell) = 2^(O(ell^(2 alpha + beta) + ell^(alpha + 2 delta))) = 2^(O(ell^((1 + 3 alpha)\/2))) << 2^(ell - k)$ (since $(1 + 3 alpha)\/2 < 1$);
- _Point location:_ $S' dot t^2 dot N_1 dot poly(d, B_P, ell) = 2^(ell - k - ell^beta + O(ell^(alpha + 2 delta))) << 2^(ell - k)$ (since $alpha + 2 delta < beta$);
- _Vertex-crossing table:_ $O(S' t N_2 dot poly(d, B_P, ell)) = 2^(ell^beta + O(ell^(alpha + 2 delta))) << 2^(ell - k)$.
3. _Blocked Coppersmith Rectangular Matrix Multiplication:_ The inner dimension is
$ R_("mat") = M dot t^D = 2^(ell^(c_1 delta) + D log_2 t) = 2^(O(ell^(alpha + (c_1 + 2) delta))) << 2^(0.17 ell^beta) = N_2^(0.17) $
(since $alpha + (c_1 + 2) delta < beta$). Partition the $N_1$ rows of $A_j in {0, 1}^(N_1 times R_("mat"))$ into $ceil(N_1 \/ N_2)$ blocks of at most $N_2$ rows each, and multiply each $(N_2 times R_("mat"))$ block by $B_j in {0, 1}^(R_("mat") times N_2)$ using Coppersmith's rectangular matrix multiplication algorithm \[15\] in time $tilde(O)(N_2^2 dot poly(D, log M))$ per block. Summing over all $ceil(N_1 \/ N_2)$ blocks takes total deterministic time
$ (k + 1) dot ceil(N_1 / N_2) dot tilde(O)(N_2^2 dot poly(D, log M)) = tilde(O)(N_1 N_2 dot poly(ell)) = tilde(O)(2^(ell - k) dot poly(ell)) = 2^(ell - Omega(ell^(2 delta))), $
yielding a 100% deterministic $(1\/10)$-approximation to $Pr_(x in {0,1}^ell)[C(x) = 1]$. #h(1fr) $square$

= Proof of Theorem 5: Hybrid low-rank + sub-quadratic $ell^(2 - epsilon)$-sparse $PTF_2$

We now prove Theorem 5 in three crisp steps: absorbing diagonal entries $x_i^2 = x_i$ into the linear terms, applying our Matching-Rank Lemma (machine-checked in Lean 4.36), running a deterministic scan over a $2 h_0$-wise independent hash family that directly tests restricted matrix rank via Gaussian elimination, and invoking Theorem 4.

*Lemma 12 (Matching-Rank Lemma).* _Let $S in RR^(ell times ell)$ be any **strictly zero-diagonal** matrix whose nonzero entries define a simple graph $G = ([ell], E)$ with minimum vertex cover size $tau(G)$ and maximum matching size $nu(G)$. Then_
$ rank(S) <= 2 tau(G) <= 4 nu(G). $

*Proof.* Let $C subset.eq [ell]$ be a minimum vertex cover of $G$ ($|C| = tau(G)$). Decompose $S = S_1 + S_2$ where $(S_1)_(i,j) = S_(i,j)$ if $i in C$ (else $0$) and $(S_2)_(i,j) = S_(i,j)$ if $i in.not C$ (else $0$). Every nonzero row of $S_1$ lies in $C$, so $rank(S_1) <= |C|$. Every nonzero entry $(S_2)_(i,j)$ has $i != j$ (zero-diagonal) and $i in.not C$, so by the vertex-cover property $j in C$; hence every nonzero column of $S_2$ lies in $C$, giving $rank(S_2) <= |C|$. Thus $rank(S) <= rank(S_1) + rank(S_2) <= 2 |C| = 2 tau(G)$ (formally verified in Lean 4.36 as `Acc0Ptf2.vertex_cover_rank_bound`). Finally, the endpoints of any maximal matching of size $<= nu(G)$ form a vertex cover of size $<= 2 nu(G)$, so $tau(G) <= 2 nu(G)$ and $rank(S) <= 4 nu(G)$. #h(1fr) $square$

*Proof of Theorem 5.* First, for every bottom gate $g in [S]$ and every $i in [ell]$, because $x_i^2 = x_i$ on ${0, 1}^ell$, absorb every diagonal entry $(M_g)_(i,i) x_i^2$ into the linear coefficient $(w_g)_i <- (w_g)_i + (M_g)_(i,i)$ and set $(M_g)_(i,i) <- 0$ (which preserves exact evaluation on ${0, 1}^ell$ and increases integer bit-length by at most $+1$). In particular, any diagonal contribution of $S_g$ (such as $S_g = I$) is absorbed into $w_g$, so $S_g$ is strictly zero-diagonal and its nonzero entries define a simple graph $G_g$ with $|E(G_g)| <= nnz(S_g) <= ell^(2 - epsilon)$.

Fix constants $d_0, m >= 1$ and $epsilon in (0, 1)$, and set $alpha_0 := epsilon \/ 16$, $h_0 := ceil(ell^(epsilon \/ 16))$, and round the bucket count to a **power of $2$**: $q := 2^(ceil((1 - epsilon \/ 3) log_2 ell)) in [ell^(1 - epsilon \/ 3), 2 ell^(1 - epsilon \/ 3))$. Partition the $ell$ variables into $q$ blocks via a hash function $h : [ell] -> [q]$ (obtained by truncating a degree-$(2 h_0 - 1)$ polynomial over $bb(F)_(q')$ with $q' = 2^(ceil(log_2 ell))$ to its top $log_2 q$ bits, which gives *exact* uniform marginals $1\/q$ because $q | q'$) and consider a single bucket $B = h^(-1)(b)$ of expected size $ell \/ q in (ell^(epsilon \/ 3) \/ 2, ell^(epsilon \/ 3)]$.
For a single edge $e = (u, v) in E(G_g)$, the probability under a $2 h_0$-wise independent hash function $h : [ell] -> [q]$ that both endpoints land in a fixed bucket $b in [q]$ is $1 \/ q^2$. For $h_0$ *vertex-disjoint* edges (a matching of size $h_0$), all $2 h_0$ endpoints are distinct, so under $2 h_0$-wise independence the probability that all $h_0$ edges land inside bucket $b$ is *exactly* $q^(-2 h_0)$.
Since $G_g$ has at most $nnz(S_g) <= ell^(2 - epsilon)$ edges, the number of matchings of size $h_0$ in $G_g$ is at most $binom(ell^(2 - epsilon), h_0) <= (e ell^(2 - epsilon) \/ h_0)^(h_0)$. Hence the expected number of surviving $h_0$-matchings in bucket $b$ for a single gate $g$ is at most
$ (e ell^(2 - epsilon) / h_0)^(h_0) dot q^(-2 h_0) <= (e ell^(2 - epsilon - 2 + 2 epsilon \/ 3) / h_0)^(h_0) = (e ell^(-epsilon \/ 3) / h_0)^(h_0) <= ell^(-(epsilon \/ 3) h_0). $
Taking a union bound over all $S <= 2^(ell^delta)$ bottom gates (with $delta < epsilon \/ 20$, so $S << ell^((epsilon \/ 3) h_0)$) and all $q$ buckets:
1. _Existence of a low-rank bucket $B$:_ Let $cal(H)$ be the explicit $2 h_0$-wise independent family of hash functions $h : [ell] -> [q]$ (Alon–Babai–Itai \[21\], via degree-$(2 h_0 - 1)$ polynomials over $bb(F)_(q')$ truncated to $log_2 q$ bits), of size $|cal(H)| = (q')^(2 h_0) = ell^(O(h_0)) = 2^(O(ell^(epsilon \/ 16) log ell)) = 2^(o(ell^(epsilon \/ 3)))$. With probability $> 1\/2$ over $h in cal(H)$, every bucket $b in [q]$ satisfies $nu(G_g[h^(-1)(b)]) < h_0 = ceil(ell^(epsilon \/ 16))$ for all $g in [S]$; since $q < 2 ell^(1 - epsilon \/ 3)$, the pigeonhole principle guarantees a bucket $B = h^(-1)(b)$ of size $ell' := |B| >= ell \/ q > ell^(epsilon \/ 3) \/ 2$. On this bucket $B$, by Lemma 12 applied to the strictly zero-diagonal matrix $S_g[B, B]$,
$ rank(S_g[B, B]) <= 4 nu(G_g[B]) <= 4 h_0 = O(ell^(epsilon \/ 16)) = O((ell')^(3 \/ 16)). $
Since $rank(L_g[B, B]) <= rank(L_g) <= ell^(alpha_0) = O((ell')^(3 \/ 16))$, every gate $g in [S]$ satisfies
$ rank(M_g[B, B]) <= rank(L_g[B, B]) + rank(S_g[B, B]) = O((ell')^(3 \/ 16)) <= (ell')^(1 \/ 4) $
(for all sufficiently large $ell$), where $1\/4 < 1\/3$ matches Theorem 4!
2. _Deterministic hash scan via direct rank testing (no decomposition access needed):_ Without needing access to the promised decomposition $(L_g, S_g)$, the algorithm deterministically enumerates all $h in cal(H)$ and buckets $b in [q]$ with $|h^(-1)(b)| >= ell^(epsilon \/ 3) \/ 2$, directly computes $rank_(QQ)(M_g[B, B])$ for every gate $g in [S]$ via exact Gaussian elimination in $poly(S, ell, B_("len"))$ time, and selects the first bucket $B$ satisfying $rank_(QQ)(M_g[B, B]) <= (ell')^(1\/4)$ for all $g in [S]$. Total scan time is $|cal(H)| dot q dot poly(S, ell, B_("len")) = 2^(o(ell^(epsilon \/ 3)))$, and Step 1 guarantees success.
3. _Invoke Theorem 4:_ Iterate deterministically over all $2^(ell - ell')$ assignments to the outside variables $[ell] backslash B$ (which only modify linear and constant terms, leaving $M_g[B, B]$ unchanged). For each outside assignment, the restricted circuit on the $ell' = Theta(ell^(epsilon \/ 3))$ live variables in $B$ lies in $ACC^0_(d_0)[m](2^((ell')^(delta'))) compose PTF_2^("rank" <= (ell')^(1\/4),\; "bit-len" <= 2^((ell')^(delta')))$ (for $delta < (epsilon \/ 3) delta'$). Running Theorem 4's 100% deterministic $(1\/10)$-$CAPP$ algorithm (with $alpha = 1\/4 < 1\/3$) on each restricted circuit takes time $2^(ell' - Omega((ell')^(delta')))$, and averaging the $2^(ell - ell')$ outputs yields a 100% deterministic $(1\/10)$-approximation to $Pr_(x in {0,1}^ell) [C(x) = 1]$ in total time
$ 2^(ell - ell') dot 2^(ell' - Omega((ell')^(delta'))) = 2^(ell - Omega(ell^(epsilon delta' \/ 3))). $
#h(1fr) $square$

*Proof of Corollary 5.1.* First reduce all variables multilinearily ($x_i^2 = x_i$) so every monomial is squarefree. For each bottom $PTF_k$ gate $g in [2^(ell^delta)]$, let $H_g$ be the hypergraph of its at most $ell^(2 - epsilon)$ sparse monomials of degree $2 <= |e| <= k$, and replace $G_g$ by the *$2$-shadow graph* $partial_2(H_g)$ containing all pairs ${u, v} subset.eq e$ for $e in H_g$, which has at most $|E_g| <= binom(k, 2) ell^(2 - epsilon)$ edges. Set the power-of-$2$ bucket count $q := 2^(ceil((1 - epsilon \/ 3) log_2 ell))$ and $h := ceil(ell^(delta_0))$ for small $delta_0 > 0$, and enumerate all $h_("hash") in cal(H)$ and buckets $V' = h_("hash")^(-1)(b)$ of size $ell' := |V'| >= ell^(epsilon \/ 3) \/ 2$.

Crucially, for degree $k >= 3$, a live-only rank test (setting outside variables to $0$) is *insufficient*: a term such as $x_("outside") sum u_i v_i$ vanishes when $x_("outside") = 0$ and passes a live-only test, yet has unbounded rank once $x_("outside") = 1$ is fixed! Therefore, without needing access to the decomposition, for each candidate bucket $V'$ the algorithm explicitly iterates over all $2^(ell - ell')$ outside assignments $x_(overline(V')) in {0, 1}^(ell - ell')$ and **directly tests the actual restricted mixed-flattening matrix** $A_(g, x_(overline(V')))^("mix")$ for every gate $g in [S]$ via exact Gaussian elimination, aborting $V'$ immediately if any outside assignment exceeds rank $(ell')^(1\/4)$ and selecting the first bucket $V'$ that passes for *all* $2^(ell - ell')$ outside assignments. Because $|cal(H)| dot q = 2^(o(ell^(epsilon \/ 3))) = 2^(o(ell'))$, the total testing cost across all candidate buckets is at most $|cal(H)| dot q dot 2^(ell - ell') dot poly(S, (ell')^k, B_("len")) = 2^(ell - ell' + o(ell')) << 2^(ell - Omega(ell^(epsilon delta' \/ 3)))$.

Existence of a passing bucket $V'$ is guaranteed because the $2 h$-wise independent union bound over $partial_2(H_g)$ yields a bucket $V'$ of size $ell' >= ell^(epsilon \/ 3) \/ 2$ where every $partial_2(H_g)[V']$ has maximum matching size $< h$ and hence a vertex cover $T_g subset.eq V'$ of size $|T_g| <= 2 h$. Because $T_g$ covers every pair of vertices in $partial_2(H_g)[V']$, every original hyperedge $e in H_g$ satisfies $|e inter (V' backslash T_g)| <= 1$. Consequently, for *every* assignment $x_(overline(V'))$ to the outside variables $[ell] backslash V'$, every surviving monomial of $H_g$ (including all cross-edges of degrees $2, dots, k$) contains at most *one* variable outside $T_g$: it is a product of a subset $J subset.eq T_g$ ($1 <= |J| <= k - 1$) with a linear form on $V' backslash T_g$ (plus pure terms inside $T_g$ or linear terms). Grouping monomials by their subset $J subset.eq T_g$ ($1 <= |J| <= k - 1$) gives an exact CP-rank decomposition (and hence rational mixed flattening factorization via Lemma 4) of cross-rank at most
$ sum_(j=1)^(k-1) binom(2 h, j) = O(h^(k - 1)) = O(ell^((k - 1) delta_0)) <= (ell')^(1\/4) $
for $delta_0 < epsilon \/ (16 k)$ simultaneously for every outside assignment $x_(overline(V'))$. Invoking Theorem 4's deterministic $(1\/10)$-$CAPP$ algorithm (with $alpha = 1\/4 < 1\/3$) on each restricted circuit and averaging over $x_(overline(V'))$ yields total deterministic time $2^(ell - Omega(ell^delta))$. Finally, for sharpness at any $k >= 3$: given any unrestricted dense $ACC^0 compose PTF_2$ circuit on $ell - (k - 2)$ variables, multiplying every quadratic form by the single $(k - 2)$-monomial $product_(t=1)^(k - 2) x_t$ produces a homogeneous $PTF_k$ circuit with at most $binom(ell, 2) <= ell^2 \/ 2$ monomials per gate, proving that the $ell^(2 - epsilon)$ threshold cannot be pushed to $ell^2 \/ 2$ without breaking unrestricted dense $ACC^0 compose PTF_2$. #h(1fr) $square$

= Machine-checked Lean 4.36 partial formalization

To provide machine-checked assurance for the algebraic and combinatorial core of the paper, `Acc0Ptf2.lean` provides a **partial formalization** in Lean 4.36 against Mathlib covering 9 core algebraic, convexity-soundness, shrunk-simplex interior-crossing, projection-rank, Waring-rank, wire-rank exponent tradeoff, and vertex-cover rank lemmas, built with `warningAsError = true` (`lake build --wfail`), using *zero* `sorry`, *zero* `admit`, *zero* `native_decide`, and *zero* custom axioms (verified via `#print axioms`, depending only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`). The remaining geometric-cutting, algorithmic, and complexity-theoretic reductions (Matoušek/greedy cuttings, Beigel–Tarui, Coppersmith matrix multiplication, Sauer–Shelah row sampling, and Murray–Williams / Chen–Lyu transfers) are proved on paper. Table 2 maps each of the 9 verified Lean theorems to its role in this paper.

#block(breakable: false)[
#set text(size: 9pt)
#align(center)[
#table(
  columns: (38%, 14%, 48%),
  stroke: 0.45pt,
  inset: 4.5pt,
  [*Lean theorem (`Acc0Ptf2.lean`)*], [*Paper result*], [*Verified statement*],
  [`cross_partition_halfspace_lift`], [Lemma 1], [$x_1^T (U V^T) x_2 + f(x_1) + h(x_2) = ⟨ Phi(x_1), Psi(x_2) ⟩ + h(x_2)$ in $RR^(r_0 + 1)$],
  [`simplex_verifier_sound_ge0`], [Lemma 5(1)], [$forall i, f(v_i) >= 0 ==> f(sum lambda_i v_i) >= 0$ (tie-safe)],
  [`simplex_verifier_sound_lt0`], [Lemma 5(2)], [$forall i, f(v_i) < 0 ==> f(sum lambda_i v_i) < 0$ (tie-safe)],
  [`shrunk_simplex_strict_interior_crossing`], [Lemma 6(2)], [Boundary-touching crossing on $Delta'$ implies strict separation of $Delta$],
  [`projection_rank_bound`], [Lemma 3(1)], [$rank(P^T M P) <= rank(M)$ over any field $F$],
  [`waring_cross_rank_bound`], [Lemma 4(1)], [$(a + b)^k - a^k - b^k = sum_(j=1)^(k-1) binom(k, j) a^j b^(k-j)$ ($k - 1$ summands)],
  [`beta_d_reciprocal_identity`], [Theorem 2], [$1 \/ (1 - 2^(1 - k)) = 1 + 1 \/ (2^(k - 1) - 1)$ for $k >= 2$ (applied at $k = d - 1$)],
  [`theorem2_wire_rank_tradeoff`], [Theorem 2], [$W <= n^((1 - alpha)(1 + 1\/(2^(k-1)-1)) - epsilon) ==> W^(beta_k) n^alpha <= n^(1 - beta_k epsilon)$ (at $k = d - 1$)],
  [`vertex_cover_rank_bound`], [Lemma 12], [$forall i j, S_(i j) != 0 ==> i in C or j in C$ implies $rank(S) <= 2 |C|$],
)
]
]

= References

#set par(hanging-indent: 1.8em, first-line-indent: 0em)

\[1\] R. Williams. Nonuniform $ACC$ circuit lower bounds. _Journal of the ACM_, 61(1):2:1–2:32, 2014 (preliminary version in _CCC 2011_).

\[2\] R. Williams. New algorithms and lower bounds for circuits with linear threshold gates. _Theory of Computing_, 14(17):1–25, 2018 (preliminary version in _STOC 2014_).

\[3\] C. Murray and R. Williams. Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for $sans("NP")$. In _Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018)_, pages 890–901, 2018.

\[4\] L. Chen and H. Ren. Strong average-case lower bounds from non-trivial derandomization. In _Proceedings of the 52nd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2020)_, pages 1327–1334, 2020.

\[5\] L. Chen and H. Ren. Strong average-case circuit lower bounds from non-trivial derandomization. _SIAM Journal on Computing_, 51(3):STOC20-115–STOC20-173, 2022.

\[6\] L. Chen, X. Lyu, and R. Williams. Almost-everywhere circuit lower bounds from non-trivial derandomization. In _Proceedings of the 61st IEEE Annual Symposium on Foundations of Computer Science (FOCS 2020)_, pages 1–12, 2020.

\[7\] L. Chen and X. Lyu. Inverse-exponential correlation bounds and extremely rigid matrices from a new derandomized XOR lemma. In _Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2021)_, pages 761–771, 2021.

\[8\] T. Sakai, K. Seto, S. Tamaki, and J. Teruyama. Bounded depth circuits with weighted symmetric gates: satisfiability, lower bounds and compression. In _Proceedings of the 40th International Symposium on Mathematical Foundations of Computer Science (MFCS 2015)_, LNCS 9235, pages 552–563, 2015.

\[9\] E. Ben-Sasson and E. Viola. Short PCPs with projection queries. In _Proceedings of the 41st International Colloquium on Automata, Languages, and Programming (ICALP 2014)_, LNCS 8572, pages 163–173, 2014.

\[10\] J. Matoušek. Efficient partition trees. _Discrete & Computational Geometry_, 8(3):315–334, 1992.

\[11\] K. L. Clarkson. A randomized algorithm for closest-point queries. _SIAM Journal on Computing_, 17(4):830–847, 1988.

\[12\] B. Chazelle and J. Friedman. A deterministic view of random sampling and its use in geometry. _Combinatorica_, 10(3):229–249, 1990.

\[13\] R. Beigel and J. Tarui. On $ACC$. _Computational Complexity_, 4(4):350–366, 1994.

\[14\] M. Ajtai. $Sigma_1^1$-formulae on finite structures. _Annals of Pure and Applied Logic_, 24(1):1–48, 1983.

\[15\] D. Coppersmith. Rapid multiplication of rectangular matrices. _SIAM Journal on Computing_, 11(3):467–471, 1982.

\[16\] A. A. Razborov. Lower bounds on the size of bounded depth circuits over a complete basis with logical addition. _Mathematical Notes of the Academy of Sciences of the USSR_, 41(4):333–338, 1987.

\[17\] R. Smolensky. Algebraic methods in the theory of lower bounds for Boolean circuit complexity. In _Proceedings of the 19th Annual ACM Symposium on Theory of Computing (STOC 1987)_, pages 77–82, 1987.

\[18\] J. Spencer. _Ten Lectures on the Probabilistic Method_. CBMS-NSF Regional Conference Series in Applied Mathematics, SIAM, 1987.

\[19\] P. Raghavan. Probabilistic construction of deterministic algorithms: approximating packing integer programs. _Journal of Computer and System Sciences_, 37(2):130–143, 1988.

\[20\] H. Edelsbrunner and E. P. Mücke. Simulation of simplicity: a technique to cope with degenerate cases in geometric algorithms. _ACM Transactions on Graphics_, 9(1):66–104, 1990.

\[21\] N. Alon, L. Babai, and A. Itai. A fast and simple randomized parallel algorithm for the maximal independent set problem. _Journal of Algorithms_, 7(4):567–583, 1986.

\[22\] J. Alman and R. Williams. Probabilistic polynomials and Hamming nearest neighbors. In _Proceedings of the 56th IEEE Annual Symposium on Foundations of Computer Science (FOCS 2015)_, pages 136–150, 2015.

\[23\] R. Williams. Communication and circuit complexity consequences of Fourier matrix rigidity. MIT CSAIL manuscript (`Fourier-matrix-rigidity.pdf`), Lemma 10.1.

\[24\] S. Muroga. _Threshold Logic and Its Applications_. Wiley-Interscience, 1971.
