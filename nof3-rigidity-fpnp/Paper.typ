#let author = "Daniel Berlin"
#let title = "Exponential 3-Party F_q-NOF Rigidity and Parity-NOF Lower Bounds in FP^NP and E^NP"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.96in, y: 0.85in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let FF = $bb(F)$
#let Fq = $bb(F)_q$
#let Fp = $bb(F)_p$
#let F2 = $bb(F)_2$
#let QQ = $bb(Q)$
#let ZZ = $bb(Z)$
#let RR = $bb(R)$
#let NN = $bb(N)$
#let CC = $bb(C)$
#let calU = $cal(U)$
#let calF = $cal(F)$
#let FP = math.sans("FP")
#let NP = math.sans("NP")
#let Pclass = math.sans("P")
#let Eclass = math.sans("E")
#let DTIME = math.sans("DTIME")
#let MOD = math.sans("MOD")
#let NOF = math.sans("NOF")
#let NAND = math.upright("NAND")
#let ETR = math.sans("ETR")
#let HN = math.sans("HN")
#let poly = math.op("poly")
#let supp = math.op("supp")
#let charop = math.op("char")
#let tr = math.op("tr")
#let bit = math.op("bit")
#let otimes = $times.o$
#let langle = $chevron.l$
#let rangle = $chevron.r$

#align(center)[
  #text(size: 15.8pt, weight: "bold", hyphenate: false)[
    Exponential 3-Party $Fq$-$NOF$ Rigidity and \
    $plus.o$-$NOF$ Lower Bounds in $FP^NP$ and $Eclass^NP$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* Proving super-logarithmic lower bounds on 3-party Number-on-Forehead ($NOF$) communication complexity—and in particular on 3-party $plus.o$-$NOF$ ($F2$-$NOF$ rank) and $MOD_p$-$NOF$ ($Fq$-$NOF$ rank)—for explicit functions has been a longstanding challenge, with no explicit super-logarithmic $Fq$-$NOF$ rank lower bound known to our knowledge. Adapting the self-verifying compression chain of `000157-rigid-matrices-np-oracle` (combining finite counting via $NP$-oracle prefix search with modulus-amplifying straight-line programs) from 2D matrices to 3-tensors on $[B]^3$ ($B = 2^(n\/3)$, $N = 2^n = B^3$) using *plain Boolean $NAND$ circuits only*—requiring no matrix-multiplication oracle gates, no Behrend Hadamard reduction, and no DGW dictionary witness—we construct in $FP^NP$ (on input $1^N$) and $Eclass^NP$ (for *all* sufficiently large $n in NN$) explicit 3-party functions with *exponential* $Fq$-$NOF$ rank and *simultaneous near-maximal rigidity*. Specifically, for any finite field $Fq$ ($charop(Fq) = p$), any valid matrix-multiplication exponent bound $omega_0 >= omega$, and any $delta in (0, (3 - omega_0)\/4)$, there is a constant $c_0 > 0$ and a deterministic $poly(N)$-time algorithm with an $NP$ oracle outputting a *single common tensor* $f_n : {0, 1}^n -> Fp$ that has no $(R, s)$ $Fq$-$NOF$ decomposition (rank $R <= R_max = floor(B^((3 - omega_0)\/4 - delta))$ and sparsity $s = floor(N \/ (R_max dot n^(c_0)))$) simultaneously for all $R <= R_max$. Using $omega_0 = 2.371552$ (Williams–Xu–Xu–Zhou, 2024) and any sufficiently small $delta in (0, 0.00021)$, this yields 3-party $plus.o$-$NOF$ and $MOD_p$-$NOF$ complexity $Lambda = log_2 R > 0.0523 n$ even against $s >= 2^(0.9476 n - o(n))$ entry corruptions, strictly subsuming deterministic interactive 3-party $NOF$ protocols; using Strassen's algorithm alone ($omega_0 = 2.8074$, $0 < delta < 0.00015$) already yields $Lambda > 0.016 n$. We also analyze the sharp structural barriers at $T >= 4$ parties (the $T$-hyperclique barrier), 2D matrix rigidity engines, and characteristic-$0$ rigidity ($ETR$\/$HN$), and report a partial Lean 4.36 formalization (`Nof3RigidityFpnp.lean`, 18 verified theorems, zero warnings, zero `sorry`).

= Introduction and main results

In the $k$-party Number-on-Forehead ($NOF$) communication model of Chandra, Furst, and Lipton \[1\], $k$ players wish to evaluate a function $f(x_1, dots, x_k)$ where player $i$ sees all inputs *except* $x_i$. Even for $k = 3$ parties, proving strong explicit lower bounds in algebraic $NOF$ models—such as $plus.o$-$NOF$ (where the output is the $F2$-sum of cylinder intersections, capturing $F2$-$NOF$ tensor rank) or $MOD_p$-$NOF$ ($Fq$-$NOF$ rank)—has remained notoriously difficult. While classical discrepancy and Gowers-norm methods yield $Omega(n \/ 2^k)$ bounds for randomized $NOF$ protocols \[2, 3\], no explicit super-logarithmic $Fq$-$NOF$ rank lower bound is known to our knowledge (even without rigidity), and explicit lower bounds for *rigidity* of 3-party $NOF$ tensors (ruling out *simultaneous* low $Fq$-$NOF$ rank plus sparse error corrections) have remained open.

In the 2D matrix setting, Alman and Chen \[4\], Bhangale, Harsha, Paradise, and Tal \[5\], and Chen, Lyu, and Williams \[6\] pioneered the use of an $NP$ oracle ($FP^NP$ and $Eclass^NP$) to construct explicit rigid matrices by combining non-trivial circuit analysis with witness compression. A parallel line of work constructs hard combinatorial objects via range avoidance with an $NP$ oracle (Korten \[7\]; Chen, Hirahara, and Ren \[8\]; Li \[9\]). However, generic range avoidance in $FP^NP$ does not directly produce rigid 3-tensors at our parameters: the natural generator mapping an $(R, s)$ decomposition to its truth table has description length $Omega(s + R B^2)$ and output length $N$, which is neither a $sans("NC")^0$ generator nor a polynomial-stretch generator when $s = N \/ (R dot poly(n))$, and deterministic $FP^NP$ range avoidance for general polynomial-time generators remains open (cf. `000158-range-avoidance-ma-oracle`, which reaches $FP^(upright("prMA"))$ rather than $FP^NP$). Recently, the self-verifying compression framework of `000157-rigid-matrices-np-oracle` \[10\] streamlined the 2D matrix-rigidity paradigm into a purely finite, plain-circuit counting chain (`framework.tex` Prop. `counting` + `integers.tex` Lemma `slp`) that avoids PCPs of proximity altogether by checking a universal $NAND$ constraint system via modulus amplification and 4-way sum queries.

In this paper, we lift this self-verifying compression chain to *3-tensors* on $[B]^3$ ($B = 2^(n\/3)$, $N = 2^n = B^3$) and observe a remarkable algebraic phenomenon: whereas evaluating a 4-way sum of low-rank 2D matrices requires rectangular matrix multiplication or Behrend/DGW machinery, evaluating a *4-way sum of rank-1 3-party $NOF$ cylinder intersections* collapses *identically* to a single $B times B$ square matrix trace $tr(C_bold(j) A_bold(j) B_bold(j)^top)$! Because $B = N^(1\/3)$, each $B times B$ matrix multiplication takes only $B^(omega_0 + o(1)) = N^(omega_0\/3 + o(1)) << N$ gates—leaving a massive multiplicative headroom $N \/ B^(omega_0) = B^(3 - omega_0)$ that absorbs $(R')^4$ traces for *exponential* rank $R = B^((3 - omega_0)\/4 - delta) = 2^(Omega(n))$! Moreover, the entire verifier is built from *plain Boolean $NAND$ circuits only* (no matrix-multiplication oracle gates, no Behrend Hadamard reduction, and no DGW dictionary witness).

== Definitions, communication models, and error counting

Fix a finite field $Fq$ of characteristic $p$ ($q = p^kappa$, $p$ prime, $kappa >= 1$). For $n = 3b$ divisible by $3$, set $B := 2^b = 2^(n\/3)$ and $N := 2^n = B^3$, and identify ${0, 1}^n = ({0, 1}^b)^3 tilde.equiv [B]^3$.

*Definition 1 ($(R, s)$ $Fq$-$NOF$ decomposition and rigidity).* A function $f : [B]^3 -> Fp subset.eq Fq$ admits an *$(R, s)$ $Fq$-$NOF$ decomposition* if there exist a sparse tensor $S : [B]^3 -> Fq$ with $|supp(S)| <= s$ and factor tables $a_j, b_j, c_j : [B]^2 -> Fq$ ($1 <= j <= R$) such that for all $(x_1, x_2, x_3) in [B]^3$,
$ f(x_1, x_2, x_3) = S(x_1, x_2, x_3) + sum_(j=1)^R a_j (x_2, x_3) dot b_j (x_1, x_3) dot c_j (x_1, x_2). $
Each summand $a_j (x_2, x_3) b_j (x_1, x_3) c_j (x_1, x_2)$ is a weighted *cylinder intersection* over $Fq$ (for $Fq = F2$, literally the indicator of a cylinder intersection $A_j inter B_j inter C_j$). The *$Fq$-$NOF$ rank* of $f$ is the minimum $R$ admitting an $(R, 0)$ $Fq$-$NOF$ decomposition, and its *3-party $plus.o$-$NOF$* (for $q = 2$) or *$MOD_p$-$NOF$* (for $q = p$) *communication complexity* is $Lambda_Fq (f) := ceil(log_2 R)$.

*Exact communication model vs. interactive $NOF$ and error counting.* It is essential to distinguish 3-party $plus.o$-$NOF$ (XOR of cylinder intersections / $F2$-$NOF$ rank $Lambda = log_2 R$) from ordinary deterministic or randomized interactive 3-party $NOF$ protocols:
- *Strict subsumption of deterministic 3-party $NOF$:* Every deterministic 3-party interactive $NOF$ protocol $Pi$ of communication cost $c$ bits partitions ${0, 1}^n$ into at most $2^c$ *pairwise disjoint* monochromatic cylinder intersections. Writing $Pi(x) = sum_(tau in upright("Acc")) bold(1)_(C_tau) (x)$ over $F2$ (where $|upright("Acc")| <= 2^c$ and each $C_tau = A_tau (x_2, x_3) and B_tau (x_1, x_3) and C_tau (x_1, x_2)$ is a cylinder intersection), the disjointness of ${C_tau}$ implies that the indicator of $union.big_(tau in upright("Acc")) C_tau$ equals the exact $F2$-sum of the indicators (verified in Lean as `det_nof_subsumed_by_xor_nof`). Thus $Pi$ has $F2$-$NOF$ rank $R <= 2^c$, so our $plus.o$-$NOF$ lower bound *strictly subsumes* deterministic 3-party interactive $NOF$.
- *Weak (absolute-count) error vs. correlation:* If a protocol or $Fq$-$NOF$ expression $Pi$ disagrees with $f_n$ on at most $s$ inputs, i.e., $|{x in {0, 1}^n : Pi(x) != f_n (x)}| <= s$, then $S := f_n - Pi$ has $|supp(S)| <= s$. Thus our rigidity bound rules out any rank-$R$ approximation with absolute error count $<= s$, i.e., error fraction
  $ s / N = 2^(-((3 - omega_0) / 12 - delta / 3) n - o(n)). $
  We emphasize clearly that this is *weak error* ($s << N\/2$, rather than $1\/2 - epsilon$ correlation): it is strong enough to rule out all exact and near-exact protocols while still allowing an enormous explicit count $s >= 2^(0.9476 n - o(n))$ of arbitrary entry corruptions.

== Main theorems

*Theorem 1 (Exponential 3-party $Fq$-$NOF$ rigidity in $FP^NP$ — single common tensor).* _Fix any finite field $Fq$ ($charop(Fq) = p$, $q = p^kappa$), any valid upper bound $omega_0 >= omega$ on the matrix-multiplication exponent over $QQ$, and any $delta in (0, (3 - omega_0)\/4)$. There exists a constant $c_0 > 0$ and a deterministic $poly(N)$-time algorithm with an $NP$ oracle that, for all sufficiently large $n$ divisible by $3$ ($B = 2^(n\/3)$, $N = 2^n = B^3$), on input $1^N$ outputs a *single common tensor* $f_n : {0, 1}^n -> Fp$ such that for_
$ R_max := floor(B^((3 - omega_0) / 4 - delta)) = floor(2^(((3 - omega_0) / 12 - delta / 3) n)) quad "and" quad s := floor(N / (R_max dot n^(c_0))), $
_$f_n$ admits *no* $(R, s)$ $Fq$-$NOF$ decomposition simultaneously for every $R <= R_max$._

*Remark 1 (Quantifier order in $R$ and per-$R$ sparsity tradeoff).* Because any $(R, s)$-decomposition with $R <= R_max$ pads trivially (by appending $R_max - R$ zero terms) to an $(R_max, s)$-decomposition, ruling out $(R_max, s)$ for a *single common* $f_n$ simultaneously rules out all $R <= R_max$ at sparsity $s = floor(N \/ (R_max n^(c_0)))$. Moreover, for any specific target rank $1 <= R <= R_max$, running the exact same $FP^NP$ algorithm with parameter $R$ instead of $R_max$ yields a tensor $f_n^((R))$ with the stronger sparsity bound $s(R) = floor(N \/ (R dot n^(c_0)))$.

*Corollary 1.1 (Extension to all sufficiently large $n in NN$ via padding).* _Under the hypotheses of Theorem 1, there is a deterministic $poly(2^n)$-time algorithm with an $NP$ oracle that, for *every* sufficiently large integer $n in NN$ (not merely $3 divides n$), on input $1^(2^n)$ outputs a single common function $f_n : {0, 1}^n -> Fp$ (partitioned into three parties of sizes $(floor(n\/3) + (n mod 3), floor(n\/3), floor(n\/3))$) admitting no $(R, s_n)$ $Fq$-$NOF$ decomposition for any $R <= R_max (3 floor(n\/3))$ and $s_n := 2^(n mod 3) dot s(3 floor(n\/3)) >= floor(2^n \/ (R_max n^(c_0))) - 4$._

*Corollary 1.2 (Concrete exponential rates, $Eclass^NP$ membership, and Boolean alphabet conversion).*
1. *Concrete exponential rates (Table 1):* Using $omega_0 = 2.371552$ (Williams–Xu–Xu–Zhou \[11\]), $(3 - omega_0)\/12 = 0.0523706 dots > 0.0523$, so for *every sufficiently small* $delta in (0, 0.00021)$ and all sufficiently large $n in NN$, $f_n$ has $Fq$-$NOF$ rank $R > 2^(0.0523 n)$ (i.e., $plus.o$-$NOF$ / $MOD_p$-$NOF$ complexity $Lambda > 0.0523 n$) even with $s >= 2^(0.9476 n - o(n))$ entry changes. Using Strassen's algorithm alone ($omega_0 = 2.8074 > log_2 7$), $(3 - omega_0)\/12 = 0.01605 > 0.016$, so every $delta in (0, 0.00015)$ yields $Lambda > 0.016 n$ and $s >= 2^(0.9839 n - o(n))$.
2. *Full-table $Eclass^NP$ computation (vs. $Pclass^NP$ per-entry extraction):* On input $1^N$ ($N = 2^n$), Theorem 1's algorithm runs deterministically in time $poly(N) = 2^(O(n))$, making $poly(N)$ adaptive queries of length $poly(N)$ to an $NP$ oracle and outputting the entire $N$-entry table of $f_n$. Consequently, for any input $x in {0, 1}^n$, a machine in $Eclass^NP = DTIME(2^(O(n)))^NP$ computes $N = 2^n$, executes the $FP^NP$ algorithm on $1^N$ in time $2^(O(n))$ (with $NP$ queries of length $2^(O(n))$) to generate the full table $f_n$, and outputs the $x$-th entry $f_n (x)$. We emphasize that this is *full-table $Eclass^NP$ computation*, not $poly(n)$-time per-entry witness extraction (which would place the language in $Pclass^NP$).
3. *Field-to-Boolean alphabet conversion:* When $p = 2$ (so $Fq = FF_(2^kappa)$, including $F2$), $f_n : {0, 1}^n -> F2 = {0, 1}$ is *already Boolean*, directly defining a language $L = {x in {0, 1}^* : f_(|x|) (x) = 1} in Eclass^NP$ with 3-party $plus.o$-$NOF$ (and deterministic 3-party $NOF$) complexity $> 0.0523 n$ at error count $2^(0.9476 n - o(n))$. When $p$ is an odd prime ($Fq = FF_(p^kappa)$), the $Fq$-$NOF$ rigidity theorem applies directly to $f_n : {0, 1}^n -> Fp$, which can be encoded as a Boolean language $L_p in Eclass^NP$ via bit-readout $L_p (x, i) := bit_i (f_n (x))$ ($i in [ceil(log_2 p)]$) or indicator $L_p (x, a) := bold(1)[f_n (x) = a]$ ($a in Fp$).

#block(breakable: false)[
#align(center)[
#set text(size: 9.5pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*MM bound $omega_0$*], [*Valid $delta$*], [*$plus.o$-$NOF$ / $MOD_p$-$NOF$ cost $Lambda$*], [*Simultaneous rigidity $s$*],
  [Williams–Xu–Xu–Zhou ($2.371552$)], [$0 < delta < 0.00021$], [*$> 0.0523 n$*], [*$>= 2^(0.9476 n - o(n))$*],
  [Strassen alone ($2.8074$)], [$0 < delta < 0.00015$], [*$> 0.016 n$*], [*$>= 2^(0.9839 n - o(n))$*],
  [Conjectural ($omega_0 = 2$)], [$delta -> 0^+$], [$-> n\/12 approx 0.0833 n$], [$-> 2^(11 n\/12 - o(n))$],
)
#v(0.15em)
#text(size: 9pt)[*Table 1:* Concrete exponential 3-party $Fq$-$NOF$ rank and rigidity tradeoffs in $FP^NP$ and $Eclass^NP$.]
]
]

= Field descent ($Fq -> Fp$) and all-$n$ padding

We first dispose of two clean algebraic reductions: reducing arbitrary finite fields $Fq = FF_(p^kappa)$ to their prime subfield $Fp$, and extending $3 divides n$ to all sufficiently large $n in NN$.

*Lemma 1 ($Fq -> Fp$ rank descent).* _Let $Fq = FF_(p^kappa)$ ($kappa >= 1$). If $f : [B]^3 -> Fp$ admits an $(R, s)$ $Fq$-$NOF$ decomposition, then $f$ admits a $(kappa^2 R, s)$ $Fp$-$NOF$ decomposition._

*Proof.* Choose an $Fp$-basis $theta_1, dots, theta_kappa$ of $Fq$ with $theta_1 = 1$, and let $psi : Fq -> Fp$ be the $Fp$-linear coordinate projection onto $theta_1$, so $psi(1) = 1$ and $psi|_(Fp) = upright("id")_(Fp)$. Given
$ f(x_1, x_2, x_3) = S(x_1, x_2, x_3) + sum_(j=1)^R a_j (x_2, x_3) dot b_j (x_1, x_3) dot c_j (x_1, x_2) $
over $Fq$, expand $a_j (x_2, x_3) = sum_(u=1)^kappa a_(j, u) (x_2, x_3) theta_u$ and $b_j (x_1, x_3) = sum_(v=1)^kappa b_(j, v) (x_1, x_3) theta_v$ with $a_(j, u), b_(j, v) : [B]^2 -> Fp$. Applying $psi$ to both sides and using $psi(f) = f$ and $Fp$-linearity of $psi$ gives
$ f(x_1, x_2, x_3) = psi(S(x_1, x_2, x_3)) + sum_(j=1)^R sum_(u=1)^kappa sum_(v=1)^kappa a_(j, u) (x_2, x_3) dot b_(j, v) (x_1, x_3) dot psi(theta_u theta_v c_j (x_1, x_2)). $
Set $S' := psi compose S : [B]^3 -> Fp$ and $c'_(j, u, v) (x_1, x_2) := psi(theta_u theta_v c_j (x_1, x_2)) : [B]^2 -> Fp$. Since $psi(0) = 0$, $S'(x) != 0 ==> S(x) != 0$, so $|supp(S')| <= |supp(S)| <= s$. The rank is exactly $|[R] times [kappa] times [kappa]| = kappa^2 R$. #h(1fr) $square$

Because $kappa = log_p q = O(1)$ is a fixed constant depending only on $Fq$, setting $R' := kappa^2 R_max$ absorbs $kappa^2$ into the $delta$-slack of $R_max$ and into $n^(c_0)$ in $s$. Thus Theorem 1 reduces completely to constructing $f_n : [B]^3 -> Fp$ with no $(R', s)$ $Fp$-$NOF$ decomposition.

*Proof of Corollary 1.1 (All large $n$ padding).* For any sufficiently large $n in NN$, write $n = 3b + r$ with $b = floor(n\/3)$ and $r in {0, 1, 2}$. Given $1^(2^n)$, run Theorem 1 on $1^(2^(3b))$ (length $2^(3b) <= 2^n$) to obtain $f_(3b) : ({0, 1}^b)^3 -> Fp$, and define $f_n : {0, 1}^n -> Fp$ by placing the $r <= 2$ padding bits $z in {0, 1}^r$ in party 1's input and ignoring them:
$ f_n ((x_1, z), x_2, x_3) := f_(3b) (x_1, x_2, x_3). $
Suppose $f_n$ admits an $(R, s_n)$ $Fq$-$NOF$ decomposition with sparse error $S((x_1, z), x_2, x_3)$ of support size $<= s_n$. Since $sum_(z in {0, 1}^r) |supp(S(dot, z))| = |supp(S)| <= s_n$, by averaging there exists $z^* in {0, 1}^r$ such that the restricted slice $S_(z^*) (x_1, x_2, x_3) := S((x_1, z^*), x_2, x_3)$ has $|supp(S_(z^*))| <= floor(s_n \/ 2^r)$ (verified in Lean as `padding_averaging_sparsity`). Fixing $z = z^*$ in every factor $b_j ((x_1, z^*), x_3)$ and $c_j ((x_1, z^*), x_2)$ produces an $(R, floor(s_n \/ 2^r))$ $Fq$-$NOF$ decomposition of $f_(3b)$. Hence $f_(3b)$ having no $(R, s(3b))$-decomposition implies $f_n$ has no $(R, 2^r s(3b))$-decomposition, losing at most a factor $4$ in $s$ and an $O(1)$ additive term ($r\/3 <= 2\/3$) in $n\/3$. #h(1fr) $square$

= Universal $NAND$ system $calU$ and Beneš routing

Following the framework of `000157` \[10\], we work exclusively with *plain Boolean $NAND$ circuits*—no matrix-multiplication oracle gates, no Behrend Hadamard reduction, and no DGW dictionary witness. Fix $n = 3b$, $B = 2^b$, $N = 2^n = B^3$, and prime-field rank parameter $R' := kappa^2 R_max$.

== Parameters and universal system $calU$

Let $c_"eval" > 0$ be the fixed constant exponent of the polylogarithmic overhead in our 4-way sum evaluation circuit (Section 4). Couple the universal system's block-count parameter $m$ and input-block parameter $m'$ as:
$ m' := 1, quad quad m := 2^(ceil(log_2(R' dot n^(c_"eval" + 1)))), quad quad c_0 := c_"eval" + 5, quad quad s := floor(N / (R_max dot n^(c_0))). $
This parameter coupling is the cleanest possible: $m$ is a power of $2$ satisfying $R' n^(c_"eval" + 1) <= m < 2 R' n^(c_"eval" + 1)$, while $m' N = N$.

A *universal $NAND$ constraint system* $calU$ on $K = O(m)$ tensor blocks $W = (W_1, dots, W_K) in ({0, 1}^N)^K$ (total $O(m N)$ Boolean variables, each block indexed by $[B]^3$) simulates *every* plain Boolean $NAND$ circuit $C : {0, 1}^(m' N) -> {0, 1}$ of size $|C| <= m N \/ 2$ as follows:
1. *Gate layers:* Each gate layer consists of $N$ parallel $NAND$ gates operating coordinate-wise across $x in [B]^3$: $W_c (x) = NAND(W_a (x), W_b (x))$.
2. *Beneš permutation routing:* Arbitrary wiring between $N$-wire layers is realized by a Beneš network of $2n - 1$ butterfly stages. In stage $ell in {0, dots, 2n - 2}$, every wire $x in {0, 1}^n$ is paired with its butterfly neighbor $pi_ell (x) := x plus.o e_(k_ell)$, which flips a *single bit* $k_ell in [n]$—hence acts on *only one* of the three coordinates $(x_1, x_2, x_3) in [B]^3$! Thus every butterfly permutation has the exact product form
   $ pi_ell = pi_(ell, 1) otimes pi_(ell, 2) otimes pi_(ell, 3) in S_B^3. $
3. *Preservation of $(R', s)$-descriptions under $pi_ell$:* If a tensor $U : [B]^3 -> Fp$ has an $(R', s)$ $Fp$-$NOF$ decomposition $S + sum_(j=1)^(R') a_j b_j c_j$, then the permuted tensor $(U compose pi_ell)(x_1, x_2, x_3) = U(pi_(ell, 1) (x_1), pi_(ell, 2) (x_2), pi_(ell, 3) (x_3))$ has the *exact same* $(R', s)$-decomposition parameters—merely permuting the coordinates of $S, a_j, b_j, c_j$ by $pi_(ell, 1), pi_(ell, 2), pi_(ell, 3)$—with zero rank or sparsity blowup.
4. *Control masks $Z_0$ as witness variables via 4 $NAND$ constraints:* In each Beneš stage, a conditional swap with control bit $z_0 in {0, 1}$ and wire inputs $(u, v)$ is implemented by *four $NAND$ constraints*:
   $ z_1 = NAND(z_0, z_0), quad z_2 = NAND(z_0, v), quad z_3 = NAND(z_1, u), quad w = NAND(z_2, z_3) = cases(v & "if" z_0 = 1, u & "if" z_0 = 0), $
   and symmetrically for the partner output (verified in Lean as `nand_conditional_swap`). Crucially, the Beneš routing control masks $Z_0$ are included as *witness variables* of $calU$ rather than arbitrary unstructured external constants: every constraint of $calU$ is purely a uniform coordinate-wise $NAND$ constraint between witness blocks (and their product-permuted copies $W_t compose pi_ell$).

= Modulus amplification and plain-$NAND$ 4-way sum evaluation

To verify that a candidate $(R', s)$-decomposable assignment $W = (W_1, dots, W_K)$ satisfies *every* Booleanity and $NAND$ constraint of $calU$ at *every* coordinate $x in [B]^3$ using a compact plain Boolean $NAND$ circuit $C_V$, we combine modulus amplification (`integers.tex` Lemma `slp` \[10\]) with fast 4-way sum evaluation.

== Integer lifting and modulus amplification

For each tensor block $W_t : [B]^3 -> Fp$ given by its $(R', s)$ $Fp$-$NOF$ description $(S_t, {(a_(t, j), b_(t, j), c_(t, j))}_(j=1)^(R'))$, lift every coefficient of $S_t, a_(t, j), b_(t, j), c_(t, j)$ from $Fp$ to its canonical representative in ${0, 1, dots, p - 1} subset.eq ZZ$. This defines an integer tensor
$ tilde(W)_t (x) := tilde(S)_t (x) + sum_(j=1)^(R') tilde(a)_(t, j) (x_2, x_3) tilde(b)_(t, j) (x_1, x_3) tilde(c)_(t, j) (x_1, x_2) in ZZ $
satisfying $tilde(W)_t (x) equiv W_t (x) space (mod p)$ and $0 <= tilde(W)_t (x) <= xi$, where $xi := p + R' p^3$.

For each coordinate-wise $NAND$ constraint $W_c (x) = 1 - W_a (x) W_b (x)$ (and Booleanity constraint $W_t (x)(W_t (x) - 1) = 0$), its lifted integer residual is
$ E_r (x) := tilde(W)_c (x) + tilde(W)_a (x) tilde(W)_b (x) - 1 in ZZ quad ("or" quad E_r (x) := tilde(W)_t (x)(tilde(W)_t (x) - 1)), $
which satisfies $|E_r (x)| <= 2 xi^2$. To prevent modular wrap-around when summing $E_r (x)^2$ over all $N = B^3$ coordinates $x in [B]^3$, we amplify the modulus from $p$ to $p^a$ using the degree-$3$ Toda/Beigel–Tarui modulus-amplifying polynomial
$ Q(y) := 3 y^2 - 2 y^3 in ZZ[y]. $
Directly by algebraic factorization (verified in Lean as `mod_amp_step_zero` and `mod_amp_step_one`):
$ p^k divides y ==> p^(2 k) divides Q(y), quad quad p^k divides (y - 1) ==> p^(2 k) divides (Q(y) - 1). $
Iterating $Q$ in a straight-line program (`integers.tex` Lemma `slp`) for $i_0 = ceil(log_2(n + 2))$ doubling rounds—more generally $O(log a)$ rounds with $a = O(log H) = poly(n)$ chosen so that
$ p^a > 2 N xi^4 $
(where $H = O(N xi^4)$ is the height bound)—amplifies any $\{0, 1\}$-valued assignment modulo $p$ to $\{0, 1\}$ modulo $p^a$ using $O(log a) = O(log n)$ auxiliary SLP layers per constraint. Because every squared residual satisfies $0 <= E_r (x)^2 <= O(xi^4)$ (and for amplified Boolean residuals $|E_r (x)| <= 1$, $sum_x E_r (x)^2 <= N < p^a$), the sum of squares over $[B]^3$ satisfies $0 <= sum_(x in [B]^3) E_r (x)^2 < p^a$, whence
$ sum_(x in [B]^3) E_r (x)^2 equiv 0 space (mod p^a) <==> sum_(x in [B]^3) E_r (x)^2 = 0 <==> forall x in [B]^3, space E_r (x) = 0 $
(verified in Lean as `sum_sq_eq_zero_iff_all_zero` and `mod_sum_sq_implies_zero`).

Expanding $E_r (x)^2 = (tilde(W)_c (x) + tilde(W)_a (x) tilde(W)_b (x) - 1)^2$ reduces checking each constraint of $calU$ across all $x in [B]^3$ to a constant number of *4-way sum queries* modulo $p^a$:
$ Sigma(T_1, T_2, T_3, T_4) := sum_(x_1, x_2, x_3 in [B]) T_1 (x_1, x_2, x_3) T_2 (x_1, x_2, x_3) T_3 (x_1, x_2, x_3) T_4 (x_1, x_2, x_3) mod p^a, $
where each $T_ell = S_ell + L_ell$ is an integer-lifted $(R', s)$ $Fp$-$NOF$ tensor ($ell in {1, 2, 3, 4}$).

== Fast plain-$NAND$ circuit for 4-way sum queries

Expanding $product_(ell=1)^4 (S_ell + L_ell)$ yields $2^4 = 16$ terms: *1 pure-$L$ term* and *15 sparse/cross terms*. We evaluate both by explicit, $poly(N)$-time constructible plain Boolean $NAND$ circuits.

*Lemma 2 (Pure-$L$ 4-way sum via $B times B$ fast matrix multiplication).* _For any four lifted rank-$R'$ tensors $L_ell (x) = sum_(j=1)^(R') a_(ell, j) (x_2, x_3) b_(ell, j) (x_1, x_3) c_(ell, j) (x_1, x_2)$ with entries in $[0, p)$, the exact integer sum $sum_(x in [B]^3) L_1 (x) L_2 (x) L_3 (x) L_4 (x)$ is computed by a $poly(N)$-time constructible plain Boolean $NAND$ circuit of size_
$ O((R')^4 dot B^(omega_0 + delta) dot poly(n)) = O(N dot B^(-3 delta) dot poly(n)). $

*Proof.* Expanding the 4-fold product over $bold(j) = (j_1, j_2, j_3, j_4) in [R']^4$ and grouping factors by the three coordinate pairs $(x_2, x_3)$, $(x_1, x_3)$, $(x_1, x_2)$ gives the exact trace identity (verified in Lean as `nof3_triple_sum_eq_trace`, `nof3_four_way_product_factor`, and `nof3_four_way_sum_eq_trace`):
$ sum_(x_1, x_2, x_3 in [B]) L_1 (x) L_2 (x) L_3 (x) L_4 (x) = sum_(bold(j) in [R']^4) tr(C_bold(j) A_bold(j) B_bold(j)^top), $
where $A_bold(j), B_bold(j), C_bold(j) in ZZ^(B times B)$ are the Hadamard-product matrices
$ A_bold(j) [x_2, x_3] := product_(ell=1)^4 a_(ell, j_ell) (x_2, x_3), quad B_bold(j) [x_1, x_3] := product_(ell=1)^4 b_(ell, j_ell) (x_1, x_3), quad C_bold(j) [x_1, x_2] := product_(ell=1)^4 c_(ell, j_ell) (x_1, x_2). $
Each matrix entry lies in $[0, p^4)$, so each exact integer trace $tr(C_bold(j) A_bold(j) B_bold(j)^top)$ lies in $[0, B^3 p^12)$.

To implement $tr(C_bold(j) A_bold(j) B_bold(j)^top)$ as a *uniform plain Boolean $NAND$ circuit* with zero coefficient blowup, fix a constant-size rational bilinear matrix-multiplication algorithm of base format $langle B_0, B_0, B_0 rangle$ achieving exponent $omega_0 + delta' <= omega_0 + delta$ (setting $delta' := delta$), and let $D_0 = O(1)$ be the common denominator of its rational coefficients (independent of $n$). In deterministic $poly(N)$ time, find a prime $P in (B^3 p^12, 2 B^3 p^12)$ with $P divides.not D_0$ (for $B^3 p^12 = O(N)$, a Sieve of Eratosthenes up to $2 B^3 p^12$ runs in $O(N log log N) = poly(N)$ time, and Bertrand's postulate guarantees a prime $P > D_0$ for all sufficiently large $n$). Since $P divides.not D_0$, $D_0$ is invertible modulo $P$, so the fixed-base rational bilinear recursion reduces modulo $P$ to a uniform bilinear circuit of $O(B^(omega_0 + delta))$ ring operations in $ZZ\/P ZZ$ with every intermediate value bounded in $[0, P)$ ($O(n)$ bits). Implementing each $ZZ\/P ZZ$ addition and multiplication by $O(n^2)$ plain $NAND$ gates—and computing $tr(C_bold(j) A_bold(j) B_bold(j)^top) = sum_(x_1, x_3) (C_bold(j) A_bold(j))[x_1, x_3] B_bold(j) [x_1, x_3] mod P$—recovers the exact integer trace in $[0, B^3 p^12) subset.eq [0, P)$ using $O(B^(omega_0 + delta) poly(n))$ plain $NAND$ gates per tuple $bold(j)$.

Summing across all $(R')^4$ tuples and using $R_max <= B^((3 - omega_0)\/4 - delta)$ (verified in Lean as `pure_L_exponent_saving`),
$ (R')^4 dot B^(omega_0 + delta) = kappa^8 R_max^4 B^(omega_0 + delta) <= kappa^8 B^(3 - 3 delta) = kappa^8 N dot B^(-3 delta), $
giving a total plain $NAND$ circuit size of $O(N dot B^(-3 delta) dot poly(n)) << N$. #h(1fr) $square$

*Lemma 3 (15 sparse/cross terms via Batcher sorting).* _Each of the 15 terms in $product_(ell=1)^4 (S_ell + L_ell)$ containing at least one sparse factor $S_ell$ is computed modulo $p^a$ by a $poly(N)$-time constructible plain Boolean $NAND$ circuit of size_
$ O(R' (s + B^2) dot poly(n)). $

*Proof.* Without loss of generality, suppose $S_1$ appears in the term. Then the sum is supported solely on the at most $s$ triples $(x_1, x_2, x_3) in supp(S_1)$. To align any other sparse tables $S_2, S_3, S_4$ with $supp(S_1)$, sort the tagged union of their sparse lists ($<= 4 s$ items, each carrying $O(n + log p)$ bits) by coordinate key $(x_1, x_2, x_3)$ using an oblivious Batcher bitonic sorting network of $O(s log^2 s)$ comparators ($O(s poly(n))$ plain $NAND$ gates), and scan adjacent entries to attach $S_2 (x), S_3 (x), S_4 (x)$ to each $x in supp(S_1)$.

Similarly, to evaluate each low-rank factor $L_ell (x) = sum_(j=1)^(R') a_(ell, j) (x_2, x_3) b_(ell, j) (x_1, x_3) c_(ell, j) (x_1, x_2)$ at all $x in supp(S_1)$: for each $j in [R']$, form the tagged union of the $B^2$ table entries of $a_(ell, j)$ and the $s$ query items $x in supp(S_1)$ (total $s + B^2$ items), sort by key $(x_2, x_3)$ via a Batcher sorting network of $O((s + B^2) log^2(s + B^2))$ comparators, propagate each table value to all matching queries via a single linear segmented-prefix pass, and restore query order. Repeating for $b_(ell, j)$ (key $(x_1, x_3)$) and $c_(ell, j)$ (key $(x_1, x_2)$) across $j = 1, dots, R'$ evaluates $L_ell (x)$ for all $x in supp(S_1)$ in $O(R'(s + B^2) poly(n))$ plain $NAND$ gates. Multiplying the attached values at each $x in supp(S_1)$ and summing modulo $p^a$ (using $a = poly(n)$ bit arithmetic) adds $O(s poly(n))$ gates. #h(1fr) $square$

= Verifier size, proof length, and the counting chain

We now verify the exact two inequalities required by `framework.tex` Prop. `counting` \[10\] and complete the proof of Theorem 1.

*Proof of Theorem 1.* Let $c_"eval" > 0$ be large enough that every 4-way sum evaluation (Lemmas 2–3, including the $O(log a)$ SLP amplification rounds and $O(n)$ Beneš butterfly stages) uses at most $O((R')^4 B^(omega_0 + delta) n^(c_"eval") + R'(s + B^2) n^(c_"eval"))$ plain $NAND$ gates, and direct evaluation of a single $(R', s)$-tensor at all $N$ coordinates uses at most $R' N n^(c_"eval") \/ 4$ plain $NAND$ gates. Recall our parameter coupling:
$ m' = 1, quad m = 2^(ceil(log_2(R' n^(c_"eval" + 1)))), quad c_0 = c_"eval" + 5, quad s = floor(N / (R_max n^(c_0))). $
We check the two core bounds of the self-verifying compression verifier $C_V$:

1. *Verifier circuit size $|C_V| <= m N \/ 2$:* The universal system $calU$ has $K = O(m)$ constraints across $[B]^3$. By Lemmas 2 and 3, verifying each constraint via modulus-amplified 4-way sum queries costs
   $ O((R')^4 B^(omega_0 + delta) n^(c_"eval") + R' (s + B^2) n^(c_"eval")). $
   By Lemma 2, $(R')^4 B^(omega_0 + delta) n^(c_"eval") = O(N dot B^(-3 delta) n^(c_"eval")) = o(N)$. For the sparse/cross bound,
   $ R' s n^(c_"eval") <= kappa^2 R_max dot (N / (R_max n^(c_0))) dot n^(c_"eval") = kappa^2 N / n^5 = o(N), $
   and $R' B^2 n^(c_"eval") = O(N dot (R_max \/ B) n^(c_"eval")) = o(N)$ since $R_max <= B^(1\/4) << B$. Summing over all $O(m)$ constraints of $calU$ gives $o(m N) <= m N \/ 4$ plain $NAND$ gates for all sufficiently large $n$. Checking the single $N$-bit input/boundary block against its $(R', s)$-description directly takes at most $R' N n^(c_"eval") \/ 4 <= m N \/ 4$ gates (since $m >= R' n^(c_"eval" + 1)$). Hence the total plain Boolean $NAND$ circuit size of $C_V$ satisfies
   $ |C_V| <= m N / 4 + m N / 4 = m N / 2. $

2. *Proof length $|pi| < m' N = N$:* A proof $pi$ specifies the $(R', s)$ $Fp$-$NOF$ descriptions of all $K = O(m)$ tensor blocks $W_1, dots, W_K$ of $calU$. Each block requires $3 R' B^2 ceil(log_2 p) + s (n + ceil(log_2 p))$ bits. Summing over all $K = O(m)$ blocks:
   $ |pi| = O(m dot (R' B^2 + s n) log p). $
   For the first term, because $omega_0 >= 2$ and $delta > 0$, we have $2 dot ((3 - omega_0)\/4 - delta) < 1\/2 < 1$ (verified in Lean as `r_squared_lt_B`), so $R_max^2 <= B^(1\/2)$ and therefore
   $ m dot R' B^2 log p = O((R')^2 B^2 n^(c_"eval" + 1) log p) = O(B^(5\/2) poly(n)) << B^3 = N. $
   For the second term,
   $ m dot s n log p = O(R' n^(c_"eval" + 1) dot (N / (R_max n^(c_0))) dot n log p) = O(N / n^(c_0 - c_"eval" - 2)) = O(N / n^3) << N. $
   Thus $|pi| < N = m' N$ for all sufficiently large $n$.

3. *Counting chain (`framework.tex` Prop. `counting`) and $NP$-oracle search:* Since $|C_V| <= m N \/ 2$ and $|pi| < m' N = N$, the self-verifying compression counting proposition (`framework.tex` Prop. `counting` \[10\]) applies verbatim: because $2^(|pi|) < 2^(m' N)$, not every witness of the universal $NAND$ system $calU$ (which simulates $C_V$ itself) can admit a valid compressed proof $pi$ accepted by $C_V$. Running the deterministic $poly(N)$-time binary/prefix search with the $NP$ oracle finds a satisfying witness $W^* = (W^*_1, dots, W^*_K)$ of $calU$ for which compression fails, meaning at least one tensor block $W^*_t in {0, 1}^N subset.eq Fp^N$ admits *no* $(R', s)$ $Fp$-$NOF$ decomposition. Finally, testing each of the $K = O(m) = poly(N)$ blocks $W^*_t$ via a single $NP$-oracle query ("does $W^*_t$ admit an $(R', s)$ $Fp$-$NOF$ decomposition?") isolates and outputs the first rigid block $f_n := W^*_t$. By Lemma 1, $f_n$ admits no $(R_max, s)$ $Fq$-$NOF$ decomposition (and hence no $(R, s)$-decomposition for any $R <= R_max$). #h(1fr) $square$

= Structural barriers

Our proof illuminates three sharp barriers explaining why natural extensions require fundamentally new ideas:

1. *The $T >= 4$-party $Fq$-$NOF$ hyperclique barrier:* For $T >= 4$ parties on $[B]^T$ ($N = B^T$), each cylinder intersection is a product of $T$ functions depending on $T - 1$ coordinates each. Evaluating the pure-$L$ 4-way sum $sum_(x in [B]^T) product_(ell=1)^4 L_ell (x)$ reduces to computing the weighted $T$-hyperclique sum in a $(T - 1)$-uniform $T$-partite hypergraph on parts of size $B$. For $T = 3$, $(T - 1) = 2$ is an ordinary graph (triangle counting), which reduces to $B times B$ matrix multiplication in $O(B^(omega_0))$ time, giving the critical saving $B^(3 - omega_0)$. For $T >= 4$, the $T$-Hyperclique Hypothesis \[12\] conjectures that $T$-hyperclique counting in $(T - 1)$-uniform hypergraphs requires $B^(T - o(1)) = N^(1 - o(1))$ time—blocking any polynomial saving in the pure-$L$ circuit size and preventing exponential rank $R = B^(Omega(1))$.
2. *2D matrix rigidity barriers in `000157` Engines 1 & 2:* In 2D ($B = N^(1\/2)$), a 4-way sum of rank-$R$ matrices $L_ell (x, y) = sum_j u_(ell, j) (x) v_(ell, j) (y)$ has $O(R^4 B)$ naive cost without MM, or uses fast rectangular MM / Behrend Hadamard reductions (`000157` Engines 1 and 2 \[10\]), hitting the $n^(1.03)$ and $Omega(n log log n)$ barriers for 2D matrix rigidity in $FP^NP$. Moving to 3-tensors replaces 2D rank-$1$ rectangles by 3D cylinder intersections, whose 4-way sum directly harnesses square $B times B$ matrix multiplication at $B = N^(1\/3)$, jumping directly to exponential rank $R = 2^(Omega(n))$.
3. *The characteristic-$0$ ($QQ$, $RR$, $CC$) rigidity barrier ($ETR$\/$HN$):* Over a finite field $Fq$, testing whether a given tensor $f$ admits an $(R, s)$ $Fq$-$NOF$ decomposition lies in $NP$ because the factor entries have $O(log q)$-bit descriptions. Over characteristic-$0$ fields ($RR$ or $CC$), even checking whether a given 3-tensor has rank $<= R$ (let alone $(R, s)$-rigidity) involves polynomial systems over $RR$ or $CC$ with potentially doubly-exponential bit complexity, placing the witness-verification oracle in the Existential Theory of the Reals ($ETR$) or Hilbert's Nullstellensatz ($HN$) rather than $NP$.

= Formal verification in Lean 4.36

To provide machine-checked assurance for the core algebraic, combinatorial, circuit-gadget, and exponent-tradeoff pillars of our proof, we formalized 18 theorems in Lean 4.36 (`Nof3RigidityFpnp.lean`, `namespace Nof3RigidityFpnp`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms only. Table 2 maps the 18 verified Lean theorems to the corresponding components of this paper.

#block(breakable: false)[
#align(center)[
#set text(size: 9.0pt)
#set par(justify: false)
#table(
  columns: (2.25in, 3.65in, 0.55in),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper component*], [*Verified Lean 4.36 theorems (`Nof3RigidityFpnp.lean`)*], [*Count*],
  [Lemma 2 (3-tensor trace identity & 4-way Hadamard-product trace reduction)], [`nof3_triple_sum_eq_trace`, `nof3_four_way_product_factor`, `nof3_four_way_sum_eq_trace`], [3],
  [Lemma 1 ($Fq -> Fp$ field descent: support bound, expansion, rank $kappa^2 R$)], [`field_descent_supp_le`, `field_descent_rank_bound`, `field_descent_rank_card`], [3],
  [Corollary 1.1 (All-$n$ padding averaging over $2^r$ slices)], [`padding_averaging_sparsity`], [1],
  [Section 4.1 (Modulus amplification $3y^2 - 2y^3$ & sum-of-squares vanishing)], [`mod_amp_step_zero`, `mod_amp_step_one`, `sum_sq_eq_zero_iff_all_zero`, `mod_sum_sq_implies_zero`], [4],
  [Section 3 (Beneš conditional swap via 4 $NAND$ gates)], [`nand_conditional_swap`], [1],
  [Theorem 1 & Cor. 1.2 (Pure-$L$ saving, WXXZ/Strassen rates, sparsity, $R^2 << B$, det. $NOF subset.eq plus.o$-$NOF$)], [`pure_L_exponent_saving`, `omega_wxxz_concrete_rate`, `omega_strassen_concrete_rate`, `rigidity_sparsity_exponent`, `r_squared_lt_B`, `det_nof_subsumed_by_xor_nof`], [6],
)
#v(0.15em)
#text(size: 9pt)[*Table 2:* Machine-checked Lean 4.36 theorems in `Nof3RigidityFpnp.lean` (18 total, zero warnings, zero `sorry`).]
]
]

_Scope of formalization._ This is a *partial formalization* machine-checking the 18 core algebraic, combinatorial, circuit-gadget, and exponent-tradeoff theorems listed in Table 2; the full `000157` counting chain (`framework.tex` Prop. `counting`), the Batcher sorting network construction, and the uniform rational bilinear matrix-multiplication circuit reduction remain paper proofs.

= Conclusion

By lifting the plain-$NAND$ self-verifying compression chain to 3-tensors and exploiting the exact collapse of 4-way cylinder-intersection sums to $B times B$ square matrix traces ($B = N^(1\/3)$), we have constructed in $FP^NP$ and $Eclass^NP$ (for all sufficiently large $n in NN$) explicit 3-party functions with exponential $Fq$-$NOF$ rank ($Lambda > 0.0523 n$ via WXXZ, $> 0.016 n$ via Strassen alone) and simultaneous near-maximal rigidity ($2^(0.9476 n - o(n))$ entry changes). Extending these bounds from weak error to constant-fraction or $(1\/2 - epsilon)$-correlation error, achieving $poly(n)$-time per-entry extraction ($Pclass^NP$), or bypassing the $T >= 4$ hyperclique barrier remain compelling open problems.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] A. K. Chandra, M. L. Furst and R. J. Lipton. _Multi-party protocols._ STOC, 1983, pp. 94–99. \
\[2\] L. Babai, N. Nisan and M. Szegedy. _Multiparty protocols, pseudorandom generators for logspace, and time-space trade-offs._ Journal of Computer and System Sciences 45(2), 1992, pp. 204–232. \
\[3\] P. Beame, M. David, T. Pitassi and P. Woelfel. _Separating deterministic from nondeterministic NOF multiparty communication complexity._ ICALP, 2007, pp. 134–145. \
\[4\] J. Alman and L. Chen. _Efficient construction of rigid matrices using an NP oracle._ FOCS, 2019, pp. 1034–1055. \
\[5\] A. Bhangale, P. Harsha, O. Paradise and A. Tal. _Rigid matrices from rectangular PCPs or: hard claims have complex proofs._ FOCS, 2020, pp. 858–869. \
\[6\] L. Chen, X. Lyu and R. R. Williams. _Almost-everywhere circuit lower bounds from non-trivial derandomization._ FOCS, 2020, pp. 1–12. \
\[7\] O. Korten. _The hardest explicit construction._ FOCS, 2021, pp. 433–444. \
\[8\] Y. Chen, S. Hirahara and H. Ren. _Symmetric exponential time requires near-maximum circuit size._ STOC, 2024, pp. 1990–1999. \
\[9\] Z. Li. _Symmetric exponential time requires near-maximum circuit size: simpler, truly uniform._ STOC, 2024, pp. 2000–2007. \
\[10\] `anthropics/crypto-notes` `000157-rigid-matrices-np-oracle` (`framework.tex` Prop. `counting` & `integers.tex` Lemma `slp`). _Self-verifying compression for rigid matrices using an NP oracle._ 2025–2026. \
\[11\] V. Vassilevska Williams, Y. Xu, Z. Xu and R. Zhou. _New bounds for matrix multiplication: from alpha to omega._ SODA, 2024, pp. 3792–3835. \
\[12\] A. Lincoln, V. Vassilevska Williams and R. Williams. _Tight hardness for shortest cycles and paths in sparse graphs._ SODA, 2018, pp. 1236–1252.
