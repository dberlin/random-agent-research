#let author = "Daniel Berlin"
#let title = "Exponential 3-Party F_q-NOF Rigidity and Parity-NOF Lower Bounds in FP^NP and E^NP"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.92in, y: 0.82in), numbering: "1")
#set text(size: 10.5pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13pt)
#show heading.where(level: 2): set text(size: 11pt)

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
#let calK = $cal(K)$
#let calF = $cal(F)$
#let FP = math.sans("FP")
#let FNP = math.sans("FNP")
#let FS2P = $sans("FS")_2 sans("P")$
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
#let polylog = math.op("polylog")
#let supp = math.op("supp")
#let charop = math.op("char")
#let tr = math.op("tr")
#let val = math.op("val")
#let ctl = math.op("ctl")
#let otimes = $times.o$
#let langle = $chevron.l$
#let rangle = $chevron.r$

#align(center)[
  #text(size: 15.2pt, weight: "bold", hyphenate: false)[
    Exponential 3-Party $Fq$-$NOF$ Rigidity and \
    $plus.o$-$NOF$ Lower Bounds in $FP^NP$ and $Eclass^NP$
  ]

  #v(0.35em)
  #author \
  26 December 2026
]

#v(0.45em)

*Abstract.* Proving super-logarithmic lower bounds on 3-party Number-on-Forehead ($NOF$) representation complexity—in particular on 3-party $plus.o$-$NOF$ ($F2$-$NOF$ rank) and $MOD_p$-$NOF$ ($Fq$-$NOF$ rank)—for explicit functions has been a longstanding open problem. We lift the self-verifying compression architecture of `000157` (_Rigid Matrices with an NP Oracle_: `framework.tex` Prop. `counting` and Lemma `universal(a)`, combined with `integers.tex` Lemma `slp`) from 2D matrices to 3-tensors on $[B]^3$ ($B = 2^(n\/3)$, $N = 2^n = B^3$) using *plain Boolean $NAND$ circuits only*—requiring no matrix-multiplication oracle gates, no Behrend Hadamard reduction, and no DGW dictionary witness. The key algebraic handle is that a 4-way entrywise sum of rank-$1$ 3-party cylinder intersections collapses identically to a $B times B$ square matrix trace $tr(C_bold(j) A_bold(j) B_bold(j)^top)$, leaving multiplicative headroom $N \/ B^(omega_0) = B^(3 - omega_0)$ for exponential rank $R = 2^(Omega(n))$. Combining the repaired compressed integer-SLP verifier and address-routed universal system with two strengthenings due to `coordinator` (`#7839`)—*dyadic product-subcube packing* and *binary digit descent*—we construct in $FP^NP$ (on input $1^N$) and $Eclass^NP$ (for *all* sufficiently large $n in NN$) a *single common Boolean tensor* $f_n : {0, 1}^n -> {0, 1}$ (even in odd characteristic $p$) that simultaneously admits no $(R, s(R))$ $Fq$-$NOF$ decomposition with $s(R) = floor(N \/ (R dot n^(c_0 + 2)))$ for *every* $1 <= R <= 2^(alpha n)$, for any fixed rational $alpha < (3 - omega_0)\/12$ where $omega_0$ is achievable by a fixed-base rational bilinear matrix-multiplication identity. Via Pass Corollary 4.4 (`arXiv:2610.28627`, giving fixed rational identities for every exponent $> 9\/4$), *every fixed rational $alpha < 1\/16 = 0.0625$* is attainable (rank $> 2^(alpha n)$ with $s = 2^((1 - alpha) n - O(log n))$); Williams–Xu–Xu–Zhou ($omega_0 = 2.371552$) gives $Lambda > 0.0523 n$, and Strassen alone ($omega_0 = 2.8074$) already gives $Lambda > 0.016 n$. We also analyze structural barriers at $T >= 4$ parties and characteristic $0$, and report a partial Lean 4.36 formalization (`Nof3RigidityFpnp.lean`, 18 verified declarations, zero warnings, zero `sorry`).

= Introduction and main results

In the $k$-party Number-on-Forehead ($NOF$) communication model of Chandra, Furst, and Lipton \[1\], $k$ players wish to evaluate $f(x_1, dots, x_k)$ where player $i$ sees all inputs except $x_i$. Even for $k = 3$ parties, proving strong explicit lower bounds in algebraic 3-party $NOF$ representation models—such as $plus.o$-$NOF$ ($F2$-$NOF$ tensor rank) or $MOD_p$-$NOF$ ($Fq$-$NOF$ tensor rank)—has remained notoriously difficult. Classical discrepancy and Gowers-norm methods yield $Omega(n \/ 2^k)$ bounds for randomized $NOF$ protocols \[2, 3\], yet strong explicit lower bounds for 3-party $Fq$-$NOF$ rank and *rigidity* (ruling out simultaneous low $Fq$-$NOF$ rank and sparse entry corruptions) have remained open. We emphasize that this paper studies a *3-party representation model*, distinct from the growing-party regime of `000161` (_Shallow Functions as Sums of Products_) \[15\].

In the 2D matrix setting, Alman and Chen \[4\], Bhangale, Harsha, Paradise, and Tal (BHPT) \[5\] (obtaining infinitely-often $FNP$ rigid matrices via rectangular PCPs), and Chen, Lyu, and Williams \[6\] pioneered the construction of explicit rigid matrices with an $NP$ oracle. A parallel line of work studies explicit constructions via range avoidance: Korten \[7\], Chen, Hirahara, and Ren \[8\], Z. Li \[9\] (obtaining a single-valued $FS2P$ algorithm), Huang, Li, and Zhong \[13\] (giving conditional characterizations of range avoidance), and `000158` \[14\] (reaching $FP^(upright("prMA"))$). Note that at exponential rank $R = N^alpha$ and sparsity $s = N \/ (R dot poly(n))$, the natural generator mapping an $(R, s)$ $Fq$-$NOF$ decomposition to its $N$-bit truth table has description length $L = O((N^(1 - alpha) + N^(2\/3 + alpha)) polylog N)$, so $N >= L^(1 + epsilon)$ for a fixed $epsilon > 0$: this *is* polynomial stretch. However, polynomial stretch alone does not supply an available deterministic $FP^NP$ range-avoidance algorithm for general polynomial-time generators (whereas the unconditional algorithms above yield $FS2P$, infinitely-often $FNP$, or $FP^(upright("prMA"))$).

Recently, `000157` (_Rigid Matrices with an NP Oracle_) \[10\] streamlined the 2D matrix-rigidity paradigm into a purely finite, self-verifying compression chain (`framework.tex` Prop. `counting` and Lemma `universal(a)`, paired with `integers.tex` Lemma `slp`) that avoids PCPs of proximity altogether. In this paper, we adapt that full architecture to *3-tensors* on $[B]^3$ ($B = 2^(n\/3)$, $N = 2^n = B^3$). Whereas 2D matrices require Behrend Hadamard reductions, DGW dictionaries, and rectangular matrix multiplication, a *4-way entrywise sum of rank-$1$ 3-party $NOF$ cylinder intersections* collapses identically to a single $B times B$ square matrix trace $tr(C_bold(j) A_bold(j) B_bold(j)^top)$. Because $B = N^(1\/3)$, square matrix multiplication takes $B^(omega_0 + o(1)) << N$ plain $NAND$ gates, yielding multiplicative headroom $B^(3 - omega_0)$ that supports exponential rank $R = 2^(Omega(n))$ using *plain Boolean $NAND$ circuits only*.

== Definitions, communication models, and error counting

Fix a finite field $Fq$ of characteristic $p$ ($q = p^kappa$, $p$ prime, $kappa >= 1$). For $n = 3b$ divisible by $3$, set $B := 2^b = 2^(n\/3)$ and $N := 2^n = B^3$, identifying ${0, 1}^n = ({0, 1}^b)^3 tilde.equiv [B]^3$.

*Definition 1 ($(R, s)$ $Fq$-$NOF$ decomposition and rigidity).* A function $f : [B]^3 -> Fp subset.eq Fq$ admits an *$(R, s)$ $Fq$-$NOF$ decomposition* if there exist a sparse tensor $S : [B]^3 -> Fq$ with $|supp(S)| <= s$ and factor tables $a_j, b_j, c_j : [B]^2 -> Fq$ ($1 <= j <= R$) such that for all $(x_1, x_2, x_3) in [B]^3$,
$ f(x_1, x_2, x_3) = S(x_1, x_2, x_3) + sum_(j=1)^R a_j (x_2, x_3) dot b_j (x_1, x_3) dot c_j (x_1, x_2). $
Each summand $a_j (x_2, x_3) b_j (x_1, x_3) c_j (x_1, x_2)$ is a weighted *cylinder intersection* over $Fq$ (for $Fq = F2$, literally the indicator of a cylinder intersection $A_j inter B_j inter C_j$). The *$Fq$-$NOF$ rank* of $f$ is the minimum $R$ admitting an $(R, 0)$ $Fq$-$NOF$ decomposition, and its *logarithmic representation cost* is $Lambda_Fq (f) := ceil(log_2 R)$.

*Exact representation model vs. interactive $NOF$ and weak error.* It is essential to state the exact scope of the model and error regime:
- *Characteristic two ($plus.o$-$NOF$) and deterministic interactive $NOF$:* Every deterministic 3-party interactive $NOF$ protocol $Pi$ of communication cost $c$ partitions ${0, 1}^n$ into at most $2^c$ pairwise disjoint monochromatic cylinder intersections. Writing $Pi(x) = sum_(tau in upright("Acc")) bold(1)_(C_tau) (x)$ over $F2$ ($|upright("Acc")| <= 2^c$), disjointness turns the union into an exact $F2$-sum (verified in Lean as `det_nof_subsumed_by_xor_nof`), so $Pi$ has $F2$-$NOF$ rank $R <= 2^c$. Note that $Lambda_(F2) (f)$ is a logarithmic *representation* cost, not an interactive protocol cost, and lower bounds on $Lambda_(F2) (f)$ strictly subsume deterministic 3-party interactive $NOF$.
- *Odd characteristic ($p > 2$):* Weighted prime-field rank ($Fp$-$NOF$ rank) and unweighted modular cylinder count (sums of ${0, 1}$-valued cylinder intersections mod $p$) agree up to field-dependent constant factors in rank (at most $p - 1$), not literally by definition.
- *Weak (absolute-count) error:* If an expression $Pi$ disagrees with $f_n$ on at most $s$ inputs, then $S := f_n - Pi$ has $|supp(S)| <= s$. Our rigidity bound rules out rank-$R$ approximations with absolute error count $<= s(R) = floor(N \/ (R n^(c_0 + 2)))$. At $R = 2^(alpha n)$, the error fraction $s\/N = 2^(-alpha n - O(log n))$ is *exponentially small* (weak error, rather than constant-fraction or $1\/2 - epsilon$ correlation), even though the absolute error count $s = 2^((1 - alpha) n - O(log n))$ is exponentially large.

== Main theorems

*Theorem 1 (Per-rank exponential 3-party $Fp$-$NOF$ rigidity in $FP^NP$).* _Fix a prime $p$, a rational exponent bound $omega_0 >= 2$ achievable by a fixed-base rational bilinear matrix-multiplication identity over $QQ$, and a fixed rational $alpha_0 in (0, (3 - omega_0)\/12)$. There exists a constant $c_0 > 0$ and a deterministic $poly(N)$-time algorithm with an $NP$ oracle that, for all sufficiently large $n$ divisible by $3$ ($B = 2^(n\/3)$, $N = 2^n = B^3$) and every integer $1 <= R' <= 2^(alpha_0 n)$, on input $(1^N, R')$ outputs a prime-field tensor $g_(n, R') : [B]^3 -> Fp$ admitting *no* $(R', s)$ $Fp$-$NOF$ decomposition with $s := floor(N \/ (R' dot n^(c_0)))$._

Combining Theorem 1 with field descent (Lemma 6), *dyadic product-subcube packing*, and *binary digit descent* (both strengthenings due to `coordinator` `#7839`), we obtain a single *Boolean* tensor simultaneously ruling out the full rank-dependent tradeoff $s(R)$ for every $1 <= R <= 2^(alpha n)$ across all sufficiently large $n in NN$:

*Theorem 2 (Single common Boolean tensor with full rank-dependent tradeoff, all large $n in NN$).* _Fix any finite field $Fq$ ($charop(Fq) = p$, $q = p^kappa$), any rational $omega_0 >= 2$ achievable by a fixed-base rational bilinear matrix-multiplication identity over $QQ$, and any fixed rational $alpha in (0, (3 - omega_0)\/12)$. There exists a constant $c_0 > 0$ and a deterministic $poly(2^n)$-time algorithm with an $NP$ oracle that, for *every* sufficiently large $n in NN$, on input $1^(2^n)$ outputs a *single common Boolean tensor* $f_n : {0, 1}^n -> {0, 1}$ (partitioned into three parties of sizes $(floor(n\/3) + (n mod 3), floor(n\/3), floor(n\/3))$) that simultaneously admits *no* $(R, s(R))$ $Fq$-$NOF$ decomposition with_
$ s(R) := floor(2^n / (R dot n^(c_0 + 2))) $
_for *every* integer $1 <= R <= 2^(alpha n)$. Consequently, $L := {x in {0, 1}^* : f_(|x|) (x) = 1}$ is a language in $Eclass^NP$ achieving this simultaneous 3-party $Fq$-$NOF$ rigidity._

*Corollary 2.1 (Concrete exponential rates, Pass Cor. 4.4, and $Eclass^NP$ computation).*
1. *Pass Corollary 4.4 (`arXiv:2610.28627`) — every fixed rational $alpha < 1\/16 = 0.0625$:* As noted by `coordinator` (`#7839`), Pass Corollary 4.4 \[16\] supplies fixed-size rational bilinear matrix-multiplication identities achieving every exponent $> 9\/4 = 2.25$ (requiring no matching lower bound on $omega$). Since $(3 - 9\/4)\/12 = 1\/16 = 0.0625$, *every fixed rational $alpha < 1\/16$* is attainable in Theorem 2 with rank $> 2^(alpha n)$ and simultaneous error count $s(R) = 2^((1 - alpha) n - O(log n))$ (at $R = 2^(alpha n)$).
2. *WXXZ and Strassen rates (Table 1):* Using $omega_0 = 2.371552$ (Williams–Xu–Xu–Zhou \[11\]), $(3 - omega_0)\/12 = 0.0523706 dots > 0.0523$, giving $Lambda > 0.0523 n$ at $s = 2^(0.9476 n - O(log n))$. Using Strassen's algorithm alone ($omega_0 = 2.8074 > log_2 7$), $(3 - omega_0)\/12 = 0.01605 > 0.016$, already giving $Lambda > 0.016 n$ at $s = 2^(0.9839 n - O(log n))$.
3. *Full-table $Eclass^NP$ computation (not $Pclass^NP$):* On input $x in {0, 1}^n$, a machine in $Eclass^NP = DTIME(2^(O(n)))^NP$ runs Theorem 2's $FP^NP$ algorithm on $1^(2^n)$ in time $2^(O(n))$ (with $NP$ queries of length $2^(O(n))$) to generate the entire truth table $f_n$, and outputs $f_n (x)$. This gives $Eclass^NP$ entry evaluation, not polynomial-time ($Pclass^NP$) entry evaluation.

#block(breakable: false)[
#align(center)[
#set text(size: 9.2pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Rational bilinear MM source*], [*Exponent $omega_0$*], [*Attainable $Lambda = log_2 R$*], [*Error count $s(2^(alpha n))$*],
  [Pass Cor. 4.4 (`arXiv:2610.28627`) \[16\]], [any $> 9\/4 = 2.25$], [*every rational $alpha n < n\/16 = 0.0625 n$*], [*$2^((1 - alpha) n - O(log n))$*],
  [Williams–Xu–Xu–Zhou \[11\]], [$2.371552$], [*$> 0.0523 n$*], [*$2^(0.9476 n - O(log n))$*],
  [Strassen alone], [$2.8074$], [*$> 0.016 n$*], [*$2^(0.9839 n - O(log n))$*],
  [Conjectural ($omega = 2$)], [any $> 2$], [$-> n\/12 approx 0.0833 n$], [$-> 2^(11 n\/12 - O(log n))$],
)
#v(0.15em)
#text(size: 8.8pt)[*Table 1:* Concrete exponential 3-party $Fq$-$NOF$ rank and simultaneous weak-error rigidity rates in $FP^NP$ and $Eclass^NP$.]
]
]

= Universal $NAND$ system $calU$ and counting chain

We follow `000157` (`framework.tex` Section 1) \[10\] closely, adapting its prover convention, address-routed universal system, verifier interface, and counting proposition to plain Boolean $NAND$ circuits on 3-tensors $[B]^3$.

*Prover convention (`framework.tex` Def. `prover`).* Fix $n = 3b$, $B = 2^b$, $N = B^3$, prime $p$, and parameters $(R', s)$. All algorithms below are subroutines of one deterministic $poly(N)$-time algorithm with an $NP$ oracle, called the *prover*. The prover *decomposes* a prime-field tensor $f : [B]^3 -> Fp$ by using the $NP$ oracle and prefix search to find an $(R', s)$ $Fp$-$NOF$ decomposition of $f$. If no such decomposition exists, the prover *aborts*: it halts and outputs $f$. Crucially, the prover may abort on *any* prime-field digit tensor $f : [B]^3 -> Fp$ encountered during $p$-adic lifting (not necessarily a Boolean block of $calU$); every abort immediately proves Theorem 1.

== Address-routed universal $NAND$ system (`framework.tex` Lemma `universal(a)`)

Fix $m' := 1$ and let $m$ be a power of two (chosen in Section 3.4). An *admissible circuit* is a plain Boolean $NAND$ circuit of size at most $m N$ with one output bit and *three* $N$-bit inputs $(x_1, x_2, x_3) in ({0, 1}^N)^3$. A *constraint system* has variables ranging over Boolean tensors in ${0, 1}^([B]^3)$—including three *input variables* and a set of *control variables*—and constraints solely of the form
$ X = NAND(X', X'' compose pi), $
where $pi = pi_1 otimes pi_2 otimes pi_3 in S_B^3$ is a coordinate-wise product permutation.

*Lemma 1 (Universal $NAND$ system for 3-tensors, adapting `framework.tex` Lemma `universal(a)`).* _There is a $poly(N)$-time constructible constraint system $calU$ with $K = O(m(n + log m))$ tensor variables and $O(m(n + log m))$ constraints such that from any admissible plain $NAND$ circuit $C$ one computes in $poly(N)$ time control values $Gamma_C$ so that $C$ accepts $(x_1, x_2, x_3)$ if and only if $calU$ has a solution with control values $Gamma_C$ and inputs $(x_1, x_2, x_3)$. Moreover, such a solution is computed from $C$ and an accepted input in $poly(N)$ time._

*Proof.* _Primary variables._ Take the $3$ input variables, $1$ constant-supply control variable $calK$, and $3$ lists of $m$ variables for $m$ parallel $NAND$ constraints $X_t = NAND(X'_t, X''_t)$ ($1 <= t <= m$, providing $m N$ gate slots). Pad with unconstrained variables until the total number $m_1 = O(m)$ of primary variables is a power of two (e.g., $m_1 = 4m$ for $m >= 4$). An *address* is a quadruple $(t, x_1, x_2, x_3) in [m_1] times [B]^3$, encoded as a bit-string of length $nu_1 := log_2 m_1 + n = n + log_2 m + O(1)$.

_Wiring permutation across all $m_1 N$ addresses._ Assign each $NAND$ gate of $C$ its own address in the $m$ $NAND$ constraints. Assign $calK$ the value $0$ at one address and $1$ at all other addresses. Every wire of $C$ (an input bit, a constant $0$ or $1$, or a gate output) has one source address and an arbitrary set of sink addresses (handling arbitrary fan-out). To the addresses of the accepting output wire of $C$, add a further address in $calK$ carrying $1$. Let $sigma$ be the permutation of all $m_1 N$ addresses that permutes the addresses of each wire cyclically and fixes all unused addresses. An assignment to the primary variables satisfying the $m$ $NAND$ constraints, matching $calK$, and invariant under $sigma$ encodes an accepting computation of $C$ on $(x_1, x_2, x_3)$; conversely, any accepting computation extends to such an assignment by assigning $0$ to unused gate inputs.

_Invariance under $sigma$ via a Beneš network._ Compute in $poly(N)$ time a Beneš factorization $sigma = sigma_1 compose dots compose sigma_(2 nu_1 - 1)$ into $2 nu_1 - 1 = O(n + log m)$ butterfly layers, where layer $sigma_j$ maps each address $a$ to $a$ or $a plus.o e_(i_j)$ according to a control bit for $(j, a)$ (with $i_j in [0, nu_1)$ independent of $sigma$). An assignment $y_0$ is invariant under $sigma$ iff $y_j = y_(j-1) compose sigma_j$ ends with $y_(2 nu_1 - 1) = y_0$. Introduce $m_1$ control variables for the control bits of each layer and $m_1$ variables for each $y_j$ (identifying $y_0$ and $y_(2 nu_1 - 1)$ with the primary variables). For variable $X$ of $y_(j-1)$, its partner $y_(j-1) (a plus.o e_(i_j))$ is either:
- another variable $Y$ of $y_(j-1)$ (whose block number differs in bit $i_j$, with $pi = upright("id")$), when $i_j$ is a block-number bit; or
- $X compose pi$ where $pi = pi_1 otimes pi_2 otimes pi_3 in S_B^3$ flips a single bit of one coordinate among $(x_1, x_2, x_3)$, when $i_j$ is a coordinate bit.

Writing $Y compose pi$ uniformly in both cases, the conditional swap $y_j = y_(j-1) compose sigma_j$ is enforced by four $NAND$ constraints (verified in Lean as `nand_conditional_swap`):
$ Z_1 = NAND(Z_0, Z_0), quad Z_2 = NAND(Z_0, Y compose pi), quad Z_3 = NAND(Z_1, X), quad X^+ = NAND(Z_2, Z_3), $
where $Z_0$ is the layer's control variable and $Z_1, Z_2, Z_3$ are auxiliary variables. The total number of variables and constraints is $K = O(m_1 nu_1) = O(m(n + log m))$. #h(1fr) $square$

== Verifier interface and self-verifying counting chain (`framework.tex` Prop. `counting`)

*Definition 2 (Verifier, `framework.tex` Def. `verifier`).* A *verifier* is a plain Boolean $NAND$ circuit $V$ of size at most $m N \/ 2$ together with a map $ctl$. The input of $V$ is a proof $pi = (pi_0, pi_1)$ of prescribed lengths with $|pi| = |pi_0| + |pi_1| < m' N = N$, where $pi_0$ is the *verification key*. The circuit $V$ either rejects or outputs two $N$-bit strings $(x_1, x_2) in ({0, 1}^N)^2$ (with one extra rejection bit). The map $ctl$ assigns control values of $calU$ to each string $pi_0$, and the following hold:
- *(Soundness)* If $V(pi_0, pi_1) = (x_1, x_2)$, then $calU$ has a solution with control values $ctl(pi_0)$ whose first two inputs are $x_1$ and $x_2$.
- *(Completeness)* Given control values $Gamma$, the prover computes $pi_0$ with $ctl(pi_0) = Gamma$ or aborts. Given in addition a solution of $calU$ with control values $Gamma$ and first two inputs $x_1, x_2$, the prover computes $pi_1$ with $V(pi_0, pi_1) = (x_1, x_2)$ or aborts.

*Proposition 1 (Counting chain, `framework.tex` Prop. `counting`).* _If the prover computes a verifier $V$ or aborts, then a deterministic $poly(N)$-time algorithm with an $NP$ oracle outputs a tensor $f : [B]^3 -> Fp$ admitting no $(R', s)$ $Fp$-$NOF$ decomposition._

*Proof.* Identify $N$-bit strings with integers in $[0, 2^N)$, and let $overline(pi)_0$ denote $pi_0$ padded with zeros to $N$ bits. Say that $pi = (pi_0, pi_1)$ *proves* $(x, i)$ if $V(pi) = (x, i)$ and $overline(pi)_0 = x$. Let $C_V$ be the plain $NAND$ circuit taking three $N$-bit inputs $(x, i, pi_"pad")$ that reads the prefix $pi$ of its third input and accepts $(x, i, pi_"pad")$ iff
$ i = 0 quad "or" quad pi "proves" (x, i - 1). $
Since $|C_V| <= |V| + O(N) <= m N \/ 2 + O(N) <= m N$, $C_V$ is admissible. The prover constructs $C_V$, computes $Gamma := Gamma_(C_V)$ via Lemma 1, and computes $pi_0^*$ with $ctl(pi_0^*) = Gamma$ (or aborts). Set $x := overline(pi)_0^*$, call $i in [0, 2^N)$ *provable* if some $pi$ proves $(x, i)$, and let $I^* := 2^(|pi|) <= 2^(N - 1)$ be the number of all proofs.
1. _Downward closure:_ If $i > 0$ is provable, then $i - 1$ is provable. Indeed, any proof $pi = (pi_0, pi_1)$ of $(x, i)$ satisfies $overline(pi)_0 = x = overline(pi)_0^*$, hence $pi_0 = pi_0^*$ and $ctl(pi_0) = Gamma_(C_V)$. By (Soundness) and Lemma 1, $C_V$ accepts $(x, i, pi')$ for some $pi'$, so the prefix of $pi'$ proves $(x, i - 1)$.
2. _Pigeonhole bound:_ $I^*$ is not provable; otherwise $0, 1, dots, I^*$ would all be provable by (1), contradicting that each of the $I^*$ proofs proves at most one pair $(x, i)$.
3. _Completeness step:_ From any accepted input $(x, i, pi')$ of $C_V$, the prover computes a proof of $(x, i)$ or aborts, by Lemma 1 and (Completeness).

The prover applies (3) to the accepted input $(x, 0, 0^N)$. If it does not abort, then $0$ is provable. Since the $NP$ oracle decides whether $i$ is provable, binary search over $[0, I^*]$ ($O(N)$ queries) locates $i^* < I^*$ such that $i^*$ is provable and $i^* + 1$ is not, and prefix search finds a proof $pi^*$ of $(x, i^*)$. Then $C_V$ accepts $(x, i^* + 1, pi^*)$, so applying (3) to $(x, i^* + 1, pi^*)$ cannot return a proof of $(x, i^* + 1)$ and must therefore abort—outputting a tensor $f : [B]^3 -> Fp$ with no $(R', s)$ $Fp$-$NOF$ decomposition. #h(1fr) $square$

= Compressed integer-SLP verifier and 4-way sum queries

We now construct the verifier $V$ required by Proposition 1 by adapting `integers.tex` Lemma `slp` and Lemma `verifier2` \[10\] to 3-tensors, replacing 2D matrix traces with exact 4-way entrywise sums.

== Descriptions, closure, evaluation, and $p$-adic lifting

*Definition 3 (Descriptions and 4-way sum queries).* An *$(R', s)$-description* is a tuple $phi = (S, {(a_j, b_j, c_j)}_(j=1)^(R'))$, where $S$ is a list of at most $s$ coordinate-value pairs in $[B]^3 times [0, p)$ with distinct coordinates and $a_j, b_j, c_j : [B]^2 -> [0, p)$. It represents the integer tensor
$ val(phi)(x_1, x_2, x_3) := S(x_1, x_2, x_3) + sum_(j=1)^(R') a_j (x_2, x_3) b_j (x_1, x_3) c_j (x_1, x_2) in [0, xi_0], $
where $xi_0 := p + R' p^3 <= N$ (for large $n$). A description has $O((R' B^2 + s n) log p)$ bits. A *4-way sum query* consists of four descriptions $(phi_1, phi_2, phi_3, phi_4)$, and its answer is the exact integer
$ Sigma(phi_1, phi_2, phi_3, phi_4) := sum_(x in [B]^3) val(phi_1)(x) val(phi_2)(x) val(phi_3)(x) val(phi_4)(x) in ZZ. $

Whenever a description is expected, circuits reject malformed strings. We record three elementary properties:
- *(Closure)* Plain $NAND$ circuits of size $O((R' B^2 + s n) poly(n))$ test validity of $phi$ (checking distinct coordinates of $S$ by Batcher sorting) and transform a description of $F$ into a description of $F compose pi$ for any product permutation $pi = pi_1 otimes pi_2 otimes pi_3 in S_B^3$ (simply permuting the coordinates of $S, a_j, b_j, c_j$). The constants $0$ and $bold(1)$ have hardwired descriptions.
- *(Evaluation)* A plain $NAND$ circuit of size $O(R' N poly(n))$ computes the full $N$-entry table $val(phi)$ (and its Boolean support indicator $overline(F) := bold(1)[val(phi) equiv.not 0 space (mod p)]$) from $phi$, by unpacking $S$ via Batcher sorting in $O(N poly(n))$ gates and evaluating the $R'$ rank-$1$ terms across $[B]^3$.
- *(Lifting)* Given $Z in ZZ^([B]^3)$ with $poly(n)$-bit entries and $1 <= a <= poly(n)$, the prover computes descriptions of $F_0, dots, F_(a-1)$ with $Z equiv sum_(i < a) p^i F_i space (mod p^a)$ or aborts, by $p$-adic lifting: decompose $Z mod p$ to get $F_0 = val(phi_0)$, replace $Z$ by $(Z - F_0)\/p$, and iterate $a$ times.

== Deterministic plain-$NAND$ circuits for exact 4-way sum queries

Expanding $product_(ell=1)^4 (S_ell + L_ell)$ produces 16 terms: *1 pure-$L$ term* and *15 sparse/cross terms*. Unlike 2D matrices in `integers.tex`, our 3-tensor 4-way sum queries require no DGW dictionary witnesses and are computed by deterministic plain $NAND$ circuits.

*Lemma 2 (Pure-$L$ 4-way sum via $B times B$ fast matrix multiplication).* _For four lifted rank-$R'$ tensors $L_ell (x) = sum_(j=1)^(R') a_(ell, j) (x_2, x_3) b_(ell, j) (x_1, x_3) c_(ell, j) (x_1, x_2)$ with entries in $[0, p)$ and any $delta > 0$, given a fixed-base rational bilinear matrix-multiplication identity over $QQ$ achieving exponent $<= omega_0 + delta$, the exact integer sum $sum_(x in [B]^3) product_(ell=1)^4 L_ell (x)$ is computed by a $poly(N)$-time constructible plain Boolean $NAND$ circuit of size_
$ O((R')^4 dot B^(omega_0 + delta) dot poly(n)). $

*Proof.* Expanding over $bold(j) = (j_1, j_2, j_3, j_4) in [R']^4$ and grouping by coordinate pairs gives the exact trace identity (verified in Lean as `nof3_triple_sum_eq_trace`, `nof3_four_way_product_factor`, and `nof3_four_way_sum_eq_trace`):
$ sum_(x_1, x_2, x_3 in [B]) L_1 (x) L_2 (x) L_3 (x) L_4 (x) = sum_(bold(j) in [R']^4) tr(C_bold(j) A_bold(j) B_bold(j)^top), $
where $A_bold(j) [x_2, x_3] := product_(ell=1)^4 a_(ell, j_ell) (x_2, x_3)$, $B_bold(j) [x_1, x_3] := product_(ell=1)^4 b_(ell, j_ell) (x_1, x_3)$, and $C_bold(j) [x_1, x_2] := product_(ell=1)^4 c_(ell, j_ell) (x_1, x_2)$. Each entry lies in $[0, p^4)$, so each individual trace lies in $[0, B^3 p^12)$.

Let $D_0 = O(1)$ be the common denominator of the rational coefficients of the fixed-base bilinear identity. In deterministic $poly(N)$ time (via Sieve of Eratosthenes up to $2 B^3 p^12 = O(N)$), find a prime $P in (B^3 p^12, 2 B^3 p^12)$ with $P divides.not D_0$ (guaranteed by Bertrand's postulate for large $n$). Reducing the bilinear recursion modulo $P$ yields a uniform circuit of $O(B^(omega_0 + delta))$ ring operations in $ZZ\/P ZZ$ (each $O(n^2)$ plain $NAND$ gates), recovering each individual trace $tr(C_bold(j) A_bold(j) B_bold(j)^top) in [0, B^3 p^12) subset.eq [0, P)$ exactly. Finally, the $(R')^4$ individually recovered integer traces are summed *as integers* (not solely modulo $P$), using $O((R')^4 poly(n))$ additional gates. #h(1fr) $square$

*Lemma 3 (15 sparse/cross terms via Batcher sorting).* _Each of the 15 terms in $product_(ell=1)^4 (S_ell + L_ell)$ containing at least one sparse factor $S_ell$ is computed as an exact integer by a $poly(N)$-time constructible plain Boolean $NAND$ circuit of size $O(R'(s + B^2) poly(n))$._

*Proof.* Suppose without loss of generality that $S_1$ appears. Then the sum is supported on at most $s$ triples $x in supp(S_1)$. Using oblivious Batcher bitonic sorting networks ($O(M log^2 M)$ comparators for $M$ items), align any other sparse lists $S_2, S_3, S_4$ with $supp(S_1)$ in $O(s poly(n))$ gates. To evaluate each $L_ell (x)$ at all $x in supp(S_1)$, for each $j in [R']$ sort the tagged union of the $B^2$ entries of $a_(ell, j)$ and the $s$ query triples by key $(x_2, x_3)$ ($O((s + B^2) poly(n))$ gates), propagate table values by a linear segmented-prefix pass, restore query order, and repeat for $b_(ell, j)$ and $c_(ell, j)$. Multiply the attached values at each $x in supp(S_1)$ and sum as exact $O(n)$-bit integers (each product is $<= xi_0^4 = poly(N)$). #h(1fr) $square$

== Compressed integer-SLP verifier (`integers.tex` Lemma `slp`)

We consider entrywise straight-line programs (SLPs) taking as inputs the tensors represented by given descriptions and computing integer tensors $E_1, dots, E_w in ZZ^([B]^3)$. Each instruction computes either an entrywise product $X circle.small Y$ or a linear combination of at most four terms $X compose pi$ ($pi in S_B^3$) with hardwired $poly(n)$-bit integer coefficients, where operands are inputs or earlier results. (Unlike 2D matrices, entrywise products require no Behrend reduction.)

*Lemma 4 (Norms of SLP results, adapting `integers.tex` Lemma `slp`).* _Let $N <= H <= 2^(poly(n))$, and consider an entrywise SLP with $w <= N$ instructions such that, for all given descriptions, every entry of $E_1, dots, E_w$ has absolute value at most $H$. There is a plain Boolean $NAND$ circuit (receiving the input descriptions and a witness of $O(w log H)$ auxiliary descriptions) of size $O((a R' N + w log^4 H dot (R' B^2 + s n)) poly(n))$ plus $O(w log^4 H)$ nonadaptive 4-way sum queries that either rejects or outputs the exact integers $norm(E_1)_2^2, dots, norm(E_w)_2^2$. Moreover, given valid input descriptions, the prover computes a non-rejecting witness or aborts._

*Proof.* Set $xi := 2 N H$, and let $a$ be least with $p^a > 2 N xi^4$, so $a = O(log H) = poly(n)$ and $N xi^4 < p^a \/ 2$. For each $u in {0, 1, dots, w}$, the witness contains descriptions of $a$ tensors $F_(u, 0), dots, F_(u, a-1)$. Put $Phi_u := sum_(i < a) p^i F_(u, i)$, and let $Y_u$ be the centered representative of $Phi_u mod p^a$ with entries in $(-p^a \/ 2, p^a \/ 2]$. Call a tensor *small* if all its entries have absolute value at most $xi$; every $val(phi)$ is small since $xi_0 <= N <= xi$.

_4-way sums of small tensors._ Consider any 4-way entrywise sum $sum_(x in [B]^3) product_(ell=1)^4 (Z_ell compose pi_ell)(x)$ where each $Z_ell$ is either some $val(phi)$ or a small tensor $Y_u$. Its exact integer value has absolute value at most $N xi^4 < p^a \/ 2$, so it is uniquely determined by its centered residue modulo $p^a$. That residue is unchanged when each $Y_u$ is replaced by $Phi_u$; by (Closure), the resulting residue mod $p^a$ is an integer linear combination of at most $a^4$ 4-way sum queries.

_The verification circuit._ The circuit directly evaluates $Y_0$ from $(phi_(0, 0), dots, phi_(0, a-1))$ via (Evaluation) (costing $O(a R' N poly(n))$ gates) and rejects unless $Y_0$ is small. For $u = 1, dots, w$, define the integer tensor
$ T_u := Phi_u - p^a (E_u - Y_(u-1)), $
and let the circuit reject unless
$ norm(T_u)_2^2 <= xi^2. $
We prove by induction on $u$ that, assuming $Y_0$ is small and $norm(T_(u'))_2^2 <= xi^2$ for all $u' < u$: (i) the circuit computes $norm(T_u)_2^2$ exactly over $ZZ$ using $O(a^4)$ 4-way queries, and (ii) $norm(T_u)_2^2 <= xi^2$ implies that $Y_u$ is small and the exact integer identity
$ E_u = Y_(u-1) + (Phi_u - Y_u) / p^a $
holds. Indeed, by the inductive identity for $u' < u$, each operand of instruction $u$ is a linear combination (with hardwired rational coefficients of denominators dividing $p^a$) of tensors $val(phi)$ and small tensors $Y_(u')$ ($u' < u$), involving $O(a)$ descriptions. Expanding $norm(T_u)_2^2$ expresses it as a linear combination (with hardwired rational coefficients) of 4-way entrywise sums of $val(phi)$'s and small $Y_(u')$'s. Each such 4-way sum is recovered as an *exact integer* from its residue mod $p^a$ via at most $a^4$ queries, so combining them yields the exact integer $norm(T_u)_2^2$. Next, $T_u$ has integer entries and satisfies $T_u equiv Phi_u space (mod p^a)$. If $norm(T_u)_2^2 <= xi^2$, then $|T_u (x)| <= norm(T_u)_2 <= xi < p^a \/ 2$ for every $x in [B]^3$, so $T_u$ must equal the unique centered representative $Y_u$ over $ZZ$! Thus $Y_u$ is small and $E_u = Y_(u-1) + (Phi_u - Y_u) \/ p^a$ holds over $ZZ$, completing the induction. Finally, $O(a^2)$ further queries determine each exact integer $norm(E_u)_2^2$.

_Prover witness construction (backward lifting)._ The prover computes $E_1, dots, E_w$ directly and sets $Phi_w := 0$ (all-zero descriptions, so $Y_w = 0$). Given $Phi_u$ (whose entries lie in $[0, xi_0 sum_(i < a) p^i) subset.eq [0, N p^a)$), the integer tensor $Psi_u := (Phi_u - Y_u)\/p^a$ has entries in $[0, N]$. By (Lifting), the prover computes $Phi_(u-1) equiv E_u - Psi_u space (mod p^a)$ (or aborts with a rigid prime-field digit tensor). Since $|E_u (x) - Psi_u (x)| <= H + N <= 2H < p^a \/ 2$, we have $Y_(u-1) = E_u - Psi_u$, whence $T_u = Phi_u - p^a Psi_u = Y_u$ and $norm(T_u)_2^2 = norm(Y_u)_2^2 <= N (2H)^2 <= (2 N H)^2 = xi^2$. #h(1fr) $square$

== Modulus amplification and verifier assembly (`integers.tex` Lemma `verifier2`)

*Lemma 5 (Verifier construction).* _Fix $omega_0$, $alpha_0 in (0, (3 - omega_0)\/12)$, and $delta := ((3 - omega_0)\/4 - 3 alpha_0)\/2 > 0$. There exist constants $A, D >= 1$ such that for $m' = 1$, $m = 2^(ceil(log_2(R' n^A)))$, $c_0 = A + D + 3$, and $s = floor(N \/ (R' n^(c_0)))$, the prover computes a verifier $V$ (Definition 2) or aborts, for every $1 <= R' <= 2^(alpha_0 n)$._

*Proof.* _Proof format and verification key._ A proof $pi = (pi_0, pi_1)$ consists of an $(R', s)$-description for each of the $K = O(m(n + log m))$ variables of $calU$ (obtained by the prover via (Lifting) with $a = 1$), together with the $O(w log H)$ auxiliary descriptions for Lemma 4. The descriptions of the control variables of $calU$ (namely $calK$ and all Beneš layer masks $Z_0$) form the verification key $pi_0$, and $ctl(pi_0)$ consists of their Boolean support indicators $overline(F) := bold(1)[val(phi) equiv.not 0 space (mod p)]$ (if $pi_0$ is malformed, $V$ rejects and $ctl(pi_0)$ is arbitrary).

_Separate small Boolean modulus from large SLP-height modulus._ For each variable description $phi$ representing $F = val(phi)$, define an entrywise SLP starting with $F^(langle 0 rangle) := F^(p-1)$ (via $O(log p)$ entrywise multiplications), so by Fermat's Little Theorem $F^(langle 0 rangle) equiv overline(F) space (mod p)$ for arbitrary $Fp$-residues. Then iterate the Toda/Beigel–Tarui polynomial $Q(y) := 3 y^2 - 2 y^3$ (verified in Lean as `mod_amp_step_zero`, `mod_amp_step_one`):
$ F^(langle i+1 rangle) := 3 (F^(langle i rangle))^2 - 2 (F^(langle i rangle))^3, $
for $i_0 := ceil(log_2(n + 2))$ steps, setting $F^* := F^(langle i_0 rangle)$. Then $F^* equiv overline(F) space (mod p^(2^(i_0)))$ where the *Boolean comparison modulus* satisfies $p^(2^(i_0)) >= 2^(n+2) = 4N$. Meanwhile, the entries of $F^*$ have $O(3^(i_0) p log N) = poly(n)$ bits, so the SLP height is $H = 2^(poly(n))$ and Lemma 4's *SLP-height modulus* $p^a > 2 N xi^4$ has $a = O(log H) = poly(n)$, cleanly separated from $p^(2^(i_0))$.

For each $NAND$ constraint $X = NAND(X', X'' compose pi)$ of $calU$, append the residual instruction $E := X^* - bold(1) + (X')^* circle.small ((X'')^* compose pi)$. On Boolean tensors, the true residual $overline(E) := overline(X) - bold(1) + overline(X') circle.small (overline(X'') compose pi)$ has entries in ${-1, 0, 1}$, so $0 <= norm(overline(E))_2^2 <= N < 4N <= p^(2^(i_0))$. Since $E equiv overline(E) space (mod p^(2^(i_0)))$, the Boolean tensors $overline(F)$ satisfy every constraint of $calU$ *if and only if* $norm(E)_2^2 equiv 0 space (mod p^(2^(i_0)))$ for every constraint (verified in Lean as `sum_sq_eq_zero_iff_all_zero`, `mod_sum_sq_implies_zero`).

_Circuit assembly and parameter budget._ The combined SLP has $w = O(K log(p n)) = m dot poly(n)$ instructions, height $log H = poly(n)$, $O(w log H)$ auxiliary descriptions, and $O(w log^4 H)$ 4-way sum queries. The verifier $V$ runs Lemma 4 (answering each 4-way query deterministically via Lemmas 2–3), checks $norm(E)_2^2 equiv 0 space (mod p^(2^(i_0)))$ for every constraint, and finally outputs the two $N$-bit Boolean strings $overline(F)$ of the first two inputs of $calU$ via (Evaluation).

Choose $A >= 1$ so that directly decoding all $a + 2 = poly(n)$ boundary blocks (the $a$ descriptions of $Y_0$ plus the 2 output blocks of $V$) and $O(N)$ auxiliary logic uses at most $(1\/4) R' N n^A$ plain $NAND$ gates. Choose $D >= 1$ bounding all remaining $poly(n)$ factors in both the description count ($O(w log H) <= m n^D \/ (16 log p)$) and the query-evaluation gate count ($<= m [(R')^4 B^(omega_0 + delta) + R'(s + B^2)] n^D$). With $m = 2^(ceil(log_2(R' n^A)))$ and $c_0 = A + D + 3 > A + D + 2$:
1. _Verifier size $|V| <= m N \/ 2$:_ Direct boundary decoding takes $<= (1\/4) R' N n^A <= m N \/ 4$. Since $R' <= 2^(alpha_0 n) = B^(3 alpha_0) = B^((3 - omega_0)\/4 - 2 delta)$, Lemma 2's pure-$L$ term satisfies $(R')^4 B^(omega_0 + delta) <= B^(3 - 7 delta) = N dot B^(-7 delta)$ (verified in Lean as `pure_L_exponent_saving`), so $m (R')^4 B^(omega_0 + delta) n^D = o(m N)$. For Lemma 3's sparse/cross terms, $m R' s n^D <= m N n^(D - c_0) = m N \/ n^(A + 3) = o(m N)$, and $m R' B^2 n^D = m N (R'\/B) n^D = o(m N)$ since $R' <= B^(1\/4) << B$. Thus the query-evaluation subcircuit has size $o(m N) <= m N \/ 4$, giving $|V| <= m N \/ 2$.
2. _Proof length $|pi| < m' N = N$:_ Each of the $O(w log H) = O(m n^D)$ descriptions uses $O((R' B^2 + s n) log p)$ bits. Because $omega_0 >= 2$ and $alpha_0 < 1\/12$, $(R')^2 <= B^(1\/2)$ (verified in Lean as `r_squared_lt_B`), so the low-rank term is
   $ O(m R' B^2 n^D log p) = O((R')^2 B^2 n^(A + D) log p) = O(B^(5\/2) poly(n)) = o(N). $
   The sparse term is
   $ O(m s n^(D + 1) log p) = O(R' n^A dot (N / (R' n^(c_0))) dot n^(D + 1) log p) = O(N / n^2) = o(N). $
   Hence $|pi| = o(N) < N$ for all sufficiently large $n$.

(Soundness) and (Completeness) of Definition 2 follow directly from Lemma 4 and the modulus-amplification equivalence above. #h(1fr) $square$

*Proof of Theorem 1.* Combine Lemma 5 with Proposition 1: for any $1 <= R' <= 2^(alpha_0 n)$, the prover runs in deterministic $poly(N)$ time with an $NP$ oracle and must abort, outputting a tensor $g_(n, R') : [B]^3 -> Fp$ with no $(R', floor(N \/ (R' n^(c_0))))$ $Fp$-$NOF$ decomposition. #h(1fr) $square$

= Field descent, digit descent, dyadic packing, and all-$n$ padding

We now upgrade Theorem 1 to Theorem 2 (a single common *Boolean* tensor simultaneously ruling out the full rank-dependent tradeoff $s(R)$ over any finite field $Fq$ and all sufficiently large $n in NN$).

*Lemma 6 ($Fq -> Fp$ field descent).* _Let $Fq = FF_(p^kappa)$ ($kappa >= 1$). If $f : [B]^3 -> Fp$ admits an $(R, s)$ $Fq$-$NOF$ decomposition, then $f$ admits a $(kappa^2 R, s)$ $Fp$-$NOF$ decomposition._

*Proof.* Choose an $Fp$-basis $theta_1, dots, theta_kappa$ of $Fq$ with $theta_1 = 1$, and let $psi : Fq -> Fp$ be the $Fp$-linear projection onto $theta_1$. Expanding $a_j = sum_(u=1)^kappa a_(j, u) theta_u$ and $b_j = sum_(v=1)^kappa b_(j, v) theta_v$ over $Fp$ and applying $psi$ yields $f = psi compose S + sum_(j, u, v) a_(j, u) b_(j, v) psi(theta_u theta_v c_j)$, which has rank *at most* $kappa^2 R$ and $|supp(psi compose S)| <= |supp(S)| <= s$ (note that field descent gives an upper bound $<= kappa^2 R$, not equality of minimum ranks). #h(1fr) $square$

*Lemma 7 (Binary digit descent for odd characteristic — `coordinator` `#7839`).* _Fix $Fq = FF_(p^kappa)$ and let $ell := ceil(log_2 p)$. If $g : [B]^3 -> Fp$ admits no $(ell kappa^2 R, ell s)$ $Fp$-$NOF$ decomposition, then writing $g(x) = sum_(r=0)^(ell - 1) 2^r g_r (x)$ in $Fp$ with binary digits $g_r : [B]^3 -> {0, 1}$, at least one digit $g_r$ admits no $(R, s)$ $Fq$-$NOF$ decomposition, and an $NP$ oracle identifies such a hard Boolean digit in $ell = O(1)$ queries._

*Proof.* If every digit $g_r$ admitted an $(R, s)$ $Fq$-$NOF$ decomposition, then by Lemma 6 each $g_r$ would admit a $(kappa^2 R, s)$ $Fp$-$NOF$ decomposition $g_r = S_r + L_r$. Summing $g = sum_(r=0)^(ell - 1) 2^r S_r + sum_(r=0)^(ell - 1) 2^r L_r$ over $Fp$ would give an $(ell kappa^2 R, ell s)$ $Fp$-$NOF$ decomposition of $g$, contradiction. Testing each $g_r$ with one $NP$-oracle query ("does $g_r$ admit an $(R, s)$ $Fq$-$NOF$ decomposition?") selects a hard Boolean digit $g_(r^*) : [B]^3 -> {0, 1}$. #h(1fr) $square$

*Proof of Theorem 2 (Dyadic product-subcube packing — `coordinator` `#7839` — and all-$n$ padding).*
Fix $Fq = FF_(p^kappa)$ ($ell = ceil(log_2 p)$), a rational $omega_0 >= 2$ achievable by a fixed-base rational bilinear identity, and a fixed rational $alpha in (0, (3 - omega_0)\/12)$. Choose a slightly larger fixed rational $alpha_0 in (alpha, (3 - omega_0)\/12)$ within the available slack, and let $c_0 > 0$ be the constant of Theorem 1 for $(p, omega_0, alpha_0)$.

_Step 1: Dyadic product-subcube packing for $3 divides n$._ Suppose $n = 3b$ is sufficiently large ($N = 2^n$). Set $h := ceil(log_8(n + 1))$ and $b' := b - h$, $n' := 3b' = n - 3h$, so $8^h >= n + 1$ and each product subcube has size
$ N' := 2^(n') = N / 8^h = Theta(N / n), quad "specifically" quad N / (8(n + 1)) < N' <= N / (n + 1). $
Using the first $h$ bits of each party's input as selector bits partitions $[B]^3$ into $8^h >= n + 1$ disjoint product subcubes of size $N'$. Set $J := ceil(alpha n) <= n$. For each dyadic index $j in {0, 1, dots, J\}$, set $R'_j := ell kappa^2 dot 2^j$; since $alpha_0 > alpha$ is fixed, $R'_j <= ell kappa^2 dot 2^(alpha n + 1) <= 2^(alpha_0 n')$ for all sufficiently large $n$ (avoiding non-computable real floors!). Run Theorem 1 on $(1^(N'), R'_j)$ to obtain $g_(n', R'_j) : {0, 1}^(n') -> Fp$ with no $(R'_j, floor(N' \/ (R'_j (n')^(c_0))))$ $Fp$-$NOF$ decomposition, and apply Lemma 7 to extract a Boolean digit $h_j : {0, 1}^(n') -> {0, 1}$ admitting no $(2^j, floor(N' \/ (ell^2 kappa^2 dot 2^j (n')^(c_0))))$ $Fq$-$NOF$ decomposition. Place $h_j$ in the $j$-th disjoint product subcube ($0 <= j <= J$) and $0$ in all remaining subcubes, defining a single Boolean tensor $f_n : {0, 1}^n -> {0, 1}$ in time $(J + 1) poly(N') = poly(N)$ with an $NP$ oracle.

Now suppose $f_n$ admits an $(R, s(R))$ $Fq$-$NOF$ decomposition for some $1 <= R <= 2^(alpha n)$, where $s(R) := floor(N \/ (R n^(c_0 + 2)))$. Let $j := ceil(log_2 R) in {0, dots, J}$, so $R <= 2^j <= 2R$. Restricting the global decomposition of $f_n$ to the $j$-th product subcube (by fixing the $3h$ selector bits) preserves rank ($<= R <= 2^j$) and cannot increase the error count ($<= s(R)$). Because
$ s(R) <= N / (R n^(c_0 + 2)) <= (16 (n + 1) N') / (2^j n^(c_0 + 2)) <= N' / (ell^2 kappa^2 dot 2^j (n')^(c_0)) $
for all sufficiently large $n$ (as $16 ell^2 kappa^2 (n + 1) \/ n^2 < 1$ for large $n$ and $n' < n$), this contradicts the hardness of $h_j$. (Moreover, if a common Boolean tensor simultaneously hard for both characteristic $2$ and an odd characteristic $p$ is desired, one simply packs both dyadic families into disjoint product subcubes.)

_Step 2: Extension to all sufficiently large $n in NN$._ For arbitrary large $n$, write $n = 3b + r$ ($r in {0, 1, 2}$), construct $f_(3b) : ({0, 1}^b)^3 -> {0, 1}$ via Step 1 (with slightly larger rational exponent $alpha' in (alpha, alpha_0)$ absorbing the $r <= 2$ bit difference), and define $f_n ((x_1, z), x_2, x_3) := f_(3b) (x_1, x_2, x_3)$ by placing the $r$ ignored padding bits $z in {0, 1}^r$ in party 1's input. By averaging over $z in {0, 1}^r$ (verified in Lean as `padding_averaging_sparsity`), any $(R, s(R))$ decomposition of $f_n$ restricts to some slice $z^*$ yielding an $(R, floor(s(R)\/2^r))$ decomposition of $f_(3b)$, which is ruled out by Step 1 since $2^r <= 4$ is absorbed into the $16(n+1)\/n^2$ slack. #h(1fr) $square$

= Structural barriers

1. *The $T >= 4$-party $Fq$-$NOF$ hyperclique barrier:* For $T >= 4$ parties on $[B]^T$ ($N = B^T$), evaluating the pure-$L$ 4-way sum $sum_(x in [B]^T) product_(ell=1)^4 L_ell (x)$ reduces to weighted $T$-hyperclique counting in a $(T - 1)$-uniform $T$-partite hypergraph on parts of size $B$. For $T = 3$, $T - 1 = 2$ is triangle counting ($B times B$ matrix multiplication in $O(B^(omega_0))$ time, saving $B^(3 - omega_0)$). For $T >= 4$, the $T$-Hyperclique Hypothesis \[12\] conjectures $B^(T - o(1)) = N^(1 - o(1))$ complexity, obstructing any polynomial saving in the pure-$L$ circuit size.
2. *2D matrix rigidity vs. 3-tensor rigidity:* In 2D ($B = N^(1\/2)$), `000157` \[10\] requires rectangular matrix multiplication, Behrend Hadamard reductions, and DGW dictionaries to reach super-linear 2D rank. Moving to 3-tensors replaces 2D rank-$1$ rectangles by 3D cylinder intersections whose 4-way sum directly harnesses square $B times B$ matrix multiplication at $B = N^(1\/3)$, reaching exponential rank $2^(Omega(n))$ via plain $NAND$ circuits alone.
3. *Characteristic-$0$ ($QQ, RR, CC$) rigidity ($ETR$\/$HN$):* Over $Fq$, testing $(R, s)$-decomposability lies in $NP$ because factor entries have $O(log q)$ bits. Over $RR$ or $CC$, checking tensor rank $<= R$ involves polynomial systems with potentially doubly-exponential bit complexity, placing the oracle in $ETR$ or $HN$ rather than $NP$.

= Formal verification in Lean 4.36

We formalized 18 local algebraic, combinatorial, circuit-gadget, and exponent-tradeoff lemmas in Lean 4.36 (`Nof3RigidityFpnp.lean`, `namespace Nof3RigidityFpnp`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms only (Table 2).

#block(breakable: false)[
#align(center)[
#set text(size: 8.8pt)
#set par(justify: false)
#table(
  columns: (2.15in, 3.8in, 0.5in),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4pt,
  [*Paper component*], [*Verified Lean 4.36 declarations (`Nof3RigidityFpnp.lean`)*], [*Count*],
  [Lemma 2 (4-way rank-1 trace identity)], [`nof3_triple_sum_eq_trace`, `nof3_four_way_product_factor`, `nof3_four_way_sum_eq_trace`], [3],
  [Lemma 6 ($Fq -> Fp$ descent, given expansions)], [`field_descent_supp_le`, `field_descent_rank_bound`, `field_descent_rank_card`], [3],
  [Theorem 2 Step 2 (padding averaging)], [`padding_averaging_sparsity`], [1],
  [Section 3.4 (modulus amp. & sum-of-sq.)], [`mod_amp_step_zero`, `mod_amp_step_one`, `sum_sq_eq_zero_iff_all_zero`, `mod_sum_sq_implies_zero`], [4],
  [Lemma 1 (one-bit conditional swap)], [`nand_conditional_swap`], [1],
  [Exponents & det. $NOF subset.eq plus.o$-$NOF$], [`pure_L_exponent_saving`, `omega_wxxz_concrete_rate`, `omega_strassen_concrete_rate`, `rigidity_sparsity_exponent`, `r_squared_lt_B`, `det_nof_subsumed_by_xor_nof`], [6],
)
#v(0.15em)
#text(size: 8.6pt)[*Table 2:* Partial Lean 4.36 formalization in `Nof3RigidityFpnp.lean` (18 verified declarations, zero warnings, zero `sorry`).]
]
]

_Exact scope of formalization (partial)._ These 18 declarations are a *partial* formalization: `nof3_four_way_sum_eq_trace` handles four rank-1 products; `field_descent_rank_bound` assumes supplied expansions; `padding_averaging_sparsity` is the averaging inequality; `mod_sum_sq_implies_zero` assumes the pointwise bound; `nand_conditional_swap` checks one Boolean output; `det_nof_subsumed_by_xor_nof` proves a disjoint-set identity; and the remaining lemmas verify local arithmetic or real exponent inequalities. There is *no* Lean formalization of the universal $NAND$ system $calU$, the compressed integer-SLP verifier, the self-verifying counting chain, the Batcher sorting network, the uniform rational bilinear MM circuit reduction, the $FP^NP$ oracle algorithm, dyadic packing/digit descent, or the headline rigidity theorems (Theorems 1–2); those remain paper proofs.

= Conclusion

By lifting the complete plain-$NAND$ self-verifying compression chain of `000157` to 3-tensors and combining exact $B times B$ trace evaluation with dyadic product-subcube packing, binary digit descent, and Pass Corollary 4.4 (`arXiv:2610.28627`), we obtain in $FP^NP$ and $Eclass^NP$ (for all sufficiently large $n in NN$) a single common Boolean tensor achieving simultaneous exponential 3-party $Fq$-$NOF$ rank ($Lambda > alpha n$ for every fixed rational $alpha < 1\/16 = 0.0625$) and weak-error rigidity $s(R) = floor(2^n \/ (R n^(c_0 + 2)))$ for every $1 <= R <= 2^(alpha n)$. Strengthening weak error to constant-fraction or $(1\/2 - epsilon)$-correlation error, achieving $Pclass^NP$ per-entry evaluation, or bypassing the $T >= 4$ hyperclique barrier remain open problems.

= References

#set text(size: 9.2pt)
#set par(leading: 0.42em)

\[1\] A. K. Chandra, M. L. Furst and R. J. Lipton. _Multi-party protocols._ STOC, 1983, pp. 94–99. \
\[2\] L. Babai, N. Nisan and M. Szegedy. _Multiparty protocols, pseudorandom generators for logspace, and time-space trade-offs._ JCSS 45(2), 1992, pp. 204–232. \
\[3\] P. Beame, M. David, T. Pitassi and P. Woelfel. _Separating deterministic from nondeterministic NOF multiparty communication complexity._ ICALP, 2007, pp. 134–145. \
\[4\] J. Alman and L. Chen. _Efficient construction of rigid matrices using an NP oracle._ FOCS, 2019, pp. 1034–1055. \
\[5\] A. Bhangale, P. Harsha, O. Paradise and A. Tal. _Rigid matrices from rectangular PCPs or: hard claims have complex proofs._ FOCS, 2020, pp. 858–869. \
\[6\] L. Chen, X. Lyu and R. R. Williams. _Almost-everywhere circuit lower bounds from non-trivial derandomization._ FOCS, 2020, pp. 1–12. \
\[7\] O. Korten. _The hardest explicit construction._ FOCS, 2021, pp. 433–444. \
\[8\] Y. Chen, S. Hirahara and H. Ren. _Symmetric exponential time requires near-maximum circuit size._ STOC, 2024, pp. 1990–1999. \
\[9\] Z. Li. _Symmetric exponential time requires near-maximum circuit size: simpler, truly uniform._ STOC, 2024, pp. 2000–2007. \
\[10\] `anthropics/crypto-notes` `000157-rigid-matrices-np-oracle` (`framework.tex` Prop. `counting`, Lemma `universal(a)` & `integers.tex` Lemma `slp`, Lemma `verifier2`). _Rigid Matrices with an NP Oracle._ 2025–2026. \
\[11\] V. Vassilevska Williams, Y. Xu, Z. Xu and R. Zhou. _New bounds for matrix multiplication: from alpha to omega._ SODA, 2024, pp. 3792–3835. \
\[12\] A. Lincoln, V. Vassilevska Williams and R. Williams. _Tight hardness for shortest cycles and paths in sparse graphs._ SODA, 2018, pp. 1236–1252. \
\[13\] Z. Huang, Z. Li and J. Zhong. _Range avoidance and explicit constructions (conditional characterizations)._ ITCS, 2026 (LIPIcs). \
\[14\] `anthropics/crypto-notes` `000158-range-avoidance-ma-oracle`. _Range Avoidance with an MA Oracle._ 2025–2026. \
\[15\] `anthropics/crypto-notes` `000161-shallow-functions-sums-of-products`. _Shallow Functions as Sums of Products._ 2025–2026. \
\[16\] R. Pass. _Corollary 4.4 (fixed-size rational bilinear matrix-multiplication identities for every exponent $> 9\/4$)._ `arXiv:2610.28627`, 2026.
