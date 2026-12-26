#let author = "Daniel Berlin"
#let title = "Gamma-Balanced Partition-Rank Rigidity in FP^NP and E^NP: Exponential Lower Bounds for Arbitrary-Order ROABP Sums and Arbitrary-Topology Tree-Tensor Networks"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.80in), numbering: "1")
#set text(size: 10.3pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.53em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.8pt)
#show heading.where(level: 2): set text(size: 10.8pt)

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
#let calM = $cal(M)$
#let FP = math.sans("FP")
#let FNP = math.sans("FNP")
#let FS2P = $sans("FS")_2 sans("P")$
#let NP = math.sans("NP")
#let Pclass = math.sans("P")
#let Eclass = math.sans("E")
#let DTIME = math.sans("DTIME")
#let NOF = math.sans("NOF")
#let NAND = math.upright("NAND")
#let ETR = math.sans("ETR")
#let HN = math.sans("HN")
#let ROABP = math.upright("ROABP")
#let MPS = math.upright("MPS")
#let TTN = math.upright("TTN")
#let poly = math.op("poly")
#let polylog = math.op("polylog")
#let supp = math.op("supp")
#let charop = math.op("char")
#let tr = math.op("tr")
#let val = math.op("val")
#let ctl = math.op("ctl")
#let diam = math.op("diam")
#let EE = $bb(E)$
#let PP = $bb(P)$
#let langle = $chevron.l$
#let rangle = $chevron.r$

#align(center)[
  #text(size: 14.8pt, weight: "bold", hyphenate: false)[
    $gamma$-Balanced Partition-Rank Rigidity in $FP^NP$ and $Eclass^NP$: \
    Exponential Lower Bounds for Arbitrary-Order $ROABP$ Sums and \
    Arbitrary-Topology Tree-Tensor Networks
  ]

  #v(0.35em)
  #author \
  26 December 2026
]

#v(0.45em)

*Abstract.* For any fixed finite field $Fq$ ($charop(Fq) = p$) and any fixed balance parameter $gamma in (1\/4, 1\/2]$, let $calM_gamma (R)$ denote the class of functions $L : {0, 1}^n -> Fq$ admitting a *variable-partition* rank-$R$ representation $L(x_1, dots, x_n) = sum_(r=1)^R u_r (x_(S_r)) v_r (x_(overline(S)_r))$ where *each* summand $r in [R]$ chooses its own arbitrary $gamma$-balanced bipartition $(S_r, overline(S)_r)$ of $[n]$ with $|S_r| in [floor(gamma n), ceil((1 - gamma) n)]$. Unlike fixed-cut matrix rank or fixed-partition 3-party $NOF$ rank, $calM_gamma (R)$ is non-flattenable even at $R = 2$ (containing functions with exponential matrix rank across every balanced cut simultaneously) and encompasses both sums of Read-Once Oblivious Algebraic Branching Programs ($ROABP$s) in arbitrary different variable orders ($gamma = 1\/2$) and sums of arbitrary-topology binary/cubic Tree-Tensor Networks ($TTN$s, $gamma = 1\/3$). We prove an exact hypercube classification (Lemma 1): a subset $S subset.eq {0, 1}^4$ contains neither an antipodal covering pair nor a *distinct* covering triple if and only if $S$ lies in one of $24$ maximal families ($8$ half-cubes and $16$ radius-$1$ Hamming balls). From this we derive a quantitative heavy-atom guarantee sharp at $gamma^* = 1\/4$ (Lemma 2), yielding a uniform plain Boolean $NAND$ circuit (Lemma 3) that evaluates exact 4-way entrywise sums of $calM_gamma (R)$ functions in time $tilde(O)(R^4 N^(1 - delta(gamma)))$ where $N = 2^n$ and $delta(gamma) = (3 - omega_0)(4 gamma - 1)\/34 > 0$. Embedding this 4-way sum circuit into the repaired plain-$NAND$ self-verifying compression engine of `000157`—with single-bit-flip Beneš closure, compressed integer-SLP carry verification, dyadic subcube packing, and odd-$p$ binary digit descent—we construct in $FP^NP$ (on input $1^N$) and $Eclass^NP$ (for *every* sufficiently large $n in NN$) a *single common Boolean tensor* $f_n : {0, 1}^n -> {0, 1}$ that simultaneously admits no $(R, s(R))$ $gamma$-balanced decomposition with $s(R) = floor(N \/ (R dot n^(c_0 + 2)))$ for *every* $1 <= R <= 2^(alpha n)$, for any fixed rational $alpha < delta(gamma)\/4 = (3 - omega_0)(4 gamma - 1)\/136$. Via Pass Corollary 4.4 (`arXiv:2610.28627`, giving fixed rational bilinear matrix-multiplication identities for every exponent $> 9\/4$), this yields every rational $alpha < 3\/544$ for arbitrary-order $ROABP$\/$MPS$ sums ($gamma = 1\/2$) and every rational $alpha < 1\/544$ for arbitrary-topology binary/cubic $TTN$ sums ($gamma = 1\/3$), shattering Raz's $2^(Omega(sqrt(n)))$ random-partition barrier while adding simultaneous rigidity. We also report a partial Lean 4.36 formalization (`PartitionRankRigidityFpnp.lean`, 18 verified theorems, zero warnings, zero `sorry`, zero `native_decide`), including a full machine-checked algebraic proof of Lemma 1 (`covering_classification_iff`) and Lemma 2's quantitative contradiction inequalities.

= Introduction and main results

A central challenge in algebraic complexity, communication complexity, and quantum many-body tensor networks is proving exponential lower bounds against *multi-partition* low-rank models—functions expressed as a sum of low-rank terms in which *each* term is allowed to choose its own balanced bipartition of the $n$ input variables. Prominent examples include sums of Read-Once Oblivious Algebraic Branching Programs ($ROABP$s) in arbitrary different variable orders \[1, 2\], sums of Matrix Product States ($MPS$) along arbitrary 1D orderings, and sums of Tree-Tensor Networks ($TTN$s) of arbitrary tree topologies.

Classical rank methods fix a single matricization (bipartition) of the $2^n$ tensor entries; yet even a sum of *two* rank-$1$ functions over transverse bipartitions can have near-maximum matrix rank across every balanced cut simultaneously. Random-partition and multilinear-formula methods originating with Raz \[3, 4\] overcome fixed cuts for multilinear formulas and arbitrary-order $ROABP$s, but stall at the $2^(Omega(sqrt(n)))$ (or $n^(Omega(log n))$) barrier and do not yield *rigidity* (resistance to simultaneous sparse entry corruptions). Meanwhile, recent $FP^NP$ rigidity constructions for 2D matrices (`000157` \[5\], building on \[6, 7, 8\]) and fixed-partition 3-party $NOF$ tensors (`nof3-rigidity-fpnp` \[9\]) rely on a *single* fixed partition of $[n]$ shared by all rank-$1$ summands.

In this paper, we shatter the $2^(Omega(sqrt(n)))$ random-partition barrier and establish *simultaneous exponential rigidity* in $FP^NP$ and $Eclass^NP$ for the full variable-partition class $calM_gamma (R)$ across the entire regime $gamma in (1\/4, 1\/2]$.

== $gamma$-Balanced partition-rank decompositions and non-flattenability

Fix a finite field $Fq$ of characteristic $p$ ($q = p^kappa$, $p$ prime, $kappa >= 1$) and a fixed balance parameter $gamma in (1\/4, 1\/2]$. For $n in NN$, set $N := 2^n$.

*Definition 1 ($calM_gamma (R)$ and $(R, s)$ $gamma$-balanced decomposition).* Let $calM_gamma (R)$ denote the set of functions $L : {0, 1}^n -> Fq$ admitting a representation
$ L(x_1, dots, x_n) = sum_(r=1)^R u_r (x_(S_r)) dot v_r (x_(overline(S)_r)), quad |S_r| in [floor(gamma n), ceil((1 - gamma) n)], $
where each term $r in [R]$ chooses its own arbitrary subset $S_r subset.eq [n]$ (with $overline(S)_r := [n] without S_r$) and arbitrary factor functions $u_r : {0, 1}^(|S_r|) -> Fq$, $v_r : {0, 1}^(|overline(S)_r|) -> Fq$. (The floor/ceiling interval handles odd $n$ at $gamma = 1\/2$ cleanly, giving $|S_r|, |overline(S)_r| in {floor(n\/2), ceil(n\/2)}$.) A function $f : {0, 1}^n -> Fq$ admits an *$(R, s)$ $gamma$-balanced partition-rank decomposition* over $Fq$ if $f = S + L$ for some sparse tensor $S : {0, 1}^n -> Fq$ with $|supp(S)| <= s$ and some $L in calM_gamma (R)$.

*Non-flattenability even at $R = 2$, and independence from fixed-partition 3-party $NOF$.*
- *Non-flattenability:* Take two transverse balanced bipartitions $(S_1, overline(S)_1)$ and $(S_2, overline(S)_2)$ (for instance, $S_1 = {1, dots, floor(n\/2)}$ and $S_2 = {i in [n] : i "even"}$). A single term $u_2 (x_(S_2)) v_2 (x_(overline(S)_2))$ can have matrix rank $2^(floor(n\/2))$ across the cut $(S_1, overline(S)_1)$ (by choosing $u_2, v_2$ to be equality predicates across the two halves of $S_1$ and $overline(S)_1$). Consequently, even $calM_(1\/2)(2)$ contains functions having exponential matrix rank across *every* balanced bipartition $(A, overline(A))$ simultaneously (and rank $>= 2^(floor(n\/2)) - 1$ on transverse cuts). No fixed matricization can witness non-membership in $calM_gamma (R)$.
- *Not subsumed by fixed-partition 3-party $NOF$:* In 3-party $NOF$ \[9\], all $R$ summands share one fixed 3-partition of $[n]$, whereas each summand of $calM_gamma (R)$ freely selects any of the $binom(n, floor(gamma n)) = 2^(Theta(n))$ balanced bipartitions. Conversely, our rigidity theorem rules out approximations with weak (absolute-count) error $<= s(R) = floor(N \/ (R n^(c_0 + 2)))$: at $R = 2^(alpha n)$, the absolute error count $s(R) = 2^((1 - alpha) n - O(log n))$ is exponentially large, while the fractional error $s(R)\/N$ is exponentially small.

== Main theorem and corollaries

For any rational exponent bound $omega_0 in [2, 3)$ achievable by a fixed-base rational bilinear matrix-multiplication identity over $QQ$ and any $gamma in (1\/4, 1\/2]$, define the 4-way sum saving exponent
$ delta(gamma) := (3 - omega_0)(4 gamma - 1) / 34 > 0. $

*Theorem 1 (Master $calM_gamma (R)$ Rigidity Theorem in $FP^NP$ and $Eclass^NP$).* _Fix a finite field $Fq$ ($charop(Fq) = p$, $q = p^kappa$), a rational balance parameter $gamma in (1\/4, 1\/2]$, a rational exponent bound $omega_0 in [2, 3)$ achievable by a fixed-base rational bilinear matrix-multiplication identity over $QQ$, and any fixed rational $alpha in (0, delta(gamma)\/4)$ (i.e., $alpha < (3 - omega_0)(4 gamma - 1)\/136$). There exist a constant $c_0 > 0$ and a deterministic $poly(2^n)$-time algorithm with an $NP$ oracle that, for *every* sufficiently large $n in NN$, on input $1^(2^n)$ outputs a *single common Boolean tensor* $f_n : {0, 1}^n -> {0, 1}$ that simultaneously admits *no* $(R, s(R))$ $gamma$-balanced partition-rank decomposition over $Fq$ with_
$ s(R) := floor(2^n / (R dot n^(c_0 + 2))) $
_for *every* integer $1 <= R <= 2^(alpha n)$. Consequently, $L := {x in {0, 1}^* : f_(|x|) (x) = 1}$ is a language in $Eclass^NP$ achieving this simultaneous $calM_gamma (R)$ rigidity._

Specializing Theorem 1 to $gamma = 1\/2$ and $gamma = 1\/3$ yields immediate exponential rigidity lower bounds for two flagship algebraic and tensor-network models (proved in Section 4.4):

*Corollary 1.1 (Arbitrary-order $ROABP$ and $MPS$ sums, $gamma = 1\/2$).* _Fix $Fq$, $omega_0$, and any fixed rational $alpha < (3 - omega_0)\/136$. For every sufficiently large $n in NN$, the single common Boolean tensor $f_n : {0, 1}^n -> {0, 1}$ of Theorem 1 (computable in $FP^NP$ on $1^(2^n)$, with language $L in Eclass^NP$) cannot be approximated with at most $s(K W) = floor(2^n \/ (K W dot n^(c_0 + 2)))$ errors by any sum of $K$ Read-Once Oblivious $Fq$-ABPs (or open-boundary Matrix Product States) of width (bond dimension) $W$ in *arbitrary, possibly distinct* variable orders $pi_1, dots, pi_K in S_n$, for all integers $K, W >= 1$ with $K W <= 2^(alpha n)$. Via Pass Corollary 4.4 \[10\] ($omega_0 > 9\/4$), *every fixed rational $alpha < 3\/544 approx 0.00551$* is attainable._

*Corollary 1.2 (Arbitrary-topology Tree-Tensor Network sums, $gamma = 1\/3$).* _Fix $Fq$, $omega_0$, and any fixed rational $alpha < (3 - omega_0)\/408$. For every sufficiently large $n in NN$, the single common Boolean tensor $f_n : {0, 1}^n -> {0, 1}$ of Theorem 1 (in $FP^NP$ / $Eclass^NP$) cannot be approximated with at most $s(K D) = floor(2^n \/ (K D dot n^(c_0 + 2)))$ errors by any sum of $K$ arbitrary-topology (binary/cubic) $Fq$-Tree-Tensor Networks of bond dimension $D$ for all integers $K, D >= 1$ with $K D <= 2^(alpha n)$. Via Pass Corollary 4.4 \[10\] ($omega_0 > 9\/4$), *every fixed rational $alpha < 1\/544 approx 0.00184$* is attainable._

#block(breakable: false)[
#align(center)[
#set text(size: 8.9pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.2pt,
  [*Rational bilinear MM source*], [*Exponent $omega_0$*], [*$gamma = 1\/2$ ($ROABP$\/$MPS$ sums)*], [*$gamma = 1\/3$ (binary/cubic $TTN$ sums)*],
  [Pass Cor. 4.4 (`arXiv:2610.28627`) \[10\]], [any $> 9\/4$], [*every $alpha < 3\/544 approx 0.00551$*], [*every $alpha < 1\/544 approx 0.00184$*],
  [Williams–Xu–Xu–Zhou \[11\]], [$2.371552$], [*$alpha > 0.00462$*], [*$alpha > 0.00154$*],
  [Strassen alone], [$2.8074$], [*$alpha > 0.00141$*], [*$alpha > 0.00047$*],
  [Conjectural ($omega = 2$)], [any $> 2$], [$-> 1\/136 approx 0.00735$], [$-> 1\/408 approx 0.00245$],
)
#v(0.15em)
#text(size: 8.6pt)[*Table 1:* Concrete exponential rank rates $R = 2^(alpha n)$ (with simultaneous weak-error rigidity $s(R) = floor(2^n \/ (R n^(c_0 + 2)))$) in $FP^NP$ and $Eclass^NP$.]
]
]

= Hypercube covering classification and heavy-atom guarantee

To evaluate a 4-way entrywise sum $sum_(x in {0, 1}^n) product_(ell=1)^4 u_ell (x_(S_ell)) v_ell (x_(overline(S)_ell))$ faster than $2^n$ when the four bipartitions $(S_1, overline(S)_1), dots, (S_4, overline(S)_4)$ are arbitrary and unrelated, we examine the $16$ Venn atoms of $(S_1, S_2, S_3, S_4)$ indexed by vertices $w in {0, 1}^4$.

*Definition 2 (Covering pair and distinct covering triple).* Let $S subset.eq {0, 1}^4$.
- $S$ contains a *covering pair* if there exist $w_A, w_B in S$ with $w_B = overline(w_A)$ (an antipodal pair, $d_H (w_A, w_B) = 4$).
- $S$ contains a *distinct covering triple* if there exist three *distinct* vertices $w_A, w_B, w_C in S$ such that ${(w_A)_ell, (w_B)_ell, (w_C)_ell} = {0, 1}$ for every coordinate $ell in {1, 2, 3, 4}$.

*Lemma 1 (Exact classification of non-covering subsets of ${0, 1}^4$; Lean: `covering_classification_iff`).* _A subset $S subset.eq {0, 1}^4$ contains *neither* a covering pair *nor* a distinct covering triple *if and only if* $S$ is contained in one of the $24$ maximal families: the $8$ half-cubes $H_(ell, b) := {w in {0, 1}^4 : w_ell = b}$ ($ell in [4]$, $b in {0, 1}$) or the $16$ radius-$1$ Hamming balls $B_1 (v) := {w in {0, 1}^4 : d_H (w, v) <= 1}$ ($v in {0, 1}^4$)._

*Proof.* _($arrow.l.double$)_ If $S subset.eq H_(ell, b)$, then no subset of $S$ covers both $0$ and $1$ in coordinate $ell$. If $S subset.eq B_1 (v)$, bit-flipping by $v$ maps $S$ into $B_1 (0000)$, where every vertex has Hamming weight $|w| <= 1$; hence any two or three vertices of $S$ have total Hamming weight at most $3$ and cannot place a $1$ in all four coordinates.

_($arrow.r.double$)_ Suppose $S subset.eq {0, 1}^4$ has neither a covering pair nor a distinct covering triple, and is not contained in any half-cube $H_(ell, b)$. Since $S$ has no antipodal pair, $diam(S) <= 3$. If $diam(S) <= 1$, then $S subset.eq B_1 (u)$ for any $u in S$ (or $S = emptyset subset.eq B_1 (0000)$).
- _Case $diam(S) = 3$:_ By cube symmetry, assume $0000, 1110 in S$. Since $S subset.eq.not H_(4, 0)$, there exists $w in S$ with $w_4 = 1$. Then $w in.not {0000, 1110}$, so ${0000, 1110, w}$ is a distinct covering triple (coordinates $1, 2, 3$ are covered by $0000, 1110$ and coordinate $4$ by $0000, w$), a contradiction.
- _Case $diam(S) = 2$:_ By cube symmetry, assume $0000, 1100 in S$. Since $S subset.eq.not H_(3, 0)$, pick $w in S$ with $w_3 = 1$. The constraints $d_H (w, 0000) <= 2$ and $d_H (w, 1100) <= 2$ read $w_1 + w_2 + 1 + w_4 <= 2$ and $(1 - w_1) + (1 - w_2) + 1 + w_4 <= 2$, forcing $1 + w_4 <= w_1 + w_2 <= 1 - w_4$, so $w_4 = 0$ and $w in {1010, 0110}$. Symmetrically, since $S subset.eq.not H_(4, 0)$, there exists $w' in S$ with $w' in {1001, 0101}$. Because $d_H (w, w') <= 2$, $w$ and $w'$ cannot be antipodal, so either ${1010, 1001} subset.eq S$ or ${0110, 0101} subset.eq S$. In the first subcase, every $z in S$ satisfies $d_H (z, u) <= 2$ for $u in {0000, 1100, 1010, 1001}$:
  $ z_1 + z_2 + z_3 + z_4 <= 2, quad z_3 + z_4 <= z_1 + z_2, quad z_2 + z_4 <= z_1 + z_3, quad z_2 + z_3 <= z_1 + z_4. $
  Summing the last three inequalities gives $z_2 + z_3 + z_4 <= 3 z_1$; hence $z_1 = 0 => z = 0000 in B_1 (1000)$, while $z_1 = 1 => z_2 + z_3 + z_4 <= 1 => z in B_1 (1000)$, so $S subset.eq B_1 (1000)$. By symmetry, the second subcase yields $S subset.eq B_1 (0100)$. #h(1fr) $square$

*Lemma 2 (Quantitative heavy-atom guarantee, sharp at $gamma^* = 1\/4$).* _Fix $gamma in (1\/4, 1\/2]$ and set $epsilon := (4 gamma - 1)\/34 > 0$. For every integer $n > 136 \/ (4 gamma - 1)$ and any four $gamma$-balanced bipartitions $(S_1, overline(S)_1), dots, (S_4, overline(S)_4)$ of $[n]$ (i.e., $|S_ell| in [floor(gamma n), ceil((1 - gamma) n)]$), partition $[n]$ into the $16$ Venn atoms $V_w := {i in [n] : (bold(1)[i in S_ell])_(ell=1)^4 = w}$ ($w in {0, 1}^4$) and let $S_epsilon := {w in {0, 1}^4 : |V_w|\/n >= epsilon}$. Then $S_epsilon$ contains *either* a covering pair ${w_A, w_B}$ ($w_B = overline(w_A)$) *or* a distinct covering triple ${w_A, w_B, w_C}$._

*Proof.* Set $p(w) := |V_w|\/n$ (so $sum_w p(w) = 1$) and $q_ell := |S_ell|\/n$. Since $|S_ell| in [floor(gamma n), ceil((1 - gamma) n)]$, both $q_ell$ and $1 - q_ell$ are at least $floor(gamma n)\/n > gamma - 1\/n$. Because $n > 136 \/ (4 gamma - 1)$, we have $4\/n < (4 gamma - 1)\/34 = epsilon$, whence both strict inequalities
$ 1 + 33 epsilon = 4 gamma - epsilon < 4(gamma - 1 / n) quad "and" quad 8 epsilon = (32(4 gamma - 1)) / 136 < gamma - 1 / n $
hold simultaneously (the second follows from $(gamma - 1\/n) - 8 epsilon > gamma - 33(4 gamma - 1)\/136 = (4 gamma + 33)\/136 > 0$). By Lemma 1, if $S_epsilon$ contains neither a covering pair nor a distinct covering triple, then one of two contradictions arises:
1. _Half-cube contradiction ($S_epsilon subset.eq H_(ell, b)$):_ Every $w$ with $w_ell != b$ lies outside $S_epsilon$ and therefore satisfies $p(w) < epsilon$. Since there are $8$ such vertices,
   $ min(q_ell, 1 - q_ell) <= sum_(w in.not S_epsilon, space w_ell != b) p(w) < 8 epsilon < gamma - 1 / n < floor(gamma n) / n, $
   contradicting $gamma$-balance.
2. _Hamming-ball contradiction ($S_epsilon subset.eq B_1 (v)$):_ Flipping coordinates by $v$ (replacing $S_ell$ by $overline(S)_ell$ whenever $v_ell = 1$) preserves $min(q'_ell, 1 - q'_ell) > gamma - 1\/n$ and maps $S_epsilon$ into $B_1 (0000)$. Since $|B_1 (0000)| = 5$, there are $11$ vertices outside $B_1 (0000)$, each with $p(w) < epsilon$, so $PP_(w tilde p)[w in.not B_1 (0000)] < 11 epsilon$. Computing the expected Hamming weight $EE_(w tilde p)[abs(w)] = sum_(ell=1)^4 q'_ell$ yields
   $ 4(gamma - 1 / n) < EE[abs(w)] <= 1 dot PP[w in B_1 (0000)] + 4 dot PP[w in.not B_1 (0000)] = 1 + 3 PP[w in.not B_1 (0000)] < 1 + 33 epsilon < 4(gamma - 1 / n), $
   a contradiction. #h(1fr) $square$

*Sharpness at $gamma^* = 1\/4$.* The threshold $gamma^* = 1\/4$ in Lemma 2 is exact: at $gamma = 1\/4$ ($4 divides n$), placing weight $1\/4$ on each of the four weight-$1$ vertices $e_1, e_2, e_3, e_4 in B_1 (0000)$ gives $S_ell = V_(e_ell)$ of size $n\/4$ and $overline(S)_ell = union.sq_(j != ell) V_(e_j)$ of size $3n\/4$. Then $u_ell (x_(S_ell)) v_ell (x_(overline(S)_ell))$ can depend arbitrarily on the 3-block tuple $x_(overline(S)_ell)$, so the 4-way sum literally encodes weighted $K_4^((3))$ counting (4-party $NOF$) on four blocks of size $n\/4$—blocked by the 4-Hyperclique Hypothesis \[12\].

= Deterministic plain-$NAND$ circuits for exact 4-way sum queries

Fix a prime $p$ and rational $gamma in (1\/4, 1\/2]$, with $epsilon = (4 gamma - 1)\/34$ and $m_"blk" := floor(epsilon n)$.

*Definition 3 ($(R', s)$ $gamma$-balanced descriptions and 4-way sum queries).* An *$(R', s)$ $gamma$-balanced description* is a tuple $phi = (S, {(S_r, u_r, v_r)}_(r=1)^(R'))$, where $S$ is a list of at most $s$ coordinate-value pairs in ${0, 1}^n times [0, p)$ with distinct coordinates, each $S_r in {0, 1}^n$ is the indicator string of a $gamma$-balanced subset ($|S_r| in [floor(gamma n), ceil((1 - gamma) n)]$), and $u_r : {0, 1}^(|S_r|) -> [0, p)$, $v_r : {0, 1}^(|overline(S)_r|) -> [0, p)$ are integer factor tables (padded to fixed length $2^(ceil((1 - gamma) n))$). It represents the integer tensor
$ val(phi)(x) := S(x) + sum_(r=1)^(R') u_r (x_(S_r)) dot v_r (x_(overline(S)_r)) in [0, xi_0], $
where $xi_0 := p + R' p^2$ (so $xi_0 <= N$ whenever $R' <= (N - p)\/p^2$). A description uses $O((R' N^(1 - gamma) + s n) log p)$ bits. A *4-way sum query* takes four descriptions $(phi_1, phi_2, phi_3, phi_4)$ and returns the exact integer
$ Sigma(phi_1, phi_2, phi_3, phi_4) := sum_(x in {0, 1}^n) val(phi_1)(x) val(phi_2)(x) val(phi_3)(x) val(phi_4)(x) in ZZ. $

*Lemma 3 (Uniform plain-$NAND$ 4-way sum circuit).* _Fix a prime $p$, $gamma in (1\/4, 1\/2]$, $omega_0 in [2, 3)$, and any $delta' > 0$ such that a fixed-base rational bilinear matrix-multiplication identity over $QQ$ (with common denominator $D_0 = O(1)$) achieves exponent $<= omega_0 + delta'$. For all integers $n > max(136 \/ (4 gamma - 1), log_2 (D_0 \/ p^(12)))$ and all integers $1 <= R' <= (N - p)\/p^2$ and $0 <= s <= N$, the exact integer 4-way sum $Sigma(phi_1, phi_2, phi_3, phi_4)$ of four valid $(R', s)$ $gamma$-balanced descriptions is computed by a $poly(N)$-time constructible plain Boolean $NAND$ circuit of size_
$ O((R')^4 dot N^(1 - delta(gamma) + delta' epsilon) dot poly(n) + R' (s + N^(1 - gamma)) dot poly(n)), $
_where $delta(gamma) = (3 - omega_0)(4 gamma - 1)\/34 > 0$._

*Proof.* Expanding $product_(ell=1)^4 (S_ell + L_ell)$ gives $1$ pure-$L$ term and $15$ sparse/cross terms.

_Part 1: The pure-$L$ term (two distinct cases, zero repeated blocks)._ Expanding over $bold(r) = (r_1, r_2, r_3, r_4) in [R']^4$ reduces the pure-$L$ sum to $(R')^4$ atomic 4-tuples, each of the form
$ Sigma_bold(r) := sum_(x in {0, 1}^n) product_(ell=1)^4 u_(ell, r_ell) (x_(S_ell)) dot v_(ell, r_ell) (x_(overline(S)_ell)), $
where $S_ell := S_(ell, r_ell)$ is read from the input descriptions. For each fixed $bold(r)$, the circuit computes the sizes $|V_w|$ of the $16$ Venn atoms in $O(n log n)$ gates and checks all $binom(16, 2) + binom(16, 3) = O(1)$ pairs and triples to select the lexicographically first heavy covering pair (Case 1) or heavy distinct covering triple (Case 2) in $S_epsilon$, guaranteed to exist by Lemma 2. Every chosen atom has size $>= ceil(epsilon n) >= m_"blk" = floor(epsilon n)$.

To re-index any factor table $f(x_U)$ ($U subset.eq W subset.eq [n]$, $|W| = n - m_"blk"$) into canonical bit order on $W$, the circuit dynamically pads $f$ along the $|W without U|$ dummy coordinates via $n - m_"blk"$ conditional table-doubling layers (expanding from $|U|$ to $n - m_"blk"$ active address bits) and routes it through an oblivious $(n - m_"blk")$-bit index permutation network (a Beneš or insertion-swap network on the $n - m_"blk"$ address bit positions, whose control bits are computed from the indicator strings of $U$ and $W$ in $O(n^2)$ gates; each bit-swap layer permutes pairs of table entries whose addresses differ in bit positions $(k, k + 1)$, a fixed wiring matching of $O(2^(n - m_"blk") log p)$ gates). Thus routing each factor costs $O(n^2 dot 2^(n - m_"blk") log p) = tilde(O)(N^(1 - epsilon))$ plain-$NAND$ gates. Both Case 1 and Case 2 below are evaluated in parallel and combined by a single MUX controlled by the Case 1/Case 2 selection bit.

- *Case 1 (Antipodal heavy pair ${w_A, w_B}$, $w_B = overline(w_A)$):* Pick disjoint blocks $A subset.eq V_(w_A)$ and $B subset.eq V_(w_B)$ of size $m_"blk"$, and set $T := [n] without (A union.sq B)$ of size $n - 2 m_"blk"$. Since $(w_A)_ell != (w_B)_ell$ for every $ell in [4]$, each of $S_ell$ and $overline(S)_ell$ misses one of $A, B$ and hence lies inside either $T union.sq A$ or $T union.sq B$. Route each of the $8$ factors to $(T, A)$ or $(T, B)$ in $tilde(O)(N^(1 - epsilon))$ gates, multiply the routed factors pointwise into $U(x_T, x_A)$ and $V(x_T, x_B)$ (with entries in $[0, p^8)$), and contract directly over $x_T$:
  $ Sigma_bold(r) = sum_(x_T in {0, 1}^(n - 2 m_"blk")) (sum_(x_A in {0, 1}^(m_"blk")) U(x_T, x_A)) dot (sum_(x_B in {0, 1}^(m_"blk")) V(x_T, x_B)). $
  This uses $O(n^2 dot 2^(n - m_"blk") poly(n)) = tilde(O)(N^(1 - epsilon))$ plain-$NAND$ gates—*requiring no matrix multiplication at all*, and strictly faster than Case 2 since $delta(gamma) = (3 - omega_0) epsilon <= epsilon$.

- *Case 2 (Distinct covering triple ${w_A, w_B, w_C}$):* Because $w_A, w_B, w_C$ are *distinct*, choosing the first $m_"blk"$ indices of $V_(w_A), V_(w_B), V_(w_C)$ gives *three pairwise disjoint* blocks $A, B, C subset.eq [n]$ of size $m_"blk"$ and a remainder $T := [n] without (A union.sq B union.sq C)$ of size $n - 3 m_"blk"$. Because ${(w_A)_ell, (w_B)_ell, (w_C)_ell} = {0, 1}$ for every $ell in [4]$, each of $S_ell$ and $overline(S)_ell$ is disjoint from at least one of $A, B, C$, and hence lies in one of $T union.sq B union.sq C$, $T union.sq A union.sq C$, or $T union.sq A union.sq B$. Route each of the $8$ factors to its containing $(n - m_"blk")$-bit bucket in $tilde(O)(N^(1 - epsilon))$ gates and multiply the factors within each bucket pointwise to form tables $P(x_T, x_B, x_C)$, $Q(x_T, x_A, x_C)$, and $R(x_T, x_A, x_B)$.

  Set $M := 2^(m_"blk")$. For each $x_T in {0, 1}^(n - 3 m_"blk")$, form the $M times M$ matrices $P_(x_T) [x_B, x_C] := P(x_T, x_B, x_C)$, $Q_(x_T) [x_C, x_A] := Q(x_T, x_A, x_C)$, and $R_(x_T) [x_A, x_B] := R(x_T, x_A, x_B)$. Then
  $ Sigma_bold(r) = sum_(x_T in {0, 1}^(n - 3 m_"blk")) tr(P_(x_T) Q_(x_T) R_(x_T)). $
  Each term in $tr(P_(x_T) Q_(x_T) R_(x_T))$ equals $product_(ell=1)^4 u_(ell, r_ell) v_(ell, r_ell) in [0, p^8)$, so each trace lies in $[0, M^3 p^8) subset.eq [0, 2^n p^(12))$. Let $D_0 = O(1)$ be the common denominator of the rational coefficients of the fixed-base bilinear matrix-multiplication identity. In deterministic $poly(N)$ time (via Sieve of Eratosthenes), select a prime $P in (2^n p^(12), 2 dot 2^n p^(12))$ with $P divides.not D_0$ (guaranteed by Bertrand's postulate since $2^n p^(12) > D_0$). Reducing the bilinear recursion modulo $P$ computes each $tr(P_(x_T) Q_(x_T) R_(x_T)) in [0, P)$ exactly in $O(M^(omega_0 + delta') poly(n))$ plain-$NAND$ gates; summing the $2^(n - 3 m_"blk")$ recovered traces *as exact integers* costs
  $ O(2^(n - 3 m_"blk") dot 2^((omega_0 + delta') m_"blk") poly(n)) = O(N^(1 - (3 - omega_0 - delta') epsilon) poly(n)) = O(N^(1 - delta(gamma) + delta' epsilon) poly(n)) $
  plain-$NAND$ gates. Summing the $(R')^4$ individually recovered integer values $Sigma_bold(r)$ as exact integers yields the pure-$L$ term in $O((R')^4 N^(1 - delta(gamma) + delta' epsilon) poly(n))$ gates.

_Part 2: The 15 sparse/cross terms via Batcher sorting._ Suppose without loss of generality that $S_1$ appears (at most $s$ entries). Align any other sparse lists $S_2, S_3, S_4$ with $supp(S_1)$ via Batcher bitonic sorting in $O(s poly(n))$ gates. To evaluate $L_ell (x)$ at all $x in supp(S_1)$, for each $r in [R']$: compact each query $x in supp(S_1)$ onto its $S_(ell, r)$-coordinates via an oblivious $O(n log^2 n)$-gate prefix-compaction network controlled by the indicator string $S_(ell, r)$ ($O(s poly(n))$ gates across all queries); sort the tagged union of the $<= 2^(ceil((1 - gamma) n)) = O(N^(1 - gamma))$ table entries of $u_(ell, r)$ and the $s$ projected queries by key $x_(S_(ell, r))$ via Batcher bitonic sort in $O((s + N^(1 - gamma)) poly(n))$ gates; propagate table values by a linear segmented-prefix pass; restore query order; and repeat for $v_(ell, r)$. Multiply the attached values at each $x in supp(S_1)$ and sum as exact $O(n)$-bit integers (valid since $xi_0 = p + R' p^2 <= N$ and $s <= N$). Total cost across all $15$ sparse/cross terms: $O(R' (s + N^(1 - gamma)) poly(n))$ plain-$NAND$ gates. #h(1fr) $square$

= Self-verifying compression engine, dyadic packing, and proof of Theorem 1

We now assemble the complete repaired self-verifying compression architecture of `000157` (`framework.tex` Lemma `universal(a)` & Prop. `counting`, paired with `integers.tex` Lemma `slp` & Lemma `verifier2`) \[5\] for $calM_gamma (R)$, incorporating all verifier repairs from \[9\].

== Universal $NAND$ system $calU$ with single-bit-flip Beneš closure and counting chain

Fix $n in NN$ ($N = 2^n$), prime $p$, rational $gamma in (1\/4, 1\/2]$, and parameters $(R', s)$. Following `framework.tex` Def. `prover`, all subroutines below belong to one deterministic $poly(N)$-time algorithm with an $NP$ oracle (the *prover*), which *decomposes* a prime-field tensor $f : {0, 1}^n -> Fp$ by prefix search with the $NP$ oracle to find an $(R', s)$ $gamma$-balanced decomposition over $Fp$, and *aborts* (halting and outputting $f$) whenever no such decomposition exists.

Let $m' := 1$ and let $m$ be a power of two (chosen in Section 4.2). An *admissible circuit* is a plain Boolean $NAND$ circuit of size at most $m N$ with one output bit and three $N$-bit inputs $(x_1, x_2, x_3) in ({0, 1}^N)^3$. A *constraint system* has variables ranging over Boolean tensors in ${0, 1}^({0, 1}^n)$—including three *input variables* and *control variables*—and constraints solely of the form
$ X = NAND(X', X'' compose pi), $
where $pi : {0, 1}^n -> {0, 1}^n$ is either the identity or a *single-bit flip* $pi(x) = x plus.o e_j$ ($j in [n]$).

*Single-bit-flip Beneš closure of $calM_gamma (R')$.* Crucially, for any single-bit flip $pi(x) = x plus.o e_j$, transforming a description $phi$ of $F = val(phi)$ into a description of $F compose pi$ *preserves every bipartition $(S_r, overline(S)_r)$*: if $j in S_r$, we simply permute the table $u_r (x_(S_r)) |-> u_r (x_(S_r) plus.o e_j)$ (leaving $v_r$ and $S_r$ untouched); if $j in overline(S)_r$, we permute $v_r (x_(overline(S)_r)) |-> v_r (x_(overline(S)_r) plus.o e_j)$; and in $S$, we flip bit $j$ of every coordinate. Plain $NAND$ circuits of size $O((R' N^(1 - gamma) + s n) poly(n))$ test validity of $phi$ (checking distinctness of $S$ by Batcher sorting and $gamma$-balance of each $S_r$) and perform this single-bit-flip closure. Moreover, (Evaluation) computes $val(phi)$ and its Boolean support $overline(F) := bold(1)[val(phi) equiv.not 0 space (mod p)]$ in $O(R' N poly(n))$ gates, and ($p$-adic Lifting) decomposes any $poly(n)$-bit integer tensor $Z in ZZ^({0, 1}^n)$ modulo $p^a$ into $a$ descriptions $F_0, dots, F_(a-1)$ with $Z equiv sum_(i < a) p^i F_i space (mod p^a)$ (or aborts).

*Lemma 4 (Universal $NAND$ system $calU$, adapting `framework.tex` Lemma `universal(a)`).* _There is a $poly(N)$-time constructible constraint system $calU$ with $K = O(m(n + log m))$ tensor variables and $O(m(n + log m))$ constraints such that from any admissible plain $NAND$ circuit $C$ one computes in $poly(N)$ time control values $Gamma_C$ so that $C$ accepts $(x_1, x_2, x_3)$ iff $calU$ has a solution with control values $Gamma_C$ and inputs $(x_1, x_2, x_3)$ (computable in $poly(N)$ time from $C$ and an accepted input)._

*Proof.* Take $3$ input variables, $1$ constant-supply control variable $calK$ (carrying $0$ at one address and $1$ elsewhere), and $3m$ gate variables for $m$ parallel $NAND$ constraints, padded to a power-of-two count $m_1 = O(m)$ of primary variables; addresses $(t, x) in [m_1] times {0, 1}^n$ have bit-length $nu_1 = log_2 m_1 + n = n + log_2 m + O(1)$. Let $sigma$ be the permutation of all $m_1 N$ addresses cycling the source and sink addresses of each wire of $C$ (linking the accepting output wire to a $1$-address of $calK$) and fixing unused addresses. Factor $sigma = sigma_1 compose dots compose sigma_(2 nu_1 - 1)$ in $poly(N)$ time into $2 nu_1 - 1 = O(n + log m)$ Beneš butterfly layers, where layer $sigma_j$ maps each address $a$ to $a$ or $a plus.o e_(i_j)$ controlled by a layer mask $Z_0$. Each partner $y_(j-1) (a plus.o e_(i_j))$ is either another variable $Y$ of $y_(j-1)$ (when $i_j$ is a block-index bit, $pi = upright("id")$) or $X compose pi$ where $pi$ flips a single coordinate bit of $x in {0, 1}^n$ (when $i_j$ is a coordinate bit). Writing $Y compose pi$ uniformly, the conditional swap is enforced by four $NAND$ constraints $Z_1 = NAND(Z_0, Z_0)$, $Z_2 = NAND(Z_0, Y compose pi)$, $Z_3 = NAND(Z_1, X)$, $X^+ = NAND(Z_2, Z_3)$, totaling $K = O(m_1 nu_1) = O(m(n + log m))$ variables and constraints. #h(1fr) $square$

*Proposition 1 (Self-verifying counting chain, `framework.tex` Prop. `counting`).* _A *verifier* is a plain $NAND$ circuit $V$ of size $<= m N \/ 2$ with a map $ctl$ taking a verification key $pi_0$ (part of a proof $pi = (pi_0, pi_1)$ of length $|pi| < N$) to control values of $calU$, rejecting or outputting $(x_1, x_2) in ({0, 1}^N)^2$, satisfying: (Soundness) $V(pi_0, pi_1) = (x_1, x_2)$ implies $calU$ has a solution with controls $ctl(pi_0)$ and first two inputs $(x_1, x_2)$; and (Completeness) given $Gamma$ (and a solution with inputs $x_1, x_2$), the prover computes $pi_0$ with $ctl(pi_0) = Gamma$ (and $pi_1$ with $V(pi_0, pi_1) = (x_1, x_2)$) or aborts. If the prover computes a verifier $V$ or aborts, then a deterministic $poly(N)$-time algorithm with an $NP$ oracle outputs a tensor $g : {0, 1}^n -> Fp$ admitting no $(R', s)$ $gamma$-balanced decomposition over $Fp$._

*Proof.* Pad $pi_0$ with zeros to $N$ bits as $overline(pi)_0$; say $pi = (pi_0, pi_1)$ *proves* $(x, i)$ if $V(pi) = (x, i)$ and $overline(pi)_0 = x$. Let $C_V$ be the admissible circuit ($|C_V| <= |V| + O(N) <= m N$) on $(x, i, pi_"pad")$ accepting iff $i = 0$ or the prefix $pi$ of $pi_"pad"$ proves $(x, i - 1)$. Compute $Gamma := Gamma_(C_V)$ via Lemma 4 and $pi_0^*$ with $ctl(pi_0^*) = Gamma$ (or abort), fix $x := overline(pi)_0^*$, and set $I^* := 2^(|pi|) <= 2^(N - 1)$. By (Soundness) and Lemma 4, provability of $i > 0$ implies provability of $i - 1$ (since $overline(pi)_0 = x = overline(pi)_0^*$ forces $pi_0 = pi_0^*$ and $ctl(pi_0) = Gamma_(C_V)$). By pigeonhole, $I^*$ is not provable; by (Completeness) on $(x, 0, 0^N)$, either the prover aborts or $0$ is provable. Binary search with the $NP$ oracle ($O(N)$ queries) finds $i^* < I^*$ such that $i^*$ is provable (with witness $pi^*$ found by prefix search) and $i^* + 1$ is not; running (Completeness) on the accepted input $(x, i^* + 1, pi^*)$ of $C_V$ must therefore abort, outputting a rigid $g : {0, 1}^n -> Fp$. #h(1fr) $square$

== Compressed integer-SLP carry verifier and verifier assembly

Consider an entrywise straight-line program (SLP) computing integer tensors $E_1, dots, E_w in ZZ^({0, 1}^n)$ from input descriptions via entrywise products $X circle.small Y$ and linear combinations of at most four terms $X compose pi$ ($pi$ identity or single-bit flip) with hardwired $poly(n)$-bit integer coefficients.

*Lemma 5 (Compressed integer-SLP carry verifier, `integers.tex` Lemma `slp`).* _Let $N <= H <= 2^(poly(n))$ and $w <= N$ such that every entry of $E_1, dots, E_w$ has absolute value $<= H$. There is a plain $NAND$ circuit (taking input descriptions and $O(w log H)$ auxiliary descriptions) of size $O((a R' N + w log^4 H dot (R' N^(1 - gamma) + s n)) poly(n))$ plus $O(w log^4 H)$ nonadaptive 4-way sum queries that either rejects or outputs the exact integers $norm(E_1)_2^2, dots, norm(E_w)_2^2$. Given valid input descriptions, the prover computes a non-rejecting witness or aborts._

*Proof.* Set $xi := 2 N H$ and let $a = O(log H) = poly(n)$ be least with $p^a > 2 N xi^4$ (so $N xi^4 < p^a \/ 2$). For each $u in {0, dots, w}$, the witness supplies descriptions of $F_(u, 0), dots, F_(u, a-1)$; set $Phi_u := sum_(i < a) p^i F_(u, i)$ and let $Y_u$ be the centered representative of $Phi_u mod p^a$ in $(-p^a \/ 2, p^a \/ 2]$. Call a tensor *small* if its entries have absolute value $<= xi$. Every 4-way entrywise sum of $val(phi)$'s and small $Y_u$'s has magnitude $<= N xi^4 < p^a \/ 2$, so it is uniquely recovered *over $ZZ$* from its residue mod $p^a$ via at most $a^4$ 4-way sum queries (substituting $Phi_u$ for $Y_u$).

The circuit directly decodes $Y_0$ via (Evaluation) ($O(a R' N poly(n))$ gates) and rejects unless $Y_0$ is small. For $u = 1, dots, w$, define $T_u := Phi_u - p^a (E_u - Y_(u-1))$ and reject unless $norm(T_u)_2^2 <= xi^2$. By induction on $u$, if $Y_0$ is small and $norm(T_(u'))_2^2 <= xi^2$ for all $u' < u$, then $E_(u') = Y_(u'-1) + (Phi_(u') - Y_(u'))\/p^a$ holds over $ZZ$ for all $u' < u$. Expanding $norm(T_u)_2^2$ expresses it as a hardwired rational combination of 4-way sums whose four factors consist of $k$ factors of $Phi_(u')$, $m <= 4 - k$ factors of small $Y_(u'')$, and $4 - k - m$ input descriptions $val(phi)$. Expanding the $k$ factors of $Phi_(u')$ produces $a^k$ terms, each containing $m$ remaining factors of small $Y_(u'')$ and thus recovered as an exact integer modulo $p^a$ via $a^m$ queries (substituting $Phi_(u'')$ for each $Y_(u'')$), for a total of $a^k dot a^m = a^(k + m) <= a^4$ queries per 4-way sum. Once $norm(T_u)_2^2 <= xi^2$ is verified over $ZZ$, every entry satisfies $|T_u (x)| <= xi < p^a \/ 2$, forcing $T_u = Y_u$ over $ZZ$ (since $T_u equiv Phi_u space (mod p^a)$); hence $Y_u$ is small and $E_u = Y_(u-1) + (Phi_u - Y_u)\/p^a$ holds over $ZZ$. Finally, $O(a^2)$ further queries give each exact integer $norm(E_u)_2^2$. For completeness, the prover sets $Phi_w := 0$ and performs *backward $p$-adic lifting*: given $Phi_u$, $Psi_u := (Phi_u - Y_u)\/p^a$ has entries in $[0, N]$, and lifting $Phi_(u-1) equiv E_u - Psi_u space (mod p^a)$ (or aborting) yields $|E_u - Psi_u| <= H + N <= 2H < p^a \/ 2$, so $Y_(u-1) = E_u - Psi_u$, $T_u = Y_u$, and $norm(T_u)_2^2 <= N (2H)^2 <= xi^2$. #h(1fr) $square$

*Lemma 6 (Verifier assembly with separated moduli, `integers.tex` Lemma `verifier2`).* _Fix $p$, $gamma in (1\/4, 1\/2]$, $omega_0 in [2, 3)$, and a fixed rational $alpha_0 in (0, delta(gamma)\/4)$. Set $delta' := (delta(gamma) - 4 alpha_0)\/(2 epsilon) > 0$. There exist constants $A, D >= 1$ such that for $m = 2^(ceil(log_2 (R' n^A)))$, $c_0 = A + D + 3$, and $s = floor(N \/ (R' n^(c_0)))$, the prover computes a verifier $V$ (Proposition 1) or aborts, for every $1 <= R' <= 2^(alpha_0 n)$ and all sufficiently large $n$._

*Proof.* A proof $pi = (pi_0, pi_1)$ holds an $(R', s)$ description for each of the $K = O(m(n + log m))$ variables of $calU$ (with the descriptions of $calK$ and all Beneš layer masks $Z_0$ bound into the verification key $pi_0$, defining $ctl(pi_0)$ via their Boolean supports $overline(F) := bold(1)[val(phi) equiv.not 0 space (mod p)]$) plus the $O(w log H)$ auxiliary descriptions of Lemma 5.

_Modulus amplification (separating Boolean vs. SLP-height moduli)._ For each variable $F = val(phi)$, start the SLP with $F^(langle 0 rangle) := F^(p - 1)$ (so $F^(langle 0 rangle) equiv overline(F) space (mod p)$ by Fermat's Little Theorem) and iterate $Q(y) := 3 y^2 - 2 y^3$ for $i_0 := ceil(log_2 (n + 2))$ steps to obtain $F^* := F^(langle i_0 rangle) equiv overline(F) space (mod p^(2^(i_0)))$, where the *Boolean comparison modulus* satisfies $p^(2^(i_0)) >= 2^(n + 2) = 4 N$. Meanwhile, entries of $F^*$ have $O(3^(i_0) p log N) = poly(n)$ bits, so the SLP height is $H = 2^(poly(n))$ and Lemma 5's *SLP-height modulus* $p^a > 2 N xi^4$ has $a = O(log H) = poly(n)$, cleanly separated from $p^(2^(i_0))$. For each $NAND$ constraint $X = NAND(X', X'' compose pi)$ of $calU$, append $E := X^* - bold(1) + (X')^* circle.small ((X'')^* compose pi)$. Since the Boolean residual $overline(E)$ has entries in ${-1, 0, 1}$, we have $0 <= norm(overline(E))_2^2 <= N < 4 N <= p^(2^(i_0))$, so $overline(F)$ satisfies every constraint of $calU$ iff $norm(E)_2^2 equiv 0 space (mod p^(2^(i_0)))$ for every constraint.

_Parameter budget._ The SLP has $w = m dot poly(n)$ instructions, $O(w log H)$ descriptions, and $O(w log^4 H)$ 4-way sum queries, answered deterministically by Lemma 3; $V$ also decodes the $2$ output blocks of $calU$ via (Evaluation). Choose $A >= 1$ so directly decoding $Y_0$ ($a$ descriptions) plus the $2$ output blocks and $O(N)$ overhead uses $<= (1\/4) R' N n^A <= m N \/ 4$ gates, and choose $D >= 1$ bounding all $poly(n)$ factors in both the description count ($<= m n^D \/ (16 log p)$) and query-circuit size ($<= m [(R')^4 N^(1 - delta(gamma) + delta' epsilon) + R'(s + N^(1 - gamma))] n^D$).
1. _Verifier size $|V| <= m N \/ 2$:_ Because $4 alpha_0 + delta' epsilon = delta(gamma) - (delta(gamma) - 4 alpha_0)\/2$, Lemma 3's pure-$L$ term satisfies $(R')^4 N^(1 - delta(gamma) + delta' epsilon) <= N dot N^(-(delta(gamma) - 4 alpha_0)\/2) = o(N \/ n^D)$. For the sparse/cross terms, $m R' s n^D <= m N \/ n^(A + 3) = o(m N)$, and $R' N^(1 - gamma) <= N^(1 - (gamma - alpha_0)) = o(N \/ n^D)$ because $alpha_0 < delta(gamma)\/4 <= (4 gamma - 1)\/136 < gamma\/34 < gamma$. Hence $|V| <= m N \/ 4 + o(m N) <= m N \/ 2$.
2. _Proof length $|pi| < N$:_ Each of the $O(m n^D)$ descriptions has $O((R' N^(1 - gamma) + s n) log p)$ bits. Since $2 alpha_0 < gamma\/17 < gamma$, the low-rank bit count is $O(m R' N^(1 - gamma) n^D log p) = O((R')^2 N^(1 - gamma) n^(A + D) log p) = O(N^(1 - (gamma - 2 alpha_0)) poly(n)) = o(N)$. The sparse bit count is $O(m s n^(D + 1) log p) = O(R' n^A dot (N \/ (R' n^(c_0))) dot n^(D + 1) log p) = O(N \/ n^2) = o(N)$. Thus $|pi| = o(N) < N$. #h(1fr) $square$

Combining Proposition 1 and Lemma 6 gives the per-rank prime-field rigidity engine: for every $1 <= R' <= 2^(alpha_0 n)$ and all large $n$, a deterministic $poly(N)$-time algorithm with an $NP$ oracle outputs $g_(n, R') : {0, 1}^n -> Fp$ admitting no $(R', floor(N \/ (R' n^(c_0))))$ $gamma$-balanced decomposition over $Fp$.

== Field descent, odd-$p$ binary digit descent, and dyadic subcube packing

*Lemma 7 ($Fq -> Fp$ field descent and odd-$p$ binary digit descent).* _Let $Fq = FF_(p^kappa)$ ($kappa >= 1$) and $ell := ceil(log_2 p)$._
1. _If $f : {0, 1}^n -> Fp$ admits an $(R, s)$ $gamma$-balanced decomposition over $Fq$, then $f$ admits a $(kappa^2 R, s)$ $gamma$-balanced decomposition over $Fp$ (preserving every bipartition $S_r$)._
2. _If $g : {0, 1}^n -> Fp$ admits no $(ell kappa^2 R, ell s)$ $gamma$-balanced decomposition over $Fp$, then writing $g(x) = sum_(t=0)^(ell - 1) 2^t g_t (x)$ with Boolean digits $g_t : {0, 1}^n -> {0, 1}$, at least one digit $g_(t^*)$ admits no $(R, s)$ $gamma$-balanced decomposition over $Fq$, and an $NP$ oracle identifies $g_(t^*)$ in $ell = O(1)$ queries._

*Proof.* (1) Choose an $Fp$-basis $theta_1, dots, theta_kappa$ of $Fq$ with $theta_1 = 1$ and $Fp$-linear projection $psi : Fq -> Fp$ onto $theta_1$. Expanding $u_r = sum_(a=1)^kappa u_(r, a) theta_a$ and $v_r = sum_(b=1)^kappa v_(r, b) theta_b$ over $Fp$ and applying $psi$ gives $f = psi compose S + sum_(r, a, b) psi(theta_a theta_b) u_(r, a) (x_(S_r)) v_(r, b) (x_(overline(S)_r))$, which has rank $<= kappa^2 R$ (over the same cuts $S_r$) and $|supp(psi compose S)| <= s$. (2) If every digit $g_t$ admitted an $(R, s)$ $Fq$-decomposition, then by (1) each would admit a $(kappa^2 R, s)$ $Fp$-decomposition, and summing $sum_(t=0)^(ell - 1) 2^t g_t$ over $Fp$ would yield an $(ell kappa^2 R, ell s)$ $Fp$-decomposition of $g$, contradiction. #h(1fr) $square$

*Proof of Theorem 1 (Dyadic subcube packing for all large $n in NN$).*
Fix $Fq = FF_(p^kappa)$ ($ell = ceil(log_2 p)$), rational $gamma in (1\/4, 1\/2]$, rational $omega_0 in [2, 3)$, and fixed rational $alpha in (0, delta(gamma)\/4)$. Since $delta(gamma) = (3 - omega_0)(4 gamma - 1)\/34$ is strictly increasing and continuous in $gamma$, choose a slightly smaller fixed rational $gamma' in (1\/4, gamma)$ and a fixed rational $alpha_0 in (alpha, delta(gamma')\/4)$. Let $c_0 > 0$ be the constant of Lemma 6 for $(p, gamma', omega_0, alpha_0)$.

For any sufficiently large $n in NN$ ($N = 2^n$), set $h := ceil(log_2 (n + 1))$ and $n' := n - h$, so $2^h >= n + 1$ and $N' := 2^(n') = N \/ 2^h in (N \/ (2(n + 1)), N \/ (n + 1)]$. Use the first $h$ coordinates $x_1, dots, x_h$ as selector bits partitioning ${0, 1}^n$ into $2^h >= n + 1$ disjoint subcubes on the $n'$ free coordinates $I := {h + 1, dots, n\}$. Set $J := ceil(alpha n) <= n$. For each dyadic index $j in {0, 1, dots, J\}$, put $R'_j := ell kappa^2 dot 2^j$; since $alpha_0 > alpha$ is fixed and $h = O(log n)$, we have $R'_j <= ell kappa^2 dot 2^(alpha n + 1) <= 2^(alpha_0 n')$ for all sufficiently large $n$. Run Proposition 1 + Lemma 6 (at balance parameter $gamma'$ on $n'$ variables) for $(1^(N'), R'_j)$ to obtain $g_(n', R'_j) : {0, 1}^(n') -> Fp$ admitting no $(R'_j, floor(N' \/ (R'_j (n')^(c_0))))$ $gamma'$-balanced $Fp$-decomposition, and apply Lemma 7(2) to extract a *Boolean* digit $h_j : {0, 1}^(n') -> {0, 1}$ admitting no $(2^j, floor(N' \/ (ell^2 kappa^2 dot 2^j (n')^(c_0))))$ $gamma'$-balanced $Fq$-decomposition. Place $h_j$ in the $j$-th disjoint subcube ($0 <= j <= J$) and $0$ in all remaining subcubes, producing a single common Boolean tensor $f_n : {0, 1}^n -> {0, 1}$ in time $(J + 1) poly(N') = poly(N)$ with an $NP$ oracle.

Suppose $f_n$ admits an $(R, s(R))$ $gamma$-balanced $Fq$-decomposition for some $1 <= R <= 2^(alpha n)$ with $s(R) := floor(N \/ (R n^(c_0 + 2)))$. Let $j := ceil(log_2 R) in {0, dots, J}$ (so $R <= 2^j <= 2 R$) and restrict the global decomposition of $f_n$ to the $j$-th subcube by fixing $(x_1, dots, x_h)$. For every bipartition $(S_r, overline(S)_r)$ of $[n]$ with $|S_r|, |overline(S)_r| >= floor(gamma n)$, the restricted cut $S'_r := S_r inter I$ satisfies
$ |S'_r| >= |S_r| - h >= floor(gamma n) - ceil(log_2 (n + 1)) >= floor(gamma' n') $
(and symmetrically $|overline(S)'_r| >= floor(gamma' n')$, so $|S'_r| <= ceil((1 - gamma') n')$) for all sufficiently large $n$, because $h = O(log n) << (gamma - gamma') n$! Thus restricting to the $j$-th subcube yields a $(2^j, s(R))$ $gamma'$-balanced $Fq$-decomposition of $h_j$. Since
$ s(R) <= N / (R n^(c_0 + 2)) <= (4 (n + 1) N') / (2^j n^(c_0 + 2)) <= N' / (ell^2 kappa^2 dot 2^j (n')^(c_0)) $
for all sufficiently large $n$ (as $4 ell^2 kappa^2 (n + 1) \/ n^2 < 1$ and $n' < n$), this contradicts the hardness of $h_j$. Finally, on input $x in {0, 1}^n$, an $Eclass^NP = DTIME(2^(O(n)))^NP$ machine runs this $FP^NP$ algorithm on $1^(2^n)$ and outputs $f_n (x)$. #h(1fr) $square$

== Proofs of Corollaries 1.1 and 1.2

*Proof of Corollary 1.1 ($ROABP$\/$MPS$ sums, $gamma = 1\/2$).* Any $Fq$-$ROABP$ (or open-boundary $MPS$) of width $W$ in variable order $pi in S_n$ computes $g(x) = langle a, M_1 (x_(pi(1))) dots.c M_n (x_(pi(n))) b rangle$. Splitting the matrix product at $k = floor(n\/2)$ sets $S := {pi(1), dots, pi(k)}$ of size $floor(n\/2) in [floor(n\/2), ceil(n\/2)]$ and writes $g(x) = sum_(t=1)^W u_t (x_S) v_t (x_(overline(S))) in calM_(1\/2) (W)$. Hence a sum of $K$ such $ROABP$s in arbitrary orders lies in $calM_(1\/2) (K W)$. Apply Theorem 1 at $gamma = 1\/2$ (where $delta(1\/2)\/4 = (3 - omega_0)\/136$; Pass Cor. 4.4 gives $3\/544$). #h(1fr) $square$

*Proof of Corollary 1.2 (Tree-Tensor Network sums, $gamma = 1\/3$).* We invoke the standard *Tree Centroid Edge Lemma*: in any finite tree $T$ with $n >= 2$ leaves whose internal nodes have degree $<= 3$, there exists an edge $e^* in E(T)$ whose removal splits the leaves into $(S_(e^*), overline(S)_(e^*))$ with $|S_(e^*)| in [floor(n\/3), ceil(2n\/3)]$. Indeed, direct each edge toward the side with strictly more than $n\/2$ leaves (if an edge splits evenly into $n\/2$ and $n\/2$, it already qualifies). Since $T$ is acyclic, following directed edges reaches a sink $v^*$. Each of the $<= 3$ subtrees across edges incident to $v^*$ has at most $floor(n\/2)$ leaves, and their union contains all $n$ leaves (for $n >= 3$, $v^*$ is internal), so the largest subtree has between $ceil(n\/3) >= floor(n\/3)$ and $floor(n\/2) <= ceil(2n\/3)$ leaves. Cutting a $TTN$ of bond dimension $D$ along $e^*$ expresses its contracted tensor in $calM_(1\/3) (D)$; hence a sum of $K$ arbitrary-topology $TTN$s of bond dimension $D$ lies in $calM_(1\/3) (K D)$. Apply Theorem 1 at $gamma = 1\/3$ (where $delta(1\/3)\/4 = (3 - omega_0)\/408$; Pass Cor. 4.4 gives $1\/544$). #h(1fr) $square$

= Structural barriers and comparison with prior work

1. *The sharp $gamma^* = 1\/4$ barrier ($K_4^((3))$ / 4-Hyperclique Hypothesis):* Lemma 2 is tight at $gamma^* = 1\/4$: placing weight $1\/4$ on each of $e_1, e_2, e_3, e_4 in B_1 (0000)$ embeds 4-party $NOF$ ($K_4^((3))$ counting) into 4-way sums of $calM_(1\/4) (R)$ functions. Under the 4-Hyperclique Hypothesis \[12\], no polynomial saving over $N = 2^n$ is possible for 4-way sums at $gamma <= 1\/4$. Extending our rigidity bounds below $gamma = 1\/4$ would require a fundamentally different verification primitive that avoids 4-way sums of four independent bipartitions.
2. *Shattering Raz's $2^(Omega(sqrt(n)))$ random-partition barrier:* Classical lower bounds for multilinear formulas and arbitrary-order $ROABP$s \[1, 2, 3, 4\] select a random equipartition and apply a rank-subadditivity or partial-derivative argument, where the probability that a small formula's product gates remain unbalanced limits lower bounds to $n^(Omega(log n))$ or $2^(Omega(sqrt(n)))$ (and gives no sparse-error rigidity). By instead evaluating exact 4-way sums across arbitrary quadruples of cuts via Lemma 1's hypercube dichotomy and $M times M$ matrix multiplication, we reach truly *exponential* rank $2^(Omega(n))$ together with simultaneous weak-error rigidity $s(R) = floor(2^n \/ (R n^(c_0 + 2)))$ in $FP^NP$ and $Eclass^NP$.
3. *Comparison with fixed-partition 3-party $NOF$ (`nof3-rigidity-fpnp` \[9\]):* While \[9\] achieves a larger exponent ($alpha < 1\/16$ via Pass Cor. 4.4) for a single fixed 3-partition, $calM_gamma (R)$ allows *every* summand to choose its own arbitrary balanced cut among $2^(Theta(n))$ possibilities, strictly generalizing arbitrary-order $ROABP$\/$MPS$ sums and arbitrary-topology $TTN$ sums. As in \[9\], characteristic-$0$ fields ($QQ, RR, CC$) face an $ETR$\/$HN$ oracle barrier rather than $NP$, and upgrading weak error to constant-fraction error or $Pclass^NP$ per-entry evaluation remains open.

= Formal verification in Lean 4.36

We formalized 18 core combinatorial, algebraic, cut-preservation, and exponent-budget theorems in Lean 4.36 (`PartitionRankRigidityFpnp.lean`, `namespace PartitionRankRigidityFpnp`), compiling cleanly under `lake build --wfail` in 9.7 s with zero warnings, zero `sorry`, zero `native_decide`, and standard Lean/Mathlib axioms only (Table 2).

#block(breakable: false)[
#align(center)[
#set text(size: 8.6pt)
#set par(justify: false)
#table(
  columns: (2.05in, 3.90in, 0.48in),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4pt,
  [*Paper component*], [*Verified Lean 4.36 theorems (`PartitionRankRigidityFpnp.lean`)*], [*Count*],
  [Lemma 1 (Hypercube 24-family classification)], [`halfCube_no_cover`, `ball_no_cover`, `covering_dichotomy`, `covering_classification_iff`], [4],
  [Lemma 2 (Quantitative heavy-atom inequalities)], [`halfCube_card_compl`, `ball_card_compl`, `halfCube_marginal_contradiction`, `ball_expectation_contradiction`, `weighted_hamming_ball_bound`], [5],
  [Lemma 3 & §4.2 (Saving, Case 1 vs. 2, budget)], [`delta_gamma_pos`, `pure_L_saving`, `description_budget_fits`, `case1_faster_than_case2`], [4],
  [Corollaries 1.1–1.2 & Table 1 (Rates & $ROABP$ cut)], [`pass_gamma_half_rate`, `strassen_gamma_half_pos`, `tree_centroid_gamma_third_rate`, `roabp_cut_balance`], [4],
  [Section 4.1 (Single-bit-flip Beneš closure)], [`bit_flip_preserves_cut`], [1],
)
#v(0.15em)
#text(size: 8.5pt)[*Table 2:* Partial Lean 4.36 formalization in `PartitionRankRigidityFpnp.lean` (18 verified theorems, zero warnings, zero `sorry`, zero `native_decide`).]
]
]

_Exact scope of formalization (partial)._ These 18 theorems provide a complete machine-checked algebraic proof of Lemma 1 (`covering_classification_iff`, without `native_decide`), Lemma 2's quantitative half-cube and Hamming-ball contradiction inequalities (`halfCube_marginal_contradiction`, `ball_expectation_contradiction`, `weighted_hamming_ball_bound`), single-bit-flip factorization/cut preservation (`bit_flip_preserves_cut`), $ROABP$ cut balance (`roabp_cut_balance`), and the concrete exponent, rate, and description-budget inequalities (`delta_gamma_pos`, `pure_L_saving`, `description_budget_fits`, `case1_faster_than_case2`, `pass_gamma_half_rate`, `strassen_gamma_half_pos`, `tree_centroid_gamma_third_rate`). The Beneš routing network, Batcher sorting networks, fast matrix-multiplication circuit construction, universal $NAND$ system $calU$, compressed integer-SLP verifier, self-verifying `000157` counting chain, $FP^NP$ oracle algorithm, dyadic subcube packing, and tree centroid edge lemma remain paper proofs.

= Conclusion

By combining an exact 24-family hypercube covering classification (Lemma 1) and sharp $gamma^* = 1\/4$ heavy-atom guarantee (Lemma 2) with a uniform plain-$NAND$ 4-way sum circuit (Lemma 3) inside the repaired `000157` self-verifying compression engine, we establish simultaneous exponential rigidity in $FP^NP$ and $Eclass^NP$ for the variable-partition class $calM_gamma (R)$ across all $gamma in (1\/4, 1\/2]$. This yields exponential weak-error rigidity against sums of arbitrary-order $ROABP$s/$MPS$ ($gamma = 1\/2$, $alpha < 3\/544$) and arbitrary-topology binary/cubic $TTN$s ($gamma = 1\/3$, $alpha < 1\/544$), bypassing fixed-cut flattenability and shattering the $2^(Omega(sqrt(n)))$ random-partition barrier.

= References

#set text(size: 9.0pt)
#set par(leading: 0.42em)

\[1\] N. Nisan. _Lower bounds for non-commutative computation._ STOC, 1991, pp. 410–418. \
\[2\] M. A. Forbes, R. Saptharishi and A. Shpilka. _Hitting sets for multilinear read-once algebraic branching programs, in any order._ STOC, 2014, pp. 867–875. \
\[3\] R. Raz. _Multi-linear formulas for permanent and determinant are of super-polynomial size._ JACM 56(2), 2009 (STOC 2004). \
\[4\] R. Raz. _Separation of multilinear circuit and formula size._ Theory of Computing 2(6), 2006, pp. 121–135. \
\[5\] `anthropics/crypto-notes` `000157-rigid-matrices-np-oracle` (`framework.tex` Prop. `counting`, Lemma `universal(a)` & `integers.tex` Lemma `slp`, Lemma `verifier2`). _Rigid Matrices with an NP Oracle._ 2025–2026. \
\[6\] J. Alman and L. Chen. _Efficient construction of rigid matrices using an NP oracle._ FOCS, 2019, pp. 1034–1055. \
\[7\] A. Bhangale, P. Harsha, O. Paradise and A. Tal. _Rigid matrices from rectangular PCPs or: hard claims have complex proofs._ FOCS, 2020, pp. 858–869. \
\[8\] L. Chen, X. Lyu and R. R. Williams. _Almost-everywhere circuit lower bounds from non-trivial derandomization._ FOCS, 2020, pp. 1–12. \
\[9\] D. Berlin. _Exponential 3-Party $Fq$-$NOF$ Rigidity and $plus.o$-$NOF$ Lower Bounds in $FP^NP$ and $Eclass^NP$._ Manuscript (`nof3-rigidity-fpnp`), December 2026. \
\[10\] R. Pass. _Corollary 4.4 (fixed-size rational bilinear matrix-multiplication identities for every exponent $> 9\/4$)._ `arXiv:2610.28627`, 2026. \
\[11\] V. Vassilevska Williams, Y. Xu, Z. Xu and R. Zhou. _New bounds for matrix multiplication: from alpha to omega._ SODA, 2024, pp. 3792–3835. \
\[12\] A. Lincoln, V. Vassilevska Williams and R. Williams. _Tight hardness for shortest cycles and paths in sparse graphs._ SODA, 2018, pp. 1236–1252.
