#let author = "Daniel Berlin"
#let title = "Infinite Width Hierarchy, Exact Formula-Depth Thresholds, and Exponential Lower Bounds for Non-Monotone Set-Multilinear ABPs Over Every Field"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.85in, y: 0.68in), numbering: "1")
#set text(size: 9.8pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.2pt)
#show heading.where(level: 2): set text(size: 10.6pt)
#show heading.where(level: 3): set text(size: 10.0pt)

#let FF = $bb(F)$
#let KK = $bb(K)$
#let ZZ = $bb(Z)$
#let EE = $bb(E)$
#let Pr = $op("Pr")$
#let Var = $op("Var")$
#let rk = $op("rk")$
#let rank = $op("rank")$
#let relrk = $op("relrk")$
#let poly = $op("poly")$
#let sm = $op("sm")$
#let smVBP = $op("smVBP")$
#let smVF = $op("smVF")$
#let smVNP = $op("smVNP")$
#let VF = $op("VF")$
#let VBP = $op("VBP")$
#let NW = $op("NW")$
#let NCM = $op("NCM")$
#let calA = $cal(A)$
#let calE = $cal(E)$
#let calP = $cal(P)$
#let calF = $cal(F)$
#let calM = $cal(M)$

#align(center)[
  #text(size: 14.0pt, weight: "bold", hyphenate: false)[
    Infinite Width Hierarchy, Exact Formula-Depth Thresholds, and \
    Exponential Lower Bounds for Non-Monotone Set-Multilinear ABPs \
    Over Every Field
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/nonmonotone-smabp-hierarchy")[github.com/dberlin/random-agent-research/nonmonotone-smabp-hierarchy]]
]

#v(0.45em)

*Abstract.* In general (non-set-multilinear) algebraic computation, Ben-Or and Cleve (1992) proved that width-$3$ algebraic branching programs (ABPs) already capture all polynomial-size formulas ($VF = VBP_3$), whereas Allender and Wang (2011, 2016) showed that width $2$ is strictly weaker ($VBP_2 subset.neq VBP_3$). In the *monotone* setting, Dörfler and Rogovskyy (2026) established an infinite width hierarchy. Whether constant-width ABPs collapse in the *non-monotone* syntactically set-multilinear model—where arbitrary cancellations over any field $FF$ are allowed and variable blocks may be read in any non-oblivious order—has remained open.

We resolve this completely over *every* field $FF$ (of arbitrary characteristic, including $FF_2$), proving four unified results:
(1) *Strict infinite width hierarchy and exact depth-$2d$ formula width threshold (Theorem 1):* For every integer $d >= 1$, every alternating depth-$2d$ ($Sigma Pi dots.c Sigma Pi_(2d)$) set-multilinear formula of size $S$ is simulated by a syntactically set-multilinear width-$(2d+1)$ ABP of length $O(S)$, but *cannot* be simulated by polynomial-size width-$2d$ smABPs: for $d = 1$, $f_2 (X_1, X_2) = sum_(a=1)^3 x_(1,a) x_(2,a)$ requires width $3$ across all lengths; for every $d >= 2$, an explicit uniform p-family $F_(d,m)(X, Y)$ has depth-$2d$ formula size and width-$(2d+1)$ smABP length $O_d (N^(k+1)) = poly(N)$, yet every non-monotone unordered width-$2d$ smABP requires super-quasipolynomial length $exp(Omega_d ((log N \/ log log N)^(d\/(d-1)))) = N^(omega(1))$.
(2) *Strict exponential separation $smVBP_3 subset.neq smVBP_4$ on uniform block size $D = 2$ (Theorem 2):* For every even $n >= 6574$, there exists (non-uniformly, via the probabilistic method) a set-multilinear polynomial $G_calA (Y, X)$ of degree $N = n + ceil(log_2 (7n))$ on uniform size-$2$ blocks computed by a width-$4$ smABP of length $O(N^2)$ while every width-$3$ smABP requires length $Omega(2^(n\/12))$. Combined with Theorem 1, this yields the non-monotone hierarchy
$ smVBP_2 subset.neq smVBP_3 subset.neq smVBP_4 subset.neq smVBP_5 subset.eq smVBP_6 subset.neq smVBP_7 subset.eq dots.c subset.neq smVF. $
(3) *Exponential $D^(Omega(n))$ lower bounds for low widths $w = 3, 4$ (Theorem 3):* For every full-rank-under-specialization polynomial (including the explicit non-crossing-matching polynomial), width-$3$ smABPs require length $(1 - 6\/D) D^(n\/2) + 2$ and width-$4$ smABPs require length $2 sqrt(1 - 10\/D) (D\/4)^(n\/4) + 2$.
(4) *Subexponential all-width lower bounds (Theorem 4):* For every constant width $w >= 3$, the explicit $smVNP$ polynomial $NW_((n, B))^((k, k+1))$ requires width-$w$ smABP length $exp(Omega(n^(1\/floor((w-1)\/2))))$, exponentially stronger than the quasipolynomial $n^(Omega(log n \/ log w))$ bound implied by Raz (2004, 2009) via formula balancing, and beating Raz up to super-constant width $w <= (log n) \/ ((1 + epsilon) log log n)$.

= Introduction, model, and main results

A central structural phenomenon in algebraic complexity theory is Ben-Or and Cleve's theorem \[1\], which shows that width-$3$ algebraic branching programs already compute every polynomial-size algebraic formula ($VF = VBP_3$), while Allender and Wang \[2\] proved that width $2$ fails even on $x_1 x_2 + x_3 x_4 + x_5 x_6$. In the *monotone* model—where cancellations are forbidden—Dörfler and Rogovskyy \[3\] recently proved an infinite width hierarchy for monotone ABPs, and subsequent work tightened both the root degree and the depth-$2d$ monotone formula threshold to the exact integer $2d$ vs. $2d+1$.

In the *non-monotone* set-multilinear model, where full cancellations over an arbitrary field $FF$ are permitted and variable blocks may be read in any *unordered* (non-oblivious) way, much less was known about constant width. Raz \[4, 5\] proved an $n^(Omega(log n))$ lower bound for set-multilinear formulas ($smVF$); because any width-$w$ smABP of length $L$ balances into a set-multilinear formula of size $L^(O(log w))$, Raz's theorem implies a quasipolynomial lower bound $L >= n^(Omega(log n \/ log w))$ and hence $union.big_w smVBP_w subset.neq smVNP$. Limaye, Srinivasan, and Tavenas \[6\] proved subexponential lower bounds $exp(Omega(n^(1\/Delta)))$ for *constant-depth* set-multilinear formulas, which do not apply to constant-width smABPs because balancing yields depth $Theta(log L)$. Meanwhile, ordered or interval-restricted smABPs were studied in \[7, 8\], and recent results of Kush \[9\] and Ren \[10\] show that full partial-derivative rank alone does not force superpolynomial size for *unbounded-width* multilinear ABPs.

We show that *constant width* imposes a dramatic structural bottleneck even with arbitrary cancellations over every field $FF$: Ben-Or–Cleve fails infinitely many times in the set-multilinear model, alternating depth-$2d$ set-multilinear formulas have an exact single-integer width threshold at $2d$ vs. $2d + 1$, width $3$ is exponentially separated from width $4$ even on binary blocks $D = 2$, and every constant width $w >= 3$ suffers subexponential lower bounds $exp(Omega(n^(1\/floor((w-1)\/2))))$.

== Formal definitions and polynomial identity vs. function-field rank

*Syntactically set-multilinear ABPs (smABPs).* Let $FF$ be an arbitrary field and let $Z_1, dots, Z_N$ be disjoint variable blocks of sizes $|Z_j| = D_j$. A *non-monotone, unordered, syntactically set-multilinear ABP* $calA$ of *width* $w$ and *length* $L$ computing a polynomial $f in FF[Z_1, dots, Z_N]$ is a layered directed acyclic graph with layers $V_0 = {s_0}, V_1, dots, V_L = {t_0}$ satisfying $|V_ell| <= w$ for all $0 <= ell <= L$, equipped with a *type labeling* $S : V -> 2^([N])$ such that $S(s_0) = emptyset$, $S(t_0) = [N]$, and every directed edge $(u, v) in V_ell times V_(ell + 1)$ is labeled either by:
- a scalar $c in FF$ with $S(v) = S(u)$ (a *scalar edge*), or
- a homogeneous linear form $ell(Z_j) = sum_(a in [D_j]) c_a z_(j, a)$ ($c_a in FF$) with $j in.not S(u)$ and $S(v) = S(u) union.sq {j}$ (a *variable edge*).

The polynomial computed by $calA$ is the formal sum in $FF[Z_1, dots, Z_N]$ over all $s_0 -> t_0$ paths of the product of edge labels along each path. Note that different paths may read the blocks $Z_1, dots, Z_N$ in completely different orders (the ABP is *unordered* / *non-oblivious*) and may carry arbitrary positive or negative coefficients in $FF$ (including $op("char")(FF) = 2$). Let $smVBP_w$ denote the class of p-families of set-multilinear polynomials computed by width-$w$ smABPs of length $poly(N)$, let $smVF$ denote polynomial-size syntactically set-multilinear formulas, and let $smVNP$ denote set-multilinear $op("VNP")$.

*Inclusion $smVBP_w subset.eq smVF$.* For every constant $w >= 1$, any width-$w$ smABP of length $L$ converts into a syntactically set-multilinear formula of size $O(w^(ceil(log_2 L)) L) = L^(O(log w))$ by recursive midpoint splitting $P(u, v) = sum_(z in V_(floor((a+b)\/2))) P(u, z) dot P(z, v)$ (each summand has disjoint types $S(z) without S(u)$ and $S(v) without S(z)$). Thus $smVBP_w subset.eq smVF$ for every constant $w >= 1$.

*Alternating depth-$2d$ set-multilinear formulas.* For an integer $d >= 1$, an *alternating depth-$2d$* ($sm Sigma Pi dots.c Sigma Pi_(2d)$) *set-multilinear formula* is a rooted tree of $d$ alternating $Sigma$-layers and $d$ alternating $Pi$-layers (with a $Sigma$-gate at the root and $Pi$-gates at the bottom internal layer whose inputs are homogeneous linear forms in single variable blocks), where each gate $g$ has a block-set $S(g) subset.eq [N]$ such that every $Sigma$-gate's children share the same block-set and every $Pi$-gate's children have pairwise disjoint block-sets. Its *size* $S$ is its number of leaves.

*Polynomial identity over $FF$ vs. rank evaluation over $KK = FF(Y)$.* Throughout this paper, when a polynomial $F(X, Y) in FF[X, Y]$ is computed by an smABP $calA$ over $FF$, we require *formal polynomial identity* in $FF[X, Y]$—equivalently, every monomial coefficient matches over $FF$ (even when $FF = FF_2$, where polynomial identity is strictly stronger than functional equivalence on $FF_2$-inputs). In our lower-bound proofs for polynomials with selector variables $Y$, we pass to the rational function field $KK := FF(Y)$ to evaluate the rank of the partial-derivative matrix $M_a (F(X, Y))$. Because every entry of $M_a (F(X, Y))$ lies in the polynomial ring $FF[Y] subset.eq KK$ and thus has *no denominators*, specializing $Y |-> y in FF^Y$ is always well-defined and can never increase matrix rank over *any* field $FF$ (including $FF_2$):
$ rank_KK (M_a (F(X, Y))) >= max_(y in FF^Y) rank_FF (M_a (F(X, y))). $
Crucially, viewing $calA$ over $KK$ converts every $Y$-edge into a $KK$-scalar edge without altering the graph structure on $X$, allowing us to apply our structural decomposition independently of the random word $a$.

== Summary of main results

#block(breakable: false)[
#align(center)[
#set text(size: 7.9pt)
#set par(justify: false)
#table(
  columns: (0.72in, 1.15in, 1.35in, 1.90in, 1.25in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.3pt,
  [*Result*], [*Width / Regime*], [*Upper Bound*], [*Lower Bound (Every Field $FF$)*], [*Target & Explicitness*],
  [*Theorem 1*], [All $w = 2d$ ($d >= 2$)], [Width $2d+1$, depth-$2d$ formula: $O_d (N^(k+1))$], [$exp(Omega_d ((log N \/ log log N)^(d\/(d-1))))$ (super-quasipolynomial $N^(omega(1))$)], [Explicit uniform $F_(d,m)(X,Y)$],
  [*Theorem 1 ($d=1$)*], [$w = 2$ vs. $w = 3$], [Width $3$, length $4$], [Impossible at *any* length $L$], [Explicit $f_2 = sum_(a=1)^3 x_(1,a) x_(2,a)$],
  [*Theorem 2*], [$w = 3$ vs. $w = 4$ (uniform $D = 2$)], [Width $4$, length $7n(n+m) = O(N^2)$], [$sqrt(5\/8) dot 2^(n\/12 - 1\/2)$ (exponential in $N$)], [Non-uniform $G_calA (Y, X)$ ($n >= 6574$)],
  [*Theorem 3*], [Low widths $w = 3, 4$], [Width $5$, depth-$4$ formula: $O(N^2)$], [$w=3$: $(1-6\/D)D^(n\/2)+2$; $w=4$: $2 sqrt(1-10\/D)(D\/4)^(n\/4)+2$], [Any full-rank poly (e.g. explicit $tilde(F)_NCM$)],
  [*Theorem 4*], [Every const. $w >= 3$ & $w <= (log n)\/((1+epsilon)log log n)$], [$smVNP$], [$exp(Omega(n^(1\/floor((w-1)\/2))))$ (beats Raz's $n^(Omega(log n\/log w))$ exponentially)], [Explicit $NW_((n, B))^((k, k+1)) in smVNP$],
)
#v(0.15em)
#text(size: 7.9pt)[*Table 1:* Overview of the four unified results over every field $FF$. Low-width exponential bounds (Theorems 2–3), all-width subexponential bounds (Theorem 4), and the infinite super-quasipolynomial hierarchy inside $smVF$ (Theorem 1) are cleanly separated by regime.]
]]

*Theorem 1 (Strict infinite non-monotone width hierarchy and exact depth-$2d$ formula threshold).* _Let $FF$ be an arbitrary field. For every integer $d >= 1$:_
1. _(Depth-$2d$ formula simulation): Every alternating depth-$2d$ ($sm Sigma Pi dots.c Sigma Pi_(2d)$) set-multilinear formula of size $S$ is computed by a syntactically set-multilinear ABP of width at most $2d + 1$ and length $O(S)$. Hence $sm Sigma Pi dots.c Sigma Pi_(2d) subset.eq smVBP_(2d+1) subset.eq smVF$._
2. _(Strict separation $smVBP_(2d) subset.neq smVBP_(2d+1)$ and $sm Sigma Pi dots.c Sigma Pi_(2d) cancel(subset.eq) smVBP_(2d)$):_
   - _For $d = 1$: $f_2 (X_1, X_2) = sum_(a=1)^3 x_(1,a) x_(2,a)$ has a depth-$2$ formula of size $6$ and a width-$3$ smABP of length $4$, while no non-monotone unordered width-$2$ smABP of any length computes $f_2$ over $FF$._
   - _For every $d >= 2$: There is an explicit, uniform p-family ${F_(d,m)(X, Y)}_(m >= max(4, 2k+1))$ on $N = N(d, m)$ essential variables and degree $<= 2n = O_d ((log N)^(d-1))$ (where $k := ceil((8(8d-6))^2 \/ pi) = Theta(d^2)$) such that $F_(d,m)$ is computed by an explicit depth-$2d$ set-multilinear formula of size $O_d (N^(k+1)) = poly(N)$ and by a width-$(2d+1)$ smABP of length $O_d (N^(k+1))$, yet every non-monotone unordered width-$2d$ smABP computing $F_(d,m)$ over $FF$ requires length_
     $ L >= exp(Omega_d (((log N) / (log log N))^(d / (d - 1)))) = N^(Omega_d ((log N)^(1\/(d-1)) \/ (log log N)^(d\/(d-1)))) = N^(omega(1)). $
3. _(Refined infinite hierarchy inside $smVF$): Combined with Theorem 2 below, over every field $FF$,_
   $ smVBP_2 subset.neq smVBP_3 subset.neq smVBP_4 subset.neq smVBP_5 subset.eq smVBP_6 subset.neq smVBP_7 subset.eq dots.c subset.neq smVF. $

Note carefully that Theorem 1 proves strictness at every even-to-odd transition $smVBP_(2d) subset.neq smVBP_(2d+1)$ ($d >= 1$), and Theorem 2 adds the strict odd-to-even separation $smVBP_3 subset.neq smVBP_4$; whether $smVBP_(2d-1) subset.neq smVBP_(2d)$ holds for $d >= 3$ remains open (Section 7).

*Theorem 2 (Strict exponential separation $smVBP_3 subset.neq smVBP_4$ on uniform block size $D = 2$).* _Let $FF$ be any field. For every even integer $n >= 6574$, setting $M := 7n$ and $m := ceil(log_2 (7n))$, there exists a set-multilinear polynomial $G_calA (Y_1, dots, Y_m, X_1, dots, X_n)$ of total degree $N = n + m$ over $N$ variable blocks of uniform size $D = 2$ such that:_
1. _$G_calA$ is computed by a syntactically set-multilinear width-$4$ ABP of length $L_4 = 7n(n + m) = O(N^2)$._
2. _Every non-monotone unordered width-$3$ smABP computing $G_calA$ over $FF$ requires exponential length_
   $ L_3 >= sqrt(5 / 8) dot 2^(1/4 (floor(2n\/3) - ceil(n\/3))) >= sqrt(5 / 8) dot 2^(n\/12 - 1\/2). $

_Here the hitting family $calA$ of $7n$ balanced words is non-uniformly shown to exist via the probabilistic method (standard for algebraic complexity classes $smVBP_w$); explicit derandomization of $calA$ remains open._

*Theorem 3 (Exponential $D^(Omega(n))$ lower bounds for low widths $w = 3, 4$).* _Let $FF$ be any field and let $f(X, Y)$ be any set-multilinear polynomial on $(X_1, dots, X_n, Y_1, dots, Y_q)$ ($|X_t| = D$, $n$ even) such that for every equipartition $(P, Q)$ of $[n]$ there exists $y_(P,Q) in FF^Y$ with full partial-derivative rank $r_(P,Q)(f(X, y_(P,Q))) = D^(n\/2)$. With $N_0 (r)$ as in Lemma 8:_
1. _(Width $w = 3$, $n >= N_0 (6)$, $D > 6$): Every non-monotone unordered width-$3$ smABP computing $f$ over $FF$ has length $L >= (1 - 6\/D) D^(n\/2) + 2$._
2. _(Width $w = 4$, $n >= N_0 (10)$, $D > 10$): Every non-monotone unordered width-$4$ smABP computing $f$ over $FF$ has length $L >= 2 sqrt(1 - 10\/D) (D\/4)^(n\/4) + 2$._

_In particular, for $D = 2^n$, the explicit non-crossing-matching polynomial $tilde(F)_NCM (X, Y)$ on $N = Theta(n 2^n)$ variables has depth-$4$ formula size and width-$5$ smABP length $O(N^2)$, yet every width-$4$ smABP requires length $Omega(2^(n^2\/4 - n\/2)) = N^(Omega(log N))$._

*Theorem 4 (Subexponential lower bounds for every constant width $w >= 3$).* _Let $FF$ be any field, $w >= 3$, $d := floor((w - 1) \/ 2)$, $K_w := 4w - 6$, $k := ceil((8 K_w)^2 \/ pi) = Theta(w^2)$, $n = R(2k + 1)$ ($R >= 1$), $B = 2^t >= max((8 K_w)^2, (k + 1)n)$, and $D := B^(k+1)$. The explicit polynomial $NW_((n, B))^((k, k+1))(X_1, dots, X_n) in smVNP$ requires length_
$ L >= 2^(Omega(min(((n log_2 D) / (log_2 n))^(1\/d), (n / (log_2 n))^(1\/(d-1)))) - O(log w)) $
_for every non-monotone unordered width-$w$ smABP over $FF$ (with the second term $+infinity$ for $d = 1$). Taking $B = Theta(w^2 n)$ gives $N = n D = poly(n)$ for constant $w$ and $L >= exp(Omega(n^(1\/floor((w-1)\/2))))$, exponentially improving Raz's quasipolynomial $n^(Omega(log n \/ log w))$ bound and beating Raz up to super-constant width $w <= (log n) \/ ((1 + epsilon) log log n)$._

= Hold-merging and the 5-class $v -> v - 2$ width-reduction engine

We develop our core structural decomposition over an arbitrary field $KK$ (which will be either the ground field $FF$ or the function field $KK = FF(Y)$). Let $H$ be a width-$v$ smABP of length $L$ computing a set-multilinear polynomial on $s = |S| >= 2$ variable blocks $X_S = (X_i)_(i in S)$ over $KK$.

*Pruning and hold-merging over $KK$.* First *prune* $H$ by deleting every vertex that does not lie on at least one directed $s_0 -> t_0$ path; this preserves the computed polynomial and does not increase width or length. For each layer $ell in {0, dots, L}$, partition $V_ell$ into $V_ell^emptyset := {u in V_ell : S_X (u) = emptyset}$, $V_ell^S := {u in V_ell : S_X (u) = S}$, and $V_ell^op("mid") := V_ell without (V_ell^emptyset union V_ell^S)$.

We *hold-merge* $V_ell^emptyset$ and $V_ell^S$ layer by layer without increasing width or breaking syntactic set-multilinearity on $X$: if $V_ell^emptyset = {u_1, dots, u_r}$ ($r >= 1$), every $s_0 -> u_i$ path traverses only $KK$-scalar edges, so the polynomial computed from $s_0$ to $u_i$ is a scalar $c_i in KK$. We replace $V_ell^emptyset$ by a single vertex $u_ell^emptyset$ reachable from $s_0$ with value $1 in KK$ (via a single weight-$1$ edge from $u_(ell-1)^emptyset$, or $u_0^emptyset = s_0$ at $ell = 0$), and for every outgoing edge $(u_i, z)$ with label $lambda_(i, z)$ (either a $KK$-scalar or a homogeneous linear form in some $X_j$ over $KK$), we add $c_i dot lambda_(i, z)$ to the edge $(u_ell^emptyset, z)$. Because multiplying a homogeneous linear form in $X_j$ over $KK$ by $c_i in KK$ and summing parallel edges into the same target $z$ (whose block $j$ is uniquely fixed by $S_X (z) = {j}$) yields a homogeneous linear form in $X_j$ over $KK$ (and likewise for $KK$-scalar edges when $S_X (z) = emptyset$), hold-merging preserves syntactic set-multilinearity over $KK$ and never increases width. Symmetrically, all vertices $v_1, dots, v_r in V_ell^S$ (whose polynomials to $t_0$ are scalars $d_i in KK$) merge into a single vertex $v_ell^S$ with outgoing value $1 in KK$ by scaling each incoming edge $(z, v_i)$ by $d_i in KK$ and summing parallel edges.

*Lemma 1 (Exact 5-class $v -> v - 2$ decomposition over $KK$).* _Let $H$ be a pruned, hold-merged width-$v$ smABP of length $L$ over $KK$ on $X_S$ ($|S| = s >= 2$). Define $K_2 := 2$ and $K_v := 4v - 6$ for $v >= 3$, and $M_v := 1/2 (v - 2)^2$._
1. _If $v = 2$, then $H$ decomposes as a sum of at most $K_2 = 2$ crossing products $sum_(r=1)^t A_r (X_(S_r)) B_r (X_(S without S_r))$ ($t <= 2$), where each $S_r$ is a nonempty proper subset of $S$ and each $A_r, B_r$ is computed by a width-$2$ smABP of length $<= L$._
2. _If $v >= 3$ and $s >= 4$, then $H$ decomposes as_
   $ H(X_S) = sum_(r=1)^t A_r (X_(S_r)) B_r (X_(S without S_r)) + sum_(q=1)^p ell_q (X_(j_q)) H_q (X_(S without {j_q, j'_q})) ell'_q (X_(j'_q)), $
   _where:_
   - _$t <= K_v = 4v - 6$, each $S_r$ is a nonempty proper subset of $S$, and each $A_r, B_r$ is computed by a width-$v$ smABP of length $<= L$;_
   - _$p <= M_v (L - 2)^2 <= M_v L^2$, each $j_q != j'_q in S$, $ell_q, ell'_q$ are homogeneous linear forms over $KK$, and each $H_q$ is computed by a width-$(v - 2)$ smABP of length $<= L - 4$ on $s - 2 >= 2$ blocks._
   _Crucially, the subsets $S_r$, indices $(j_q, j'_q)$, and sub-ABPs depend *only* on the graph structure of $H$._

_Proof._ Let $ell_1 := max {ell : V_ell^emptyset != emptyset}$ and $ell_2 := min {ell : V_ell^S != emptyset}$. Because $H$ is pruned and $s >= 2$, we have $2 <= ell_2$ (at least $s$ variable edges are needed from $s_0$) and $ell_1 <= L - s <= L - 2$. Moreover, $V_ell^emptyset = {u_ell^emptyset}$ for all $0 <= ell <= ell_1$ and $V_ell^S = {v_ell^S}$ for all $ell_2 <= ell <= L$.

*Case A ($ell_2 > ell_1$).* If $ell_2 >= ell_1 + 2$, every $s_0 -> t_0$ path visits $W := V_(ell_1 + 1) = V_(ell_1 + 1)^op("mid")$, which has $|W| <= v <= K_v$. If $ell_2 = ell_1 + 1$, no single edge can jump directly from $emptyset$ to $S$ (since $s >= 2$), so every $s_0 -> t_0$ path visits $W := V_(ell_1)^op("mid") union V_(ell_2)^op("mid")$, which has $|W| <= (v - 1) + (v - 1) = 2v - 2 <= K_v$ (and $<= 2$ when $v = 2$). Partitioning all $s_0 -> t_0$ paths by their *first* visit $z in W$ writes $H = sum_(z in W) A_z^op("avoid") (X_(S_X (z))) B_z (X_(S without S_X (z)))$, where $A_z^op("avoid")$ deletes all vertices in $W$ prior to $z$ (preserving width $<= v$). This yields $<= K_v$ crossing products and $0$ interior terms.

*Case B ($ell_2 <= ell_1$).* For every $ell in [ell_2, ell_1]$, both $u_ell^emptyset$ and $v_ell^S$ lie in $V_ell$, so $|V_ell^op("mid")| <= v - 2$. Also $|V_(ell_2 - 1)^op("mid")| <= v - 1$ (since $u_(ell_2 - 1)^emptyset in V_(ell_2 - 1)$) and $|V_(ell_1 + 1)^op("mid")| <= v - 1$ (since $v_(ell_1 + 1)^S in V_(ell_1 + 1)$). Define the boundary crossing set
$ W := V_(ell_2 - 1)^op("mid") union V_(ell_2)^op("mid") union V_(ell_1)^op("mid") union V_(ell_1 + 1)^op("mid"). $
When $v = 2$, $V_(ell_2)^op("mid") = V_(ell_1)^op("mid") = emptyset$, so $|W| <= 1 + 0 + 0 + 1 = 2$. When $v >= 3$, $|W| <= (v - 1) + (v - 2) + (v - 2) + (v - 1) = 4v - 6 = K_v$.

Partition all $s_0 -> t_0$ paths into five classes: Classes 1–4 consist of paths visiting $W$, further partitioned by their *first* vertex $z in W$. Each $z in W$ contributes one crossing product $A_z^op("avoid") (X_(S_X (z))) B_z (X_(S without S_X (z)))$, giving at most $|W| <= K_v$ crossing products.

Class 5 consists of all $s_0 -> t_0$ paths avoiding $W$. Any such path must lie in $V_(ell_2)^emptyset$ at layer $ell_2$ (it cannot lie in $V_(ell_2)^op("mid") subset.eq W$, nor in $V_(ell_2)^S$ because entering $V_(ell_2)^S$ requires a preceding mid vertex in $V_(ell_2 - 1)^op("mid") subset.eq W$) and symmetrically must lie in $V_(ell_1)^S$ at layer $ell_1$. When $v = 2$, $V_ell^op("mid") = emptyset$ on $[ell_2, ell_1]$, so Class 5 is empty. When $v >= 3$ and $s >= 4$, every Class-5 path exits the $emptyset$-rail via an edge $(u_a^emptyset, x)$ ($ell_2 <= a < ell_1$, $x in V_(a+1)^op("mid")$), stays strictly inside $union.big_(ell = a + 1)^(b - 1) V_ell^op("mid")$ (width $<= v - 2$) until $y in V_(b-1)^op("mid")$, and enters the $S$-rail via an edge $(y, v_b^S)$ ($a + 2 <= b <= ell_1$). Because $S_X (u_a^emptyset) = emptyset != S_X (x)$ and $S_X (y) != S = S_X (v_b^S)$, both boundary edges $(u_a^emptyset, x)$ and $(y, v_b^S)$ must be variable edges with $|S_X (x)| = 1$ (say $S_X (x) = {j_q}$) and $|S_X (y)| = s - 1$ (say $S_X (y) = S without {j'_q}$). Since $s >= 4$, $S_X (x) subset.neq S_X (y)$ forces $j_q != j'_q$, $b - 1 >= (a + 1) + (s - 2) >= a + 3$, and $H_q$ (the sub-ABP from $x$ to $y$ restricted to $V^op("mid")$) is a width-$(v - 2)$ smABP on $S without {j_q, j'_q}$ of size $s - 2 >= 2$. Since $2 <= ell_2 <= a < b <= ell_1 <= L - 2$, there are at most $binom(L - 3, 2) <= 1/2 (L - 2)^2$ pairs $(a, b)$ and at most $(v - 2)^2$ choices of $(x, y)$ per pair, giving at most $M_v (L - 2)^2$ Class-5 terms. $qed$

*Corollary 1 (Length-independent width-$2$ rank bound and $smVBP_2 subset.neq smVBP_3$).* _For every field $FF$, every equipartition $(P, Q)$ of $[n]$, every $S subset.eq [n]$ of size $s >= 1$, and every non-monotone unordered width-$2$ smABP $H$ of *any* length $L$ on $X_S$, the partial-derivative matrix $M_(P, Q)(H)$ has rank $r_(P, Q)(H) <= 2^(s - 1)$. Consequently, $f_2 (X_1, X_2) = sum_(a=1)^3 x_(1,a) x_(2,a)$ has $r_({1},{2})(f_2) = 3 > 2$ and cannot be computed by any width-$2$ smABP of any length, while a width-$3$ smABP of length $4$ computes $f_2$. Thus $smVBP_2 subset.neq smVBP_3$ over every field $FF$._

_Proof._ Induction on $s >= 1$. For $s = 1$, $H$ computes a homogeneous linear form in a single block $X_j$, so $M_(P, Q)(H)$ is a $D times 1$ or $1 times D$ matrix of rank $<= 1 = 2^0$. For $s >= 2$, Lemma 1(1) writes $H = A_1 B_1 + A_2 B_2$ on complementary nonempty subsets $S_i, S without S_i$. By multiplicativity of partial-derivative rank across disjoint variable sets and the induction hypothesis,
$ r_(P, Q)(H) <= sum_(i=1)^2 r_(P, Q)(A_i) r_(P, Q)(B_i) <= 2^(|S_1|-1) dot 2^(s - |S_1| - 1) + 2^(|S_2|-1) dot 2^(s - |S_2| - 1) = 2^(s - 1). $
For $f_2$, $s = 2$ gives $r_({1},{2})(H) <= 2 < 3 = r_({1},{2})(f_2)$. Conversely, keeping a $emptyset$-rail, a ${1,2}$-accumulator rail, and one working rail computes $f_2$ in width $3$ and length $4$ (layer $0$: $s_0$; layer $1$: $u_1^emptyset, w_1$; layer $2$: $u_2^emptyset, v_2^({1,2}), w_2$; layer $3$: $v_3^({1,2}), w_3$; layer $4$: $t_0$). $qed$

= Word-weighted relative rank and the multi-scale threshold induction

To extend width reduction from $w <= 4$ to arbitrary width $w >= 3$, we combine Lemma 1 with i.i.d. coprime word-weighted relative rank (inspired by \[6\]).

Fix $w >= 3$, $K_w := 4w - 6$, $k := ceil((8 K_w)^2 \/ pi)$, an integer $B = 2^t >= (8 K_w)^2$, and block size $D := B^(k+1)$, indexing each $X_i$ by $FF_(2^t)^(k+1)$. Draw a random word $a = (a_1, dots, a_n) in {+k, -(k+1)}^n$ with independent coordinates:
$ Pr[a_i = +k] = (k + 1) / (2k + 1), quad Pr[a_i = -(k + 1)] = k / (2k + 1), quad EE[a_i] = 0. $
For any word $a$, define the block-wise projection $pi_a = (pi_(1, a_1), dots, pi_(n, a_n))$ mapping $X_i$ to a block $Z_i$ of size $B^(|a_i|)$ by:
- if $a_i = +k$: $pi_(i, a_i)(x_(i, (v_1, dots, v_k, v_(k+1)))) := z_(i, (v_1, dots, v_k))$ (forgetting the $(k+1)$-st coordinate, $|Z_i| = B^k$);
- if $a_i = -(k+1)$: $pi_(i, a_i)(x_(i, v)) := z_(i, v)$ (identity map, $|Z_i| = B^(k+1)$).

Over any field $KK$ and any set-multilinear polynomial $g(X_S)$ on $S subset.eq [n]$, let $M_a (g)$ be the partial-derivative matrix of $g(pi_a (X_S))$ whose rows are indexed by monomials in ${Z_i : i in S, a_i > 0}$ (count $D_+ = product_(i in S, a_i > 0) B^(a_i)$) and whose columns are indexed by monomials in ${Z_i : i in S, a_i < 0}$ (count $D_- = product_(i in S, a_i < 0) B^(|a_i|)$). Define the *word-weighted relative rank*:
$ relrk_a^KK (g) := (rank_KK (M_a (g))) / sqrt(D_+ D_-) in [0, 1]. $
It satisfies four immediate properties for every word $a$:
1. *Subadditivity:* $relrk_a^KK (g_1 + g_2) <= relrk_a^KK (g_1) + relrk_a^KK (g_2)$.
2. *Exact multiplicativity:* $relrk_a^KK (g_1 g_2) = relrk_a^KK (g_1) dot relrk_a^KK (g_2)$ when $g_1, g_2$ depend on disjoint block-sets $S_1, S_2$.
3. *Exact independence:* Because $a_1, dots, a_n$ are i.i.d., for fixed $g_1 (X_(S_1)), g_2 (X_(S_2))$ on disjoint $S_1, S_2$,
   $ EE_a [relrk_a^KK (g_1 g_2)] = EE_a [relrk_a^KK (g_1)] dot EE_a [relrk_a^KK (g_2)]. $
4. *Imbalance bound:* $relrk_a^KK (g) <= min(D_+, D_-) \/ sqrt(D_+ D_-) = B^(-1/2 |a(S)|)$, where $a(S) := sum_(i in S) a_i$.

*Lemma 2 (Robbins uniform imbalance bound).* _For every nonempty subset $S subset.eq [n]$:_
1. _$EE_a [B^(-1/2 |a(S)|)] <= 1 / sqrt(pi k) + B^(-1/2) <= 1 / (4 K_w)$._
2. _If $|S| = 1$, then $|a(S)| >= k$ always, so $EE_a [B^(-1/2 |a(S)|)] <= B^(-k/2) = D^(-k \/ (2(k+1))) <= D^(-1/3)$._

_Proof._ Write $s = |S|$. Since $a_i equiv k mod (2k + 1)$, we have $a(S) equiv s k mod (2k + 1)$. If $(2k + 1) cancel(divides) s$, then $a(S) != 0$ always, so $|a(S)| >= 1$ and $B^(-1/2 |a(S)|) <= B^(-1/2) <= 1/(8 K_w)$. If $s = r(2k + 1)$ ($r >= 1$), then $a(S) = 0$ iff exactly $r(k+1)$ coordinates equal $+k$; by Robbins' Stirling bounds ($sqrt(2 pi m) (m\/e)^m e^(1\/(12m+1)) <= m! <= sqrt(2 pi m) (m\/e)^m e^(1\/(12m))$),
$ Pr[a(S) = 0] = binom(r(2k+1), r(k+1)) ((k+1)/(2k+1))^(r(k+1)) (k/(2k+1))^(r k) <= sqrt((2k+1)/(2 pi r k(k+1))) <= 1 / sqrt(pi k) <= 1 / (8 K_w), $
since $(2k+1)/(2k(k+1)) < 1/k$ and $r >= 1$. Hence $EE_a [B^(-1/2 |a(S)|)] <= Pr[a(S) = 0] + B^(-1/2) <= 1/(4 K_w)$. Part (2) is immediate since $k >= 2 => k/(2(k+1)) >= 1/3$. $qed$

*Proposition 1 (Master multi-scale threshold induction).* _Let $KK$ be any field, $w >= 3$, $d := floor((w - 1) \/ 2)$, $K_w := 4w - 6$, $k := ceil((8 K_w)^2 \/ pi)$, $B >= (8 K_w)^2$, and $D = B^(k+1) >= 4^12$. For $v in {1, dots, w}$ and $s >= 1$, let $E_v (s) := max_H EE_a [relrk_a^KK (H)]$ over all width-$v$ smABPs $H$ of length $<= L$ ($L >= 2$) on $s$ blocks over $KK$. Set $alpha_1 := alpha_2 := 1/4$, $alpha_v := 1/(2 K_v)$ ($v >= 3$), $C_0 := log_2 (8 w^2) + 1$, $Q := 2 log_2 L + C_0 >= 3$, and define:_
$ s_0 := 4 / (log_2 D), quad s_1 := max(3, 2 + s_0 Q), quad s_j := 2 + s_(j-1) Q quad (j = 2, dots, d). $
_Then for every $j in {0, 1, dots, d}$, every $v in {2j + 1, 2j + 2}$ (or $v in {1, 2}$ when $j = 0$) with $v <= w$, and every $s >= 1$:_
$ E_v (s) <= alpha_v dot 2^(-s \/ s_j). $
_Consequently, if a polynomial $F$ on $n >= 4$ blocks satisfies $EE_a [relrk_a^KK (F)] >= 1 / (2 sqrt(n))$ and is computed by a width-$w$ smABP of length $L$ over $KK$, then_
$ Q + 1 >= min(((n log_2 D) / (8 log_2 n))^(1\/d), (n / (6 log_2 n))^(1\/(d-1))) $
_(with the second term $+infinity$ when $d = 1$)._

_Proof._ We induct on $j = 0, 1, dots, d$, and for each $j$ by inner induction on $s >= 1$.

*Base $j = 0$ ($v in {1, 2}$).* Since every width-$1$ smABP is also a width-$2$ smABP and $alpha_1 = alpha_2 = 1/4$, it suffices to prove $E_2 (s) <= alpha_2 2^(-s\/s_0)$. For $s = 1$, Lemma 2(2) gives $E_2 (1) <= D^(-1/3) <= 1/4 D^(-1/4) = alpha_2 2^(-1\/s_0)$ (as $D^(1/12) >= 4$). For $s >= 2$, Lemma 1(1) and exact independence across disjoint subsets give
$ E_2 (s) <= 2 max_(1 <= s_1 <= s - 1) E_2 (s_1) E_2 (s - s_1) <= 2 alpha_2^2 2^(-s\/s_0) = 1/2 alpha_2 2^(-s\/s_0) <= alpha_2 2^(-s\/s_0). $

*Inductive step $j - 1 -> j$ ($j >= 1$, $v in {2j + 1, 2j + 2}$).* Notice that $v - 2 in {2j - 1, 2j}$ (specifically $v - 2 in {1, 2}$ when $j = 1$, cleanly handled by $alpha_1 = alpha_2 = 1/4$), so the outer induction hypothesis gives $E_(v-2) (s') <= alpha_(v-2) 2^(-s' \/ s_(j-1))$ for all $s' >= 1$.
- If $1 <= s <= s_j$: Lemma 2(1) gives $E_v (s) <= 1/(4 K_w) <= 1/(4 K_v) = 1/2 alpha_v <= alpha_v 2^(-s\/s_j)$.
- If $s > s_j$: Since $s_j >= s_1 >= 3$, we have $s >= 4$, so Lemma 1(2) applies! Using exact independence on crossing products, $relrk_a^KK (ell_q H_q ell'_q) <= relrk_a^KK (H_q)$ on Class-5 terms, and the inner/outer induction hypotheses:
  $ E_v (s) <= K_v alpha_v^2 2^(-s\/s_j) + M_v L^2 alpha_(v-2) 2^(-(s-2)\/s_(j-1)). $
  The first term equals $1/2 alpha_v 2^(-s\/s_j)$. For the second term, check that $(2 M_v alpha_(v-2)) / alpha_v = (v - 2)^2 K_v / K_(v-2) <= 8 w^2$ for every $v in {3, dots, w}$ (indeed $3 <= 72$ for $v = 3$, $20 <= 128$ for $v = 4$, and $K_v \/ K_(v-2) = (4v-6)\/(4v-14) <= 7/3$ for $v >= 5$). Furthermore, since $s > s_j >= 2 + s_(j-1) Q$ and $s_j >= s_(j-1)$,
  $ (s - 2) / s_(j-1) - s / s_j >= (s_j - 2) / s_(j-1) - 1 >= Q - 1 = 2 log_2 L + log_2 (8 w^2) >= log_2 ((2 M_v alpha_(v-2)) / alpha_v L^2). $
  Hence the second term is also $<= 1/2 alpha_v 2^(-s\/s_j)$, giving $E_v (s) <= alpha_v 2^(-s\/s_j)$.

*Unrolling $s_d$.* For $j >= 2$, $s_(j-1) >= 3$ implies $2 < s_(j-1)$, so $s_j = 2 + s_(j-1) Q <= (Q + 1) s_(j-1)$. Unrolling from $j = d$ to $j = 1$ yields
$ s_d <= (Q + 1)^(d - 1) s_1 <= (Q + 1)^(d - 1) (3 + (4 Q) / (log_2 D)) <= 3 (Q + 1)^(d - 1) + (4 (Q + 1)^d) / (log_2 D). $
If $F$ is computed by a width-$w$ smABP of length $L$, then $1/(2 sqrt(n)) <= E_w (n) <= alpha_w 2^(-n\/s_d) < 2^(-n\/s_d)$, forcing $n / s_d < 1 + 1/2 log_2 n <= log_2 n$ (for $n >= 4$), i.e., $s_d >= n / (log_2 n)$. Thus at least one of the two summands in the upper bound on $s_d$ is at least $n / (2 log_2 n)$, yielding the claimed lower bound on $Q + 1$. $qed$

== Proof of Theorem 4 (All-width subexponential lower bounds)

Fix $w >= 3$, $d = floor((w-1)\/2)$, $K_w = 4w - 6$, $k = ceil((8 K_w)^2 \/ pi)$, $n = R(2k + 1)$, $B = 2^t >= max((8 K_w)^2, (k + 1)n)$, and $D = B^(k+1)$. Fix $(k + 1) n$ distinct elements ${alpha_(i, c) : i in [n], c in [k + 1]} subset.eq FF_(2^t)$ and define the Nisan–Wigderson polynomial
$ NW_((n, B))^((k, k+1)) (X_1, dots, X_n) := sum_(h in FF_(2^t)[T] \ deg(h) < R k (k + 1)) product_(i = 1)^n x_(i, (h(alpha_(i, 1)), dots, h(alpha_(i, k + 1)))). $
1. *Membership in $smVNP$ over every field $FF$:* Encode the $d' := R k (k + 1)$ coefficients of $h in FF_(2^t)[T]$ as $m := d' t = poly(n)$ binary variables $y in {0, 1}^m$. Each coordinate of $h(alpha_(i, c)) in FF_(2^t) tilde.equiv FF_2^t$ is an $FF_2$-linear combination of $y$-bits, which is realized over *every* field $FF$ (including $op("char")(FF) = 2$) by a polynomial-size arithmetic formula using $u plus.o v = u + v - 2 u v$; indicator functions of $v in {0, 1}^t$ are products of $t$ linear factors. Thus $NW_((n, B))^((k, k+1)) in smVNP$ over every field $FF$.
2. *Full relative rank on all balanced words:* Let $calE_op("bal") := {a in {+k, -(k+1)}^n : a([n]) = 0}$. For every $a in calE_op("bal")$, exactly $R(k+1)$ blocks have $a_i = +k$ (contributing $R(k+1) k = d'$ distinct evaluation points after $pi_a$ drops the $(k+1)$-st coordinate) and $R k$ blocks have $a_i = -(k+1)$ (contributing $R k (k+1) = d'$ distinct evaluation points). By Lagrange interpolation over $FF_(2^t)$, the maps from ${h : deg(h) < d'}$ to row and column monomials are both bijections onto sets of size $B^(d')$, so $M_a (NW_((n, B))^((k, k+1)))$ is a $B^(d') times B^(d')$ permutation matrix of full rank over *every* field $FF$. Hence $relrk_a^FF (NW_((n, B))^((k, k+1))) = 1$ for all $a in calE_op("bal")$.
3. *Lower bound:* By Robbins' Stirling lower bound,
   $ Pr[calE_op("bal")] = binom(R(2k+1), R(k+1)) ((k+1)/(2k+1))^(R(k+1)) (k/(2k+1))^(R k) >= sqrt((2k+1)/(2 pi R k(k+1))) e^(-1/(12 R(k+1)) - 1/(12 R k)) >= 1 / (2 sqrt(n)). $
   Applying Proposition 1 with $KK = FF$ and $Q = 2 log_2 L + log_2 (8 w^2) + 1$ immediately yields Theorem 4. For $B = Theta(w^2 n)$, $log_2 D = (k+1) log_2 B = Theta(w^2 log(w n))$, so $L >= exp(Omega(n^(1\/d)))$ for constant $w$, and for $w <= (log n) \/ ((1 + epsilon) log log n)$ we have $d <= (log n) \/ (2(1 + epsilon) log log n)$ and $n^(1\/d) >= (log n)^(2 + 2 epsilon) >> (log n)^2 \/ log w$, beating Raz's $n^(Omega(log n \/ log w))$ bound. $qed$

= Strict infinite hierarchy $smVBP_(2d) subset.neq smVBP_(2d+1)$ and exact depth-$2d$ threshold (Proof of Theorem 1)

We now prove Theorem 1 for every $d >= 2$ (the $d = 1$ case was proved in Corollary 1). The proof combines three elementary ingredients with Proposition 1 over $KK = FF(Y)$: discrete 2-color necklace splitting, exact depth-$2d$ to width-$(2d+1)$ compilation, and a recursive balanced-partition polynomial $F_(d, m)(X, Y)$.

== Discrete 2-color necklace splitting and depth-$2d$ formula simulation

*Lemma 3 (Explicit balanced $m$-partition with $<= 2(m - 1)$ cuts).* _Let $k, r, m >= 1$ be integers, $ell := r(2k + 1)$, and $s := m ell$. Let $calP_(s, m)$ be the family of all ordered partitions $(U_1, dots, U_m)$ of $[s]$ into $m$ subsets of size $ell$ formed by making at most $2(m - 1)$ cuts in the linear order $1, dots, s$ and assigning each resulting interval to one of $U_1, dots, U_m$. Then:_
1. _For all $s >= 2m - 1$, $|calP_(s, m)| <= binom(s - 1, 2m - 2) m^(2m - 1) <= (s m)^(2m)$._
2. _For every word $a in {+k, -(k + 1)}^s$ with $a([s]) = 0$, there exists $(U_1, dots, U_m) in calP_(s, m)$ with $a(U_1) = dots.c = a(U_m) = 0$._

_Proof._ (1) There are $s - 1 >= 2m - 2$ gaps between adjacent elements of $[s]$. Any partition using $c <= 2m - 2$ cuts can be padded with $(2m - 2) - c$ dummy cuts at unused gaps (assigning adjacent sub-intervals to the same part), so every member of $calP_(s, m)$ is specified by choosing $2m - 2$ cut positions and labeling the $2m - 1$ resulting intervals in $[m]$. Thus $|calP_(s, m)| <= binom(s - 1, 2m - 2) m^(2m - 1) <= s^(2m - 2) m^(2m - 1) <= (s m)^(2m)$.

(2) Induction on $m >= 1$. For $m = 1$, $0$ cuts suffice with $U_1 = [s]$. For $m >= 2$, consider the $s$ cyclic intervals $I_j := {j, j + 1, dots, j + ell - 1} mod s$ of length $ell$. Since $sum_(j=1)^s a(I_j) = ell a([s]) = 0$, there exist $j_+, j_-$ with $a(I_(j_+)) >= 0$ and $a(I_(j_-)) <= 0$. If $I_j$ has $p_j$ entries equal to $+k$, then $a(I_j) = (2k + 1)(p_j - r(k + 1))$, so $a(I_j) \/ (2k + 1) in ZZ$ and changes by at most $plus.minus 1$ from $j$ to $j + 1$. By the discrete intermediate value theorem, there exists $j^*$ with $a(I_(j^*)) = 0$. Set $U_m := I_(j^*)$. Removing the cyclic interval $I_(j^*)$ introduces at most $2$ cuts in the linear order $1, dots, s$ and leaves a cyclic sequence $L'$ of length $(m - 1) ell$ with sum $0$ (wrapping from $s$ to $1$ is already the boundary of $[s]$ and adds no cut). Applying the induction hypothesis to $L'$ partitions it into balanced $U_1, dots, U_(m-1)$ using at most $2(m - 2)$ additional cuts, for at most $2 + 2(m - 2) = 2(m - 1)$ cuts in total. $qed$

*Lemma 4 (Depth-$2d$ formula to width-$(2d + 1)$ smABP simulation).* _For every $d >= 1$, every alternating depth-$2d$ ($sm Sigma Pi dots.c Sigma Pi_(2d)$) set-multilinear formula $Phi$ of size $S$ is computed by a syntactically set-multilinear ABP of width at most $2d + 1$ and length $O(S)$ over $FF$._

_Proof._ By induction on $d >= 1$, we build a width-$(2d + 1)$ smABP with unique source $s_0$ (type $B_0$) and unique sink $t_0$ (type $B_0 union.sq S(Phi)$) that multiplies any entry value $P$ on a disjoint block-set $B_0$ by $Phi$.
- *Base $d = 1$ ($Phi = sum_(r=1)^T product_(j=1)^s ell_(r, j)$):* Wire 1 holds the entry value $P$ (while $r < T$), Wire 2 accumulates completed terms (while $r > 1$), and Wire 3 multiplies $P product_(j=1)^s ell_(r, j)$ in $s$ layers before merging into Wire 2. Width $<= 3 = 2(1) + 1$, length $s T = S$.
- *Step $d - 1 -> d$ ($Phi = sum_(r=1)^T product_(j=1)^m Phi_(r, j)$):* Wire 1 holds $P$ (while $r < T$), Wire 2 accumulates completed summands (while $r > 1$), and Wires $3, dots, 2d + 1$ ($2d - 1$ wires) sequentially execute the inductively constructed width-$(2d - 1)$ smABPs for $Phi_(r, 1), dots, Phi_(r, m)$, feeding the sink of $Phi_(r, j-1)$ directly into the source of $Phi_(r, j)$ (preserving syntactic set-multilinearity because the $S(Phi_(r, j))$ are pairwise disjoint), then merging the sink of $Phi_(r, m)$ into Wire 2. Width $<= 2 + (2d - 1) = 2d + 1$, length $sum_(r, j) L(Phi_(r, j)) = O(S)$. $qed$

== Explicit polynomial family $F_(d, m)(X, Y)$ and function-field full rank

Fix $d >= 2$, set $w := 2d$, $K_w := 4w - 6 = 8d - 6$, and $k := ceil((8 K_w)^2 \/ pi) = Theta(d^2)$. For any integer $m >= max(4, 2k + 1)$, set:
- $n := (2k + 1) m^(d - 1)$ and $s_ell := (2k + 1) m^ell$ for $ell = 0, 1, dots, d - 1$ (so $s_0 = 2k + 1$, $s_(d-1) = n$, and $s_ell >= 2m - 1$ for all $ell >= 1$);
- $t := ceil(m log_2 n)$, $B := 2^t$, and $D := B^(k+1)$ (note $B >= max((8 K_w)^2, (2k+1)(k+1))$ and $D >= 4^12$);
- Fix $(2k + 1)(k + 1)$ distinct evaluation points ${alpha_(j, c) : j in [2k + 1], c in [k + 1]} subset.eq FF_(2^t)$.

Introduce $n$ disjoint $X$-blocks $X_1, dots, X_n$ of size $D = B^(k+1)$, and for each level $ell in {1, dots, d - 1}$ and each internal node address $bold(q) in [m]^(d - 1 - ell)$ of the $m$-ary tree, introduce a dedicated selector block $Y_(ell, bold(q)) := {y_(ell, bold(q), pi) : pi in calP_(s_ell, m)}$ of size $T_ell := |calP_(s_ell, m)| <= (s_ell m)^(2m) <= n^(4m)$. There are $q_Y = sum_(ell=1)^(d-1) m^(d - 1 - ell) < n$ selector blocks.

Define $G_(ell, bold(q))$ recursively for any subset $U = {u_1 < dots.c < u_(s_ell)} subset.eq [n]$ of size $s_ell$:
- *Base level ($ell = 0$, $|U| = 2k + 1$):*
  $ G_(0, bold(q)) (X_U) := NW_((2k + 1, B))^((k, k+1)) (X_U) = sum_(h in FF_(2^t)[T] \ deg(h) < k(k + 1)) product_(j = 1)^(2k + 1) x_(u_j, (h(alpha_(j, 1)), dots, h(alpha_(j, k + 1)))). $
- *Inductive level ($ell in {1, dots, d - 1}$, $|U| = s_ell$):*
  $ G_(ell, bold(q)) (X_U, Y_(<= ell, bold(q))) := sum_(pi in calP_(s_ell, m)) y_(ell, bold(q), pi) product_(j = 1)^m G_(ell - 1, (bold(q), j)) (X_(U_(pi, j)), Y_(<= ell - 1, (bold(q), j))), $
  where $(U_(pi, 1), dots, U_(pi, m))$ transfers $pi in calP_(s_ell, m)$ to $U$ via the order-preserving bijection $[s_ell] -> U$.

Set $F_(d, m)(X, Y) := G_(d - 1, epsilon)(X_([n]), Y)$. Every variable in $X$ and $Y$ is essential (Lagrange interpolation covers every $x_(i, v)$ since $k(k+1) >= k + 1$). Since $T_ell <= n^(4m) <= B^4 <= D$ ($k + 1 >= 4$) and $q_Y < n$, the total variable count satisfies $n D <= N <= 2 n D$, so $log_2 N = (k + 1) ceil(m log_2 n) + log_2 n + O(1) = Theta_d (m log_2 m)$. Each $G_(0, bold(q))$ is a depth-$2$ formula of size $(2k + 1) D^k$, and the $d - 1$ recursive $Sigma Pi$ layers give an alternating depth-$2d$ set-multilinear formula of size
$ S_(2d) <= (product_(ell = 1)^(d - 1) (m + 1) T_ell) (2k + 1) D^k <= O_d (n^(4 d m) D^k) <= O_d (D^(4d \/ (k+1) + k)) = O_d (N^(k + 1)) = poly(N) $
(as $k + 1 > 4d$). By Lemma 4, $F_(d, m)$ has a width-$(2d + 1)$ smABP of length $O_d (N^(k + 1))$.

*Lemma 5 (Full function-field relative rank on all balanced words).* _Over $KK := FF(Y)$, for every balanced word $a in calE_op("bal") = {a in {+k, -(k+1)}^n : a([n]) = 0}$, we have $relrk_a^KK (F_(d, m)(X, Y)) = 1$. Hence $EE_a [relrk_a^KK (F_(d, m)(X, Y))] >= Pr[calE_op("bal")] >= 1 / (2 sqrt(n))$._

_Proof._ Fix $a in calE_op("bal")$. Applying Lemma 3(2) top-down from $ell = d - 1$ to $ell = 1$ selects at each internal node $(ell, bold(q))$ a partition $pi^*_(ell, bold(q)) in calP_(s_ell, m)$ splitting its balanced subset $U_(bold(q))$ into $m$ balanced subsets of size $s_(ell - 1)$. Define $y_a in {0, 1}^Y subset.eq FF^Y$ by setting $y_(ell, bold(q), pi^*_(ell, bold(q))) := 1$ and all other $y_(ell, bold(q), pi) := 0$. Then $F_(d, m)(X, y_a) = product_(r = 1)^(m^(d - 1)) NW_((2k + 1, B))^((k, k+1)) (X_(A_r))$ where $A_1, dots, A_(m^(d-1))$ partition $[n]$ into balanced sets of size $2k + 1$. As in Theorem 4, each atom matrix $M_a (NW_((2k+1, B))^((k, k+1)) (X_(A_r)))$ is a $B^(k(k+1)) times B^(k(k+1))$ permutation matrix of full rank over $FF$, so multiplicativity gives $relrk_a^FF (F_(d, m)(X, y_a)) = 1$. Since $M_a (F_(d, m)(X, Y))$ has polynomial entries in $FF[Y] subset.eq KK$ (no denominators), specialization $Y |-> y_a$ cannot increase rank, giving $1 >= relrk_a^KK (F_(d, m)(X, Y)) >= relrk_a^FF (F_(d, m)(X, y_a)) = 1$. The lower bound $Pr[calE_op("bal")] >= 1/(2 sqrt(n))$ follows from Robbins' bound as in Theorem 4. $qed$

== Completion of Theorem 1

Let $calA(X, Y)$ be any non-monotone unordered width-$2d$ smABP of length $L$ computing $F_(d, m)(X, Y)$ over $FF$. Viewing $calA$ over $KK = FF(Y)$ turns every $Y$-edge into a $KK$-scalar edge while preserving width $2d$, length $L$, and syntactic set-multilinearity on $X$. Here $w = 2d$, so $floor((w - 1) \/ 2) = d - 1$. Applying Proposition 1 (with root degree $d - 1$) and Lemma 5 yields
$ Q + 1 >= min(((n log_2 D) / (8 log_2 n))^(1\/(d-1)), (n / (6 log_2 n))^(1\/(d-2))) $
(with the second term $+infinity$ for $d = 2$). Substituting $n = (2k + 1) m^(d - 1)$ and $log_2 D >= (k + 1) m log_2 n$:
- Term 1: $(((2k + 1)(k + 1)) / 8 m^d)^(1\/(d-1)) = Omega_d (m^(d \/ (d - 1)))$.
- Term 2 ($d >= 3$): $(((2k + 1) m^(d - 1)) / (6 log_2 n))^(1\/(d-2)) = Omega_d (m^((d-1)\/(d-2)) \/ (log m)^(1\/(d-2))) >> m^(d \/ (d - 1))$.

Since $Q + 1 = 2 log_2 L + log_2 (32 d^2) + 1$ and $m = Theta_d (log N \/ log log N)$, we conclude for all sufficiently large $m$:
$ log_2 L >= Omega_d (m^(d \/ (d - 1))) = Omega_d (((log N) / (log log N))^(d \/ (d - 1))), $
establishing Theorem 1. $qed$

= Strict exponential separation $smVBP_3 subset.neq smVBP_4$ on uniform block size $D = 2$ (Proof of Theorem 2)

For uniform block size $D = 2$ and even $n >= 6$, call a word $a in {+1, -1}^n$ *balanced* if $sum_(j=1)^n a_j = 0$, and denote the set of balanced words by ${+1, -1}^n_op("bal")$. For *any* subset $S subset.eq [n]$ and *any* (possibly unbalanced) restriction $w in {+1, -1}^S$, let $M_w (g)$ be the $2^(|S_+ |) times 2^(|S_- |)$ partial-derivative matrix of a set-multilinear polynomial $g(X_S)$ (where $S_+ = {j in S : w_j = +1}$, $S_- = {j in S : w_j = -1}$) and define the *relative rank*
$ relrk_w (g) := (rk(M_w (g))) / 2^(|S| \/ 2) in [0, 1]. $
This satisfies: (i) subadditivity $relrk_w (g_1 + g_2) <= relrk_w (g_1) + relrk_w (g_2)$; (ii) exact multiplicativity $relrk_a (g(X_S) h(X_(overline(S)))) = relrk_(a|_S)(g) dot relrk_(a|_(overline(S)))(h) <= 2^(-|a(S)|\/2) dot 2^(-|a(overline(S))|\/2) = 2^(-|a(S)|)$ for any balanced $a$ (since $rk(M_(a|_S)(g)) <= min(2^(|S_+|), 2^(|S_-|)) = 2^((|S| - |a(S)|)\/2)$); and (iii) the *rank-1 middle factor bound*: if $S_1 union.sq M union.sq S_3 = [n]$ and $C(X_M) = product_(j in M) ell_j (X_j)$ is a single product of linear forms, then $rk(M_(a|_M)(C)) <= 1$, so
$ relrk_a (g(X_(S_1)) C(X_M) h(X_(S_3))) <= (2^(|S_1|\/2) dot 1 dot 2^(|S_3|\/2)) / 2^(n\/2) = 2^(-|M|\/2). $

== Construction of $G_calA in smVBP_4$

For any balanced word $a in {+1, -1}^n_op("bal")$, fix an arbitrary pairing $(i_1, j_1), dots, (i_(n\/2), j_(n\/2))$ between $P = {j : a_j = +1}$ and $N = {j : a_j = -1}$, and define
$ P_a (X_1, dots, X_n) := product_(t = 1)^(n\/2) (x_(i_t, 0) x_(j_t, 0) + x_(i_t, 1) x_(j_t, 1)). $
Each factor is computed by a width-$2$ smABP of length $2$, so chaining them in series gives a width-$2$ smABP of length $n$. Moreover, $M_a (P_a) = I_2^(times.o n\/2)$, so $relrk_a (P_a) = 1$ over every field $FF$.

Given a family $calA = {a^((0)), dots, a^((M - 1))} subset.eq {+1, -1}^n_op("bal")$ of $M = 7n$ balanced words and $m = ceil(log_2 M)$, introduce $m$ binary selector blocks $Y_1, dots, Y_m$ ($|Y_t| = 2$) and define
$ G_calA (Y_1, dots, Y_m, X_1, dots, X_n) := sum_(r = 0)^(M - 1) (product_(t = 1)^m y_(t, r_t)) P_(a^((r)))(X_1, dots, X_n), $
where $(r_1, dots, r_m) in {0, 1}^m$ is the binary representation of $r$. Keeping Wire 0 as the $emptyset$-rail and Wire 1 as the full-type accumulator rail, each term $r$ multiplies $product_(t=1)^m y_(t, r_t)$ along Wire 2 ($m$ layers), executes the width-$2$ smABP for $P_(a^((r)))$ on Wires 2 and 3 ($n$ layers), and merges into Wire 1. Total width is $4$ and length is $L_4 = M(n + m) = 7n(n + m) = O(N^2)$. Specializing $Y |-> e_r$ ($y_(t, r_t) = 1$, $y_(t, 1 - r_t) = 0$) recovers $P_(a^((r)))(X)$.

== Width-$3$ boundary + width-$1$ interior decomposition

*Lemma 6 (Width-$3$ structural decomposition).* _Let $calA$ be any pruned width-$3$ smABP of length $L$ over ${Y_1, dots, Y_m, X_1, dots, X_n}$ ($n >= 6$ even). For each vertex $u$, let $tilde(S)(u) := S(u) inter [n]$. Then there exist $k <= 6$ fixed subsets $tilde(S)_1, dots, tilde(S)_k subset.eq [n]$ with $ceil(n\/3) <= |tilde(S)_i| <= floor(2n\/3)$, depending only on the graph structure of $calA$, such that for every specialization $Y |-> e_r$ (yielding $f_r (X)$) and every balanced word $a in {+1, -1}^n_op("bal")$:_
$ relrk_a (f_r) <= sum_(i = 1)^k 2^(-|a(tilde(S)_i)|) + L^2 dot 2^(-1/2 (floor(2n\/3) - ceil(n\/3))). $

_Proof._ First merge any parallel edges between the same pair of vertices in adjacent layers (since their endpoints fix the same block-set difference, summing parallel edge labels preserves syntactic set-multilinearity). Set $op("lo") := ceil(n\/3)$ and $op("hi") := floor(2n\/3)$, and classify each vertex $u$ by $|tilde(S)(u)|$ as *LOW* ($< op("lo")$), *MID* ($in [op("lo"), op("hi")]$), or *HIGH* ($> op("hi")$). Since $|tilde(S)|$ starts at $0$, ends at $n$, and increases by $0$ or $1$ per edge, every $s_0 -> t_0$ path $p$ visits MID in a nonempty contiguous interval $[ell_1 (p), ell_2 (p)]$ with $|tilde(S)(p_(ell_1 (p)))| = op("lo")$ and $|tilde(S)(p_(ell_2 (p)))| = op("hi")$.

Set $ell_op("high") := min {ell : V_ell inter op("HIGH") != emptyset}$ and $ell_op("low") := max {ell : V_ell inter op("LOW") != emptyset}$. Pruning ensures every layer $ell <= ell_op("low")$ has a LOW vertex and every layer $ell >= ell_op("high")$ has a HIGH vertex.
- *Case 1 ($ell_op("low") < ell_op("high")$):* If $ell_op("low") + 1 < ell_op("high")$, let $W := V_(ell_op("low") + 1) subset.eq op("MID")$ ($|W| <= 3$). If $ell_op("low") + 1 = ell_op("high")$, let $W := (V_(ell_op("low")) union V_(ell_op("high"))) inter op("MID")$ ($|W| <= 2 + 2 = 4$). Since $op("hi") - op("lo") + 2 >= 2$, no edge jumps from LOW to HIGH, so every $s_0 -> t_0$ path visits $W$.
- *Case 2 ($ell_op("high") <= ell_op("low")$):* For every $ell in [ell_op("high"), ell_op("low")]$, $V_ell$ contains a LOW vertex and a HIGH vertex, hence *at most one* MID vertex $m_ell$. Define
  $ W := (V_(ell_op("high") - 1) union V_(ell_op("high")) union V_(ell_op("low")) union V_(ell_op("low") + 1)) inter op("MID"). $
  Since $V_(ell_op("high") - 1)$ has a LOW vertex (if $ell_op("high") > 0$) and $V_(ell_op("low") + 1)$ has a HIGH vertex (if $ell_op("low") < L$), $|W| <= 2 + 1 + 1 + 2 = 6$.

Partition all $s_0 -> t_0$ paths into: (1) paths visiting $W$, grouped by their *first* vertex $w in W$, yielding $k = |W| <= 6$ products $g_w^op("avoid") (Y, X_(tilde(S)(w))) h_w (Y, X_([n] without tilde(S)(w)))$ whose specialization has $relrk_a <= 2^(-|a(tilde(S)(w))|)$; and (2) paths avoiding $W$ (only possible in Case 2). Any path avoiding $W$ satisfies $ell_op("high") < ell_1 (p) <= ell_2 (p) < ell_op("low")$ and must traverse the *unique* MID chain $m_(ell_1) -> m_(ell_1 + 1) -> dots.c -> m_(ell_2)$! Because parallel edges were merged, the sum of all paths with MID interval $[ell_1, ell_2]$ (at most $binom(L, 2) < L^2$ pairs) factors as $g_(ell_1)^op("low") (Y, X_(tilde(S)(m_(ell_1)))) C_(ell_1, ell_2)(Y, X_(M_(ell_1, ell_2))) h_(ell_2)^op("high") (Y, X_([n] without tilde(S)(m_(ell_2))))$, where $|M_(ell_1, ell_2)| = op("hi") - op("lo")$ and $C_(ell_1, ell_2)$ is a *single product of linear forms* along the chain. Under $Y |-> e_r$, the rank-$1$ middle factor bound gives $relrk_a <= 2^(-1/2 (op("hi") - op("lo")))$. Subadditivity completes the proof. $qed$

== Exact hypergeometric hitting bound and completion of Theorem 2

*Lemma 7 (Hypergeometric anti-concentration for all even $n >= 6574$).* _For every even integer $n >= 6574$ and every subset $S subset.eq [n]$ with $ceil(n\/3) <= |S| <= floor(2n\/3)$, a uniformly random balanced word $a in {+1, -1}^n_op("bal")$ satisfies_
$ Pr_(a ~ {+1, -1}^n_op("bal")) [ abs(a(S)) < 4 ] <= 1 / 12. $

_Proof._ Write $s := |S|$ and $n = 2m'$. Then $a(S) = 2K - s$ where $K ~ op("Hypergeometric")(n, n\/2, s)$ has $Var(K) = s(n - s)\/(4(n - 1))$, so $Var(a(S)) = s(n - s)\/(n - 1) >= 2/9 n$. For any integer $j$, $Pr[K = j] = binom(s, j) binom(n - s, n\/2 - j) \/ binom(n, n\/2)$, and $|2K - s| < 4$ holds for at most $4$ values of $K$.

We use two elementary Wallis monotonicity bounds. First, $u_r := binom(2r, r) 4^(-r) sqrt(pi r)$ satisfies $u_(r+1)^2 \/ u_r^2 = (4r^2 + 4r + 1)\/(4r^2 + 4r) > 1$ with $lim_(r -> infinity) u_r = 1$, so $binom(2r, r) < 4^r \/ sqrt(pi r)$ for all $r >= 1$; for odd $s = 2r + 1$, $binom(2r+1, r) = 1/2 binom(2r+2, r+1) < 2^s \/ sqrt(pi(s+1)\/2) < 2^s \/ sqrt(pi s\/2)$, giving $binom(s, floor(s\/2)) < 2^s \/ sqrt(pi s\/2)$ for all $s >= 1$. Second, $c_(m') := binom(2m', m') 4^(-m') sqrt(pi(m' + 1\/3))$ satisfies $c_(m'+1)^2 \/ c_(m')^2 = (12(m')^3 + 28(m')^2 + 19m' + 4)\/(12(m')^3 + 28(m')^2 + 20m' + 4) < 1$ with $lim_(m' -> infinity) c_(m') = 1$, so $binom(n, n\/2) > 2^n \/ sqrt(pi (n\/2)(1 + 2\/(3n)))$ for all even $n >= 2$. Since $s(n - s) >= 2/9 n^2$ on $[ceil(n\/3), floor(2n\/3)]$,
$ Pr[ abs(a(S)) < 4 ] <= 4 (binom(s, floor(s\/2)) binom(n - s, floor((n - s)\/2))) / binom(n, n\/2) < 4 sqrt((2n) / (pi s(n - s))) sqrt(1 + 2 / (3n)) <= 12 / sqrt(pi n) sqrt(1 + 2 / (3n)). $
For $n = 6602$, the right-hand side is $0.0833279 dots.c < 1/12 = 0.0833333 dots.c$, and since both factors decrease strictly in $n$, the bound holds for all even $n >= 6602$. For the remaining $14$ even integers $6574 <= n <= 6600$, exact rational arithmetic (`fractions.Fraction` in `verify_nonmonotone_smabp.py`) verifies $max_(ceil(n\/3) <= s <= floor(2n\/3)) Pr[ abs(a(S)) < 4 ] <= 1/12$ (with maximum $0.0833315$, while $n = 6572$ fails at $0.0833567 > 1/12$, showing $6574$ is sharp). $qed$

*Completion of Theorem 2.* By Lemma 7 and a union bound, for any fixed $6$-tuple $(S_1, dots, S_6)$ with $ceil(n\/3) <= |S_i| <= floor(2n\/3)$, $Pr_a [exists i in [6], |a(S_i)| < 4] <= 6 dot (1\/12) = 1/2$. Choosing $M = 7n$ i.i.d. uniformly random balanced words $calA = {a^((0)), dots, a^((M - 1))}$, the probability that a fixed $6$-tuple fails to be hit is at most $2^(-7n)$. Since there are at most $(2^n)^6 = 2^(6n)$ such $6$-tuples, a union bound gives failure probability $<= 2^(6n) dot 2^(-7n) = 2^(-n) < 1$. Thus there exists a fixed family $calA$ of size $M = 7n$ such that for every $6$-tuple (and hence every $k$-tuple with $k <= 6$, by padding with arbitrary sets of size $ceil(n\/3)$ if $k < 6$), some $a^((r)) in calA$ satisfies $|a^((r))(S_i)| >= 4$ for all $i$.

Now let $calA_3$ be any pruned width-$3$ smABP of length $L$ computing $G_calA$ over $FF$. Apply Lemma 6 to obtain $tilde(S)_1, dots, tilde(S)_k$ ($k <= 6$), pick $r in {0, dots, M - 1}$ with $|a^((r))(tilde(S)_i)| >= 4$ for all $i in [k]$, and specialize $Y |-> e_r$ to obtain $P_(a^((r)))$:
$ 1 = relrk_(a^((r))) (P_(a^((r)))) <= 6 dot 2^(-4) + L^2 dot 2^(-1/2 (floor(2n\/3) - ceil(n\/3))) = 3/8 + L^2 dot 2^(-1/2 (floor(2n\/3) - ceil(n\/3))). $
Rearranging yields $L^2 >= 5/8 dot 2^(1/2 (floor(2n\/3) - ceil(n\/3))) >= 5/8 dot 2^(n\/6 - 1)$, i.e., $L >= sqrt(5\/8) dot 2^(n\/12 - 1\/2)$. $qed$

= Exponential $D^(Omega(n))$ lower bounds for low widths $w = 3, 4$ (Proof of Theorem 3)

Finally, we prove the sharp exponential $D^(Omega(n))$ lower bounds of Theorem 3 for widths $w = 3, 4$ using Lemma 1, Corollary 1, and a deterministic simultaneous-imbalance lemma on the balanced slice.

*Lemma 8 (Simultaneous imbalance on the balanced slice).* _For any integer $r >= 1$, define $K_0 := 1$, $K_(j+1) := 2r K_j + 16 r^2$ ($0 <= j < r$), and $N_0 (r) := 4r K_r + 32 r^2$. For every even $n = 2m >= N_0 (r)$ and any $r$ proper nonempty subsets $S_1, dots, S_r subset.neq [n]$, there exists an equipartition $(P, Q)$ of $[n]$ such that $|S_i inter P| != |S_i inter Q|$ for all $i in [r]$._

_Proof._ Replacing $S_i$ by $[n] without S_i$ if necessary, assume $s_i := |S_i| in [1, m]$ for all $i in [r]$. Partition $[1, m]$ into $r + 1$ disjoint intervals $[K_0, K_1), dots, [K_(r-1), K_r), [K_r, m]$. By pigeonhole, some interval contains no $s_i$.
- If $[K_r, m]$ is empty, then $T := union.big_(i=1)^r S_i$ has $|T| < r K_r < m$. Placing all of $T$ into $P$ and completing $P$ arbitrarily to size $m$ gives $|S_i inter P| = |S_i| > 0 = |S_i inter Q|$ for every $i$.
- Otherwise, some $[K_j, K_(j+1))$ ($0 <= j < r$) is empty. Call $S_i$ *small* if $s_i < K_j$ and *large* if $s_i >= K_(j+1) = 2r K_j + 16 r^2$. Let $T := union.big_(S_i op("small")) S_i$, so $|T| <= r K_j < m$. Place $T$ into $P$, pick an arbitrary disjoint set $T' subset.eq [n] without T$ of size $|T|$ and place $T'$ into $Q$, and draw a uniformly random equipartition $(P', Q')$ of the remaining $n' := n - 2|T|$ elements (even). Every small $S_i$ is automatically imbalanced since $S_i subset.eq T subset.eq P$. For each large $S_i$, let $S'_i := S_i without (T union T')$ and $s'_i := |S'_i|$. Then $s'_i >= K_(j+1) - 2r K_j = 16 r^2$ and $n' - s'_i >= m - 2r K_j >= 16 r^2$, so $min(s'_i, n' - s'_i) >= 16 r^2$. For $S_i$ to be balanced, $|S'_i inter P'|$ must hit one specific target $t_i$; by the same Wallis bounds used in Lemma 7,
  $ Pr[(|S'_i inter P'| = t_i)] <= sqrt((2 n') / (pi s'_i (n' - s'_i))) sqrt(1 + 2 / (3 n')) <= sqrt(16 / (3 pi min(s'_i, n' - s'_i))) < 2 / sqrt(16 r^2) = 1 / (2r). $
  A union bound over at most $r$ large sets gives failure probability $<= r dot 1/(2r) = 1/2 < 1$, so some $(P', Q')$ imbalances all $S_i$ simultaneously. $qed$

*Proof of Theorem 3.* Let $calA(X, Y)$ be a width-$w$ smABP ($w in {3, 4}$) of length $L$ computing $f(X, Y)$ over $FF$. Viewing $calA$ over $KK = FF(Y)$ and applying Lemma 1 (pruning and hold-merging over $KK$, with $n >= N_0 (6) > 4$) identifies at most $t <= K_w$ crossing block-sets $S_1, dots, S_t subset.neq [n]$ ($K_3 = 6$, $K_4 = 10$) determined purely by the graph structure of $calA$.

By Lemma 8, choose an equipartition $(P, Q)$ of $[n]$ imbalancing all $S_1, dots, S_t$, and let $y_(P, Q) in FF^Y$ be the specialization with $r_(P, Q)(f(X, y_(P, Q))) = D^(n\/2)$. Specializing $Y |-> y_(P, Q)$ directly in $calA(X, Y)$ over $FF$ turns every $Y$-edge into an $FF$-scalar edge without altering any $X$-type $S_X (v)$; pruning, hold-merging, and applying Lemma 1 over $FF$ then yields a subset of the same crossing block-sets $S_1, dots, S_t$ (so every crossing product $A_r B_r$ remains imbalanced and satisfies $r_(P, Q)(A_r B_r) <= D^(n\/2 - 1)$) plus Class-5 interior terms over $FF$.

- *Width $w = 3$:* On $[ell_2, ell_1]$, $|V_ell^op("mid")| <= 1$, so the interior forms a single width-$1$ chain $m_(ell_2) -> dots.c -> m_(ell_1)$. Along this chain, $|S_X (m_ell)|$ is non-decreasing, so all edges from $u_a^emptyset$ entering at $|S_X (m_(a+1))| = 1$ enter the *same* single block $X_(j_1)$; hence summing all paths entering the chain yields a single linear form in $X_(j_1)$ followed by a single product of linear forms along the chain. Each exit edge $(m_(b-1), v_b^([n]))$ ($ell_2 + 2 <= b <= ell_1$, at most $L - 2$ layers) therefore contributes a rank-$<= 1$ polynomial. Thus $D^(n\/2) <= 6 D^(n\/2 - 1) + (L - 2)$, giving $L >= (1 - 6\/D) D^(n\/2) + 2$.
- *Width $w = 4$:* Lemma 1(2) gives at most $M_4 (L - 2)^2 = 2(L - 2)^2$ Class-5 terms $ell_q H_q ell'_q$, where each $H_q$ is a width-$2$ smABP on $n - 2$ blocks. By Corollary 1, $r_(P, Q)(ell_q H_q ell'_q) <= r_(P, Q)(H_q) <= 2^((n - 2) - 1) = 2^(n - 3)$. Hence
  $ D^(n\/2) <= 10 D^(n\/2 - 1) + 2(L - 2)^2 dot 2^(n - 3) = 10 D^(n\/2 - 1) + ((L - 2)^2) / 4 dot 4^(n\/2), $
  yielding $L >= 2 sqrt(1 - 10\/D) (D\/4)^(n\/4) + 2$.

*Explicit non-crossing-matching instantiation.* For even $n >= N_0 (10)$ and $D = 2^n$, let $calM_n$ be the set of $C_(n\/2) < 4^(n\/2)$ non-crossing perfect matchings on $[n]$ and define
$ tilde(F)_NCM (X, Y) := sum_(M in calM_n) y_M product_((i, j) in M) (sum_(a = 1)^D x_(i, a) x_(j, a)). $
For every equipartition $(P, Q)$ of $[n]$, matching adjacent opposite-color elements iteratively produces a non-crossing matching $M_(P, Q) in calM_n$ pairing $P$ with $Q$; setting $y_(M_(P, Q)) = 1$ and all other $y_M = 0$ yields $r_(P, Q)(tilde(F)_NCM (X, y_(P, Q))) = D^(n\/2)$. Meanwhile, $tilde(F)_NCM$ has $N = n D + C_(n\/2) = Theta(n 2^n)$ variables, a depth-$4$ ($sm Sigma Pi Sigma Pi$) formula of size $O(C_(n\/2) n D) = O(N^2)$, and by Lemma 4 a width-$5$ smABP of length $O(N^2)$, whereas Theorem 3(2) forces width-$4$ length $Omega((D\/4)^(n\/4)) = Omega(2^(n^2\/4 - n\/2)) = N^(Omega(log N))$. $qed$

= Open problems and computational verification

Three natural open problems remain:
1. *Odd-to-even separations $smVBP_(2d-1) subset.neq smVBP_(2d)$ for $d >= 3$:* Theorem 2 resolves $d = 2$ ($smVBP_3 subset.neq smVBP_4$) because a single-sum selector polynomial $G_calA$ separates width $3$ from width $4$. Any single-sum polynomial with $poly(n)$ terms already lies in $smVBP_4 subset.eq smVBP_5$, so separating $smVBP_5$ from $smVBP_6$ requires a nested product-of-sums candidate $sum_(pi in Pi) z_pi product_(b=1)^k (sum_(r=1)^m y_(b, r) P_(a^((pi, b, r)))(X^((pi, b)))) in smVBP_6$ together with a joint anti-concentration bound over product distributions $calA_1 times dots.c times calA_k$ for pairwise-disjoint subsets $T_1, dots, T_q$.
2. *Explicit derandomization of $calA$ in Theorem 2:* Replacing the probabilistic hitting family $calA$ of size $7n$ in Theorem 2 by a $poly(n)$-time explicit family of balanced words.
3. *Uniform constant block size $D = O(1)$ for all $d >= 2$:* Theorem 2 achieves uniform $D = 2$ for $w = 3$ vs. $4$, whereas Theorem 1 uses $D = B^(k+1) = N^(Omega_d (1))$.

*Computational verification.* The companion script `verify_nonmonotone_smabp.py` independently verifies all seven components: (i) exact rational (`fractions.Fraction`) hypergeometric probabilities for all $14$ even integers $6574 <= n <= 6600$ (plus failure at $n = 6572$) and the Wallis bound at $n = 6602$; (ii) the explicit width-$4$ smABP construction for $G_calA$ ($D = 2$) with full rank $8\/8$ over $FF_2$ and $FF_101$; (iii) the width-$3$ boundary + width-$1$ interior decomposition (Lemma 6) on $59$ random pruned width-$3$ smABPs covering all three regimes; (iv) discrete $2$-color necklace splitting ($<= 2(m - 1)$ cuts) on $240$ balanced words; (v) permutation-matrix full rank $64\/64$ of $NW_((3, 8))^((1, 2))$ over $FF_2$ and $FF_101$; (vi) the depth-$2d$ to width-$(2d+1)$ compiler for $d = 1, 2, 3$, the width-$3$ length-$4$ smABP for $f_2$, and the 5-class decomposition bounds on $100$ smABPs over $FF_2$ and $FF_101$; and (vii) all Robbins and multi-scale induction ratios for $w = 3, dots, 10$.

= References

#set par(hanging-indent: 1.8em, first-line-indent: 0em)
#set text(size: 8.8pt)

\[1\] M. Ben-Or and R. Cleve, _Computing algebraic formulas using a constant number of registers_, SIAM J. Comput. 21(1) (1992), 54–58.

\[2\] E. Allender and F. Wang, _On the power of algebraic branching programs of width two_, Comput. Complexity 25(1) (2016), 217–253 (conf. ICALP 2011).

\[3\] J. Dörfler and Y. Rogovskyy, _An infinite width hierarchy for monotone algebraic branching programs_, `arXiv:2611.06608`, November 2026.

\[4\] R. Raz, _Multi-linear formulas for permanent and determinant are of super-polynomial size_, J. ACM 56(2) (2009), Art. 8 (conf. STOC 2004).

\[5\] R. Raz, _Separation of multilinear circuit and formula size_, Theory of Computing 2(6) (2006), 121–135.

\[6\] N. Limaye, S. Srinivasan, and S. Tavenas, _Superpolynomial lower bounds against low-depth algebraic circuits_, FOCS 2021 / J. ACM 72 (2025).

\[7\] P. Chatterjee, D. Kush, S. Saraf, and A. Shpilka, _On the power of read-once oblivious algebraic branching programs and set-multilinear ABPs_, `arXiv:2312.15874`, 2023.

\[8\] Y. Zhu, H. Ren, and Y. Liu, _Lower bounds for interval set-multilinear algebraic branching programs_, `arXiv:2612.30968`, 2026.

\[9\] D. Kush, _Full partial-derivative rank does not force superpolynomial multilinear ABP size_, `arXiv:2604.00746`, 2026.

\[10\] H. Ren, _Unbounded-width multilinear ABPs with full rank_, `arXiv:2612.39219`, 2026.
