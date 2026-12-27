#let author = "Daniel Berlin"
#let title = "Optimal O(log n log(1/ε)) INW Seed Length for Width-3 Regular Read-Once Branching Programs"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.78in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)
#set math.equation(numbering: "(1)")

#let RR = $bb(R)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let one = $bold(1)$
#let zero = $bold(0)$
#let calP = $cal(P)$
#let calQ = $cal(Q)$
#let calU = $cal(U)$
#let Tr = $op("Tr")$
#let Var = $op("Var")$
#let osc = $op("osc")$
#let supp = $op("supp")$
#let poly = $op("poly")$
#let tildeM = $tilde(M)$
#let tildeK = $tilde(K)$
#let tildeA = $tilde(A)$
#let tildeB = $tilde(B)$
#let tildep = $tilde(p)$
#let nbi(x) = $norm(#x)_("bi")$
#let ntri(x) = $norm(#x)_(triangle)$
#let ntwo(x) = $norm(#x)_(2 -> 2)$
#let ninf(x) = $norm(#x)_(infinity -> infinity)$
#let eqnonum(body) = math.equation(block: true, numbering: none, body)

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Optimal $O(log n dot log(1\/epsilon))$ INW Seed Length for \
    Width-$3$ Regular Read-Once Branching Programs
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/inw-width3-regular-robp")[github.com/dberlin/random-agent-research/inw-width3-regular-robp]]
]

#v(0.45em)

*Abstract.* We prove that the classical Impagliazzo–Nisan–Wigderson (INW) pseudorandom generator fools every width-$3$ regular read-once branching program (ROBP) of length $n$ to error $epsilon$ with seed length $O(log n dot log(1\/epsilon))$, which is optimal within spectral analyses of the INW generator. This removes the $log log n$ factor in the $O(log n dot (log log n + log(1\/epsilon)))$ bound of Braverman, Rao, Raz, and Yehudayoff (FOCS 2010 / SICOMP 2014) for width-$3$ regular ROBPs, matches the spectral-analysis lower bound of Hoza, Pyne, and Vadhan (Algorithmica 2024) for the INW generator, and achieves this seed length via a *true* (non-negative) pseudorandom generator without resorting to negative weights.
Our analysis decomposes the dyadic INW error matrix $E_I = tildeM_I - P_I$ into its orthogonal component $F_I = Pi_perp E_I Pi_perp$ and its row-imbalance vector $g_I^T = (1\/3) one^T E_I Pi_perp$, together with the backward partition chain $K_I$ on the $3$-state quotient $S_3 \/ tilde$ of non-constant Boolean vectors. We establish three uniform $O(lambda)$ bounds independent of $n$:
(I) $ntwo(F_I) <= 72 lambda$ via a $30$-matrix universal spectral-gap classification of doubly stochastic width-$3$ transition products and a $3$-direction norm;
(II) $ninf(tildeK_I - K_I) <= C_K lambda$ via a closed finite-state automaton in a bi-weighted $4$-direction norm, verified exhaustively across all 1,174 transition inequalities with strictly outward-rounded constants (`verify_part2_automaton.py`); and
(III) $|g_I^T e_c| <= C_g lambda$ via a $2$-value oscillation-drop invariant, an exact $3\/4$ survival-gap and $2$-step contraction lemma, an exact INW imbalance-variance identity, and a $1\/2$-homogeneous Bellman super-solution on $S_3 \/ tilde$.

= Main theorem and literature calibration

== Main theorem

*Theorem 1 (Optimal INW Seed Length for Width-$3$ Regular ROBPs).* _There exist universal constants $C > 0$ and $c_0 in (0, 1)$ such that for every $n = 2^t$ ($t >= 1$), every width-$3$ regular read-once branching program (ROBP) $B$ of length $n$, every start state $s_0 in {0, 1, 2}$, and every accepting set $T subset.eq {0, 1, 2}$, the classical Impagliazzo–Nisan–Wigderson (INW) generator $D_t$ instantiated with spectral expansion parameter $lambda <= c_0$ at every level $k = 1, dots, t$ satisfies_
#eqnonum($ abs(EE_(x tilde D_t)[e_(s_0)^T M_([0, n])(x) one_T] - EE_(x tilde U_n)[e_(s_0)^T M_([0, n])(x) one_T]) <= C lambda. $)
_In particular, setting $lambda = min(c_0, epsilon\/C) = Theta(epsilon)$ (independent of $n$) yields an explicit $epsilon$-error pseudorandom generator (PRG) for width-$3$ regular ROBPs with seed length_
#eqnonum($ O(log n dot log(1\/epsilon)). $)

== Literature calibration

Table 1 situates Theorem 1 in the literature on PRGs, weighted PRGs, and derandomization for constant-width ROBPs. No prior work constructs a *true* (non-negative) PRG—and in particular no prior analysis of the classical INW generator—achieves $O(log n dot log(1\/epsilon))$ seed length for width-$3$ regular ROBPs without the $log log n$ factor of Braverman–Rao–Raz–Yehudayoff \[3\]. Our result removes this $16$-year-old $log log n$ factor for width $3$ and matches the Hoza–Pyne–Vadhan spectral-analysis lower bound \[9\], establishing optimality within spectral INW analyses.

#block(breakable: false)[
#align(center)[
#set text(size: 8.0pt)
#set par(justify: false)
#table(
  columns: (1.95in, 1.30in, 1.25in, 2.05in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.2pt,
  [*Reference*], [*Model*], [*Generator / method*], [*Seed length / bound (constant width $w$)*],
  [Nisan \[1\]; INW \[2\]], [General ROBPs], [True PRG (INW)], [$O(log^2 n + log n log(1\/epsilon))$],
  [*BRRY \[3\]*], [*Regular ROBPs*], [*True PRG (INW)*], [*$O(log n dot (log log n + log(1\/epsilon)))$*],
  [KNP \[4\]; De \[5\]; Steinke \[6\]], [Permutation ROBPs], [True PRG (INW)], [$O(log n dot log(1\/epsilon))$ (exp. in $w$)],
  [Meka–Reingold–Tal \[7\]], [General width-$3$ ROBPs], [True PRG (not INW)], [$tilde(O)(log n dot log(1\/epsilon))$ (with $poly(log log n)$)],
  [Hoza–Pyne–Vadhan \[8\]], [Unbounded-width permutation ROBPs], [True PRG (INW)], [$tilde(O)(log d + log n log(1\/epsilon))$ (single accept)],
  [Hoza–Pyne–Vadhan \[9\]], [Permutation ROBPs], [Spectral INW lower bound], [$Omega(log n log(1\/epsilon))$ within spectral INW analyses],
  [CDRST \[10\]; PV \[11\]; CL \[12\]], [Regular ROBPs], [Weighted PRG (WPRG)], [$tilde(O)(log n dot log(1\/epsilon))$ (negative weights, not a true PRG)],
  [Cheng–Wu \[13\]], [Regular / general ROBPs], [Weighted PRG (WPRG)], [WPRG via weighted pseudorandom reductions (negative weights)],
  [Cheng–Wu \[14\]], [Regular ROBPs & beyond BPL], [SC derandomization], [Deterministic space bound (not a PRG seed length)],
  [Cohen–Doron–Goldgraber \[15\]], [Permutation ROBPs (arbitrary $w$)], [True PRG (INW)], [$O((log w + log(1\/epsilon)) dot log n)$],
  [*This work*], [*Width-$3$ regular ROBPs*], [*True PRG (INW)*], [*$O(log n dot log(1\/epsilon))$* (optimal within spectral INW analyses)],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Seed lengths and derandomization bounds for constant-width ROBPs.]
]
]

= Exact definitions and setup

== Width-$3$ regular ROBPs

A width-$3$, length-$n$ ($n = 2^t$) *regular ROBP* $B$ consists of $n$ layers $i in {1, dots, n}$. Each layer $i$ is specified by two deterministic transition maps $m_i^((0)), m_i^((1)) : {0, 1, 2} -> {0, 1, 2}$ whose associated $3 times 3$ Boolean row-stochastic matrices $M_i (b)$ (with $(M_i (b))_(u, v) = one[m_i^((b))(u) = v]$) satisfy the *regularity condition* (in-degree $2$ at every vertex):
#eqnonum($ one^T (M_i (0) + M_i (1)) = 2 one^T, $)
where $one = (1, 1, 1)^T$. Exhaustive enumeration over all $3^3 times 3^3 = 729$ ordered pairs $(m^((0)), m^((1)))$ yields *exactly $90$* width-$3$ regular layers: *$36$ permutation layers* (where $M_i (0), M_i (1)$ are both permutation matrices) and *$54$ non-permutation regular layers*.

For each layer $i$, the uniform transition matrix $P_i := (1\/2)(M_i (0) + M_i (1))$ is *doubly stochastic* ($P_i one = one$ and $one^T P_i = one^T$) with entries in ${0, 1\/2, 1}$. Across all $90$ layers there are *exactly $21$* distinct matrices $P_i$.

For any interval $I = [a, b] subset.eq {0, dots, n}$ of length $|I| = b - a$ and bit string $x = (x_1, dots, x_(|I|)) in {0, 1}^(|I|)$, define
#eqnonum($ M_I (x) := M_(a+1)(x_1) M_(a+2)(x_2) dots M_b (x_(|I|)), quad P_I := EE_(x tilde U_(|I|))[M_I (x)] = P_(a+1) dots P_b. $)

== The INW generator and error decomposition

For $k = 0, 1, dots, t$, the *INW distribution* $D_k$ on ${0, 1}^(2^k)$ is defined recursively:
- $D_0 = U_1$ (uniform on ${0, 1}$).
- For $k >= 1$, let $E_k$ be a regular bipartite graph (expander) on seed space $Omega_(k-1) times Omega_(k-1)$ whose normalized adjacency operator $A_(E_k)$ satisfies $ntwo(A_(E_k)|_(one^perp)) <= lambda$. A draw $(X, Y) tilde D_k$ is generated by sampling an edge $(s, s') tilde E_k$ uniformly and outputting $(G_(k-1)(s), G_(k-1)(s'))$.

For every dyadic interval $I = [a, b]$ of length $2^k$ ($k >= 0$), define
#eqnonum($ tildeM_I := EE_(x tilde D_k)[M_I (x)], quad E_I := tildeM_I - P_I. $)
For $k >= 1$, writing $I = L compose R$ as the concatenation of its left and right dyadic halves of length $2^(k-1)$, define the *level-$k$ expander error*
#eqnonum($ Delta_I := tildeM_I - tildeM_L tildeM_R = EE_((x, y) tilde E_k)[(M_L (x) - tildeM_L)(M_R (y) - tildeM_R)]. $)
Then $tildeM_I = tildeM_L tildeM_R + Delta_I$, giving the exact matrix recursion
#eqnonum($ E_I = P_L E_R + E_L P_R + E_L E_R + Delta_I, quad E_({i}) = zero. $)

Let $Pi_perp := I_3 - (1\/3) one one^T$ be the orthogonal projection onto $one^perp subset RR^3$. Because every $M_I (x)$ is row-stochastic, $tildeM_I one = P_I one = one$, so $E_I one = zero$ and $Delta_I one = zero$ identically. Decomposing $E_I$ on the left into $one^perp$ and $op("span")(one)$ yields
#eqnonum($ E_I = F_I + one g_I^T, quad F_I := Pi_perp E_I Pi_perp, quad g_I^T := 1 / 3 one^T E_I Pi_perp. $)
Using $Pi_perp P_L = P_L Pi_perp$, $one^T P_L = one^T$, and $E_L one = zero$ (hence $E_L (one g_R^T) = zero$), the matrix recursion decouples into
$ F_I = P_L F_R + F_L P_R + F_L F_R + Pi_perp Delta_I Pi_perp, $ <eq:F-rec>
$ g_I^T = g_R^T + g_L^T P_R + g_L^T F_R + 1 / 3 one^T Delta_I Pi_perp. $ <eq:g-rec>

== The backward partition chain $K_I$ and $tildeK_I$ on $S_3 \/ tilde$

Let $S_3 := {0, 1}^3 without {zero, one}$ be the $6$ non-constant Boolean vectors in ${0, 1}^3$. Identify complements $v tilde one - v$ to obtain the $3$-element state space $S_3 \/ tilde tilde.eq {0, 1, 2}$, where state $c in {0, 1, 2}$ represents the pair ${e_c, one - e_c}$ (with $e_c$ the $c$-th standard basis vector), and adjoin an absorbing state $bot$ representing ${zero, one}$.

For any bit string $x in {0, 1}^(|I|)$ and any $c in {0, 1, 2}$, the vector $M_I (x) e_c in {0, 1}^3$ is either in ${zero, one}$ (absorbed into $bot$) or in ${e_d, one - e_d}$ for a unique $d in {0, 1, 2}$. Define the deterministic $3 times 3$ Boolean substochastic matrix $K_I (x)$ (acting *backward* on row vectors) by
#eqnonum($ (K_I (x))_(c, d) := one[M_I (x) e_c in {e_d, one - e_d}]. $)
Notice that $K_(L compose R)(x, y) = K_R (y) K_L (x)$ (reversed order). Define
#eqnonum($ K_I := EE_(x tilde U_(|I|))[K_I (x)] = K_b K_(b-1) dots K_(a+1), quad tildeK_I := EE_(x tilde D_k)[K_I (x)], $)
#eqnonum($ E_I^((K)) := tildeK_I - K_I, quad Delta_I^((K)) := tildeK_I - tildeK_R tildeK_L. $)
Then $E_I^((K))$ satisfies the exact recursion
$ E_I^((K)) = K_R E_L^((K)) + E_R^((K)) K_L + E_R^((K)) E_L^((K)) + Delta_I^((K)), quad E_({i})^((K)) = zero. $ <eq:K-rec>
Across all $90$ width-$3$ regular layers, there are *exactly $48$* distinct single-layer matrices $K_i$:
- *$21$ permutation-layer matrices* (row sums $(1, 1, 1)$, identical to the $21$ doubly stochastic matrices $P_i^T$);
- *$9$ rank-$1$ non-permutation matrices (`C2-coll`)* with row sums $(1\/2, 1\/2, 1)$ and column sums $(0, 0, 2)$ (up to permutation, $mat(0, 0, 1\/2; 0, 0, 1\/2; 0, 0, 1)$);
- *$18$ rank-$2$ non-permutation matrices (`C3-nonperm`)* with row sums $(1\/2, 1\/2, 1)$, column sums $(0, 1, 1)$, all entries in ${0, 1\/2}$, and spectral norm $sqrt(3)\/2$ (up to permutation, $mat(0, 0, 1\/2; 1\/2, 0, 1\/2; 1\/2, 0, 0)$).

== Universal expander mixing bounds

For any $lambda$-expander $E_k$ and any zero-mean vector/matrix-valued functions $X(s), Y(s')$:
1. *Scalar/vector expander mixing:* For any $u, v in RR^3$,
   #eqnonum($ |u^T Delta_I v| <= lambda sqrt(EE_(x tilde D_(k-1))[norm(u^T (M_L (x) - tildeM_L))_2^2]) sqrt(EE_(y tilde D_(k-1))[norm((M_R (y) - tildeM_R) v)_2^2]), $)
   and optimizing over basis changes (von Neumann's trace inequality) gives
   #eqnonum($ |u^T Delta_I v| <= lambda Tr(sqrt(tildeA_L^(1\/2) tildeB_R tildeA_L^(1\/2))) <= lambda sqrt(2) sqrt(Tr(tildeA_L tildeB_R)), $)
   where $tildeA_L = EE_x [(M_L (x) - tildeM_L)^T u u^T (M_L (x) - tildeM_L)]$ and $tildeB_R = EE_y [(M_R (y) - tildeM_R) v v^T (M_R (y) - tildeM_R)^T]$ (rank $<= 2$ since $(M_L (x) - tildeM_L) one = zero$).
2. *Universal operator norm bounds:* For any deterministic $3 times 3$ row-stochastic matrix $M$ and unit vectors $u, v in one^perp$:
   - $norm(u^T M)_2 <= 2\/sqrt(3)$ (attained when two entries of $u$ of the same sign collide, e.g., $u = (1\/sqrt(6))(1, 1, -2)^T$ gives $sqrt((2\/sqrt(6))^2 + (2\/sqrt(6))^2) = 2\/sqrt(3)$);
   - $norm(M v)_2 <= sqrt(2)$ (since $norm(v)_infinity <= sqrt(2\/3)$ for unit $v in one^perp$, so $norm(M v)_2^2 <= 3 dot (2\/3) = 2$).
   Since centering only decreases $L^2$ norm, for *every* dyadic interval $I$ and *every* distribution $D_(k-1)$:
   $ ntwo(Pi_perp Delta_I Pi_perp) <= sqrt(8 / 3) lambda < 2 lambda. $ <eq:Delta-F>
3. Similarly, for any $3 times 3$ Boolean substochastic matrix $K$ and any vectors $u in calU_L := {0.4 u_1, v_0, v_1, v_2}$ and $w in calU_R := {1.2 u_1, v_0, v_1, v_2}$ (defined in Section 5), $norm(u^T K)_2 <= 2\/sqrt(3)$ and $norm(K w)_2 <= sqrt(2)$, so
   $ |u^T Delta_I^((K)) w| <= sqrt(8 / 3) lambda < 2 lambda quad forall u in calU_L, w in calU_R. $ <eq:Delta-K>

= Five elementary structural lemmas

*Lemma 1 (30-Matrix Universal Spectral Gap of $P_I|_(one^perp)$).* _Let $calP$ be the multiplicative semigroup generated by the $21$ width-$3$ doubly stochastic matrices $P_i$. For any $P in calP$, let $sigma_1 (P) >= sigma_2 (P) >= 0$ be the singular values of $P|_(one^perp)$, and let $tau_1 (P) := (1\/2) max_(i, j) norm(e_i^T P - e_j^T P)_1$ be its Dobrushin ergodicity coefficient. Then:_
1. _There are *exactly $30$ matrices* in $calP$ with $sigma_1 (P) > 1\/4$:_
   - _*Class `P` ($6$ matrices):* $(sigma_1, sigma_2) = (1, 1)$, $tau_1 = 1$. These are the $6$ permutation matrices._
   - _*Class `C2` ($9$ matrices):* $(sigma_1, sigma_2) = (1, 0)$, $tau_1 = 1$. Each has a unique isolated input vertex $a$ and isolated output vertex $b$ (mapping $a |-> b$ deterministically and completely mixing the other two vertices)._
   - _*Class `C3` ($6$ matrices):* $(sigma_1, sigma_2) = (1\/2, 1\/2)$, $tau_1 = 1\/2$. These are the $6$ matrices $(1\/2)(J - Pi)$ for permutation matrices $Pi$._
   - _*Class `R1` ($9$ matrices):* $(sigma_1, sigma_2) = (1\/2, 0)$, $tau_1 = 1\/2$. Each is a product of two `C2` matrices with different isolated vertices, or a `C2` and a `C3` matrix._
2. _Every other matrix $P in calP$ belongs to *Class `S`* and satisfies $sigma_1 (P) <= 1\/4$ and $tau_1 (P) <= 1\/4$._
3. _The complete class transition table $(C(P_L), C(P_R)) |-> C(P_L P_R)$ is:_
   - _`P` with any class $X -> X$; `S` with any class $X ->$ `S`._
   - _`C2` $compose$ `C2` $->$ `C2` (if $b_L = a_R$) or `R1` (if $b_L != a_R$)._
   - _`C2` $compose$ `C3` $->$ `R1`; `C3` $compose$ `C2` $->$ `R1`._
   - _`C2` $compose$ `R1` $->$ `R1` (if $b_L$ matches the left singular vector of `R1`) or `S` (otherwise); symmetrically for `R1` $compose$ `C2`._
   - _`C3` $compose$ `C3`, `C3` $compose$ `R1`, `R1` $compose$ `C3`, `R1` $compose$ `R1` $->$ `S`._
4. _*3-direction geometry:* The three unit isolated-vertex vectors in $one^perp$,_
   #eqnonum($ v_0 = 1 / sqrt(6) (-2, 1, 1)^T, quad v_1 = 1 / sqrt(6) (1, -2, 1)^T, quad v_2 = 1 / sqrt(6) (1, 1, -2)^T, $)
   _satisfy $v_0 + v_1 + v_2 = zero$ and $chevron.l v_i, v_j chevron.r = -1\/2$ for all $i != j$._

*Proof.* Every $P_i$ has entries in ${0, 1\/2, 1}$ and is doubly stochastic, so it is either `P` ($6$), `C2` ($9$), or `C3` ($6$). Direct BFS closure of products with $sigma_1 > 1\/4$ terminates at exactly $30$ matrices: the $21$ generators plus the $9$ rank-$1$ matrices of Class `R1` (e.g., $mat(1\/2, 1\/4, 1\/4; 1\/2, 1\/4, 1\/4; 0, 1\/2, 1\/2)$ up to row/column permutation, which has $sigma_1 = 1\/2, sigma_2 = 0, tau_1 = 1\/2$). All $30 times 30 = 900$ pairwise products either remain in these $30$ matrices or drop to $sigma_1 <= 1\/4$ and $tau_1 <= 1\/4$. Since both $sigma_1$ and $tau_1$ are submultiplicative and $<= 1$ on all doubly stochastic matrices, Class `S` is closed under multiplication by $calP$ and every $P in$ `S` satisfies $sigma_1 (P) <= 1\/4$ and $tau_1 (P) <= 1\/4$. #h(1fr) $square$

*Lemma 2 (2-Value + Exact $1\/2$-Oscillation Drop Invariant).* _Let $v in RR^3$ be any $2$-valued vector (i.e., $v = alpha one plus.minus delta e_a$ for some $a in {0, 1, 2}$, $alpha in RR$, $delta > 0$, so $osc(v) := max v - min v = delta$). Then for every one of the $90$ width-$3$ regular layers $(M_i (0), M_i (1))$:_
1. _If $M_i (0) v = M_i (1) v$ (*inactive* layer on $v$): $P_i v = M_i (0) v = M_i (1) v$ is a permutation of $v$ (still $2$-valued with $osc(P_i v) = delta$)._
2. _If $M_i (0) v != M_i (1) v$ (*active* layer on $v$): $P_i v$ is still $2$-valued with $osc(P_i v) = (1\/2) delta$._
3. _*Single-active-layer bound:* If an interval $L$ has at most $1$ active layer on $e_a$, then $|g_L^T e_a| <= (2\/3) C_F lambda = 48 lambda$ (where $C_F = 72$ is the universal constant from Proposition 1, proved independently of Lemma 2(3)). In particular, if $L$ has $0$ active layers on $e_a$, or if the unique active layer on $e_a$ is the leftmost layer of $L$, then $M_L (x) e_a$ depends on at most $1$ bit of $x$, so $g_L^T e_a = 0$ identically._

*Proof.* Without loss of generality $v = e_a in S_3$. Check the $3$ types of $P_i$:
- Type `P`: $M_i (0) = M_i (1) = P_i$ (inactive; $P_i e_a = e_(a')$).
- Type `C2`: if $a$ is the isolated output vertex, both $M_i (0)$ and $M_i (1)$ map $a' |-> a$ and the other two vertices into ${0, 1, 2} without {a}$, so $M_i (0) e_a = M_i (1) e_a = e_(a')$ (inactive). Otherwise, $a$ is in the mixed pair, so $P_i e_a$ is a permutation of $(1\/2, 1\/2, 0)^T$ ($2$-valued, $osc = 1\/2$).
- Type `C3`: each row of $P_i$ averages a distinct pair of coordinates of $e_a$, giving a permutation of $(1\/2, 1\/2, 0)^T$ ($2$-valued, $osc = 1\/2$).

For (3): if $L$ has $0$ active layers on $e_a$, then $M_L (x) e_a$ is constant and $g_L^T e_a = 0$. Otherwise, let $j in L$ be the unique active layer on $e_a$. Every layer to the right of $j$ is inactive on $e_a$, mapping $e_a |-> e_(a')$ deterministically. At layer $j$, $P_j e_(a') = (1\/2)(M_j (0) e_(a') + M_j (1) e_(a'))$ is $2$-valued with odd-one-out coordinate $d$. Every layer to the left of $j$ is inactive on $P_j e_(a')$, so it must be `P`, `C2-perm`, or `C2-coll` with isolated output matching the trajectory of $d$.
- If $j$ is a *non-permutation* layer that kills one branch, then ${M_j (0) e_(a'), M_j (1) e_(a')} = {zero, one - e_d}$ (or ${one, e_d}$). Both branches have odd-one-out $d$ (or are constant), so every layer to the left of $j$ maps both branches deterministically. Thus $M_L (x) e_a$ depends only on $x_j$; since the single-bit marginal of $D_k$ is $U_1$, $g_L^T e_a = 0$. (The same holds if $j$ is the leftmost layer of $L$.)
- If $j$ is a *permutation* layer (`C2-perm` or `C3-perm`), then ${M_j (0) e_(a'), M_j (1) e_(a')} = {e_u, e_v}$ with $u, v != d$.
  - If there is *no* `C2-coll` layer to the left of $j$, then every layer to the left of $j$ is a permutation layer on the reachable states, so $one^T M_L (x) e_a = 1$ identically for all $x$ and $g_L^T e_a = 0$.
  - If there *is* a `C2-coll` layer to the left of $j$, let $j'$ be the rightmost such `C2-coll` layer. Every layer between $j'$ and $j$ is `P` or `C2-perm` with isolated output $d$, so $M_([j'+1, b])(x) e_a in {e_(u'), e_(v')}$ ($u', v' != d'$). At $j'$, `C2-coll` maps ${e_(u'), e_(v')}$ into ${zero, one - e_(d'')}$ (or ${one, e_(d'')}$). Every layer to the left of $j'$ is inactive on $P_([j', b]) e_a$ (isolated output $d''$), so it maps ${zero, one - e_(d'')}$ deterministically to ${zero, one - e_(d^*)}$ (or ${one, e_(d^*)}$). Let $delta := PP_(x tilde D_k)[M_L (x) e_a = one - e_(d^*)] - 1\/2$ (resp. $PP[M_L (x) e_a = e_(d^*)] - 1\/2$). Then $E_L e_a = plus.minus delta (one - e_(d^*))$, which yields simultaneously
    #eqnonum($ g_L^T e_a = 1 / 3 one^T E_L e_a = plus.minus 2 / 3 delta, quad F_L (Pi_perp e_a) = Pi_perp E_L e_a = minus.plus delta Pi_perp e_(d^*). $)
    Since $norm(Pi_perp e_a)_2 = norm(Pi_perp e_(d^*))_2 = sqrt(2\/3)$, Proposition 1 gives $|delta| = norm(F_L (Pi_perp e_a))_2 \/ norm(Pi_perp e_(d^*))_2 <= ntwo(F_L) <= C_F lambda = 72 lambda$, and hence $|g_L^T e_a| = (2\/3)|delta| <= (2\/3) C_F lambda = 48 lambda$. #h(1fr) $square$

*Lemma 3 (Exact $3\/4$ Gap Lemma for $K_I$).* _For every width-$3$ regular interval $I$ and every $c in {0, 1, 2}$,_
#eqnonum($ norm(e_c^T K_I)_1 in {1} union [0, 3\/4]. $)
_Moreover, if $norm(e_c^T K_I)_1 = 1$, then $one^T M_I (x) e_c = 1$ identically for all $x in {0, 1}^(|I|)$; consequently, for every distribution $D$ on ${0, 1}^(|I|)$, $norm(e_c^T tildeK_I)_1 = 1$ and $g_I^T e_c = 0$._

*Proof.* Track $p_j = e_c^T K_([j, b])$ backward from $p_b = e_c^T$. While $norm(p_j)_1 = 1$, either $p_j$ is a standard basis vector $e_a^T$ (before any mixing step), or $max(p_j) <= 1\/2$ (immediately after the first mixing permutation layer or the $1$-row $(1\/2, 0, 1\/2)$ of a `C3-nonperm` layer; since every doubly stochastic matrix preserves $max(p) <= 1\/2$, and any non-killing `C2-coll` only fixes a single-coordinate vector $e_a^T$, $max(p_j) <= 1\/2$ is preserved until the first killing layer). At the first layer $j$ where $norm(p_(j-1))_1 < 1$, $K_j$ is a non-permutation layer with row sums $(1\/2, 1\/2, 1)$:
- If $p_j = e_a^T$, then $norm(p_j K_j)_1 = 1\/2 <= 3\/4$.
- If $max(p_j) <= 1\/2$, then $norm(p_j K_j)_1 = (1\/2) norm(p_j)_1 + (1\/2)(p_j)_(c^*) <= 1\/2 + 1\/4 = 3\/4$.
Since all subsequent $K_i$ are substochastic, $norm(e_c^T K_I)_1 <= 3\/4$.

Finally, if $norm(e_c^T K_I)_1 = 1$, then $M_I (x) e_c in S_3$ for every $x in {0, 1}^(|I|)$, so $one^T M_I (x) e_c in {1, 2}$ for all $x$. Since $EE_(x tilde U_(|I|))[one^T M_I (x) e_c] = one^T P_I e_c = 1$, we must have $one^T M_I (x) e_c = 1$ for every $x in {0, 1}^(|I|)$. #h(1fr) $square$

*Lemma 4 (Universal 2-Step $3\/4$-Contraction of Killing Steps).* _Let $p in RR_(>= 0)^3$, and let $K_1, K_2$ be any two matrices in the semigroup generated by the $48$ matrices $K_i$ such that $norm(p K_1)_1 < norm(p)_1$ and $norm(p K_1 K_2)_1 < norm(p K_1)_1$. Then_
#eqnonum($ norm(p K_1 K_2)_1 <= 3 / 4 norm(p)_1. $)
_Consequently, along any nested chain of intervals with killing steps $L_(j_1), dots, L_(j_m)$, the survival probability satisfies $norm(e_c^T K_(R_(j_r)))_1 <= (3\/4)^(floor((r-1)\/2))$, so at most $m <= 2 log_(4\/3)(1\/tau) + 2$ killing levels occur before $norm(e_c^T K_(R_j))_1 <= tau$._

*Proof.* Scale $norm(p)_1 = 1$. Factor $K_1 = A M_1 B$ where $M_1$ is the first single layer in $K_1$ with $norm(p A M_1)_1 < 1$, and set $p' := p A$ ($norm(p')_1 = 1$).
- *Case 1 ($M_1$ is `C2-coll`):* $M_1$ is rank $1$ with a single non-zero column $d^*$, so $p' M_1 = s e_(d^*)^T$ with $s < 1$. Since $norm(p' M_1 B K_2)_1 < s$, Lemma 3 applied to $e_(d^*)^T (B K_2)$ gives $norm(e_(d^*)^T B K_2)_1 <= 3\/4$, hence $norm(p K_1 K_2)_1 <= (3\/4) s < 3\/4$.
- *Case 2 ($M_1$ is `C3-nonperm`):* Every entry of $M_1$ is $<= 1\/2$, so $q' := p' M_1$ satisfies $max(q') <= (1\/2) norm(p')_1 = 1\/2$. Factor $B K_2 = A' M_2 B'$ where $M_2$ is the first layer in $B K_2$ that kills mass on $q' A'$. Every layer in $A'$ is either doubly stochastic (preserving $max <= 1\/2$), `C3-nonperm` (every entry $<= 1\/2$, so $max <= (1\/2) norm(q'')_1 <= 1\/2$), or non-killing `C2-coll` (which leaves $q''$ unchanged). Thus $q'' := q' A'$ still satisfies $norm(q'')_1 <= 1$ and $max(q'') <= 1\/2$. Applying the non-permutation layer $M_2$ (row sums $(1\/2, 1\/2, 1)$) gives $norm(q'' M_2)_1 <= (1\/2) norm(q'')_1 + (1\/2) max(q'') <= 3\/4$, and substochasticity of $B'$ yields $norm(p K_1 K_2)_1 <= 3\/4$. #h(1fr) $square$

*Lemma 5 (One-Line Conservation Law).* _For any dyadic interval $I$, any suffix $R$ of $I$, and any $c in {0, 1, 2}$,_
#eqnonum($ |g_I^T e_c - g_R^T e_c| <= 2 / 3 norm(e_c^T tildeK_R)_1. $)
_More generally, if $R$ is a dyadic subinterval of $I$ such that all layers of $I$ to the right of $R$ are inactive on $e_c$ (mapping $e_c |-> e_(c')$ deterministically), then $|g_I^T e_c - g_R^T e_(c')| <= (2\/3) norm(e_(c')^T tildeK_R)_1$._

*Proof.* Write $I = L' compose R compose R'$ where $R'$ is inactive on $e_c$ ($M_(R')(z) e_c = e_(c')$ for all $z$). For every bit string $(x, y, z)$, whenever $M_R (y) e_(c') in {zero, one}$, we have $M_(L')(x) M_R (y) e_(c') = M_R (y) e_(c')$ identically. Whenever $M_R (y) e_(c') in S_3$, we have $one^T M_R (y) e_(c') in {1, 2}$ and $one^T M_(L')(x) M_R (y) e_(c') in {0, 1, 2, 3}$, so $|one^T M_(L')(x) M_R (y) e_(c') - one^T M_R (y) e_(c')| <= 2$. Taking expectation over $(x, y, z) tilde D_k$ (whose marginal on $R$ is $D_(k_R)$) and dividing by $3$ (using $one^T P_I e_c = one^T P_R e_(c') = 1$) gives $|g_I^T e_c - g_R^T e_(c')| <= (2\/3) PP_(y tilde D_(k_R))[M_R (y) e_(c') in S_3] = (2\/3) norm(e_(c')^T tildeK_R)_1$. #h(1fr) $square$

= Part I: Uniform $O(lambda)$ bound on $F_I = Pi_perp E_I Pi_perp$

*Proposition 1 (Part I).* _For all $lambda <= c_0 := 10^(-4)$ and every dyadic interval $I$ of any width-$3$ regular ROBP,_
#eqnonum($ ntwo(F_I) <= C_F lambda, quad C_F := 72. $)

*Proof.* Define the *3-direction norm* on operators $F : one^perp -> one^perp$ using the unit vectors $v_0, v_1, v_2 in one^perp$ from Lemma 1(4):
#eqnonum($ ntri(F) := max_(i, j in {0, 1, 2}) |v_i^T F v_j|. $)
Since $v_0, v_1, v_2$ are spaced at $120 degree$ in the $2$-dimensional plane $one^perp$, every $x in one^perp$ satisfies $max_i |v_i^T x| >= cos(30 degree) norm(x)_2 = (sqrt(3)\/2) norm(x)_2$, hence
$ 3 / 4 ntwo(F) <= ntri(F) <= ntwo(F). $ <eq:tri-norm>

We call an interval $I$ *left-row-collapsed on $v_a^perp$* if $(v_a^perp)^T M_I (x) = zero$ for all $x in {0, 1}^(|I|)$ (i.e., the two rows of $M_I (x)$ other than $a$ are identical for all $x$). Notice that if $I$ is left-row-collapsed on $v_a^perp$, then $v_i^T F_I = (v_i^T v_a)(v_a^T F_I) = -(1\/2) v_a^T F_I$ for all $i != a$, and prepending any `C2` interval $L$ with isolated output vertex $a$ yields $M_L (x) M_I (y) = Pi_L M_I (y)$ deterministically (where $Pi_L$ maps the isolated input vertex $a'$ of $L$ to $a$), hence $Delta_(L compose I) = zero$ and $F_L F_I = zero$.

We prove by induction on level $k >= 0$ that for every dyadic interval $I$ of length $2^k$, $ntri(F_I) <= C(I) lambda$ where:
- *Class `P`:* $F_I = zero$.
- *Class `C3`:* $F_I = zero$.
- *Class `C2`:* $ntwo(F_I) <= 3 lambda$ (and $F_I v_b = zero$ where $b$ is the isolated output vertex; if `C2-perm`, $v_a^T F_I = zero$; if `C2-coll`, $I$ is left-row-collapsed on $v_a^perp$).
- *Class `R1`:* $ntri(F_I) <= 14 lambda$ if not left-row-collapsed, and $ntri(F_I) <= 19 lambda$ if left-row-collapsed (`R1-coll`).
- *Class `S`:* $ntri(F_I) <= 50 lambda$ if not left-row-collapsed, and $ntri(F_I) <= 54 lambda$ if left-row-collapsed (`S-coll`).

By @eq:tri-norm, this implies $ntwo(F_I) <= (4\/3) dot 54 lambda = 72 lambda$ for every interval $I$. For $lambda <= c_0 = 10^(-4)$, the quadratic term in @eq:F-rec satisfies $ntri(F_L F_R) <= ntwo(F_L F_R) <= (72)^2 lambda^2 <= 0.52 lambda$; combined with @eq:Delta-F ($ntwo(Pi_perp Delta_I Pi_perp) < 2 lambda$), we have $ntwo(F_L F_R + Pi_perp Delta_I Pi_perp) <= 2.52 lambda$.

*Base case ($k = 0$):* $F_({i}) = zero$.

*Inductive step ($I = L compose R$):* We verify every transition in Lemma 1(3):
1. *$L$ or $R$ is `P`:* $M_L (x) = P_L$ (or $M_R (y) = P_R$) is constant, so $Delta_I = zero$ and $P_L$ (or $P_R$) is a signed permutation of ${v_0, v_1, v_2}$; thus $ntri(F_I)$ and left-row-collapse status are preserved exactly. (In particular, `C3` is only reachable via `P` $compose$ `C3` or `C3` $compose$ `P`, so $F_I = zero$ for all `C3`.)
2. *`C2` $compose$ `C2` $->$ `C2` (same isolated vertex $b_L = a_R$):*
   - If $R$ is `C2-coll`, $R$ is left-row-collapsed on $v_(a_R)^perp$, so $Delta_I = zero$ and $F_I = Pi_L F_R$ (unchanged, $<= 3 lambda$).
   - If $R$ is `C2-perm`, then $P_L F_R = zero$ (since $v_(a_R)^T F_R = zero$) and $F_L P_R = zero$ (since $F_L v_(b_L) = zero$), so $ntwo(F_I) <= (3 lambda)^2 + 2 lambda <= 2.01 lambda <= 3 lambda$.
3. *Entering `R1`:*
   - `C2` $compose$ `C2` $->$ `R1`: $ntri(P_L F_R + F_L P_R) <= 3 lambda + 3 lambda$, so $ntri(F_I) <= 6 lambda + 2.52 lambda = 8.52 lambda <= 14 lambda$.
   - `C2` $compose$ `C3` or `C3` $compose$ `C2` $->$ `R1`: since $F_("C3") = zero$, $ntri(F_I) <= (1\/2)(3 lambda) + 2.52 lambda = 4.02 lambda <= 14 lambda$.
4. *Self-loops on `R1`:*
   - *`C2-perm` ($a |-> b$) $compose$ `R1` $->$ `R1`:* For $i = a$, $v_a^T F_L = zero$ and $v_a^T Delta_I = zero$, so $v_a^T F_I v_j = v_b^T F_R v_j$ (unchanged, $<= 14 lambda$). For $i != a$, $v_i^T P_L = -(1\/2) v_b^T$, so $|v_i^T F_I v_j| <= (1\/2)(14 lambda) + (1\/2)(3 lambda) + 2.52 lambda = 11.02 lambda <= 14 lambda$.
   - *`C2-coll` ($a |-> b$) $compose$ `R1` $->$ `R1-coll`:* $I$ becomes left-row-collapsed on $v_a^perp$. For $i = a$, $|v_a^T F_I v_j| <= 14 lambda + (1\/2)(3 lambda) + 2.52 lambda = 18.02 lambda <= 19 lambda$; for $i != a$, $|v_i^T F_I v_j| = (1\/2)|v_a^T F_I v_j| <= 9.5 lambda$.
   - *`C2` ($a |-> b$) $compose$ `R1-coll` $->$ `R1-coll`:* Since $b$ matches the left-row-collapse vertex of `R1-coll`, $Delta_I = zero$ and $F_L F_R = zero$, so $F_I = Pi_L F_R$ (unchanged, $<= 19 lambda$).
   - *`R1` (or `R1-coll`) $compose$ `C2` ($a |-> b$) $->$ `R1` (or `R1-coll`):* For $j = b$, $F_R v_b = zero$ and $Delta_I v_b = zero$, so $v_i^T F_I v_b = v_i^T F_L v_a$ (unchanged, $<= 14 lambda$ or $19 lambda$). For $j != b$, $P_R v_j = -(1\/2) v_a$, so $|v_i^T F_I v_j| <= (1\/2)(19 lambda) + (1\/2)(3 lambda) + 2.52 lambda = 13.52 lambda <= 14 lambda$.
5. *Entering or staying in `S` (without `C2`):* Using $ntri(P_L F_R) <= sigma_1 (P_L) ntwo(F_R) <= (4\/3) sigma_1 (P_L) ntri(F_R)$:
   - `S` $compose$ `S`: $2 dot (1\/4) dot (4\/3)(54 lambda) + 2.52 lambda = 38.52 lambda <= 50 lambda$.
   - `S` $compose$ `R1` (or `R1` $compose$ `S`): $(1\/4) dot (4\/3)(19 lambda) + (1\/2) dot (4\/3)(54 lambda) + 2.52 lambda <= 44.86 lambda <= 50 lambda$.
   - `S` $compose$ `C3` (or `C3` $compose$ `S`): $(1\/2) dot (4\/3)(54 lambda) + 2.52 lambda = 38.52 lambda <= 50 lambda$.
   - `R1` $compose$ `R1` $->$ `S`: $2 dot (1\/2) dot (4\/3)(19 lambda) + 2.52 lambda <= 27.86 lambda <= 50 lambda$.
   - `R1` $compose$ `C3` or `C3` $compose$ `R1` $->$ `S`: $(1\/2) dot (4\/3)(19 lambda) + 2.52 lambda <= 15.19 lambda <= 50 lambda$.
   - `C3` $compose$ `C3` $->$ `S`: $2.52 lambda <= 50 lambda$.
   - `C2` $compose$ `R1` or `R1` $compose$ `C2` $->$ `S`: $(4\/3)(19 lambda) + (1\/2)(3 lambda) + 2.52 lambda <= 29.36 lambda <= 50 lambda$.
6. *Self-loops on `S` with `C2`:*
   - *`C2-perm` ($a |-> b$) $compose$ `S` $->$ `S`:* For $i = a$, $v_a^T F_I v_j = v_b^T F_R v_j$ (unchanged, $<= 50 lambda$; if $R$ was `S-coll` with $b$ matching its collapse vertex, $Delta_I = zero$ so unchanged $<= 54 lambda$; if $b$ differs from its collapse vertex, $|v_b^T F_R v_j| <= (1\/2)(54 lambda) = 27 lambda <= 50 lambda$). For $i != a$, $|v_i^T F_I v_j| <= (1\/2)(54 lambda) + (1\/4)(3 lambda) + 2.52 lambda = 30.27 lambda <= 50 lambda$.
   - *`C2-coll` ($a |-> b$) $compose$ `S` $->$ `S-coll`:* If $R$ is `S-coll` with collapse vertex $b$, $Delta_I = zero$ so unchanged ($<= 54 lambda$). Otherwise, $|v_b^T F_R v_j| <= 50 lambda$ (if $R$ is `S-plain`) or $<= 27 lambda$ (if $R$ is `S-coll` with collapse vertex $!= b$), so $|v_a^T F_I v_j| <= 50 lambda + (1\/4)(3 lambda) + 2.52 lambda = 53.27 lambda <= 54 lambda$, and for $i != a$, $|v_i^T F_I v_j| = (1\/2)|v_a^T F_I v_j| <= 27 lambda$.
   - *`S` (or `S-coll`) $compose$ `C2` ($a |-> b$) $->$ `S` (or `S-coll`):* Left-row-collapse is preserved. For $j = b$, $v_i^T F_I v_b = v_i^T F_L v_a$ (unchanged, $<= 50 lambda$ or $54 lambda$). For $j != b$, $|v_i^T F_I v_j| <= (1\/2)(54 lambda) + (1\/4)(3 lambda) + 2.52 lambda = 30.27 lambda <= 50 lambda$.

This closes the induction for all dyadic intervals $I$. #h(1fr) $square$

= Part II: Uniform $O(lambda)$ bound on $E_I^((K)) = tildeK_I - K_I$

*Proposition 2 (Part II).* _There exist universal constants $C_K := 2.267 times 10^9$ and $c_1 in (0, c_0]$ such that for all $lambda <= c_1$ and every dyadic interval $I$ of any width-$3$ regular ROBP,_
#eqnonum($ ninf(tildeK_I - K_I) <= C_K lambda. $)

*Proof.* Define the *bi-weighted 4-direction norm* on $3 times 3$ matrices $E$ using $w_L := 0.4$, $w_R := 1.2$, $calU_L := {0.4 u_1, v_0, v_1, v_2}$, and $calU_R := {1.2 u_1, v_0, v_1, v_2}$ (where $u_1 = (1\/sqrt(3)) one$):
#eqnonum($ nbi(E) := max_(u in calU_L, w in calU_R) |u^T E w|. $)
Since $norm(u)_2 <= 1$ for all $u in calU_L$ and $norm(w)_2 <= 1.2$ for all $w in calU_R$ (tight at $E = v_0 u_1^T$, where $nbi(E) = 1.2$ and $ntwo(E) = 1$), we have $nbi(E) <= 1.2 ntwo(E)$. Conversely, writing $x = (u_1^T x) u_1 + x_perp$ gives $norm(x)_2 <= sqrt(w_L^(-2) + 4\/3) norm(x)_(calU_L)$ and $norm(y)_2 <= sqrt(w_R^(-2) + 4\/3) norm(y)_(calU_R)$, hence
$ nbi(E) <= 1.2 ntwo(E), quad ntwo(E) <= 3.9214 nbi(E), quad ninf(E) <= sqrt(3) ntwo(E) <= 6.7921 nbi(E), $ <eq:bi-equiv>
where both upper constants are strictly outward-rounded ($sqrt((w_L^(-2) + 4\/3)(w_R^(-2) + 4\/3)) = 3.92139... < 3.9214$ and $sqrt(3) dot 3.92139... = 6.79205... < 6.7921$). By @eq:Delta-K, $nbi(Delta_I^((K))) <= sqrt(8\/3) lambda < 2 lambda$. Choosing $c_1 <= min(c_0, 1 \/ (4 (3.9214 dot 1.26 C_"Sm")^2))$ ensures the quadratic term in @eq:K-rec satisfies
#eqnonum($ nbi(E_R^((K)) E_L^((K))) <= 1.2 ntwo(E_R^((K))) ntwo(E_L^((K))) <= 1.2 (3.9214 dot 1.26 C_"Sm" lambda)^2 <= 0.3 lambda <= 0.5 lambda, $)
so $nbi(E_R^((K)) E_L^((K)) + Delta_I^((K))) <= 2.3 lambda <= 2.5 lambda$.

== Exact bi-weighted operator norms of all semigroup classes

Let $norm(K)_("bi", L) := sup_(nbi(E) <= 1) nbi(K E)$ and $norm(K)_("bi", R) := sup_(nbi(E) <= 1) nbi(E K)$. Evaluating over the $12$ extreme points of ${x : norm(x)_(calU_L) <= 1}$ and ${y : norm(y)_(calU_R) <= 1}$ (and rounding every numerical upper bound strictly outward to $4$ decimal places in `verify_part2_automaton.py`) yields:
1. *All $21$ `Perm` matrices:* $norm(K)_("bi", L) = norm(K)_("bi", R) = 1$. On $one^perp$, `C2-perm` fixes $v_a$ and contracts $v_j$ ($j != a$) by $1\/2$; `C3`, `R1`, and `S` contract all $v_j$ by $<= 1\/sqrt(3) < 0.5774 < 0.58$.
2. *All `Iso-split` matrices* ($|S(I)| = 1$, unique $1$-row has $max <= 1\/2$, generated by `C3-nonperm` and `C2-coll` $dot$ `Perm` with `Perm` on either side):
   $ norm(K)_("bi", L) <= 0.8553, quad norm(K)_("bi", R) <= 0.9496. $ <eq:iso-split>
3. *All $9$ `C2-coll` matrices:* $norm(K)_("bi", R) <= 1.1191$, and on the left, for any $E$ with $|(w_L u_1)^T E w| <= b_u$ and $|v_i^T E w| <= b_v$ (for all $i, w in calU_R$):
   #eqnonum($ |(w_L u_1)^T K E w| <= 2 / 3 b_u + (2 w_L sqrt(2)) / 3 b_v <= 0.6667 b_u + 0.3772 b_v quad ("exact at" (1, 1): <= 1.0438), $)
   #eqnonum($ |v_i^T K E w| <= 1 / (3 sqrt(2) w_L) b_u + 1 / 3 b_v <= 0.5893 b_u + 0.3334 b_v quad ("exact at" (1, 1): <= 0.9226), $)
   and $|e_c^T E w| <= (1\/(w_L sqrt(3)) + sqrt(2\/3)) max(b_u, b_v) <= 2.2599 max(b_u, b_v)$.
4. *All $|S(I)| = 0$ matrices (`Mid_r` and `Small`, where $ninf(K_I) <= 3\/4$):*
   Every matrix $K_I$ containing a non-permutation layer satisfies $one^T K_I one <= 2$ (since all $27$ non-permutation generators have $one^T K_i one = 2$ and all $21$ permutation generators preserve $one^T K_i = one^T$).
   - *Semigroup factorization for $r = 1, 2$:*
     - If $K_I$ contains no `C2-coll` layer, it contains $>= 1$ `C3-nonperm` layer, so $norm(K_I)_("bi", L) <= 0.8553$ and $norm(K_I)_("bi", R) <= 0.9496$.
     - If $K_I$ contains a `C2-coll` layer, factoring at the leftmost (resp. rightmost) `C2-coll` layer shows $norm(K_I)_("bi", R) <= 0.9524$ *always*, and $norm(K_I)_("bi", L) <= 0.8927$ *always* except when $K_I = K_("Perm(mix)") K_("Ic") K'$ (denoted *PM*), in which case `Perm(mix)` leaves $u_1$ unchanged and halves the $v_i$-component of $(1\/2, 1\/2, 1)^T$, giving $|(w_L u_1)^T K_I E w| <= 0.6667 b_u + 0.3772 b_v$ (at $(1, 1)$: $<= 1.0438$) and $|v_i^T K_I E w| <= 0.2947 b_u + 0.1667 b_v$ (at $(1, 1)$: $<= 0.4613$).
   - *Exact universal LP polytope bounds for $r >= 3$:* Over the entire polytope ${K >= 0 : K one <= (3\/4)^r one, one^T K one <= 2}$, exact LP (strictly outward-rounded UP) gives:
     - $r = 3$: $norm(K)_("bi", L) <= 0.7785$, $norm(K)_("bi", R) <= 0.6705$;
     - $r = 10$ (*`Small`*): $norm(K)_("bi", L) <= 0.1040$, $norm(K)_("bi", R) <= 0.0895$.
5. *Rank-$1$ `Lcoll(d*)` right-contractions:* If $E = z e_(d^*)^T$ is rank $1$ in column $d^*$, then $norm(e_(d^*))_(calU_R) = 2\/sqrt(6) <= 0.8165$. Multiplying on the right by any `Perm` mixing $d^*$ or any `Iso-split` gives $norm(e_(d^*)^T K)_(calU_R) \/ norm(e_(d^*))_(calU_R) <= w_R \/ sqrt(2) <= 0.8486$; multiplying by `C2-coll` with $c^* != d^*$ gives ratio $<= 0.5000$; multiplying by any $|S| = 0$ matrix ($ninf(K) <= 3\/4$) gives ratio $<= 0.7500$.

== Complete closed finite-state automaton $calQ$

We partition all dyadic intervals $I$ into the closed finite state set $calQ$ consisting of:
1. *`Perm`* ($|S(I)| = 3$): $b_u = 0$, $b_v = 72$ (by Proposition 1, since $E_I^((K)) = F_I^T$).
2. *`Iso-coll`* ($|S(I)| = 1$, deterministic $1$-row $c^* |-> d^*$, rank $1$): $b_u = b_v = 3$. For every $x$, $e_(c^*)^T K_I (x) = e_(d^*)^T$ and $(e_a^T + e_b^T) K_I (x) = e_(d^*)^T$ (since `C2-coll` collapses ${a, b}$, so exactly one of ${e_a, e_b}$ survives on every $x$). Hence $e_(c^*)^T E_I^((K)) = zero$ and $(e_a^T + e_b^T) E_I^((K)) = zero$ identically; under `Iso-coll` $compose$ `C2-perm` (fixing $c^*$), $K_R E_L^((K)) = zero$ and $E_R^((K)) K_L = zero$, so $nbi(E_I^((K))) <= 2.5 lambda <= 3 lambda$.
3. *`Iso-split`* ($b_u = b_v = 200$) and *`Iso-split-Rcoll(c*)`* ($b_u = 220, b_v = 200, b_c = 460, b_a = 310$, where $b_c = max_(w in calU_R) |e_(c^*)^T E w|$ and $b_a = max_(a != c^*, w in calU_R) |e_a^T E w|$):
   - Self-loops with `Perm` preserve $u_1$ (and $b_(c, u)$) with zero new error and contract $v_i, v_j, b_(c, v)$ by $<= 0.58$ ($0.58 dot 200 + 70.9 = 186.9 <= 200$; $0.58 dot 460 + 2.2599 dot 70.9 <= 427.1 <= 460$).
   - `Iso-split` $compose$ `Iso-coll` $->$ `Iso-split-Rcoll(c*)`: exact pass-through on row $c^*$ ($b_c <= 2.2599 dot 200 = 451.98 <= 460$), $1\/2$-contraction on rows $a, b$ ($b_a <= 225.99 + 2.2599 dot 5.4 <= 238.2 <= 310$), $b_u <= 1.0438 dot 200 + 5.4 = 214.16 <= 220$, $b_v <= 0.9226 dot 200 + 5.4 = 189.92 <= 200$.
   - `Iso-split-Rcoll(c*)` $compose$ `Iso-coll(same)` stays in `Iso-split-Rcoll(c*)` (row $c^*$ unchanged, rows $a, b$ reset to $<= 0.5 b_c + 2.2599 dot 5.4 <= 242.3 <= 310$); `Iso-split-Rcoll(c*)` $compose$ `Iso-coll(diff)` or `Perm(mix c*)` drops all row sums to $<= 3\/4$ and enters `Mid_1`.
4. *Buckets $B_r$ ($r = 1, dots, 9$ for `Mid_r`: $(3\/4)^(r+1) < ninf(K_I) <= (3\/4)^r$, and $r = 10$ for `Small`: $ninf(K_I) <= (3\/4)^(10)$):*
   Each bucket $B_r$ has scale $C_r$ and *6 sub-states* (explicitly tracking all `Lcoll`, `Rcoll`, `LRcoll`, and `Perm`-mixed states):
   - *`S0` (`plain`):* $(b_u, b_v) = (1.00, 1.00) C_r$.
   - *`S1` (`Lcoll(d*)`):* rank-$1$ column $d^*$; $(b_u, b_v) = (1.16, 1.16) C_r$.
   - *`S2` (`Rcoll(c*)`):* $(b_u, b_v, b_(v, !=), b_c, b_a) = (1.08, 0.95, 0.52, 2.30, 1.25) C_r$, where $b_(v, !=)$ bounds $|v_i^T E w| \/ lambda$ for $i != c^*$ (using $|v_i^T K_("Ic") E w| = (1\/2)|v_(c^*)^T K_("Ic") E w| <= 0.4613 C_r$ on entry, and handling `S2` $compose$ `C2-perm(mix c*)` $->$ `S3` where $v_a^T K_R = v_a^T$ for the isolated vertex $a != c^*$, giving $|v_a^T E_I w| <= 0.52 C_r < 0.62 C_r$).
   - *`S3` (`Rcoll-Perm`):* $(b_u, b_v) = (1.08, 0.62) C_r$.
   - *`S4` (`LRcoll(d*, c*)`):* rank-$1$ column $d^*$; $(b_u, b_v, b_(v, !=), b_c, b_a) = (1.26, 1.10, 0.60, 2.66, 1.45) C_r$ (analogously giving $|v_a^T E_I w| <= 0.60 C_r < 0.72 C_r$ under `S4` $compose$ `C2-perm(mix c*)` $->$ `S5`).
   - *`S5` (`LRcoll-Perm(d*)`):* rank-$1$ column $d^*$; $(b_u, b_v) = (1.26, 0.72) C_r$.

*Exhaustive machine verification (`verify_part2_automaton.py`).*
With explicit bucket scales
#eqnonum($ C_(1..9) = [46428, 122618, 227833, 355813, 522252, 744375, 1045323, 1456573, 2021233], $)
#eqnonum($ C_(10) = C_"Sm" = 264 thin 864 thin 873 approx 2.6486 times 10^8, $)
our Python verifier exhaustively checks *all 1,174 transition inequalities* using strictly outward-rounded upper bounds on every operator norm, contraction ratio, LP polytope bound, and norm-conversion factor (including `e_norm_L = 2.2599`, `rat_Lcoll_mix = 0.8486`, `R_ic = 1.1191`, and all $b_(v, !=)$ transitions on `S2`/`S4`), covering:
- Every bucket $B_r$ ($r = 1, dots, 10$) composed on left or right with `Perm`, `Iso-split`, and `Iso-coll` (all $6$ sub-states `S0..S5`, including same/different isolated vertices and `Perm`-fixing/`Perm`-mixing transitions);
- Every `Mid_a` $compose$ `Mid_b` $-> B_(min(a+b, 10))$ (using exact submultiplicativity $ninf(K_R K_L) <= ninf(K_R) ninf(K_L) <= (3\/4)^(a+b)$);
- Every `Small` $compose$ `Small` $-> B_(10) ("S0")$;
- Every `Mid_r` $compose$ `Small` $-> B_(10)$ and `Small` $compose$ `Mid_r` $-> B_(10)$ (including both non-PM and PM `Perm(mix)` $dot$ `C2-coll` subcases for $r <= 2$, where PM maps `S0`/`S2` $->$ `S3`, `S1`/`S4` $->$ `S5`, `S3` $->$ `S0`, and `S5` $->$ `S1`).

All 1,174 inequalities pass with *0 failures* and strictly positive minimum relative margin *$0.1455\%$* (tightest case: `S2 o Mid_2(PM) -> S3 (bu)`). By @eq:bi-equiv, $ninf(tildeK_I - K_I) <= 6.7921 dot 1.26 C_"Sm" lambda <= 2.267 times 10^9 lambda = C_K lambda$. #h(1fr) $square$

= Part III: Uniform $O(lambda)$ bound on $g_I^T = (1\/3) one^T E_I Pi_perp$

== Exact INW variance identity and Bellman super-solution

*Lemma 6 (Exact INW Imbalance Variance Identity).* _For any interval $L$, any distribution $D$ on ${0, 1}^(|L|)$, and any $a in {0, 1, 2}$, let $eta_(L, a) := one^T (tildeM_L - P_L) e_a = 3 g_L^T e_a$. Then_
$ Var_(x tilde D)(1 / 3 one^T M_L (x) e_a) = 2 / 9 (1 - norm(e_a^T tildeK_L)_1) + 1 / 9 (eta_(L, a) - eta_(L, a)^2). $ <eq:var-id>

*Proof.* Set $X(x) := one^T M_L (x) e_a in {0, 1, 2, 3}$ and $I_"alive" (x) := one[M_L (x) e_a in S_3] = one[X(x) in {1, 2}]$. Checking all four values $X in {0, 1, 2, 3}$ verifies the pointwise identity $(X - 1)(X - 2) = 2(1 - I_"alive")$, i.e., $X^2 = 3 X - 2 + 2(1 - I_"alive")$. Taking expectation over $x tilde D$ with $mu := EE_D [X] = 1 + eta_(L, a)$ and $EE_D [I_"alive"] = norm(e_a^T tildeK_L)_1$ gives
#eqnonum($ Var_D (X) = 2(1 - norm(e_a^T tildeK_L)_1) + (3 mu - 2 - mu^2) = 2(1 - norm(e_a^T tildeK_L)_1) + (mu - 1)(2 - mu) = 2(1 - norm(e_a^T tildeK_L)_1) + eta_(L, a) - eta_(L, a)^2. $)
Dividing by $9$ yields @eq:var-id. #h(1fr) $square$

*Lemma 7 (Bellman Super-Solution on $S_3 \/ tilde$).* _For $p in RR_(>= 0)^3$, let $s = norm(p)_1$ and $r = s - norm(p)_infinity in [0, (2\/3) s]$, and define the $1\/2$-homogeneous function_
#eqnonum($ Gamma(p) := 21 sqrt(s) + g(r, s), quad g(r, s) := 3 sqrt(r) - 3 sqrt(2) r / sqrt(s) quad (Gamma(zero) := 0). $)
_Then for every $p in RR_(>= 0)^3$ and every one of the $48$ width-$3$ regular matrices $K$ on $S_3 \/ tilde$,_
#eqnonum($ Gamma(p) - Gamma(p K) >= sqrt(norm(p)_1 - norm(p K)_1). $)
_Consequently, for any sequence of intervals $L_(j_1), dots, L_(j_m)$ along a nested chain with $p_(j_r) = e_c^T K_(R_(j_r))$,_
#eqnonum($ sum_(r=1)^m sqrt(norm(p_(j_r))_1 - norm(p_(j_r) K_(L_(j_r)))_1) <= Gamma(e_c) = 21. $)

*Proof.* By $1\/2$-homogeneity and coordinate symmetry, scale $s = norm(p)_1 = 1$ (trivial if $p = zero$). Observe that on $[0, 2\/3]$, $g(t, 1) = 3 sqrt(t)(1 - sqrt(2 t))$ satisfies: (a) $g(t, 1) >= 0$ for $t in [0, 1\/2]$ with maximum $g(1\/8, 1) = 3\/(4 sqrt(2)) < 0.5304$; (b) $g(t, 1)$ is strictly decreasing on $[1\/8, 2\/3]$, with $g(1\/2, 1) = 0$ and $g(t, 1) >= g(2\/3, 1) = sqrt(6) - 2 sqrt(2) > -0.3790$ for $t in [1\/2, 2\/3]$. Also $21(1 - sqrt(1 - d)) = 21 d \/ (1 + sqrt(1 - d)) >= (21\/2) d$ for $d in [0, 1]$. We check the three families of the $48$ matrices $K$:
1. *`Perm` ($21$ doubly stochastic matrices):* Here $s' = 1$, $d = 0$, and $r' >= r$. If $K$ is `P` or `C2-perm` mixing the two smallest coordinates of $p$, then $r' = r$ and $Gamma(p) - Gamma(p K) = 0$. Otherwise, $K$ mixes $norm(p)_infinity$ with another coordinate, so $norm(p K)_infinity <= 1\/2$, hence $r' >= 1\/2$. If $r <= 1\/2$, then $g(r, 1) >= 0 >= g(r', 1)$; if $r > 1\/2$, then $r' >= r > 1\/2$ and monotonicity on $[1\/8, 2\/3]$ gives $g(r, 1) >= g(r', 1)$.
2. *`C2-coll` ($9$ rank-$1$ matrices):* Up to permutation, $p = (a, b, c)$ and $p K = (0, 0, c + (a + b)\/2)$, so $r' = 0$, $g(r', s') = 0$, and $d = (a + b)\/2 in [0, 1\/2]$.
   - If $r <= 1\/2$ (so $g(r, 1) >= 0$): for $d >= 0.01$, $21(1 - sqrt(1 - d)) >= (21\/2) d >= (21\/20) sqrt(d) > sqrt(d)$; for $d < 0.01$, $c = 1 - 2 d > 0.98$ is the unique maximum, so $r = 2 d$ and $g(2 d, 1) = sqrt(d)(3 sqrt(2) - 6 sqrt(2) sqrt(d)) >= 3.39 sqrt(d) > sqrt(d)$.
   - If $r > 1\/2$: then $c <= 1 - r < 1\/2$, so $d = (1 - c)\/2 > 1\/4$, and $21(1 - sqrt(1 - d)) - sqrt(d) + g(r, 1) >= 21(1 - sqrt(3\/4)) - 1\/2 - 0.3790 > 1.93 > 0$.
3. *`C3-nonperm` ($18$ rank-$2$ matrices):* Up to permutation, $p = (a, b, c)$ and $p K = ((b + c)\/2, 0, (a + b)\/2)$, so $d = (a + c)\/2 in [0, 1\/2]$, $b = 1 - 2 d$, $s' = 1 - d$, and $r' = (b + min(a, c))\/2 in [(1 - 2 d)\/2, s'\/2]$.
   - If $d >= 0.12$: $21(1 - sqrt(1 - d)) - sqrt(d) >= 21(1 - sqrt(0.88)) - sqrt(0.12) > 0.953 > 0.3790 + 0.5304 sqrt(0.88) >= g(r', s') - g(r, 1)$.
   - If $d < 0.12$: $b = 1 - 2 d > 0.76$ is the unique maximum, so $r = 2 d$, and $r' \/ s' >= (1 - 2 d) \/ (2(1 - d)) > 0.43 > 1\/8$. Since $g(dot, s')$ is decreasing on $[s'\/8, s'\/2]$,
     #eqnonum($ g(r', 1 - d) <= g((1 - 2 d) / 2, 1 - d) = 3 / sqrt(2) sqrt(1 - 2 d) / sqrt(1 - d) dot d / (sqrt(1 - d) + sqrt(1 - 2 d)) <= 3 / (2 sqrt(2) sqrt(0.76)) d < 1.22 d. $)
     Combining with $21(1 - sqrt(1 - d)) >= 10.5 d$ and $g(2 d, 1) = 3 sqrt(2) sqrt(d) - 6 sqrt(2) d$ yields
     #eqnonum($ Gamma(p) - Gamma(p K) - sqrt(d) >= (3 sqrt(2) - 1) sqrt(d) + (10.5 - 6 sqrt(2) - 1.22) d > 3.24 sqrt(d) + 0.79 d >= 0. $)

Finally, telescoping $Gamma(p_(j_r)) - Gamma(p_(j_(r+1))) >= Gamma(p_(j_r)) - Gamma(p_(j_r) K_(L_(j_r))) >= sqrt(norm(p_(j_r))_1 - norm(p_(j_r) K_(L_(j_r)))_1)$ (using $Gamma(p) >= Gamma(p K)$ for any intervening layers between $I_(j_r)$ and $R_(j_(r+1))$ and subadditivity of $sqrt(dot)$ across single layers of $L_(j_r)$) yields $sum_(r=1)^m sqrt(norm(p_(j_r))_1 - norm(p_(j_r) K_(L_(j_r)))_1) <= Gamma(e_c) = 21$. #h(1fr) $square$

== Closing the induction for $g_I^T$

*Proposition 3 (Part III).* _Let $C_g := 8 C_K + 396$, and choose $c_2 in (0, c_1]$ small enough that for all $lambda <= c_2$:_
#eqnonum($ 24 C_g lambda <= 1, quad C_K lambda <= 1 / 8, quad m(lambda) dot sqrt(3) C_F lambda <= 1 / 6, quad m(lambda) sqrt(2 C_K lambda) <= 1, $)
_where $m(lambda) := 2 log_(4\/3)(1\/(C_K lambda)) + 2$. Then for every dyadic interval $I$ of any width-$3$ regular ROBP and every $c in {0, 1, 2}$,_
#eqnonum($ |g_I^T e_c| <= C_g lambda. $)

*Proof.* We induct on the level $k >= 0$ of $I$ (base case $k = 0$: $g_({i}) = zero$). Assume the bound holds for all dyadic intervals of length $< 2^k$, and fix $I$ of length $2^k$ and $c in {0, 1, 2}$.

*Step 1 (Unrolling along the dyadic path to the rightmost active layer $i_1$).*
If $I$ has no active layer on $e_c$, then $g_I^T e_c = 0$. Otherwise, let $i_1 in I$ be the *rightmost* active layer on $e_c$, and follow the unique path of dyadic intervals $I = J_s supset J_(s-1) supset dots supset J_0 = {i_1}$ down to ${i_1}$. At each node $J = L compose R$ along this path:
- If $i_1 in L$: every layer in $R$ is inactive on $e_c$, so $M_R (y) e_c = e_(c')$ deterministically for all $y$; hence $g_R^T e_c = 0$, $F_R e_c = 0$, $Delta_J e_c = 0$, and $g_J^T e_c = g_L^T e_(c')$ (exact pass-through).
- If $i_1 in R$: $R$ contains $i_1$, so $R$ has *at least $1$ active layer* on $e_c$. By @eq:g-rec,
  #eqnonum($ g_J^T e_c = g_R^T e_c + g_L^T (Pi_perp P_R e_c) + g_L^T (F_R e_c) + 1 / 3 one^T Delta_J e_c. $)
Let $I_1 subset I_2 subset dots subset I_q$ ($I_j = L_j compose R_j$) be the subsequence of nodes on this path where $i_1 in R_j$ (relabeling the deterministic state $e_(c')$ at the right end of $R_j$ as $e_c$ without loss of generality). Every $R_j$ has $>= 1$ active layer on $e_c$, so $osc(P_(R_j) e_c) <= 1\/2$ by Lemma 2.

*Step 2 (Truncation at $j^*$ via the conservation law).*
Let $j^* in {1, dots, q}$ be the first index with $norm(e_c^T tildeK_(R_(j^*)))_1 <= 2 C_K lambda$ (or $j^* = q + 1$ with $R_(q+1) = I$ if none exists). By Lemma 5,
$ |g_I^T e_c - g_(R_(j^*))^T e_c| <= 2 / 3 (2 C_K lambda) = 4 / 3 C_K lambda. $ <eq:trunc>
Unrolling $g_(R_(j^*))^T e_c$ along $I_1 subset dots subset I_(j^*-1)$—noting that $i_1$ is the *leftmost* layer of $R_1$ (since $I_1$ is the first node on the path where $i_1 in R_1$, so every layer of $R_1$ to the right of $i_1$ is inactive on $e_c$, hence $M_(R_1)(y) e_c$ depends only on the single bit $y_(i_1)$ and $g_(R_1)^T e_c = 0$ identically by Lemma 2(3))—gives
$ g_(R_(j^*))^T e_c = sum_(j=1)^(j^* - 1) (g_(L_j)^T (Pi_perp P_(R_j) e_c) + g_(L_j)^T (F_(R_j) e_c) + 1 / 3 one^T Delta_(I_j) e_c). $ <eq:unroll>

*Step 3 (Eliminating non-killing levels and counting killing levels).*
Set $p_j := e_c^T K_(R_j)$ and $tildep_j := e_c^T tildeK_(R_j)$. If $L_j$ does not kill mass on $p_j$ (i.e., $norm(p_j K_(L_j))_1 = norm(p_j)_1$), then every $a in supp(p_j)$ satisfies $norm(e_a^T K_(L_j))_1 = 1$. By Lemma 3, $one^T M_(L_j)(x) M_(R_j)(y) e_c = one^T M_(R_j)(y) e_c$ for *every* $(x, y)$, so $g_(L_j)^T tildeM_(R_j) e_c = 0$ and $one^T Delta_(I_j) e_c = 0$ identically.

Thus only the *killing levels* $j_1 < j_2 < dots < j_m < j^*$ (where $norm(p_(j_r) K_(L_(j_r)))_1 < norm(p_(j_r))_1$) contribute to @eq:unroll. For every $j < j^*$, Proposition 2 gives
#eqnonum($ norm(p_j)_1 >= norm(tildep_j)_1 - C_K lambda > C_K lambda. $)
By Lemma 4, the number of killing levels is at most $m <= 2 log_(4\/3)(1\/(C_K lambda)) + 2 = m(lambda)$.

*Step 4 (Bounding the three sums over $r = 1, dots, m$).*
1. *Linear sum $sum_(r=1)^m |g_(L_(j_r))^T (Pi_perp P_(R_(j_r)) e_c)|$:*
   By Lemma 2, $P_(R_(j_r)) e_c = alpha_r one plus.minus 2^(-A_r) e_(a_r)$ where $A_r >= 1$ is the number of active layers on $e_c$ in $R_(j_r)$. Split the indices $r$ into two groups:
   - Those where $L_(j_r)$ has $<= 1$ active layer on $e_(a_r)$: by Lemma 2(3), $|g_(L_(j_r))^T e_(a_r)| <= 48 lambda$; since each such killing level drops $A_r$ by at least $1$, their total contribution is at most $sum_(A >= 1) 2^(-A) (48 lambda) <= 48 lambda$.
   - Those $r_1 < r_2 < dots$ where $L_(j_r)$ has $>= 2$ active layers on $e_(a_r)$: since $R_(j_(r_1))$ already has $A_(r_1) >= 1$, and each $L_(j_(r_ell))$ adds $>= 2$ active layers to $R_(j_(r_(ell+1)))$, we have $A_(r_ell) >= 2 ell - 1$. By the inductive hypothesis $|g_(L_(j_r))^T e_(a_r)| <= C_g lambda$, their total contribution is at most
     #eqnonum($ sum_(ell=1)^infinity 2^(-(2 ell - 1)) C_g lambda = 2 / 3 C_g lambda. $)
2. *Quadratic sum $sum_(r=1)^m |g_(L_(j_r))^T (F_(R_(j_r)) e_c)|$:*
   By Proposition 1 ($ntwo(F_(R_(j_r))) <= C_F lambda$) and $norm(g_(L_(j_r)))_2 <= sqrt(3) C_g lambda$:
   #eqnonum($ sum_(r=1)^m |g_(L_(j_r))^T (F_(R_(j_r)) e_c)| <= m(lambda) dot sqrt(3) C_F lambda dot C_g lambda <= 1 / 6 C_g lambda. $)
3. *Expander sum $sum_(r=1)^m |(1\/3) one^T Delta_(I_(j_r)) e_c|$:*
   For each $r$, write $Y_r (y) := M_(R_(j_r))(y) e_c in {0, 1}^3$. By Section 2.4(1),
   #eqnonum($ abs(1 / 3 one^T Delta_(I_(j_r)) e_c) &<= lambda sqrt(2) sqrt(EE_(x, y)[(1 / 3 one^T (M_(L_(j_r))(x) - tildeM_(L_(j_r))) Y_r (y))^2]) \ &= lambda sqrt(2) sqrt(sum_(a=0)^2 (tildep_(j_r))_a Var_D (1 / 3 one^T M_(L_(j_r))(x) e_a)). $)
   By Lemma 6, $Var_D ((1\/3) one^T M_(L_(j_r))(x) e_a) = (2\/9)(1 - norm(e_a^T tildeK_(L_(j_r)))_1) + (1\/9)(eta_(L_(j_r), a) - eta_(L_(j_r), a)^2)$.
   By Lemma 3 and Proposition 2, either $1 - norm(e_a^T K_(L_(j_r)))_1 = 0$ (in which case $eta_(L_(j_r), a) = 0$ identically), or $1 - norm(e_a^T K_(L_(j_r)))_1 >= 1\/4$, in which case $1 - norm(e_a^T tildeK_(L_(j_r)))_1 >= (1 - norm(e_a^T K_(L_(j_r)))_1) - C_K lambda >= (1\/2)(1 - norm(e_a^T K_(L_(j_r)))_1)$ (since $C_K lambda <= 1\/8$), so the inductive hypothesis $|eta_(L_(j_r), a)| = 3|g_(L_(j_r))^T e_a| <= 3 C_g lambda$ yields
   #eqnonum($ |eta_(L_(j_r), a)| <= 3 C_g lambda dot 4(1 - norm(e_a^T K_(L_(j_r)))_1) <= 24 C_g lambda (1 - norm(e_a^T tildeK_(L_(j_r)))_1) <= 1 - norm(e_a^T tildeK_(L_(j_r)))_1 $)
   (using $24 C_g lambda <= 1$). Substituting into @eq:var-id gives $Var_D ((1\/3) one^T M_(L_(j_r))(x) e_a) <= (1\/3)(1 - norm(e_a^T tildeK_(L_(j_r)))_1)$, hence
   #eqnonum($ abs(1 / 3 one^T Delta_(I_(j_r)) e_c) <= lambda sqrt(2 / 3) sqrt(norm(tildep_(j_r))_1 - norm(tildep_(j_r) tildeK_(L_(j_r)))_1). $)
   By Proposition 2, $norm(tildep_(j_r))_1 - norm(tildep_(j_r) tildeK_(L_(j_r)))_1 <= (norm(p_(j_r))_1 - norm(p_(j_r) K_(L_(j_r)))_1) + 2 C_K lambda$. Using $sqrt(u + v) <= sqrt(u) + sqrt(v)$ and Lemma 7:
   #eqnonum($ sum_(r=1)^m abs(1 / 3 one^T Delta_(I_(j_r)) e_c) <= lambda sqrt(2 / 3) (sum_(r=1)^m sqrt(norm(p_(j_r))_1 - norm(p_(j_r) K_(L_(j_r)))_1) + m(lambda) sqrt(2 C_K lambda)) <= lambda sqrt(2 / 3) (21 + 1) < 18 lambda. $)

*Step 5 (Closing the induction).*
Combining @eq:trunc, @eq:unroll, and the three sums from Step 4:
#eqnonum($ |g_I^T e_c| <= 4 / 3 C_K lambda + (2 / 3 C_g lambda + 48 lambda) + 1 / 6 C_g lambda + 18 lambda = 5 / 6 C_g lambda + (4 / 3 C_K + 66) lambda. $)
Since $C_g = 8 C_K + 396$ satisfies $(1\/6) C_g = (4\/3) C_K + 66$, we obtain $|g_I^T e_c| <= C_g lambda$, closing the induction. #h(1fr) $square$

= Proof of Theorem 1 and final seed-length deduction

*Proof of Theorem 1.* For any width-$3$ regular ROBP $B$ of length $n = 2^t$, any $s_0 in {0, 1, 2}$, and any $T subset.eq {0, 1, 2}$ (trivial if $T in {emptyset, {0, 1, 2}}$, so assume $one_T in S_3$, i.e., $one_T = e_c$ or $one - e_c$):
#eqnonum($ abs(e_(s_0)^T (tildeM_([0, n]) - P_([0, n])) one_T) = abs((Pi_perp e_(s_0))^T F_([0, n]) (Pi_perp one_T) + g_([0, n])^T one_T) <= norm(Pi_perp e_(s_0))_2 ntwo(F_([0, n])) norm(Pi_perp one_T)_2 + |g_([0, n])^T e_c|. $)
Since $norm(Pi_perp e_(s_0))_2 = norm(Pi_perp one_T)_2 = sqrt(2\/3)$, Propositions 1 and 3 yield, for all $lambda <= c_2$:
#eqnonum($ abs(e_(s_0)^T (tildeM_([0, n]) - P_([0, n])) one_T) <= (2 / 3 C_F + C_g) lambda = C lambda, $)
where $C := (2\/3) C_F + C_g$ and $c_2$ are universal constants independent of $n$.

*Seed length.* Given any target error $epsilon in (0, 1)$, set $lambda := min(c_2, epsilon\/C) = Theta(epsilon)$. At each of the $t = log_2 n$ levels of the INW generator, instantiate $E_k$ with an explicit regular expander of spectral expansion $lambda$ and degree $d = poly(1\/lambda) = poly(1\/epsilon)$ (e.g., Ramanujan or zig-zag expanders), which requires $log_2 d = O(log(1\/epsilon))$ random bits per level. Starting from $1$ bit at level $0$, the total seed length is $1 + t dot O(log(1\/epsilon)) = O(log n dot log(1\/epsilon))$, completing the proof of Theorem 1. #h(1fr) $square$

= References

#set text(size: 8.8pt)
#set par(leading: 0.42em)

\[1\] N. Nisan. _Pseudorandom generators for space-bounded computation._ Combinatorica 12(4), 1992, pp. 449–461 (preliminary version in STOC 1990). \
\[2\] R. Impagliazzo, N. Nisan, and A. Wigderson. _Pseudorandomness for network algorithms._ Proceedings of the 26th Annual ACM Symposium on Theory of Computing (STOC), 1994, pp. 356–364. \
\[3\] M. Braverman, A. Rao, R. Raz, and A. Yehudayoff. _Pseudorandom generators for regular branching programs._ SIAM Journal on Computing 43(3), 2014, pp. 973–986 (preliminary version in FOCS 2010). \
\[4\] M. Koucký, P. Nimbhorkar, and P. Pudlák. _Pseudorandom generators for group products._ Proceedings of the 43rd Annual ACM Symposium on Theory of Computing (STOC), 2011, pp. 263–272. \
\[5\] A. De. _Pseudorandomness for permutation and regular branching programs._ Proceedings of the 26th Annual IEEE Conference on Computational Complexity (CCC), 2011, pp. 221–231. \
\[6\] T. Steinke. _Pseudorandomness for permutation branching programs without the group theory._ Electronic Colloquium on Computational Complexity (ECCC), TR12-083, 2012. \
\[7\] R. Meka, O. Reingold, and A. Tal. _Pseudorandom generators for width-3 branching programs._ Proceedings of the 51st Annual ACM Symposium on Theory of Computing (STOC), 2019, pp. 626–637 (arXiv:1806.04256). \
\[8\] W. M. Hoza, E. Pyne, and S. Vadhan. _Pseudorandom generators for unbounded-width permutation branching programs._ Proceedings of the 12th Innovations in Theoretical Computer Science Conference (ITCS), 2021. \
\[9\] W. M. Hoza, E. Pyne, and S. Vadhan. _Limitations of the Impagliazzo–Nisan–Wigderson pseudorandom generator against permutation branching programs._ Algorithmica 86, 2024. \
\[10\] G. Cohen, D. Doron, O. Renard, O. Sberlo, and A. Ta-Shma. _Error reduction for weighted PRGs against read-once branching programs._ Proceedings of the 53rd Annual ACM Symposium on Theory of Computing (STOC), 2021, pp. 1397–1409. \
\[11\] E. Pyne and S. Vadhan. _Pseudodistributions that beat all pseudorandom generators (extended abstract)._ Proceedings of the 36th Computational Complexity Conference (CCC), 2021. \
\[12\] E. Chattopadhyay and J. Liao. _Recursive error reduction for regular branching programs._ arXiv:2309.04551, 2023. \
\[13\] K. Cheng and R. Wu. _Weighted pseudorandom generators for read-once branching programs via weighted pseudorandom reductions._ arXiv:2502.08272, 2025. \
\[14\] K. Cheng and R. Wu. _SC derandomization for regular ROBPs and models beyond BPL._ arXiv:2609.23603, 2026. \
\[15\] G. Cohen, D. Doron, and N. Goldgraber. _A forward-backward weight analysis of INW for permutation branching programs._ arXiv:2607.18168, July 2026.
