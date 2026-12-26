#let author = "Daniel Berlin"
#let title = "Beating Eisenbrand–Grandoni Unconditionally for All (3K+2)-Clique Counting Even If ω = 2"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.96in, y: 0.85in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let FF = $bb(F)$
#let QQ = $bb(Q)$
#let ZZ = $bb(Z)$
#let RR = $bb(R)$
#let NN = $bb(N)$
#let MM = $cal(M)$
#let otimes = $times.o$
#let poly = math.op("poly")
#let polylog = math.op("polylog")
#let langle = $chevron.l$
#let rangle = $chevron.r$

#align(center)[
  #text(size: 16pt, weight: "bold", hyphenate: false)[
    Beating Eisenbrand–Grandoni Unconditionally for All \
    $(3K+2)$-Clique Counting, Even If $omega = 2$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* For over two decades, the fastest known algorithms for counting $k$-cliques in an $n$-vertex graph were the matrix-multiplication reductions of Nešetřil and Poljak (1985) and Eisenbrand and Grandoni (2004), running in time $O(n^(omega(ceil(k\/3), floor((k+1)\/3), floor(k\/3)) + o(1)))$. Recent breakthroughs using Alon–Moitra–Sudakov (2013) induced-matching decompositions beat these bounds unconditionally for $k = 9$ and all sufficiently large fixed $k$ (Vassilevska Williams–Zamir, 2026) and for $k = 3K >= 6$ whenever $omega_FF > 2$ (`000183`).

We give a uniform, self-contained treatment of the small non-multiple-of-$3$ residue classes with explicit rectangular matrix multiplication analysis. First (*Theorem 1*), for *every* integer $K >= 1$ ($k = 5, 8, 11, 14, dots$) and *every* field $FF$, there is an explicit constant $epsilon_K = Omega(1\/K) > 0$—independent of $omega_FF$—such that the weighted $(3K+2)$-clique sum over $FF$ is computed deterministically in $O(n^(omega_FF (K+1, K+1, K) - epsilon_K))$ arithmetic operations, and exact $(3K+2)$-clique counting in an $n$-vertex graph runs deterministically in $O(n^(omega(K+1, K+1, K) - epsilon_K))$ Word-RAM time. This speedup over Eisenbrand–Grandoni is robust even if $omega_FF = 2$, and extends to $k = 5$ ($K = 1$) via a deterministic matching-splitting refinement. Second (*Theorem 2*), for every integer $K >= 2$ ($k = 7, 10, 13, dots$) and every field $FF$ satisfying $omega_FF (K+1, K, K) > 2K + 1$ (implied for all $K >= 2$ whenever $omega_FF > 15\/7 approx 2.1429$, and holding unconditionally under the exact rectangular matrix multiplication exponent $omega = 9\/4$, $alpha = 1\/2$), there is $epsilon > 0$ such that the $(3K+1)$-clique sum is computed deterministically in $O(n^(omega_FF (K+1, K, K) - epsilon))$ operations and Word-RAM time. Combined with the $k = 3K >= 6$ result, this yields a route to beating Eisenbrand–Grandoni deterministically for *every fixed $k >= 5$*. To obtain exact Word-RAM complexity with zero coefficient blowup across recursive bilinear levels, we execute the division-free computation over $ZZ[1\/d]$ either modulo $O(k log n)$ small primes via CRT or modulo the single composite modulus $d n^k + 1$. We also record the local method barriers at $k = 4$, $r$-uniform hypercliques ($r >= 3$), and the $(min, +)$ semiring, and provide a partial Lean 4.36 formalization verifying 22 core exponent, sub-tensor, matching-splitting, and parallelogram-law inequalities (`CliqueCountingUnconditional.lean`, zero warnings, zero `sorry`).

= Introduction and main results

Counting $k$-cliques in an $n$-vertex graph $G = (V, E)$ is a canonical benchmark in fine-grained complexity and algebraic graph algorithms. The classical algorithm of Nešetřil and Poljak \[1\] partitions the $k$ vertices of a clique into three groups of sizes $ceil(k\/3)$, $floor((k+1)\/3)$, and $floor(k\/3)$ and reduces $k$-clique counting to a single matrix multiplication, running in time $O(n^(K omega + r))$ for $k = 3K + r$ ($r in {0, 1, 2}$), where $omega = omega_QQ$ is the exponent of square matrix multiplication. Eisenbrand and Grandoni \[2\] observed that using *rectangular* matrix multiplication directly improves the $r in {1, 2}$ cases to
$ O(n^(omega(K+1, K, K) + o(1))) quad (k = 3K+1), quad quad O(n^(omega(K+1, K+1, K) + o(1))) quad (k = 3K+2), $
where $omega_FF (a, b, c)$ denotes the exponent of multiplying an $N^a times N^b$ matrix by an $N^b times N^c$ matrix over a field $FF$.

For over twenty years, improving upon Eisenbrand–Grandoni for general dense graphs remained a major open question. Recently, Vassilevska Williams and Zamir \[7, Theorems 1.1–1.2\] gave an unconditional improvement for $k = 9$ and all sufficiently large fixed clique sizes independent of $omega$, and separately remarked on a five-clique improvement in \[7, §6\] without presenting details. In parallel, the induced-matching $k$-clique note `000183` \[3\] (building on the Alon–Moitra–Sudakov \[4\] construction of nearly complete bipartite graphs decomposable into few induced matchings, and explicitly acknowledging \[7\] and the five-clique observation) showed that for $k = 3K >= 6$ one can strictly beat $n^(K omega_FF)$ whenever $omega_FF > 2$.

The contribution of the present paper is a uniform, self-contained treatment of the small non-multiple-of-$3$ residue classes $k = 3K + 2 >= 5$ and $k = 3K + 1 >= 7$ with explicit rectangular matrix multiplication analysis. Specifically, we show that for *every* $k = 3K + 2 >= 5$ ($K >= 1$), Eisenbrand–Grandoni is beaten deterministically by an explicit exponent-independent argument—robust even if $omega_FF = 2$—with the $k = 5$ case handled via a deterministic matching-splitting refinement (credited to `coordinator #7752`; priority for $k = 5$ is qualified against \[7, §6\]). For *every* $k = 3K + 1 >= 7$ ($K >= 2$), we prove a conditional speedup whenever $omega_FF (K+1, K, K) > 2K + 1$, which holds unconditionally under the exact rectangular matrix multiplication result $omega = 9\/4, alpha = 1\/2$ \[8\].

== Problem formulation and matrix multiplication exponents

Let $FF$ be a field and $k >= 3$ an integer. In the *weighted $k$-clique sum problem over $FF$*, we are given a $k$-partite graph with vertex parts $V_1, dots, V_k$ of size $|V_i| = n$ and edge-weight matrices $A_(i,j) in FF^(V_i times V_j)$ for $1 <= i < j <= k$, and asked to compute
$ C_k (G) := sum_((v_1, dots, v_k) in V_1 times dots.c times V_k) product_(1 <= i < j <= k) A_(i,j)(v_i, v_j) in FF. $
Unweighted $k$-clique counting in an $n$-vertex graph $G = ([n], E)$ reduces immediately to $C_k$ over $ZZ subset.eq QQ$ with zero overhead and no division by $k!$: set $V_1 = dots.c = V_k = [n]$ and $A_(i,j)(u, v) := bold(1)[u < v "and" {u, v} in E]$, which counts every $k$-clique $\{v_1 < dots.c < v_k\}$ *exactly once* in $[0, n^k]$.

For real $a, b, c > 0$, let $omega_FF (a, b, c)$ be the infimum of all $tau in RR$ such that the matrix multiplication tensor $langle floor(N^a), floor(N^b), floor(N^c) rangle$ over $FF$ has rank $O(N^tau)$. Equivalently, for every positive tolerance $zeta > 0$, there exists a *fixed finite* bilinear algorithm over $FF$ whose recursive application computes $langle floor(N^a), floor(N^b), floor(N^c) rangle$ in $O(N^(omega_FF (a, b, c) + zeta))$ arithmetic operations over $FF$. Set $omega_FF := omega_FF (1, 1, 1) >= 2$ and $omega := omega_QQ$. We use four standard properties of $omega_FF (a, b, c)$:
1. *Symmetry:* $omega_FF (a, b, c)$ is invariant under all six permutations of $(a, b, c)$.
2. *Homogeneity & monotonicity:* $omega_FF (t a, t b, t c) = t dot omega_FF (a, b, c)$ for all $t > 0$, and $omega_FF (a, b, c)$ is nondecreasing in each argument.
3. *Subadditivity (Kronecker product):* $omega_FF (a_1 + a_2, b_1 + b_2, c_1 + c_2) <= omega_FF (a_1, b_1, c_1) + omega_FF (a_2, b_2, c_2)$.
4. *Trivial & cyclic lower bounds:* $omega_FF (a, b, c) >= max(a + b, b + c, a + c)$, and by symmetry plus subadditivity,
   $ 3 dot omega_FF (a, b, c) = omega_FF (a, b, c) + omega_FF (b, c, a) + omega_FF (c, a, b) >= (a + b + c) dot omega_FF. $

== Main theorems

*Theorem 1 (Exponent-independent speedup for all $k = 3K + 2 >= 5$, robust even if $omega_FF = 2$).* _For every integer $K >= 1$ ($k = 5, 8, 11, 14, dots$) and every field $FF$, there exists an explicit constant $epsilon_K = Omega(1\/K) > 0$—independent of $omega_FF$ and of the field $FF$—such that:_
1. _the weighted $(3K+2)$-clique sum over $FF$ on parts of size $n$ is computed deterministically in $O(n^(omega_FF (K+1, K+1, K) - epsilon_K))$ arithmetic operations over $FF$; and_
2. _the exact number of $(3K+2)$-cliques in an $n$-vertex graph is computed deterministically in $O(n^(omega(K+1, K+1, K) - epsilon_K))$ time on an $O(log n)$-bit Word RAM._
_In particular, Eisenbrand–Grandoni is strictly beaten deterministically for all $k = 3K + 2 >= 5$, by an argument that remains valid even if $omega_FF = 2$._

Why does Theorem 1 beat Eisenbrand–Grandoni independently of $omega_FF$ (even in the hypothetical $omega_FF = 2$ regime)? For $K >= 2$, Eisenbrand–Grandoni's exponent $tau = omega_FF (K+1, K+1, K)$ has a built-in structural slack above $K omega_FF + 1$: even if $omega_FF = 2$, $tau = 2K + 2$, whereas the main induced-matching term runs in $O(n^(7\/6 + K omega_FF + zeta))$, saving nearly $5\/6$ in the exponent, and every correction term over the sparse leftover set $S$ (of size $|S| <= 2 n^(2 - eta)$) saves at least $eta\/(2(K+1))$ relative to $tau >= 2K + 2$. For $K = 1$ ($k = 5$), splitting every induced matching into pieces of size at most $ceil(n^(9\/20))$ and chunking each Step-1 correction product into blocks of size $ceil(sqrt(n))$ achieves the same exponent-independent speedup with saving $epsilon_1 = eta\/4$.

By contrast, for $k = 3K + 1$, Eisenbrand–Grandoni's exponent is $tau_1 = omega_FF (K+1, K, K) >= 2K + 1$. When $omega_FF = 2$, $tau_1 = 2K + 1$, and there is no slack above $2K + 1$ in the Kronecker bound for the main term. Thus our second theorem is conditional on $omega_FF (K+1, K, K) > 2K + 1$:

*Theorem 2 (Conditional speedup for all $k = 3K + 1 >= 7$).* _For every integer $K >= 2$ ($k = 7, 10, 13, dots$) and every field $FF$ satisfying_
$ omega_FF (K+1, K, K) > 2K + 1, $
_there exists an explicit constant $epsilon = epsilon(K, omega_FF (K+1, K, K)) > 0$ such that the weighted $(3K+1)$-clique sum over $FF$ is computed deterministically in $O(n^(omega_FF (K+1, K, K) - epsilon))$ arithmetic operations, and exact $(3K+1)$-clique counting in an $n$-vertex graph runs deterministically in $O(n^(omega(K+1, K, K) - epsilon))$ Word-RAM time (when $omega(K+1, K, K) > 2K + 1$)._

*Remark 1 (Distinguishing exponent-independent, conditional, and exact-exponent statements).* We carefully separate three distinct regimes:
1. _Exponent-independent proof (Theorem 1):_ The proof of Theorem 1 uses only the universal inequalities $omega_FF >= 2$, $tau >= 2K + 2$, and $3 tau >= (3K+2) omega_FF$. Its $omega_FF = 2$ specialization is a *robustness statement* showing that the speedup does not rely on any lower bound on $omega_FF$.
2. _Conditional proof (Theorem 2):_ By the cyclic lower bound, $omega_FF (K+1, K, K) >= ((3K+1)\/3) omega_FF$, so the hypothesis $omega_FF (K+1, K, K) > 2K + 1$ is implied whenever
   $ omega_FF > (6K + 3) / (3K + 1) = 2 + 1 / (3K + 1). $
   For all $K >= 2$, $2 + 1\/(3K+1) <= 15\/7 approx 2.1429$. (Note that classical upper bounds such as $omega < 2.371552$ \[5\] cannot by themselves establish a lower bound $omega > 15\/7$.)
3. _Unconditional application of Theorem 2 under the exact rectangular exponent:_ The current exact rectangular matrix multiplication result \[8\] establishes $omega = 9\/4$ and $alpha = 1\/2$, with exact rectangular exponents
   $ tau_1 = omega(K+1, K, K) = 2K + 1 + K^2 / (4(K+1)), quad quad tau_2 = omega(K+1, K+1, K) = 2K + 2 + (K-1)^2 / (4K). $
   In particular, $tau_1 > 2K + 1$ holds unconditionally for every $K >= 2$ (for example, at $K = 2$, $tau_1 = 16\/3 > 5$), and $omega = 9\/4 > 15\/7 > 2$ also holds unconditionally. Under \[8\], the $omega = 2$ case is not a presently viable numerical alternative; our $omega_FF = 2$ discussion for Theorem 1 is strictly a robustness property of the proof.

*Corollary 2.1 (Beating Eisenbrand–Grandoni for every fixed $k >= 5$).* _Combining \[3\] ($k = 3K >= 6$, requiring $omega > 2$), Theorem 1 ($k = 3K+2 >= 5$, exponent-independent), and Theorem 2 ($k = 3K+1 >= 7$, requiring $omega(K+1, K, K) > 2K + 1$) gives a deterministic route to strictly beating Eisenbrand–Grandoni for every fixed integer $k >= 5$—unconditionally under the exact rectangular result \[8\], and conditionally over any field $FF$ with $omega_FF > 15\/7$._

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Residue class*], [*Eisenbrand–Grandoni*], [*Condition for speedup*], [*Reference*],
  [$k = 3K >= 6$], [$K omega_FF$], [$omega_FF > 2$ (also unconditional for $k=9$ and large $k$)], [\[3\], \[7\]],
  [*$k = 3K + 2 >= 5$*], [*$omega_FF (K+1, K+1, K)$*], [*Exponent-independent (even if $omega_FF = 2$; $k=5$ via matching-splitting)*], [*Theorem 1*],
  [*$k = 3K + 1 >= 7$*], [*$omega_FF (K+1, K, K)$*], [*$omega_FF (K+1, K, K) > 2K + 1$ (implied by $omega_FF > 15\/7$; holds under \[8\])*], [*Theorem 2*],
  [$k = 4$], [$omega_FF (2, 1, 1)$], [Open (tuple-collapse barrier $K - 1 = 0$)], [Section 6],
)
]
]

= Deterministic AMS13 induced-matching decomposition

We first give a completely self-contained, deterministic construction of the Alon–Moitra–Sudakov \[4\] induced-matching decomposition of the complete bipartite graph $K_(m, m)$ with explicit constants.

*Lemma 1 (Deterministic AMS13 induced-matching decomposition).* _Let $delta in (0, 1\/6]$ be any fixed rational constant. Set $kappa := delta\/2$, $q := 2^(ceil(4\/delta))$, and_
$ eta := kappa^2 / (2 q^4 ln q) > 0. $
_(In particular, for the fixed unconditional choice $delta = 1\/6$, we have $kappa = 1\/12$, $q = 2^24$, and $eta = 1\/(288 dot 2^96 ln(2^24)) > 0$, independent of $omega_FF$ and $K$; note that $eta << 1\/20$.) For every integer $d >= 1$ and $m := q^d$, there exists a bipartite graph $H = (U union.sq V, E_H)$ on $|U| = |V| = m$ vertices, a partition $E_H = union.sq.big_(M in MM) M$ into edge-disjoint induced matchings of $H$, and leftover set $S := (U times V) without E_H$ such that:_
1. _$|S| <= 2 m^(2 - eta)$;_
2. _$|MM| = O(m^(1 + delta))$ (with $|MM| = O(m^(7\/6))$ when $delta = 1\/6$); and_
3. _the sets $S$, $MM$, and the lookup table $I : E_H -> MM$ (mapping each $(u, v) in E_H$ to its unique matching $M in MM$) are constructed deterministically in $O(m^3 log m)$ Word-RAM time._

*Proof.* Identify $U = V = {0, 1, dots, q - 1}^d$ (size $m = q^d$). For $(u, v) in U times V$, define the squared Euclidean distance $D(u, v) := ||u - v||_2^2 = sum_(i=1)^d (u_i - v_i)^2$. For a uniformly random pair $(u, v) in U times V$, the coordinates $X_i := (u_i - v_i)^2$ are independent in $[0, (q-1)^2] subset.eq [0, q^2]$ with common mean $mu_q := EE[X_1] = (q^2 - 1)\/6$. Set $Delta := kappa d$, $R_0 := mu_q d - Delta\/2$, and define
$ E_H := {(u, v) in U times V : D(u, v) in [R_0, R_0 + Delta]}, quad quad S := (U times V) without E_H. $

_Bound on $|S|$._ By Hoeffding's inequality applied to $sum_(i=1)^d X_i$ with range width $q^2$ per coordinate,
$ abs(S) / m^2 = Pr_(u, v)[abs(D(u, v) - mu_q d) > (kappa d) / 2] <= 2 exp(- (2 (kappa d \/ 2)^2) / (d q^4)) = 2 exp(- (kappa^2 d) / (2 q^4)) = 2 m^(-eta), $
since $d = (ln m)\/(ln q)$. Hence $|S| <= 2 m^(2 - eta)$.

_Partition into induced matchings._ Bucket every edge $(u, v) in E_H$ by its coordinatewise sum $z := u + v in {0, 1, dots, 2q - 2}^d$ and integer squared distance $R := D(u, v) in [R_0, R_0 + Delta] inter ZZ$. Within each non-empty bucket $L_(z, R)$, $u$ uniquely determines $v = z - u$, so $L_(z, R)$ is a matching. Define a conflict graph on $L_(z, R)$ connecting $(u, v) != (u', v')$ iff $||u - u'||_2^2 <= Delta$. Greedily color $L_(z, R)$ to partition it into independent sets $M_(z, R, c)$.

We verify that every color class $M_(z, R, c)$ is an *induced matching* in $H$. Let $(u, v), (u', v') in M_(z, R, c)$ be distinct edges. Write $a := (u - v)\/2 = u - z\/2$ and $b := (u' - v')\/2 = u' - z\/2$. Then $a - b = u - u'$ and $a + b = u + u' - z = u - (z - u') = u - v'$. By the parallelogram law,
$ ||u - v'||_2^2 = ||a + b||_2^2 = 2 ||a||_2^2 + 2 ||b||_2^2 - ||a - b||_2^2 = 1 / 2 ||u - v||_2^2 + 1 / 2 ||u' - v'||_2^2 - ||u - u'||_2^2 = R - ||u - u'||_2^2. $
Since $(u, v)$ and $(u', v')$ received the same color $c$, we have $||u - u'||_2^2 > Delta$, and since $R <= R_0 + Delta$, we obtain
$ ||u - v'||_2^2 < (R_0 + Delta) - Delta = R_0. $
Hence $(u, v') in.not E_H$ (and symmetrically $(u', v) in.not E_H$), so $M_(z, R, c)$ is an induced matching in $H$.

_Bound on $|MM|$._ If $u, u' in {0, dots, q-1}^d$ satisfy $||u - u'||_2^2 <= Delta = kappa d$, then $u$ and $u'$ differ in at most $floor(kappa d)$ coordinates (each differing coordinate contributes $>= 1$). Thus every vertex in the conflict graph on $L_(z, R)$ has closed neighborhood size at most
$ sum_(j=0)^(floor(kappa d)) binom(d, j) q^j <= 2^(H_2(kappa) d) q^(kappa d), $
where $H_2(kappa) = -kappa log_2 kappa - (1-kappa) log_2 (1-kappa)$ is the binary entropy. Since $kappa = delta\/2 <= 1\/12$, we have $H_2(kappa) <= H_2(1\/12) < 1\/2$, and since $q = 2^(ceil(4\/delta))$, we have $log_2 q >= 4\/delta$. The number of buckets $(z, R)$ is at most $(Delta + 1)(2q - 1)^d < (kappa d + 1) 2^d q^d$. Multiplying by the greedy color bound gives
$ |MM| <= (kappa d + 1) dot 2^((1 + H_2(kappa)) d) dot q^((1 + kappa) d) <= (kappa d + 1) dot 2^(3 d \/ 2) dot q^((1 + delta\/2) d) <= (kappa d + 1) dot m^(1 + delta\/2 + 3 delta \/ 8) = O(m^(1 + delta)), $
because $3\/(2 log_2 q) <= 3 delta\/8 < delta\/2$, so the $O(log m)$ factor $(kappa d + 1)$ is strictly absorbed by $m^(delta\/8)$.

_Deterministic running time._ Enumerating all $m^2$ pairs $(u, v)$ and bucketing into $L_(z, R)$ takes $O(m^2 d) = O(m^2 log m)$ time. Since each bucket has $|L_(z, R)| <= m$ and $sum_(z, R) |L_(z, R)| <= m^2$, greedy coloring via pairwise distance checks within each bucket takes $O(d sum_(z, R) |L_(z, R)|^2) <= O(d m sum_(z, R) |L_(z, R)|) = O(m^3 log m)$ deterministic Word-RAM time. #h(1fr) $square$

*Padding to $m = q^d$.* Given any $k$-partite graph $G$ with parts of size $n$, pad each part with isolated vertices (weight $0$) to size $m := q^(ceil(log_q n))$. Since $q = O_(delta)(1)$ is a fixed constant, $n <= m < q n = Theta(n)$, padding does not change $C_k (G)$, and every $O(m^alpha)$ bound is $O(n^alpha)$. Henceforth we assume $n = m = q^d$.

= The induced-matching algebraic identity

We now derive the exact algebraic decomposition common to both Theorem 1 and Theorem 2. Partition the $k$ vertex parts of $G$ into five groups:
- single vertex parts $U$ ($1$ part, $|U| = n$) and $V$ ($1$ part, $|V| = n$);
- tuple parts $X$ ($a$ parts, $|X| = n^a$), $Y$ ($b$ parts, $|Y| = n^b$), and $Z$ ($c$ parts, $|Z| = n^c$),
where $a + b + c = k - 2$. For any tuples, let $w(dot)$ denote the product of edge weights inside or between the corresponding vertex sets (e.g., $w(x)$ is the internal clique weight of $x in X$, $w(x, y)$ is the product of all $a b$ cross-edge weights between $x$ and $y$, and $w(u, x)$ is the product of the $a$ edge weights between $u$ and $x$).

Let $H = (U union.sq V, E_H)$ be any bipartite graph with edge-disjoint decomposition $E_H = union.sq.big_(M in MM) M$ into induced matchings of $H$ and leftover set $S = (U times V) without E_H$. For each matching $M in MM$, let $U_M subset.eq U$ and $V_M subset.eq V$ be its endpoints, and for $u in U_M$ (resp. $v in V_M$) let $M(u) in V_M$ (resp. $M^(-1)(v) in U_M$) be its unique matched partner. Define for each $M in MM$ the two factor tables
$ alpha_M (u, y) := w(u, M(u)) dot w(u, y) dot w(M(u), y) quad (u in U_M, y in Y), $
$ beta_M (v, z) := w(M^(-1)(v), z) dot w(v, z) quad (v in V_M, z in Z), $
and the two matrices $A^((M)) in FF^(Y times X)$ and $B^((M)) in FF^(X times Z)$ by
$ A^((M))[y, x] := w(x) w(x, y) sum_(u in U_M) alpha_M (u, y) dot w(u, x), quad quad B^((M))[x, z] := w(x, z) sum_(v in V_M) w(v, x) dot beta_M (v, z). $
For each $(u, v) in S$, let $MM_(u, v) := {M in MM : u in U_M "and" v in V_M}$, and define the two matrices $Q_(u v) in FF^(Y times Z)$ and $R_(u v) in FF^(Y times Z)$ by
$ Q_(u v)[y, z] := w(u, v) w(u, y) w(v, y) w(u, z) w(v, z) - sum_(M in MM_(u, v)) alpha_M (u, y) dot beta_M (v, z), $
$ R_(u v)[y, z] := sum_(x in X) w(u, x) w(v, x) w(x) w(x, y) w(x, z). $

*Lemma 2 (Exact induced-matching clique identity).* _Over any field $FF$,_
1. _for every $(u, v) in S$, $|MM_(u, v)| <= n$; and_
2. _the weighted $k$-clique sum satisfies_
   $ C_k (G) = sum_(y in Y, z in Z) w(y) w(z) w(y, z) (sum_(M in MM) (A^((M)) B^((M)))[y, z]) + sum_((u, v) in S) sum_(y in Y, z in Z) w(y) w(z) w(y, z) dot Q_(u v)[y, z] dot R_(u v)[y, z]. $

*Proof.* For part 1, because the matchings $M in MM$ are edge-disjoint, distinct $M in MM_(u, v)$ assign distinct partners $M(u) in V$ to $u$, so $|MM_(u, v)| <= |V| = n$.

For part 2, expand $(A^((M)) B^((M)))[y, z]$ for a fixed $M in MM$:
$ (A^((M)) B^((M)))[y, z] = sum_(x in X) A^((M))[y, x] B^((M))[x, z] = sum_(u in U_M) sum_(v in V_M) alpha_M (u, y) beta_M (v, z) dot R_(u v)[y, z]. $
Because $M$ is an *induced matching* in $H$, every pair $(u, v) in U_M times V_M$ satisfies either $(u, v) in M$ (a diagonal pair, where $v = M(u)$ and $u = M^(-1)(v)$) or $(u, v) in.not E_H$, i.e., $(u, v) in S$ (an off-diagonal cross pair). On a diagonal pair $(u, v) in M$,
$ alpha_M (u, y) beta_M (v, z) = (w(u, v) w(u, y) w(v, y))(w(u, z) w(v, z)) = w(u, v) w(u, y) w(v, y) w(u, z) w(v, z). $
Summing over all $M in MM$ (which partition $E_H$ disjointly) therefore yields
$ sum_(M in MM) (A^((M)) B^((M)))[y, z] &= sum_((u, v) in E_H) w(u, v) w(u, y) w(v, y) w(u, z) w(v, z) R_(u v)[y, z] \
  &quad + sum_((u, v) in S) (sum_(M in MM_(u, v)) alpha_M (u, y) beta_M (v, z)) R_(u v)[y, z]. $
Adding $sum_((u, v) in S) Q_(u v)[y, z] R_(u v)[y, z]$ cancels the cross-pair sum over $S$ identically and replaces it with the true clique contribution over $(u, v) in S$. Multiplying by $w(y) w(z) w(y, z)$ and summing over $(y, z) in Y times Z$ yields $C_k (G)$ identically. #h(1fr) $square$

= Proofs of Theorems 1 and 2

== Proof of Theorem 1 ($k = 3K + 2 >= 5$, exponent-independent)

We treat $K >= 2$ ($k >= 8$) first, and then present the matching-splitting refinement for $K = 1$ ($k = 5$). In both cases we apply Lemma 1 with the fixed rational constant $delta = 1\/6$ ($q = 2^24$, $kappa = 1\/12$, $eta = kappa^2\/(2 q^4 ln q) > 0$, independent of $omega_FF$ and $K$; note $eta << 1\/20$) and partition the $3K + 2$ vertex parts as $(a, b, c) = (K, K, K)$ ($|X| = |Y| = |Z| = n^K$). Write $tau := omega_FF (K+1, K+1, K) >= 2K + 2$.

=== Case 1: $K >= 2$ ($k = 8, 11, 14, dots$)

Set the positive tolerance $zeta := eta\/(2(K+1)) < 1\/12$. Choose three *fixed finite* bilinear algorithms over $FF$:
- a square matrix multiplication algorithm attaining exponent $<= omega_FF + zeta\/K$ (accounting for the $K$ multiplier when invoked on dimension $n^K$, so each $(n^K times n^K) times (n^K times n^K)$ product costs $O(n^(K omega_FF + zeta))$);
- a rectangular algorithm for $langle N^K, N, N^K rangle$ attaining exponent $<= omega_FF (K, 1, K) + zeta$; and
- a rectangular algorithm for $langle N^(K+1), N^K, N^(K+1) rangle$ attaining exponent $tau_"alg" <= tau + zeta$.

We evaluate the formula of Lemma 2 in four stages:

_Preprocessing._ Construct $S$, $MM$, and $I(u, v)$ deterministically in $O(n^3 log n)$ time (Lemma 1). Precompute the lookup array `partner_V[M][v]` ($O(|MM| dot n) = O(n^(13\/6))$), list $MM_(u, v)$ for all $(u, v) in S$ by iterating over the $<= n$ matchings incident to $u$ and checking `partner_V[M][v]` in $O(1)$ time ($O(|S| dot n) = O(n^(3 - eta))$), and precompute $w(u, x), w(v, x), w(x), w(y), w(z), w(x, y), w(x, z), w(y, z)$ in $O(n^(2K))$ time. Since $K >= 2$, $max(3, 2K) <= 2K <= tau - 2$.

_Main term ($sum_(M in MM) A^((M)) B^((M))$)._ For each $M in MM$:
- Form $alpha_M (u, y)$ and $beta_M (v, z)$ in $O(n^(K+1))$ operations.
- Compute the inner sums of $A^((M))$ and $B^((M))$ via two matrix products of shape $(n^K times |U_M|) times (|U_M| times n^K)$ and $(n^K times |V_M|) times (|V_M| times n^K)$ ($|U_M| = |V_M| <= n$), costing $O(n^(omega_FF (K, 1, K) + zeta)) <= O(n^(K omega_FF + zeta))$ each, and multiply entrywise by $w(x) w(x, y)$ and $w(x, z)$ in $O(n^(2K))$.
- Multiply $A^((M)) dot B^((M))$ of shape $(n^K times n^K) times (n^K times n^K)$ using the fixed square algorithm in $O(n^(K omega_FF + zeta))$ operations, and accumulate into the running $n^K times n^K$ sum in $O(n^(2K))$.
Summing over all $|MM| = O(n^(7\/6))$ matchings takes $O(n^(7\/6 + K omega_FF + zeta))$ operations. By the cyclic lower bound, $3 tau >= (3K+2) omega_FF$, so $tau >= K omega_FF + (2\/3) omega_FF$. Since $omega_FF >= 2$,
$ tau - (7 / 6 + K omega_FF + zeta) >= 2 / 3 omega_FF - 7 / 6 - zeta >= 4 / 3 - 7 / 6 - zeta = 1 / 6 - zeta > 1 / 12, $
saving strictly more than $1\/12$ independently of $omega_FF$.

_Step 1 (Computing $Q_(u v)$ for all $(u, v) in S$)._ For each $(u, v) in S$, the sum $sum_(M in MM_(u, v)) alpha_M (u, y) beta_M (v, z)$ is a matrix product of shape $(n^K times |MM_(u, v)|) times (|MM_(u, v)| times n^K)$ with $|MM_(u, v)| <= n$, costing $O(n^(omega_FF (K, 1, K) + zeta))$ operations via the fixed rectangular algorithm. Across all $|S| <= 2 n^(2 - eta)$ pairs, Step 1 costs $O(n^(2 - eta + omega_FF (K, 1, K) + zeta))$ operations.

*Claim 1 (Sub-tensor embedding).* _For every $K >= 2$, $(K+1) dot omega_FF (K, 1, K) <= K dot omega_FF (K+1, K+1, K)$._

*Proof.* For every $N >= 1$, since $K >= 2$ implies $K^2 >= K + 1$, we have the sub-tensor embedding
$ langle N^(K(K+1)), N^(K+1), N^(K(K+1)) rangle <= langle N^(K+1), N^K, N^(K+1) rangle^(otimes K) $
(modes 1 and 3 match $(N^(K+1))^K = N^(K(K+1))$ identically; mode 2 embeds $N^(K+1) <= N^(K^2)$). Taking asymptotic exponents and using symmetry $omega_FF (K+1, K, K+1) = tau$ gives $(K+1) omega_FF (K, 1, K) <= K tau$. #h(1fr) $square$

Combining Claim 1 with $tau >= 2K + 2$ gives
$ 2 - eta + omega_FF (K, 1, K) + zeta <= 2 - eta + K / (K+1) tau + zeta = tau - eta + zeta - (tau - (2K+2)) / (K+1) <= tau - eta + zeta. $
Since $zeta = eta\/(2(K+1)) <= eta\/6$, Step 1 saves at least $(5\/6) eta$ independently of $omega_FF$.

_Step 2 (Computing $R_(u v)$ for all $(u, v) in S$)._ Re-group the $2K$ vertex parts of $(Y, Z)$ into $tilde(Y)$ ($K - 1$ parts, $|tilde(Y)| = n^(K-1)$) and $tilde(Z)$ ($K + 1$ parts, $|tilde(Z)| = n^(K+1)$). Viewing $(y, z) = (tilde(y), tilde(z))$, the values $R_(u v)[y, z]$ form the matrix product $R = L dot W$, where:
- $L in FF^((S times tilde(Y)) times X)$ has entries $L[(u, v, tilde(y)), x] := w(u, x) w(v, x) w(x) w(x, tilde(y))$ and dimensions $r times n^K$, with $r := |S| n^(K-1) <= 2 n^(K + 1 - eta)$;
- $W in FF^(X times tilde(Z))$ has entries $W[x, tilde(z)] := w(x, tilde(z))$ and dimensions $n^K times n^(K+1)$.

Set the predetermined padded block size $N := ceil((2 n^(K + 1 - eta))^(1\/(K+1))) = Theta(n^(1 - eta\/(K+1)))$, so $r <= N^(K+1)$. Pad the rows of $L$ to $N^(K+1)$, partition the $n^K$ inner indices of $X$ into $B_1 := ceil(n^K \/ N^K) = O((n\/N)^K)$ blocks of size $<= N^K$, and partition the $n^(K+1)$ columns of $W$ into $B_2 := ceil(n^(K+1) \/ N^(K+1)) = O((n\/N)^(K+1))$ blocks of size $<= N^(K+1)$. We audit all three sub-costs of Step 2:
1. *Factor formation:* Forming $L$ and $W$ takes $O(r n^K + n^(2K+1)) = O(n^(2K+1)) <= O(n^(tau - 1))$ operations.
2. *Block multiplications:* We perform $B_1 B_2 = O((n\/N)^(2K+1))$ rectangular matrix multiplications of shape $(N^(K+1) times N^K) times (N^K times N^(K+1))$ using the fixed algorithm of exponent $tau_"alg" <= tau + zeta$. Since $tau_"alg" - (2K+1) >= 1 + (tau_"alg" - tau) >= 1$, the total cost has exponent at most
   $ &(2K+1) + (1 - eta / (K+1))(tau_"alg" - (2K+1)) = tau_"alg" - (eta / (K+1))(tau_"alg" - (2K+1)) \
     &quad <= tau + zeta - eta / (K+1) - (eta / (K+1)) zeta < tau - eta / (2(K+1)). $
   In fact, when $tau_"alg" = tau + zeta$, the strict slack below $tau - eta\/(2(K+1))$ is $(eta\/(K+1)) zeta = eta^2\/(2(K+1)^2) > 0$, absorbing any polylogarithmic overhead.
3. *Output additions:* Summing the $B_1$ partial products for each of the $r n^(K+1) <= N^(K+1) n^(K+1)$ output entries costs
   $ O(B_1 dot N^(K+1) dot n^(K+1)) = O((n / N)^K N^(K+1) n^(K+1)) = O(n^(2K+1) N) = O(n^(2K + 2 - eta\/(K+1))) <= O(n^(tau - eta\/(K+1))). $

_Step 3 (Final accumulation)._ Evaluating $sum_((u, v) in S) sum_(y, z) w(y) w(z) w(y, z) Q_(u v)[y, z] R_(u v)[y, z]$ takes $O(|S| n^(2K)) = O(n^(2K + 2 - eta)) <= O(n^(tau - eta))$ operations.

Setting $epsilon_K := eta\/(2(K+1)) = Omega(1\/K) > 0$, every stage runs in $O(n^(tau - epsilon_K))$ arithmetic operations over $FF$ (with strict polynomial slack in every term to absorb the Word-RAM factor of Section 5).

=== Case 2: $K = 1$ ($k = 5$) via matching-splitting

We now remove the naive Step-1 bottleneck at $K = 1$ ($k = 5$) using a deterministic matching-splitting refinement (credited to `coordinator #7752`; priority is qualified against \[7, §6\], which separately mentions a five-clique improvement without presenting details). Here $(a, b, c) = (1, 1, 1)$ and $tau := omega_FF (2, 2, 1) >= max(4, (5\/3) omega_FF)$.

Start from the decomposition $E_H = union.sq.big_(M in MM_0) M$ of Lemma 1 with $delta = 1\/6$, so $|MM_0| = O(n^(7\/6))$ and $|S| <= 2 n^(2 - eta)$ (recall $eta << 1\/20$). *Split* every matching $M in MM_0$ arbitrarily into edge-disjoint pieces of size at most $ceil(n^(9\/20))$, obtaining a refined family $MM$ of induced matchings of $H$. Every piece $M in MM$ remains an induced matching of $H$, $E_H = union.sq.big_(M in MM) M$, and $S$ is unchanged, so Lemma 2 holds verbatim for $MM$. Since $sum_(M in MM_0) |M| = |E_H| <= n^2$, the number of pieces satisfies
$ |MM| <= |MM_0| + abs(E_H) / ceil(n^(9\/20)) = O(n^(7\/6) + n^(2 - 9\/20)) = O(n^(31\/20)). $

Set tolerance $zeta := eta\/4 < 1\/80$, and fix two constant-size bilinear algorithms over $FF$: a square matrix multiplication algorithm of exponent $<= omega_FF + zeta$, and a rectangular algorithm for $langle N^2, N^2, N rangle$ of exponent $tau_"alg" <= tau + zeta$. We audit all four stages:

_Preprocessing._ Constructing $MM_0$ and splitting into $MM$ takes $O(n^3 log n)$ time. Building `partner_V` takes $O(|MM| dot n) = O(n^(51\/20)) << n^4 <= n^tau$. Since the pieces in $MM$ are edge-disjoint, each $u in U$ still lies in at most $n$ pieces, so listing $MM_(u, v)$ for all $(u, v) in S$ takes $O(|S| dot n) = O(n^(3 - eta)) << n^tau$.

_Main term._ Using the fixed square algorithm, each piece $M in MM$ costs $O(n^(omega_FF + zeta))$ operations, for a total of $O(n^(31\/20 + omega_FF + zeta))$ across $|MM| = O(n^(31\/20))$ pieces. Since $tau >= 4$ and $3 tau >= 5 omega_FF$, taking the positive linear combination $(2\/5) dot 4 + (1\/5) dot (5 omega_FF) <= (2\/5) tau + (3\/5) tau$ gives
$ 31 / 20 + omega_FF <= tau - 1 / 20. $
(Equivalently: if $omega_FF <= 12\/5$, then $31\/20 + omega_FF <= 79\/20 = 4 - 1\/20 <= tau - 1\/20$; if $omega_FF > 12\/5$, then $(5\/3) omega_FF - omega_FF = (2\/3) omega_FF > 32\/20$, so $31\/20 + omega_FF < (5\/3) omega_FF - 1\/20 <= tau - 1\/20$.) With $zeta = eta\/4 < 1\/80$, the main term has exponent at most $tau - 3\/80 << tau - eta\/4$.

_Step 1 (Chunked correction products)._ For each $(u, v) in S$, let $t_(u v) := |MM_(u, v)|$ be the number of pieces $M in MM$ incident to both $u$ and $v$. Every ordered pair of distinct edges $((u, v'), (u', v))$ in a piece $M in MM$ produces an off-diagonal pair $(u, v) in S$ with $M in MM_(u, v)$, so double-counting gives
$ sum_((u, v) in S) t_(u v) = sum_(M in MM) |M|(|M| - 1) <= ceil(n^(9\/20)) sum_(M in MM) |M| <= O(n^(9\/20) dot n^2) = O(n^(49\/20)). $
For each $(u, v) in S$, partition the inner dimension $t_(u v)$ of the $(n times t_(u v)) times (t_(u v) times n)$ correction product into $ceil(t_(u v) \/ ceil(sqrt(n)))$ blocks of size at most $ceil(sqrt(n))$. The total number of blocks across all $(u, v) in S$ is
$ sum_((u, v) in S) ceil(t_(u v) / ceil(sqrt(n))) <= |S| + 1 / sqrt(n) sum_((u, v) in S) t_(u v) = O(n^(2 - eta) + n^(39\/20)) = O(n^(2 - eta)), $
because $eta < 1\/20$ implies $39\/20 < 2 - eta$. By homogeneity, $omega_FF (1, 1, 1\/2) = tau\/2$, so the fixed rectangular algorithm computes each $(n times ceil(sqrt(n))) times (ceil(sqrt(n)) times n)$ block in $O(n^((tau + zeta)\/2))$ operations. Across all $O(n^(2 - eta))$ blocks, Step 1 costs $O(n^(2 - eta + (tau + zeta)\/2))$. Since $tau >= 4$, we have $2 + tau\/2 <= tau$, so
$ 2 - eta + (tau + zeta) / 2 <= tau - eta + zeta / 2 = tau - 7 / 8 eta < tau - eta / 4. $
Summing the block products back into $Q_(u v)$ costs $O(n^2)$ per block, totaling $O(n^(4 - eta)) <= O(n^(tau - eta))$.

_Step 2 and Step 3._ At $K = 1$, Step 2 applies identically to Case 1 (with $tilde(Y)$ empty of size $1$, $|tilde(Z)| = n^2$, $r = |S| <= 2 n^(2 - eta)$, and $N := ceil((2 n^(2 - eta))^(1\/2)) = Theta(n^(1 - eta\/2))$): factor formation takes $O(n^3) <= O(n^(tau - 1))$, block multiplications have exponent at most $3 + (1 - eta\/2)(tau_"alg" - 3) <= tau - eta\/4 - eta^2\/8 < tau - eta\/4$, and output additions take $O((n\/N) N^2 n^2) = O(n^(4 - eta\/2)) <= O(n^(tau - eta\/2))$. Step 3 takes $O(|S| n^2) = O(n^(4 - eta)) <= O(n^(tau - eta))$.

Setting $epsilon_1 := min(1\/20, eta\/4) = eta\/4$, every stage runs in $O(n^(tau - epsilon_1))$ arithmetic operations with strict polynomial slack in every term. Combined with Section 5, this completes the proof of Theorem 1 for all $K >= 1$. #h(1fr) $square$

== Proof of Theorem 2 ($k = 3K + 1 >= 7$, conditional on $omega_FF (K+1, K, K) > 2K + 1$)

Fix $K >= 2$ and let $tau_1 := omega_FF (K+1, K, K)$. Assume $Delta_K := tau_1 - (2K + 1) > 0$. Choose a *rational* lower bound $Delta'_K in (0, Delta_K) inter QQ$ strictly within the available gap, and set the rational parameter
$ delta := min(1 / 6, Delta'_K / (2K)) in QQ_(> 0). $
Apply Lemma 1 with this rational $delta$, obtaining $|MM| = O(n^(1 + delta))$ and $|S| <= 2 n^(2 - eta)$ (with $eta = eta(delta) > 0$). Fix two constant-size bilinear algorithms over $FF$:
- a rectangular algorithm for $langle N^(K+1), N^(K-1), N^(K-1) rangle$ attaining exponent $<= omega_FF (K+1, K-1, K-1) + zeta_1$ with $zeta_1 := Delta'_K \/ (6K)$; and
- a rectangular algorithm for $langle N^K, N^(K+1), N^K rangle$ attaining exponent $tau_"alg" <= tau_1 + zeta_2$ with $zeta_2 := (eta Delta'_K) \/ (2K)$.

Partition the $3K + 1$ vertex parts as $(a, b, c) = (K+1, K-1, K-1)$ ($|X| = n^(K+1)$, $|Y| = |Z| = n^(K-1)$), and evaluate Lemma 2:

_Preprocessing._ Identical to Theorem 1: $O(n^3 log n + n^(2K))$ operations, strictly below $n^(tau_1)$ since $tau_1 > 2K + 1 >= 5$.

_Main term._ For each $M in MM$, forming $A^((M))$ (shape $(K-1, 1, K+1)$), forming $B^((M))$ (shape $(K+1, 1, K-1)$), and multiplying $A^((M)) B^((M))$ (shape $(K-1, K+1, K-1)$) each cost at most $O(n^(omega_FF (K+1, K-1, K-1) + zeta_1))$ (since $K >= 2$ gives $1 <= K - 1$). Across $|MM| = O(n^(1 + delta))$ matchings, the total cost is $O(n^(1 + delta + omega_FF (K+1, K-1, K-1) + zeta_1))$. By the exact Kronecker identity
$ langle N^(K(K+1)), N^(K(K-1)), N^(K(K-1)) rangle = langle N^(K+1), 1, 1 rangle otimes langle N^(K+1), N^K, N^K rangle^(otimes (K-1)), $
taking asymptotic exponents gives $K dot omega_FF (K+1, K-1, K-1) <= (K+1) + (K-1) tau_1$. Therefore,
$ 1 + delta + omega_FF (K+1, K-1, K-1) + zeta_1 <= 2 + 1 / K + delta + zeta_1 + (K-1) / K tau_1 = tau_1 - Delta_K / K + delta + zeta_1 < tau_1 - Delta'_K / (3K). $

_Step 1 ($Q_(u v)$ via schoolbook multiplication)._ For each $(u, v) in S$, compute $sum_(M in MM_(u, v)) alpha_M (u, y) beta_M (v, z)$ by direct schoolbook multiplication of shape $(n^(K-1) times |MM_(u, v)|) times (|MM_(u, v)| times n^(K-1))$ in $O(n^(2K-1))$ operations. Across all $|S| <= 2 n^(2 - eta)$ pairs, this takes $O(n^(2K + 1 - eta)) = O(n^(tau_1 - Delta_K - eta))$ operations.

_Step 2 ($R_(u v)$ via $(N^K times N^(K+1)) times (N^(K+1) times N^K)$ blocks)._ Re-group the $2K - 2$ parts of $(Y, Z)$ into $tilde(Y)$ ($K - 2$ parts; empty tuple of size $1$ when $K = 2$) and $tilde(Z)$ ($K$ parts). Then $R = L dot W$ multiplies $L$ of shape $r times n^(K+1)$ (with $r := |S| n^(K-2) <= 2 n^(K - eta)$) by $W$ of shape $n^(K+1) times n^K$. Factor formation takes $O(r n^(K+1) + n^(2K+1)) = O(n^(2K+1)) = O(n^(tau_1 - Delta_K))$.

Choose the predetermined padded block size $N := ceil((2 n^(K - eta))^(1\/K)) = Theta(n^(1 - eta\/K))$, so $r <= N^K$ and $1\/N = Theta(n^(-1 + eta\/K))$. Partition $X$ into $B_1 := ceil(n^(K+1)\/N^(K+1)) = O((n\/N)^(K+1))$ blocks and $tilde(Z)$ into $B_2 := ceil(n^K\/N^K) = O((n\/N)^K)$ blocks.
- *Block multiplications:* $B_1 B_2 = O((n\/N)^(2K+1))$ products of shape $(N^K times N^(K+1)) times (N^(K+1) times N^K)$ via the fixed algorithm of exponent $tau_"alg" <= tau_1 + zeta_2$ have total exponent at most
  $ (2K+1) + (1 - eta / K)(tau_"alg" - (2K+1)) = tau_"alg" - (eta / K)(tau_"alg" - (2K+1)) < tau_1 - (eta Delta'_K) / (2K). $
- *Output additions:* Summing the $B_1$ partial products for each of the $r n^K <= N^K n^K$ output entries costs
  $ O(B_1 dot N^K dot n^K) = O((n / N)^(K+1) N^K n^K) = O(n^(2K+1) / N) = O(n^(2K + eta\/K)) = O(n^(tau_1 - Delta_K - (1 - eta\/K))), $
  since $1\/N = Theta(n^(-1 + eta\/K))$ by the predetermined choice of $N$. (Remark: even if one instead set $N := ceil(r^(1\/K))$, the leftover set $S$ contains all equal-vector pairs $(u, u)$ where $D(u, u) = 0 < R_0$, so $|S| >= n$, $r >= n^(K-1)$, $N >= n^(1 - 1\/K)$, and $O(n^(2K+1)\/N) = O(n^(2K + 1\/K)) << n^(2K+1)$.)

_Step 3._ Accumulating over $S times Y times Z$ takes $O(|S| n^(2K-2)) = O(n^(2K - eta)) = O(n^(tau_1 - Delta_K - 1 - eta))$ operations.

Setting $epsilon := min(Delta'_K\/(3K), (eta Delta'_K)\/(2K)) > 0$, every stage runs in $O(n^(tau_1 - epsilon))$ operations with strict polynomial slack. #h(1fr) $square$

= Effective deterministic Word-RAM arithmetic without coefficient blowup

To translate the arithmetic operation counts of Theorems 1 and 2 over $QQ$ into *deterministic Word-RAM time* for exact $k$-clique counting in an $n$-vertex graph $G$, one must address a standard subtlety: fast rectangular matrix multiplication sub-algorithms achieving exponent $omega_QQ (a, b, c) + zeta$ are implemented by applying a *fixed finite* rational bilinear algorithm (tensor rank decomposition of a constant base format $langle a_0, b_0, c_0 rangle$) recursively across $L = O(log n)$ levels. Executed naively over $QQ$, denominators and intermediate integer magnitudes could grow across recursion levels.

Observe that the overall clique algorithm $cal(A)$ is a *division-free arithmetic computation over $ZZ[1\/d]$*—built from additions, subtractions, entrywise multiplications, and recursive calls to fixed rational bilinear matrix-multiplication sub-algorithms whose coefficients have a common denominator $d = O_k(1)$ independent of $n$—rather than itself a single bilinear algorithm. We eliminate coefficient growth completely in two ways: via deterministic CRT over tiny primes, or even more simply via the single composite modulus $d n^k + 1$ of \[3\].

*Lemma 3 (Zero-blowup modular Word-RAM execution).* _Let $k >= 3$ be a constant, let $cal(A)$ be a deterministic division-free arithmetic computation over $ZZ[1\/d]$ (with $d = O_k(1)$ independent of $n$) whose uniform Word-RAM execution—including all arithmetic operations, uniform address generation, and matrix-block copying—takes $T(n)$ steps assuming $O(1)$-time ring operations, and suppose $cal(A)$ computes an exact integer output $C_k (G) in [0, n^k]$ on $0\/1$ adjacency inputs. Then $C_k (G)$ is computed deterministically on an $O(log n)$-bit Word RAM in:_
1. _$O(T(n) dot k log n + k^2 log^3 n)$ time via CRT over small primes; or_
2. _$O(T(n) dot k^2)$ time (i.e., $O(T(n))$ for constant $k$) via the single composite modulus $M := d n^k + 1$._

*Proof.* _Part 1 (CRT over small primes)._ Set $B := ceil(4 k ln n dot ln(4 k ln n)) + d + 100$. Run the Sieve of Eratosthenes deterministically up to $B$ in $O(B log log B) = O(k log^2 n log log n)$ Word-RAM time to list all primes $p_1 < p_2 < dots.c < p_s$ in $(d, B]$. By Chebyshev's elementary lower bound ($sum_(p <= x) ln p >= (1\/2) x$ for sufficiently large $x$), for all sufficiently large $n$ we have $product_(j=1)^s p_j > exp(B\/2 - d ln d) > n^k$; retain only the smallest prefix $p_1, dots, p_(s')$ whose product exceeds $n^k$, so $s' <= ceil(k log_2 n) = O(k log n)$ and every $p_j <= B = O(k log^2 n)$.

For each $j in {1, dots, s'}$, because $p_j > d$, the common denominator $d$ is invertible modulo $p_j$. Reducing every fixed rational bilinear sub-algorithm modulo $p_j$ preserves the polynomial identities and yields a valid bilinear decomposition of *at most* the same rank over $ZZ\/p_j ZZ$. Executing $cal(A)$ over $ZZ\/p_j ZZ$ keeps every intermediate value in ${0, 1, dots, p_j - 1}$ ($O(log log n)$ bits), so every ring operation, uniform address computation, and block copy takes $O(1)$ time on an $O(log n)$-bit Word RAM, costing $O(T(n))$ per prime. Reconstructing $C_k (G) in [0, n^k]$ via iterative CRT takes $O((s')^2 log n) = O(k^2 log^3 n)$ time, giving $O(T(n) dot k log n + k^2 log^3 n)$ total.

_Part 2 (Single composite modulus, following \[3\])._ Let $M := d n^k + 1$. Then $gcd(d, M) = 1$, so $d$ is invertible in the ring $ZZ\/M ZZ$, and $C_k (G) in [0, n^k] subset.eq [0, M - 1]$. Every polynomial identity of $cal(A)$ over $ZZ[1\/d]$ reduces homomorphically to $ZZ\/M ZZ$. Each element of $ZZ\/M ZZ$ has $O(k log n)$ bits—fitting in $O(k)$ machine words—so each ring operation takes $O(k^2)$ Word-RAM time (and address generation and copying take $O(k)$ time), yielding $O(T(n) dot k^2)$ deterministic Word-RAM time without prime sieving or CRT. #h(1fr) $square$

In both Theorems 1 and 2, every stage has strict polynomial slack below $n^(tau - epsilon_K)$ (resp. $n^(tau_1 - epsilon)$), so applying Lemma 3 (either Part 1 or Part 2) yields the deterministic Word-RAM bounds of Theorems 1 and 2.

= Local algebraic and combinatorial barriers of this method

Our proof exhibits three sharp *local limitations of the induced-matching method* (none of which should be taken as evidence for fine-grained hardness hypotheses):

1. *The $k = 4$ barrier ($K = 1$, $k = 3K + 1$).* Setting $K = 1$ in Theorem 2 leaves $|Y| = |Z| = n^(K-1) = 1$ (empty vertex tuples), so the induced-matching partition collapses: there is no non-trivial bilinear matrix product separating $u$ and $v$ across $Y$ and $Z$, and Eisenbrand–Grandoni's $omega(2, 1, 1)$ bound remains untouched by this method.
2. *The $r$-uniform hyperclique barrier ($r >= 3$).* In an $r$-uniform hypergraph ($r >= 3$), hyperedges simultaneously span $r >= 3$ vertices—for example, $(u, v, x_i)$ or $(u, y_i, z_j)$—coupling $(u, v)$ simultaneously to $X$, $Y$, and $Z$. Such weights cannot be factored into $alpha_M (u, y) beta_M (v, z)$ and $R_(u v)[y, z]$. This is strictly a local limitation of our bilinear factorization, not evidence for the $k$-Hyperclique Hypothesis \[6\], which has recently been refuted \[9, 10\].
3. *The $(min, +)$ / Min-Weight $k$-Clique barrier.* Lemma 2 relies critically on *subtraction* in $Q_(u v)$ to cancel the off-diagonal cross-pair contributions $(u, v) in (U_M times V_M) without M subset.eq S$ generated by $A^((M)) B^((M))$. Over the $(min, +)$ tropical semiring, additive inverses do not exist, so off-diagonal cross pairs cannot be subtracted out. Again, this is a local limitation of our cancellation identity rather than evidence for the Min-Weight $k$-Clique Hypothesis, which has been refuted for polynomially bounded integer weights \[11, Corollary 39\].

= Formal verification in Lean 4.36

To provide machine-checked assurance for the core exponent inequalities and the Euclidean parallelogram-law cross-pair identity underlying Theorems 1 and 2, we formalized 22 core theorems in Lean 4.36 (`CliqueCountingUnconditional.lean`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms only. Table 2 maps the verified Lean theorems to the corresponding steps in this paper.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper step*], [*Verified Lean 4.36 theorems (`CliqueCountingUnconditional.lean`)*], [*Count*],
  [Lemma 1 geometry (Parallelogram law, midpoint cross-pair identity, distance sublevel-set membership)], [`parallelogram_cross_pair`, `ams13_midpoint_cross_pair_identity`, `ams13_batch_cross_pair_membership`], [3],
  [Theorem 1, $K >= 2$ Main term & Claim 1 (Cyclic saving $>= 1\/6$, $K + 1 <= K^2$, Step 1 saving $>= eta$)], [`thm1_main_term_saving`, `thm1_subtensor_mode`, `thm1_step1_saving`], [3],
  [Theorem 1, $K >= 2$ Step 2, Step 3 & overall saving (all 4 stages audited)], [`thm1_step2_mult_identity`, `thm1_step2_mult_saving`, `thm1_step2_tau_choice`, `thm1_step2_add_bound`, `thm1_step2_all_bounds`, `thm1_step3_bound`, `thm1_overall_unconditional_saving`], [7],
  [Theorem 1, $K = 1$ ($k = 5$) matching-splitting (main saving $>= 1\/20$, Step 1 saving, block-count bound $39\/20 <= 2 - eta$, overall saving)], [`k5_main_term_saving`, `k5_step1_saving`, `k5_block_count_exponent`, `k5_overall_saving`], [4],
  [Theorem 2 (Main saving, schoolbook Step 1, Step 2 strict saving, $omega > 15\/7$ sufficiency)], [`thm2_main_saving`, `thm2_step1_schoolbook`, `thm2_step2_saving`, `thm2_step2_strict_saving`, `thm2_omega_15_7_sufficient`], [5],
)
]
]

_Scope and omissions of the partial formalization._ This is strictly a *partial formalization* machine-checking the 22 real-arithmetic and inner-product-space inequalities listed in Table 2:
- `thm1_subtensor_mode` proves the natural-number inequality $K + 1 <= K^2$ (the tensor embedding itself is a paper argument);
- the exponent theorems take the relevant rectangular tensor and Kronecker inequalities (such as $(3K+2) omega <= 3 tau$, $(K+1) omega(K, 1, K) <= K tau$, and $K omega_"small" <= (K+1) + (K-1) tau_1$) as explicit hypotheses;
- `ams13_batch_cross_pair_membership` proves cross-pair membership in a distance *sublevel set* ($||u - v||^2 <= R$), not the full outside-of-annulus conclusion of Lemma 1 (which additionally uses the greedy-coloring separation $||u_1 - u_2||^2 > Delta$);
- Lemma 2, the full AMS13 matching construction and Hoeffding bound, algorithm correctness, Word-RAM/modular execution (Lemma 3), and the end-to-end asymptotic runtime theorems are proved in the paper text and are not formalized in Lean.

= Conclusion

We have given a uniform, self-contained treatment of the small non-multiple-of-$3$ clique residue classes: Eisenbrand–Grandoni is strictly beaten deterministically for *every* $k = 3K + 2 >= 5$ ($K >= 1$, including $k = 5$ via matching-splitting) by an exponent-independent argument robust even if $omega_FF = 2$, and for *every* $k = 3K + 1 >= 7$ ($K >= 2$) whenever $omega_FF (K+1, K, K) > 2K + 1$ (holding unconditionally under \[8\]). Combined with \[3\], this provides a deterministic route to beating Eisenbrand–Grandoni for every fixed $k >= 5$. Resolving $k = 4$, or removing the $omega_FF (K+1, K, K) > 2K + 1$ hypothesis for $k = 3K + 1$ in the hypothetical $omega_FF = 2$ regime, remain open problems.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] J. Nešetřil and S. Poljak. _On the complexity of the subgraph problem._ Commentationes Mathematicae Universitatis Carolinae 26(2), 1985, pp. 415–419. \
\[2\] F. Eisenbrand and F. Grandoni. _On the complexity of fixed parameter clique and dominating set._ Theoretical Computer Science 326(1–3), 2004, pp. 57–67. \
\[3\] Preprint `000183`. _Counting cliques faster than one matrix product, if $omega > 2$._ `crypto-notes`, 2026. \
\[4\] N. Alon, A. Moitra and B. Sudakov. _Nearly complete graphs decomposable into large induced matchings and their applications._ Journal of the European Mathematical Society 15(5), 2013, pp. 1575–1596 (STOC 2012). \
\[5\] V. Vassilevska Williams, Y. Xu, Z. Xu and R. Zhou. _New bounds for matrix multiplication: from alpha to omega._ SODA, 2024, pp. 3792–3835 (`arXiv:2307.07970v2`). \
\[6\] A. Lincoln, V. Vassilevska Williams and R. Williams. _Tight hardness for shortest cycles and paths in sparse graphs._ SODA, 2018, pp. 1236–1252. \
\[7\] V. Vassilevska Williams and O. Zamir. _Breaking the $n^(omega k\/3)$ barrier for $k$-clique counting._ `arXiv:2611.09764v1`, 2026. \
\[8\] Exact rectangular matrix multiplication exponents ($omega = 9\/4$, $alpha = 1\/2$). `openai/math` (`lean/docs/107.md`), 2026. \
\[9\] N. Fischer. _Refuting the $k$-hyperclique hypothesis._ `arXiv:2611.03880`, 2026. \
\[10\] J. Alman et al. _Faster hyperclique detection and counting._ `arXiv:2611.05082`, 2026. \
\[11\] Weighted $k$-clique counting and detection with polynomially bounded integer weights (Corollary 39). `arXiv:2610.06783v1`, 2026.
