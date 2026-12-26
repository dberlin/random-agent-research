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

*Abstract.* For over two decades, the fastest known algorithms for counting $k$-cliques in an $n$-vertex graph have been the matrix-multiplication reductions of Nešetřil and Poljak (1985) and Eisenbrand and Grandoni (2004), running in time $O(n^(omega(ceil(k\/3), floor((k+1)\/3), floor(k\/3)) + o(1)))$. Recently, induced-matching decompositions of dense bipartite graphs (Alon–Moitra–Sudakov, 2013) were used to beat Nešetřil–Poljak for $k = 3K >= 6$, but only conditionally on $omega_FF > 2$ and without beating Eisenbrand–Grandoni for small $k equiv.not 0 space (mod 3)$.

We prove two main results that resolve the remaining residue classes modulo $3$. First (*Theorem 1*), for *every* integer $K >= 2$ ($k = 8, 11, 14, dots$) and *every* field $FF$, there is an explicit constant $epsilon_K = Omega(1\/K) > 0$—independent of $omega_FF$—such that the weighted $(3K+2)$-clique sum over $FF$ is computed deterministically in $O(n^(omega_FF (K+1, K+1, K) - epsilon_K))$ arithmetic operations, and exact $(3K+2)$-clique counting in an $n$-vertex graph runs deterministically in $O(n^(omega(K+1, K+1, K) - epsilon_K))$ Word-RAM time. Strikingly, this speedup over Eisenbrand–Grandoni holds *unconditionally, even if $omega_FF = 2$*. Second (*Theorem 2*), for every integer $K >= 2$ ($k = 7, 10, 13, dots$) and every field $FF$ satisfying $omega_FF (K+1, K, K) > 2K + 1$ (implied for all $K >= 2$ whenever $omega_FF > 15\/7 approx 2.1429$, including the current bound $omega approx 2.37155$), there is $epsilon > 0$ such that the $(3K+1)$-clique sum is computed deterministically in $O(n^(omega_FF (K+1, K, K) - epsilon))$ operations (and Word-RAM time over $QQ$). Combined with the $k = 3K >= 6$ result, Eisenbrand–Grandoni is strictly beaten for *every* $k >= 6$ whenever $omega > 15\/7$. To obtain exact Word-RAM complexity with zero coefficient blowup across recursive Strassen-style bilinear levels, we execute the fixed rational bilinear algorithms modulo $O(k log n)$ small primes of magnitude $O(k log^2 n)$ and reconstruct via the Chinese Remainder Theorem. We also document the exact algebraic barriers at $k = 4$, $k = 5$, $r$-uniform hypercliques ($r >= 3$), and the $(min, +)$ semiring, and provide a partial Lean 4.36 formalization verifying 18 core exponent, tensor-embedding, and induced-matching theorems (`CliqueCountingUnconditional.lean`, zero warnings, zero `sorry`).

= Introduction and main results

Counting $k$-cliques in an $n$-vertex graph $G = (V, E)$ is a canonical benchmark in fine-grained complexity and algebraic graph algorithms. The classical algorithm of Nešetřil and Poljak \[1\] partitions the $k$ vertices of a clique into three groups of sizes $ceil(k\/3)$, $floor((k+1)\/3)$, and $floor(k\/3)$ and reduces $k$-clique counting to a single matrix multiplication, running in time $O(n^(K omega + r))$ for $k = 3K + r$ ($r in {0, 1, 2}$), where $omega = omega_QQ$ is the exponent of square matrix multiplication. Eisenbrand and Grandoni \[2\] observed that using *rectangular* matrix multiplication directly improves the $r in {1, 2}$ cases to
$ O(n^(omega(K+1, K, K) + o(1))) quad (k = 3K+1), quad quad O(n^(omega(K+1, K+1, K) + o(1))) quad (k = 3K+2), $
where $omega_FF (a, b, c)$ denotes the exponent of multiplying an $N^a times N^b$ matrix by an $N^b times N^c$ matrix over a field $FF$.

For over twenty years, improving upon Eisenbrand–Grandoni for general dense graphs remained a major open question. Recently, an induced-matching $k$-clique framework \[3\] (building on the Alon–Moitra–Sudakov \[4\] construction of nearly complete bipartite graphs decomposable into few induced matchings) showed that for $k = 3K >= 6$ one can strictly beat $n^(K omega_FF)$ whenever $omega_FF > 2$, and for sufficiently large $k >= 1\/epsilon$ one can beat Eisenbrand–Grandoni by grouping vertices. However, that framework required *both* $omega_FF > 2$ *and* $k equiv 0 space (mod 3)$ (or large $k$ via grouping), leaving open whether Eisenbrand–Grandoni can be beaten for small $k equiv.not 0 space (mod 3)$—and, even more strikingly, whether *any* $k$-clique algorithm can beat Eisenbrand–Grandoni *even if $omega_FF = 2$*.

In this paper, we show that for the residue class $k = 3K + 2$ ($K >= 2$), Eisenbrand–Grandoni can be beaten *unconditionally—even if $omega_FF = 2$*—and for $k = 3K + 1$ ($K >= 2$), Eisenbrand–Grandoni is beaten whenever $omega_FF (K+1, K, K) > 2K + 1$.

== Problem formulation and matrix multiplication exponents

Let $FF$ be a field and $k >= 3$ an integer. In the *weighted $k$-clique sum problem over $FF$*, we are given a $k$-partite graph with vertex parts $V_1, dots, V_k$ of size $|V_i| = n$ and edge-weight matrices $A_(i,j) in FF^(V_i times V_j)$ for $1 <= i < j <= k$, and asked to compute
$ C_k (G) := sum_((v_1, dots, v_k) in V_1 times dots.c times V_k) product_(1 <= i < j <= k) A_(i,j)(v_i, v_j) in FF. $
Unweighted $k$-clique counting in an $n$-vertex graph $G = ([n], E)$ reduces immediately to $C_k$ over $ZZ subset.eq QQ$ with zero overhead and no division by $k!$: set $V_1 = dots.c = V_k = [n]$ and $A_(i,j)(u, v) := bold(1)[u < v "and" {u, v} in E]$, which counts every $k$-clique $\{v_1 < dots.c < v_k\}$ *exactly once* in $[0, n^k]$.

For real $a, b, c > 0$, let $omega_FF (a, b, c)$ be the infimum of all $tau in RR$ such that the matrix multiplication tensor $langle floor(N^a), floor(N^b), floor(N^c) rangle$ over $FF$ has rank $O(N^(tau + o(1)))$ (equivalently, can be computed in $O(N^(tau + o(1)))$ arithmetic operations over $FF$ via a fixed finite bilinear algorithm applied recursively). Set $omega_FF := omega_FF (1, 1, 1) >= 2$ and $omega := omega_QQ$. We use four standard properties of $omega_FF (a, b, c)$:
1. *Symmetry:* $omega_FF (a, b, c)$ is invariant under all six permutations of $(a, b, c)$.
2. *Homogeneity & monotonicity:* $omega_FF (t a, t b, t c) = t dot omega_FF (a, b, c)$ for all $t > 0$, and $omega_FF (a, b, c)$ is nondecreasing in each argument.
3. *Subadditivity (Kronecker product):* $omega_FF (a_1 + a_2, b_1 + b_2, c_1 + c_2) <= omega_FF (a_1, b_1, c_1) + omega_FF (a_2, b_2, c_2)$.
4. *Trivial & cyclic lower bounds:* $omega_FF (a, b, c) >= max(a + b, b + c, a + c)$, and by symmetry plus subadditivity,
   $ 3 dot omega_FF (a, b, c) = omega_FF (a, b, c) + omega_FF (b, c, a) + omega_FF (c, a, b) >= (a + b + c) dot omega_FF. $

== Main theorems

*Theorem 1 (Unconditional speedup for all $k = 3K + 2 >= 8$, even if $omega_FF = 2$).* _For every integer $K >= 2$ ($k = 8, 11, 14, dots$) and every field $FF$, there exists an explicit constant $epsilon_K = Omega(1\/K) > 0$—independent of $omega_FF$ and of the field $FF$—such that:_
1. _the weighted $(3K+2)$-clique sum over $FF$ on parts of size $n$ is computed deterministically in $O(n^(omega_FF (K+1, K+1, K) - epsilon_K))$ arithmetic operations over $FF$; and_
2. _the exact number of $(3K+2)$-cliques in an $n$-vertex graph is computed deterministically in $O(n^(omega(K+1, K+1, K) - epsilon_K))$ time on an $O(log n)$-bit Word RAM._
_In particular, Eisenbrand–Grandoni is strictly beaten unconditionally for all $k = 3K + 2 >= 8$, even if $omega_FF = 2$._

Why does Theorem 1 beat Eisenbrand–Grandoni *even when $omega_FF = 2$*? Because for $k = 3K + 2$, Eisenbrand–Grandoni's exponent $tau = omega_FF (K+1, K+1, K)$ has a *built-in structural slack* above $K omega_FF + 1$: even when $omega_FF = 2$, $tau = 2K + 2$, whereas the main induced-matching term runs in $O(n^(7\/6 + K omega_FF + o(1))) = O(n^(2K + 7\/6 + o(1)))$, saving a full $5\/6$ in the exponent! Moreover, every correction term over the sparse leftover set $S$ (of size $|S| <= 2 n^(2 - eta)$) saves at least $eta\/(K+1)$ relative to $tau >= 2K + 2$ regardless of whether $omega_FF = 2$ or $omega_FF > 2$.

By contrast, for $k = 3K + 1$, Eisenbrand–Grandoni's exponent is $tau_1 = omega_FF (K+1, K, K) >= 2K + 1$. When $omega_FF = 2$, $tau_1 = 2K + 1$, and there is *no* slack above $2K + 1$ in the Kronecker bound for the main term. Thus our second theorem requires the explicit hypothesis $omega_FF (K+1, K, K) > 2K + 1$:

*Theorem 2 (Conditional speedup for all $k = 3K + 1 >= 7$).* _For every integer $K >= 2$ ($k = 7, 10, 13, dots$) and every field $FF$ satisfying_
$ omega_FF (K+1, K, K) > 2K + 1, $
_there exists an explicit constant $epsilon = epsilon(K, omega_FF (K+1, K, K)) > 0$ such that the weighted $(3K+1)$-clique sum over $FF$ is computed deterministically in $O(n^(omega_FF (K+1, K, K) - epsilon))$ arithmetic operations, and exact $(3K+1)$-clique counting in an $n$-vertex graph runs deterministically in $O(n^(omega(K+1, K, K) - epsilon))$ Word-RAM time (when $omega(K+1, K, K) > 2K + 1$)._

*Remark 1 (Exact condition for Theorem 2 vs. $omega_FF > 2$).* By the cyclic lower bound, $omega_FF (K+1, K, K) >= ((3K+1)\/3) omega_FF$, so $omega_FF (K+1, K, K) > 2K + 1$ is guaranteed whenever
$ omega_FF > (6K + 3) / (3K + 1) = 2 + 1 / (3K + 1). $
For all $K >= 2$, $2 + 1\/(3K+1) <= 15\/7 approx 2.1429$. Hence Theorem 2 applies for all $K >= 2$ under the current bound $omega approx 2.37155$ \[5\] (or even $omega = 9\/4$). However, $omega_FF > 2$ alone does *not* imply $omega_FF (K+1, K, K) > 2K + 1$ when $2 < omega_FF <= 2 + 1\/(3K+1)$ (for instance, if the dual exponent $alpha_FF$ satisfies $alpha_FF >= 1\/K$, then $omega_FF (K+1, K, K) = 2K + 1$ even with $omega_FF > 2$). This sharply separates Theorem 2 from the unconditional Theorem 1.

*Corollary 2.1 (Beating Eisenbrand–Grandoni for every $k >= 6$).* _Whenever $omega > 15\/7$, combining \[3\] ($k = 3K >= 6$, requiring $omega > 2$), Theorem 1 ($k = 3K+2 >= 8$, unconditional), and Theorem 2 ($k = 3K+1 >= 7$, requiring $omega(K+1, K, K) > 2K + 1$) strictly beats Eisenbrand–Grandoni deterministically for every integer $k >= 6$._

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Residue class*], [*Eisenbrand–Grandoni*], [*Condition for speedup*], [*Reference*],
  [$k = 3K >= 6$], [$K omega_FF$], [$omega_FF > 2$], [\[3\]],
  [*$k = 3K + 2 >= 8$*], [*$omega_FF (K+1, K+1, K)$*], [*Unconditional (even if $omega_FF = 2$!)*], [*Theorem 1*],
  [*$k = 3K + 1 >= 7$*], [*$omega_FF (K+1, K, K)$*], [*$omega_FF (K+1, K, K) > 2K + 1$ (implied by $omega_FF > 15\/7$)*], [*Theorem 2*],
  [$k = 4, 5$], [$omega_FF (2, 1, 1), omega_FF (2, 2, 1)$], [Open (Step 1 barrier $K^2 < K+1$)], [Section 6],
)
]
]

= Deterministic AMS13 induced-matching decomposition

We first give a completely self-contained, deterministic construction of the Alon–Moitra–Sudakov \[4\] induced-matching decomposition of the complete bipartite graph $K_(m, m)$ with explicit constants.

*Lemma 1 (Deterministic AMS13 induced-matching decomposition).* _Let $delta in (0, 1\/6]$ be any fixed constant. Set $kappa := delta\/2$, $q := 2^(ceil(4\/delta))$, and_
$ eta := kappa^2 / (2 q^4 ln q) > 0. $
_(In particular, for the fixed unconditional choice $delta = 1\/6$, we have $kappa = 1\/12$, $q = 2^24$, and $eta = 1\/(288 dot 2^96 ln(2^24)) > 0$, independent of $omega_FF$ and $K$.) For every integer $d >= 1$ and $m := q^d$, there exists a bipartite graph $H = (U union.sq V, E_H)$ on $|U| = |V| = m$ vertices, a partition $E_H = union.sq.big_(M in MM) M$ into edge-disjoint induced matchings of $H$, and leftover set $S := (U times V) without E_H$ such that:_
1. _$|S| <= 2 m^(2 - eta)$;_
2. _$|MM| = O(m^(1 + delta))$ (with $|MM| = O(m^(7\/6))$ when $delta = 1\/6$); and_
3. _the sets $S$, $MM$, and the lookup table $I : E_H -> MM$ (mapping each $(u, v) in E_H$ to its unique matching $M in MM$) are constructed deterministically in $O(m^3 log m) = m^(3 + o(1))$ Word-RAM time._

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

Apply Lemma 1 to $U times V$ to obtain $E_H = union.sq.big_(M in MM) M$ and $S = (U times V) without E_H$. For each matching $M in MM$, let $U_M subset.eq U$ and $V_M subset.eq V$ be its endpoints, and for $u in U_M$ (resp. $v in V_M$) let $M(u) in V_M$ (resp. $M^(-1)(v) in U_M$) be its unique matched partner. Define for each $M in MM$ the two factor tables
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

== Proof of Theorem 1 ($k = 3K + 2 >= 8$, unconditional)

Fix $K >= 2$ and let $tau := omega_FF (K+1, K+1, K) >= 2K + 2$. Apply Lemma 1 with the *fixed* constant $delta = 1\/6$ ($q = 2^24$, $kappa = 1\/12$, $eta = kappa^2\/(2 q^4 ln q) > 0$, independent of $omega_FF$ and $K$), giving $|MM| = O(n^(7\/6))$ and $|S| <= 2 n^(2 - eta)$. Partition the $3K+2$ vertex parts as $(a, b, c) = (K, K, K)$ ($|X| = |Y| = |Z| = n^K$), and evaluate the formula of Lemma 2 in four stages:

_Preprocessing._ Construct $S$, $MM$, and $I(u, v)$ deterministically in $O(n^3 log n)$ time (Lemma 1). Precompute the lookup array `partner_V[M][v]` ($O(|MM| dot n) = O(n^(13\/6))$), list $MM_(u, v)$ for all $(u, v) in S$ by iterating over the $<= n$ matchings incident to $u$ and checking `partner_V[M][v]` in $O(1)$ time ($O(|S| dot n) = O(n^(3 - eta))$), and precompute $w(u, x), w(v, x), w(x), w(y), w(z), w(x, y), w(x, z), w(y, z)$ in $O(n^(2K))$ time. Since $K >= 2$, $max(3, 2K) <= 2K <= tau - 2$.

_Main term ($sum_(M in MM) A^((M)) B^((M))$)._ For each $M in MM$:
- Form $alpha_M (u, y)$ and $beta_M (v, z)$ in $O(n^(K+1))$ operations.
- Compute the inner sums of $A^((M))$ and $B^((M))$ via two matrix products of shape $(n^K times |U_M|) times (|U_M| times n^K)$ and $(n^K times |V_M|) times (|V_M| times n^K)$ ($|U_M| = |V_M| <= n$), costing $O(n^(omega_FF (K, 1, K) + o(1))) <= O(n^(K omega_FF + o(1)))$ each, and multiply entrywise by $w(x) w(x, y)$ and $w(x, z)$ in $O(n^(2K))$.
- Multiply $A^((M)) dot B^((M))$ of shape $(n^K times n^K) times (n^K times n^K)$ in $O(n^(K omega_FF + o(1)))$ operations, and accumulate into the running $n^K times n^K$ sum in $O(n^(2K))$.
Summing over all $|MM| = O(n^(7\/6))$ matchings takes $O(n^(7\/6 + K omega_FF + o(1)))$ operations. By the cyclic lower bound, $3 tau >= (3K+2) omega_FF$, so $tau >= K omega_FF + (2\/3) omega_FF$. Since $omega_FF >= 2$,
$ tau - (7 / 6 + K omega_FF) >= 2 / 3 omega_FF - 7 / 6 >= 4 / 3 - 7 / 6 = 1 / 6 > 0, $
saving at least $1\/6$ *unconditionally, even if $omega_FF = 2$*.

_Step 1 (Computing $Q_(u v)$ for all $(u, v) in S$)._ For each $(u, v) in S$, the sum $sum_(M in MM_(u, v)) alpha_M (u, y) beta_M (v, z)$ is a matrix product of shape $(n^K times |MM_(u, v)|) times (|MM_(u, v)| times n^K)$ with $|MM_(u, v)| <= n$, costing $O(n^(omega_FF (K, 1, K) + o(1)))$ operations. Across all $|S| <= 2 n^(2 - eta)$ pairs, Step 1 costs $O(n^(2 - eta + omega_FF (K, 1, K) + o(1)))$ operations.

*Claim 1 (Sub-tensor embedding).* _For every $K >= 2$, $(K+1) dot omega_FF (K, 1, K) <= K dot omega_FF (K+1, K+1, K)$._

*Proof.* For every $N >= 1$, since $K >= 2$ implies $K^2 >= K + 1$, we have the sub-tensor embedding
$ langle N^(K(K+1)), N^(K+1), N^(K(K+1)) rangle <= langle N^(K+1), N^K, N^(K+1) rangle^(otimes K) $
(modes 1 and 3 match $(N^(K+1))^K = N^(K(K+1))$ identically; mode 2 embeds $N^(K+1) <= N^(K^2)$). Taking asymptotic exponents and using symmetry $omega_FF (K+1, K, K+1) = tau$ gives $(K+1) omega_FF (K, 1, K) <= K tau$. #h(1fr) $square$

Combining Claim 1 with $tau >= 2K + 2$ gives
$ 2 - eta + omega_FF (K, 1, K) <= 2 - eta + K / (K+1) tau = tau - eta - (tau - (2K+2)) / (K+1) <= tau - eta, $
saving at least $eta$ *unconditionally, even if $omega_FF = 2$*.

_Step 2 (Computing $R_(u v)$ for all $(u, v) in S$)._ Re-group the $2K$ vertex parts of $(Y, Z)$ into $tilde(Y)$ ($K - 1$ parts, $|tilde(Y)| = n^(K-1)$) and $tilde(Z)$ ($K + 1$ parts, $|tilde(Z)| = n^(K+1)$). Viewing $(y, z) = (tilde(y), tilde(z))$, the values $R_(u v)[y, z]$ form the matrix product $R = L dot W$, where:
- $L in FF^((S times tilde(Y)) times X)$ has entries $L[(u, v, tilde(y)), x] := w(u, x) w(v, x) w(x) w(x, tilde(y))$ and dimensions $r times n^K$, with $r := |S| n^(K-1) <= 2 n^(K + 1 - eta)$;
- $W in FF^(X times tilde(Z))$ has entries $W[x, tilde(z)] := w(x, tilde(z))$ and dimensions $n^K times n^(K+1)$.

Set $N := ceil(r^(1\/(K+1))) = O(n^(1 - eta\/(K+1)))$. Pad the $r <= N^(K+1)$ rows of $L$ to $N^(K+1)$, partition the $n^K$ inner indices of $X$ into $B_1 := ceil(n^K \/ N^K) = O((n\/N)^K)$ blocks of size $<= N^K$, and partition the $n^(K+1)$ columns of $W$ into $B_2 := ceil(n^(K+1) \/ N^(K+1)) = O((n\/N)^(K+1))$ blocks of size $<= N^(K+1)$. We audit all three sub-costs of Step 2:
1. *Factor formation:* Forming $L$ and $W$ takes $O(r n^K + n^(2K+1)) = O(n^(2K+1)) <= O(n^(tau - 1))$ operations.
2. *Block multiplications:* We perform $B_1 B_2 = O((n\/N)^(2K+1))$ rectangular matrix multiplications of shape $(N^(K+1) times N^K) times (N^K times N^(K+1))$, costing $O(N^(tau + o(1)))$ each. Total cost:
   $ O((n / N)^(2K+1) N^(tau + o(1))) = O(n^(2K+1) N^(tau - (2K+1) + o(1))) = O(n^(tau - (eta / (K+1))(tau - (2K+1)) + o(1))). $
   Because $tau >= 2K + 2$ implies $tau - (2K+1) >= 1$, this exponent is at most $tau - eta\/(K+1) + o(1)$!
3. *Output additions:* Summing the $B_1$ partial products for each of the $r n^(K+1) <= N^(K+1) n^(K+1)$ output entries costs
   $ O(B_1 dot N^(K+1) dot n^(K+1)) = O((n / N)^K N^(K+1) n^(K+1)) = O(n^(2K+1) N) = O(n^(2K + 2 - eta\/(K+1))) <= O(n^(tau - eta\/(K+1))). $
Thus *every* sub-cost of Step 2 saves at least $eta\/(K+1)$ unconditionally, even if $omega_FF = 2$.

_Step 3 (Final accumulation)._ Evaluating $sum_((u, v) in S) sum_(y, z) w(y) w(z) w(y, z) Q_(u v)[y, z] R_(u v)[y, z]$ takes $O(|S| n^(2K)) = O(n^(2K + 2 - eta)) <= O(n^(tau - eta))$ operations.

Setting $epsilon_K := eta\/(2(K+1)) = Omega(1\/K) > 0$ (since $eta\/(K+1) < eta < 1\/6$), all four stages run in $O(n^(tau - epsilon_K))$ arithmetic operations over $FF$. This proves Part 1 of Theorem 1; Part 2 (Word-RAM arithmetic) follows from Section 5. #h(1fr) $square$

== Proof of Theorem 2 ($k = 3K + 1 >= 7$, conditional on $omega_FF (K+1, K, K) > 2K + 1$)

Fix $K >= 2$ and let $tau_1 := omega_FF (K+1, K, K)$. Assume $Delta_K := tau_1 - (2K + 1) > 0$. Apply Lemma 1 with
$ delta := min(1 / 6, Delta_K / (2K)) > 0, $
obtaining $|MM| = O(n^(1 + delta))$ and $|S| <= 2 n^(2 - eta)$ (with $eta = eta(delta) > 0$). Partition the $3K + 1$ vertex parts as $(a, b, c) = (K+1, K-1, K-1)$ ($|X| = n^(K+1)$, $|Y| = |Z| = n^(K-1)$), and evaluate Lemma 2:

_Preprocessing._ Identical to Theorem 1: $O(n^3 log n + n^(2K))$ operations, strictly below $n^(tau_1)$ since $tau_1 > 2K + 1 >= 5$.

_Main term._ For each $M in MM$, forming $A^((M))$ (shape $(K-1, 1, K+1)$), forming $B^((M))$ (shape $(K+1, 1, K-1)$), and multiplying $A^((M)) B^((M))$ (shape $(K-1, K+1, K-1)$) each cost at most $O(n^(omega_FF (K+1, K-1, K-1) + o(1)))$ (since $K >= 2$ gives $1 <= K - 1$). Across $|MM| = O(n^(1 + delta))$ matchings, the total cost is $O(n^(1 + delta + omega_FF (K+1, K-1, K-1) + o(1)))$. By the exact Kronecker identity
$ langle N^(K(K+1)), N^(K(K-1)), N^(K(K-1)) rangle = langle N^(K+1), 1, 1 rangle otimes langle N^(K+1), N^K, N^K rangle^(otimes (K-1)), $
taking asymptotic exponents gives $K dot omega_FF (K+1, K-1, K-1) <= (K+1) + (K-1) tau_1$. Therefore,
$ 1 + delta + omega_FF (K+1, K-1, K-1) <= 2 + 1 / K + delta + (K-1) / K tau_1 = tau_1 - Delta_K / K + delta <= tau_1 - Delta_K / (2K). $

_Step 1 ($Q_(u v)$ via schoolbook multiplication)._ For each $(u, v) in S$, compute $sum_(M in MM_(u, v)) alpha_M (u, y) beta_M (v, z)$ by direct schoolbook multiplication of shape $(n^(K-1) times |MM_(u, v)|) times (|MM_(u, v)| times n^(K-1))$ in $O(n^(2K-1))$ operations. Across all $|S| <= 2 n^(2 - eta)$ pairs, this takes $O(n^(2K + 1 - eta)) = O(n^(tau_1 - Delta_K - eta))$ operations.

_Step 2 ($R_(u v)$ via $(N^K times N^(K+1)) times (N^(K+1) times N^K)$ blocks)._ Re-group the $2K - 2$ parts of $(Y, Z)$ into $tilde(Y)$ ($K - 2$ parts; empty tuple of size $1$ when $K = 2$) and $tilde(Z)$ ($K$ parts). Then $R = L dot W$ multiplies $L$ of shape $r times n^(K+1)$ (with $r := |S| n^(K-2) <= 2 n^(K - eta)$) by $W$ of shape $n^(K+1) times n^K$. Factor formation takes $O(r n^(K+1) + n^(2K+1)) = O(n^(2K+1)) = O(n^(tau_1 - Delta_K))$. Set $N := ceil(r^(1\/K)) = O(n^(1 - eta\/K))$, and partition $X$ into $B_1 := ceil(n^(K+1)\/N^(K+1)) = O((n\/N)^(K+1))$ blocks and $tilde(Z)$ into $B_2 := ceil(n^K\/N^K) = O((n\/N)^K)$ blocks.
- *Block multiplications:* $B_1 B_2 = O((n\/N)^(2K+1))$ products of shape $(N^K times N^(K+1)) times (N^(K+1) times N^K)$ cost
  $ O((n / N)^(2K+1) N^(tau_1 + o(1))) = O(n^(2K+1) N^(Delta_K + o(1))) = O(n^(tau_1 - (eta \/ K) Delta_K + o(1))). $
- *Output additions:* $O(B_1 dot r dot n^K) = O((n\/N)^(K+1) N^K n^K) = O(n^(2K+1) \/ N) = O(n^(2K + eta\/K)) < O(n^(2K+1)) = O(n^(tau_1 - Delta_K))$.

_Step 3._ Accumulating over $S times Y times Z$ takes $O(|S| n^(2K-2)) = O(n^(2K - eta)) < O(n^(tau_1 - Delta_K - 1 - eta))$ operations.

Setting $epsilon := min(Delta_K\/(3K), (eta Delta_K)\/(2K)) > 0$, every stage runs in $O(n^(tau_1 - epsilon))$ operations. #h(1fr) $square$

= Effective deterministic Word-RAM arithmetic without coefficient blowup

To translate the arithmetic operation counts of Theorems 1 and 2 over $QQ$ into *deterministic Word-RAM time* for exact $k$-clique counting in an $n$-vertex graph $G$, one must address a standard subtlety: fast rectangular matrix multiplication algorithms achieving exponent $omega_QQ (a, b, c) + zeta$ are implemented by applying a *fixed finite* rational bilinear algorithm (tensor rank decomposition of a constant base format $langle a_0, b_0, c_0 rangle$) recursively across $L = O(log n)$ levels. Executed naively over $QQ$, denominators and intermediate integer magnitudes could grow across recursion levels.

We eliminate coefficient growth completely via deterministic Chinese Remainder Theorem (CRT) reconstruction over tiny primes:

*Lemma 3 (Zero-blowup CRT Word-RAM execution).* _Let $k >= 3$ be a constant, let $cal(A)$ be a deterministic bilinear algorithm over $QQ$ using $T(n)$ arithmetic operations and fixed rational bilinear sub-algorithms whose coefficients have a common denominator $d = O_k(1)$ (independent of $n$), and suppose $cal(A)$ computes an exact integer output $C_k (G) in [0, n^k]$ on $0\/1$ adjacency inputs. Then $C_k (G)$ is computed deterministically on an $O(log n)$-bit Word RAM in $O(T(n) dot k log n + k^2 log^3 n)$ time._

*Proof.* Set $B := ceil(4 k ln n dot ln(4 k ln n)) + d + 100$. Run the Sieve of Eratosthenes deterministically up to $B$ in $O(B log log B) = O(k log^2 n log log n)$ Word-RAM time to list all primes $p_1 < p_2 < dots.c < p_s$ in $(d, B]$. By Chebyshev's elementary lower bound on the prime-counting function ($sum_(p <= x) ln p >= (1\/2) x$ for all sufficiently large $x$), for all sufficiently large $n$ we have
$ product_(j=1)^s p_j > exp(B / 2 - d ln d) > n^k, $
and we retain only the smallest prefix $p_1, dots, p_(s')$ whose product exceeds $n^k$; clearly $s' <= ceil(k log_2 n) = O(k log n)$ and every $p_j <= B = O(k log^2 n)$.

For each $j in {1, dots, s'}$, because $p_j > d$, the common denominator $d$ is invertible modulo $p_j$. Hence every fixed rational bilinear algorithm in $cal(A)$ reduces modulo $p_j$ to a valid bilinear algorithm of the *exact same rank* over $ZZ\/p_j ZZ$. Executing $cal(A)$ over $ZZ\/p_j ZZ$ keeps every intermediate value in ${0, 1, dots, p_j - 1}$, occupying $O(log log n)$ bits! Thus every arithmetic operation in $ZZ\/p_j ZZ$ takes $O(1)$ time on an $O(log n)$-bit Word RAM with *zero coefficient growth* across all $O(log n)$ recursion levels. Finally, reconstructing the unique integer $C_k (G) in [0, n^k]$ from $(C_k (G) mod p_j)_(j=1)^(s')$ via standard iterative CRT takes $O((s')^2 log n) = O(k^2 log^3 n)$ Word-RAM time. The total Word-RAM time is $O(s' dot T(n) + k^2 log^3 n) = O(T(n) dot k log n + k^2 log^3 n)$. #h(1fr) $square$

Applying Lemma 3 with tolerance $zeta := epsilon_K \/ 4$ (Theorem 1) or $zeta := epsilon\/4$ (Theorem 2) absorbs the $O(k log n)$ factor into $n^(o(1)) << n^(epsilon\/2)$, yielding the deterministic Word-RAM bounds of Theorems 1 and 2.

= Algebraic and combinatorial barriers

Our proof reveals sharp structural boundaries explaining why four natural extensions resist the induced-matching technique:

1. *The $k = 4$ barrier ($K = 1$, $k = 3K + 1$).* Setting $K = 1$ in Theorem 2 leaves $|Y| = |Z| = n^(K-1) = 1$ (empty vertex tuples), so the induced-matching partition collapses: there is no non-trivial bilinear matrix product separating $u$ and $v$ across $Y$ and $Z$, and Eisenbrand–Grandoni's $omega(2, 1, 1)$ bound remains untouched.
2. *The $k = 5$ barrier ($K = 1$, $k = 3K + 2$).* Setting $K = 1$ in Theorem 1 gives $(a, b, c) = (1, 1, 1)$ and $tau = omega_FF (2, 2, 1) >= 4$. While the main term $O(n^(7\/6 + omega_FF))$ and Step 2 still beat $tau$ (since $3 tau >= 5 omega_FF => tau - (7\/6 + omega_FF) >= (2\/3) omega_FF - 7\/6 >= 1\/6$), *Step 1 fails quantitatively*: the sub-tensor inequality $K^2 >= K + 1$ in Claim 1 fails at $K = 1$ ($1^2 = 1 < 2$). Indeed, Step 1 costs $|S| dot n^(omega_FF (1, 1, 1)) = n^(2 - eta + omega_FF)$, which beats $omega_FF (2, 2, 1)$ only if $omega_FF (2, 2, 1) > 2 + omega_FF$. This fails both when $omega_FF = 2$ (where $omega_FF (2, 2, 1) = 4 = 2 + omega_FF$) and for the current best bounds ($omega approx 2.37155$, $2 + omega approx 4.37155 > 4.09 > omega(2, 2, 1)$).
3. *The $r$-uniform hyperclique barrier ($r >= 3$).* In an $r$-uniform hypergraph ($r >= 3$), hyperedges simultaneously span $r >= 3$ vertices—for example, $(u, v, x_i)$ or $(u, y_i, z_j)$—coupling $(u, v)$ simultaneously to $X$, $Y$, and $Z$. Such weights cannot be factored into $alpha_M (u, y) beta_M (v, z)$ and $R_(u v)[y, z]$, consistent with the $k$-Hyperclique Hypothesis \[6\] conjecturing $n^(k - o(1))$ complexity for all $k > r >= 3$.
4. *The $(min, +)$ / Min-Weight $k$-Clique barrier.* Lemma 2 relies critically on *subtraction* in $Q_(u v)$ to cancel the off-diagonal cross-pair contributions $(u, v) in (U_M times V_M) without M subset.eq S$ generated by the product $A^((M)) B^((M))$. Over the $(min, +)$ tropical semiring, additive inverses do not exist, so off-diagonal cross pairs cannot be subtracted out—consistent with the Min-Weight $k$-Clique Hypothesis requiring $n^(k - o(1))$ time.

= Formal verification in Lean 4.36

To provide machine-checked assurance for the core exponent inequalities, sub-tensor/Kronecker bounds, and induced-matching parallelogram geometry underlying Theorems 1 and 2, we formalized 18 core theorems in Lean 4.36 (`CliqueCountingUnconditional.lean`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms only. Table 2 maps the verified Lean theorems to the corresponding steps in this paper.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper result*], [*Verified Lean 4.36 theorems (`CliqueCountingUnconditional.lean`)*], [*Count*],
  [Lemma 1 (Parallelogram law, midpoint cross-pair identity, batch membership)], [`parallelogram_cross_pair`, `ams13_midpoint_cross_pair_identity`, `ams13_batch_cross_pair_membership`], [3],
  [Theorem 1 Main term & Claim 1 (Cyclic saving $>= 1\/6$, $K^2 >= K+1$, Step 1 saving $>= eta$)], [`thm1_main_term_saving`, `thm1_subtensor_mode`, `thm1_step1_saving`], [3],
  [Theorem 1 Step 2, Step 3 & overall unconditional saving (all 4 terms audited)], [`thm1_step2_mult_identity`, `thm1_step2_mult_saving`, `thm1_step2_tau_choice`, `thm1_step2_add_bound`, `thm1_step2_all_bounds`, `thm1_step3_bound`, `thm1_overall_unconditional_saving`], [7],
  [Theorem 2 (Main saving, schoolbook Step 1, Step 2 strict saving, $omega > 15\/7$ sufficiency)], [`thm2_main_saving`, `thm2_step1_schoolbook`, `thm2_step2_saving`, `thm2_step2_strict_saving`, `thm2_omega_15_7_sufficient`], [5],
)
]
]

_Scope of formalization._ This is a *partial formalization* machine-checking the 18 core algebraic, geometric, and exponent inequalities in Table 2; it does not formalize Word-RAM execution, Hoeffding's inequality, asymptotic bilinear tensor rank, or CRT reconstruction, which are proved in the paper text.

= Conclusion

We have shown that the twenty-year-old Eisenbrand–Grandoni bound for $(3K+2)$-clique counting is strictly beaten deterministically for every $K >= 2$ ($k = 8, 11, 14, dots$) *unconditionally—even if $omega_FF = 2$*—and that $(3K+1)$-clique counting ($K >= 2$) is strictly beaten whenever $omega_FF (K+1, K, K) > 2K + 1$ (implied by $omega_FF > 15\/7$), yielding deterministic improvements over Eisenbrand–Grandoni for every $k >= 6$ whenever $omega > 15\/7$. Resolving the remaining small cases $k = 4$ and $k = 5$, or removing the $omega_FF (K+1, K, K) > 2K + 1$ assumption for $k = 3K + 1$, remain compelling open problems.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] J. Nešetřil and S. Poljak. _On the complexity of the subgraph problem._ Commentationes Mathematicae Universitatis Carolinae 26(2), 1985, pp. 415–419. \
\[2\] F. Eisenbrand and F. Grandoni. _On the complexity of fixed parameter clique and dominating set._ Theoretical Computer Science 326(1–3), 2004, pp. 57–67. \
\[3\] Induced-matching $3K$-clique counting framework (preprint `000183`). _Beating Nešetřil–Poljak for $3K$-clique via Alon–Moitra–Sudakov induced matchings._ 2025–2026. \
\[4\] N. Alon, A. Moitra and B. Sudakov. _Nearly complete graphs decomposable into large induced matchings and their applications._ Journal of the European Mathematical Society 15(5), 2013, pp. 1575–1596 (STOC 2012). \
\[5\] V. Vassilevska Williams, Y. Xu, Z. Xu and R. Zhou. _New bounds for matrix multiplication: from alpha to omega._ SODA, 2024, pp. 3792–3835. \
\[6\] A. Lincoln, V. Vassilevska Williams and R. Williams. _Tight hardness for shortest cycles and paths in sparse graphs._ SODA, 2018, pp. 1236–1252.
