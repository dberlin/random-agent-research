#set document(title: "Graphs whose edges split into induced matchings of average size n/4 have at most 2 log2 n + 86 matchings")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Graphs whose edges split into induced matchings of \ average size $n\/4$ have at most $2 log_2 n + 86$ matchings]

21 December 2026]

*Abstract.* Let the edges of a graph with $n$ vertices and $m > 0$ edges be partitioned into $t$ induced matchings, and suppose $m >= t n \/ 4$, which holds in particular if every matching has at least $n\/4$ edges. Then $t <= 2 log_2 n + 84$ if the graph is bipartite and $t <= 2 log_2 n + 86$ in general. A second argument gives $t <= 2 log_2 n + sqrt(8 ln n)$ for bipartite graphs, which is smaller for all $n < e^882$. Fox, Huang and Sudakov \[1\] proved $t <= (6 + o(1)) log_2 n$ for matchings of size exactly $n\/4$, and $t <= 2 log_2 n + 2$ for regular graphs; they asked to improve the constant $6$ to $2$. The hypercube shows that $2$ cannot be lowered, so the largest number of induced matchings of size $n\/4$ is $(2 + o(1)) log_2 n$. Their suggestion that $t <= 2 log_2 n + 2$ always holds is not proved here. The proof codes every vertex by the matchings that cover it, complemented on one side, and builds a binary tree on these codes by an induction on vertex sets with the potential $N log_2 N \/ 4 + C N$; the hypothesis $m >= t n\/4$ is used once, through the Cauchy–Schwarz inequality. The same method bounds edge multicovers by induced matchings. For their second question, a family that bridges the Kneser graph and the hypercube, we give for every $1 < c < 2$ graphs whose edges are partitioned into $(c + o(1)) log_2 n$ induced matchings all of the same size $n\/4 + Theta(n \/ log n)$; the value $c = 2$ with such a surplus is impossible. The bipartite and the general bound with additive constants $84$ and $86$ have been formalized in Lean.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/induced-matching-covers")]

= Results

All graphs are finite and simple. A _matching_ is a set of edges no two of which share a vertex; it _covers_ the endpoints of its edges. A matching $M$ in a graph $G$ is _induced_ if every edge of $G$ joining two vertices covered by $M$ belongs to $M$. A family $M_1, dots, M_t$ of induced matchings of $G$ _partitions_ $G$ if every edge of $G$ lies in exactly one $M_c$. Empty matchings are allowed. Fox, Huang and Sudakov \[1\] call $G$ an $(r, t)$-_RS graph_, after Ruzsa and Szemerédi \[4\], if it is partitioned into $t$ induced matchings of size $r$ each; we use the weaker hypothesis on the average size $m\/t$, where $m$ is the number of edges. Throughout, $v$ is the number of vertices, $log_2$ is the binary and $ln$ the natural logarithm, and $H_2 (q) = -q log_2 q - (1-q) log_2 (1-q)$ with $0 log_2 0 = 0$.

*Theorem 1.* Let $G$ be a graph with $v$ vertices and $m > 0$ edges, partitioned into $t$ induced matchings, and suppose $m >= t v \/ 4$.

(a) If $G$ is bipartite, then $t <= 2 log_2 v + 84$.

(b) In general, $t <= 2 log_2 (2 v) + 84 = 2 log_2 v + 86$.

*Theorem 2.* Under the hypotheses of Theorem 1, $t <= 2 log_2 v + sqrt(8 ln v)$ if $G$ is bipartite, and $t <= 2 log_2 (2 v) + sqrt(8 ln (2 v))$ in general.

Theorem 2 is the better bound when $sqrt(8 ln v) < 84$, that is, for $v < e^882$; Theorem 1 has a constant additive term. For an $(n\/4, t)$-RS graph on $n$ vertices both theorems apply with $m = t n \/ 4$, and the hypercube (Section 7) has $t = 2 log_2 n$. Hence:

*Corollary 3.* The largest $t$ for which an $(n\/4, t)$-RS graph on $n$ vertices exists satisfies $t <= 2 log_2 n + 86$ for every $n$, and $t >= 2 log_2 n$ when $n$ is a power of $2$.

The method also bounds multicovers. Let $r$ and $ell$ be positive integers. A list of $r$ induced matchings of $G$ (repetitions allowed) is an _$ell$-fold cover_ if every edge of $G$ lies in exactly $ell$ of them; put $T = r \/ ell$, which is the number of matchings per unit of coverage, and note that the average size of the matchings is $ell m \/ r = m\/T$.

*Theorem 4.* Let $G$ have $v$ vertices and $m > 0$ edges, let a list of $r$ induced matchings be an $ell$-fold cover of $G$, put $T = r\/ell$, and suppose $m >= v T \/ 4$. Let $w = v$ if $G$ is bipartite and $w = 2 v$ otherwise. Then $T <= 2 log_2 w + 1640$, and $T <= 2 log_2 w + 84$ if $T$ is an integer.

For $ell = 1$ this is Theorem 1. The constants in Theorems 1 and 4 are not optimized.

*Between the Kneser graph and the cube.* The Kneser graph $"KG"(2k+1, k)$ is an $(n\/4 + Theta(n \/ log n), (1 + o(1)) log_2 n)$-RS graph and the hypercube an $(n\/4, 2 log_2 n)$-RS graph. In their concluding remarks Fox, Huang and Sudakov ask for a family of $(r,t)$-RS graphs that bridges these two examples, with $t = c log_2 n$ for some $c in [1, 2]$ and $r - n\/4 = Omega(n \/ log n)$ \[1, Section 5\]. Section 6 gives the following.

*Theorem 5.* For every real $1 < c < 2$ let $y in (0, 1\/2)$ be defined by $c = 2 \/ (1 + H_2 (y))$ and put $a = (1 + H_2 (y)) y (1 - 2y) \/ (1-y)^2 > 0$. There are graphs $G_j$, $j = 1, 2, dots$, with $v_j -> infinity$ vertices, each partitioned into $t_j$ induced matchings all of the same size $r_j$, such that
$ t_j \/ log_2 v_j -> c quad "and" quad (4 r_j \/ v_j - 1) log_2 v_j -> a. $
So $r_j - v_j \/ 4 = (a\/4 + o(1)) v_j \/ log_2 v_j$. The graphs can be taken bipartite.

The value $c$ is attained only in the limit, and the convergence is slow: the instances small enough to build explicitly have $t \/ log_2 v$ between about $0.99$ and $1.07$ (Section 6). The surplus that is possible for a given $c$ is limited:

*Proposition 6.* Let $G$ have $v$ vertices and $m$ edges, partitioned into $t >= 1$ induced matchings, and write $m = (1 + epsilon) t v \/ 4$ with $epsilon >= 0$. Then $t (1 + epsilon) (1 + epsilon t) <= 2 log_2 w + sqrt(8 ln w)$, with $w$ as in Theorem 4. Consequently, if a sequence of such graphs has $v -> infinity$, $t \/ log_2 v -> c > 0$ and $epsilon log_2 v -> a$, then $c + a c^2 <= 2$.

In particular no family has $c = 2$ and a surplus $r - v\/4 >= delta v \/ log v$ with $delta > 0$, and Theorem 5 cannot be extended to $c = 2$. The Kneser graphs have $c = 1$, $a = 1$ and lie on the curve $c + a c^2 = 2$, the hypercubes have $c = 2$, $a = 0$ and lie on it too. The family of Theorem 5 lies strictly below the curve: its surplus coefficient $a$ is at most $0.56$ times the largest value $(2 - c)\/c^2$ allowed by Proposition 6. Whether the curve is attained for $1 < c < 2$ is open.

*What was known.* Fox, Huang and Sudakov \[1, Theorem 1.3\] proved that an $(n\/4, t)$-RS graph on $n$ vertices has $t <= (6 + o(1)) log_2 n$, and $t <= 2 log_2 n + 2$ if it is regular; the hypercube gives $t = 2 log_2 n$ \[1, Proposition 3.1\], and adding two matchings of antipodal pairs gives $t = 2 log_2 n + 2$ when $log_2 n$ is even \[1, Corollary 3.2\]. In their concluding remarks they write that "it seems plausible" that $t <= 2 log_2 n + 2$ always, and that it would be great to improve the constant before $log_2 n$ from $6$ to $2$. Theorem 1 does the latter. It does not prove the former: our additive constant is $86$ for general graphs, and Theorem 2 gives $2 + sqrt(8 ln (2n))$. For matchings of size $c n$ with $c > 1\/4$ the number of matchings is bounded by a constant depending on $c$ \[1, Theorem 1.2\]; below $1\/4$ it can be $n^(Omega(1 \/ log log n))$ \[2\], \[1, Section 1\], so the threshold $n\/4$ in Theorem 1 cannot be lowered by a constant factor (Section 7). For the second question we did not find a construction in the literature. In December 2026 we searched for later work on both questions of \[1, Section 5\] under the names induced matching, Ruzsa–Szemerédi graph, RS graph, hypercube and Kneser graph, and looked through works citing \[1\] as listed by one citation index; we read \[1\] in full and of the other works at most abstracts. This is a report of a search and not a proof of priority.

*How the proofs work.* Let $G$ be bipartite with sides $L$ and $R$. Give each vertex a code in ${0,1}^t$: a left vertex has a $1$ at $c$ if $M_c$ covers it, a right vertex has a $1$ at $c$ if $M_c$ does _not_ cover it. Inducedness says that the endpoints of an edge are never both covered by another matching, and this makes the codes of the endpoints of an edge of $M_c$ read $(1, 0)$ at $c$ and nowhere else (Lemma 7). Inside any set of vertices, the edges whose codes read $(1,0)$ at $c$ form a matching between left vertices with bit $1$ and right vertices with bit $0$, so their number is at most about $q (1-q) <= H_2 (q) \/ 4$ times the size of the set, where $q$ is the fraction of ones at $c$, up to a covariance between side and bit. Splitting a set by the bit at a well chosen coordinate therefore loses few edges compared with $N H_2 (q) \/ 4$, which is exactly the decrease of the potential $N log_2 N \/ 4$. Summed over a whole tree of splits this gives at most about $(v log_2 v) \/ 4$ edges, while the hypothesis $m >= t v\/4$ makes a weighted count of the edges at least $m\/2 >= t v \/ 8$. In Theorem 1 each edge carries a fixed weight depending on $d_u + d_w - t$, the covariance is paid by the edges with $d_u + d_w != t$, and the vertices are first grouped into bands of similar weight of code. In Theorem 2 the tree follows a random order of the coordinates and the covariance is controlled by Pinsker's inequality.

= Codes

Let $G$ be bipartite with sides $L$ and $R$ (fixed, even if $G$ is disconnected), with $v$ vertices and $m$ edges, partitioned into induced matchings $M_1, dots, M_t$. For a vertex $x$ let $d_x$ be the number of matchings covering $x$. Each matching covers $x$ by at most one edge and the edges at $x$ lie in distinct matchings, so $d_x$ is the degree of $x$.

The _code_ of a vertex $y$ is the vector in ${0,1}^t$ whose entry at $c$ is, for $y in L$, $1$ if $M_c$ covers $y$, and for $y in R$, $1$ if $M_c$ does not cover $y$. Let $K(y)$ be the number of ones in the code, so $K(u) = d_u$ for $u in L$ and $K(w) = t - d_w$ for $w in R$. An edge $e = u w$ always has $u in L$ and $w in R$, and we put
$ x_e = K(u) - K(w) = d_u + d_w - t. $
A coordinate $c$ _splits_ $e$ if the codes of $u$ and $w$ differ at $c$.

*Lemma 7.* Let $e = u w$ be an edge of $M_c$.

(a) The codes of $u$ and $w$ read $(1, 0)$ at $c$ and at no other coordinate.

(b) Exactly $2 - x_e$ coordinates split $e$. In particular $x_e <= 1$.

(c) If $m >= t v \/ 4$, then $sum_e x_e >= 0$, the sum over all edges.

*Proof.* (a) The codes read $(1,0)$ at $c'$ exactly when $M_(c')$ covers both $u$ and $w$. Then $u w$ is an edge of $G$ joining two vertices covered by $M_(c')$, so $u w in M_(c')$ by inducedness, and $c' = c$ because $e$ lies in only one matching. Conversely $M_c$ covers $u$ and $w$.

(b) Let $n_(10)$, $n_(01)$, $n_(11)$ be the numbers of coordinates where the codes of $(u, w)$ read $(1,0)$, $(0,1)$, $(1,1)$. The number of splitting coordinates is $n_(10) + n_(01)$, and $K(u) - K(w) = (n_(10) + n_(11)) - (n_(01) + n_(11))$. Hence it equals $2 n_(10) - x_e = 2 - x_e$ by (a). It is at least $n_(10) = 1$.

(c) Every vertex $x$ contributes $d_x$ to $sum_e (d_u + d_w)$ once for each of its $d_x$ edges, so $sum_e (d_u + d_w) = sum_x d_x^2$, while $sum_x d_x = 2 m$. By the Cauchy–Schwarz inequality $sum_x d_x^2 >= (2m)^2 \/ v$, so $sum_e x_e >= 4 m^2 \/ v - t m = m (4m - t v) \/ v >= 0$. $square$

Part (c) is the only place where the size of the matchings enters.

= The split lemma

Fix a nonempty set $S$ of $N$ vertices, a set $F$ of edges with both endpoints in $S$, and real weights $P_e$ for $e in F$. For a coordinate $c$ let $A_c$ and $B_c = N - A_c$ be the numbers of vertices of $S$ whose code has a $1$, respectively a $0$, at $c$. Let $a$ be the number of left vertices in $S$, and
$ K_L = sum_(u in S inter L) K(u), quad K_S = sum_(y in S) K(y). $
For integers $A, B >= 0$ put
$ cal(E)(A, B) = (A + B) log_2 (A + B) - A log_2 A - B log_2 B = (A + B) H_2 (A \/ (A + B)), $
with $0 log_2 0 = 0$.

*Lemma 8.* For $0 <= q <= 1$, $4 q (1 - q) <= H_2 (q)$. Hence $4 A B <= (A + B) cal(E)(A, B)$ for all integers $A, B >= 0$.

*Proof.* In natural logarithms the claim is $F(q) >= 0$ for $F(q) = h(q) - 4 ln 2 dot q (1-q)$, where $h(q) = -q ln q - (1-q) ln (1-q)$. Since $F(1 - q) = F(q)$ it suffices to take $0 <= q <= 1\/2$, and $F(0) = F(1\/2) = 0$. On $(0, 1)$ the derivative is $G(q) = ln (1-q) - ln q - 4 ln 2 dot (1 - 2q)$, with $G(1\/2) = 0$ and $G'(q) = 8 ln 2 - 1 \/ (q (1-q))$, which is strictly increasing on $(0, 1\/2]$. Suppose $F(q_0) < 0$ with $0 < q_0 < 1\/2$. The mean value theorem gives $s_1 in (0, q_0)$ with $G(s_1) = F(q_0) \/ q_0 < 0$ and $s_2 in (q_0, 1\/2)$ with $G(s_2) = -F(q_0) \/ (1\/2 - q_0) > 0$. Applied to $G$ it gives $s_3 in (s_1, s_2)$ with $G'(s_3) = (G(s_2) - G(s_1)) \/ (s_2 - s_1) > 0$ and $s_4 in (s_2, 1\/2)$ with $G'(s_4) = -G(s_2) \/ (1\/2 - s_2) < 0$. As $s_3 < s_4$ this contradicts the monotonicity of $G'$. For the second claim take $q = A\/(A+B)$ and multiply by $(A + B)^2$; the case $A = B = 0$ is trivial. $square$

*Lemma 9 (split lemma).* Suppose that $F$ is nonempty and
$ N K_L - a K_S <= N sum_(e in F) (1 - (2 - x_e) P_e). quad (star) $
Then there is a coordinate $c$ with $A_c > 0$, $B_c > 0$ and
$ sum_(e in F, c "splits" e) P_e <= cal(E)(A_c, B_c) \/ 4 = N H_2 (A_c \/ N) \/ 4. $

*Proof.* Fix $c$. Let $l_1$, $l_0$ be the numbers of left vertices of $S$ with bit $1$, $0$ at $c$, and $r_1$, $r_0$ those of right vertices, so that $A_c = l_1 + r_1$, $B_c = l_0 + r_0$, $a = l_1 + l_0$ and $N = A_c + B_c$. Let $m_c$ be the number of edges of $F$ whose codes read $(1,0)$ at $c$. By Lemma 7(a) these edges belong to $M_c$, so they form a matching; their left endpoints are distinct left vertices of $S$ with bit $1$ and their right endpoints distinct right vertices of $S$ with bit $0$. Hence $m_c <= min(l_1, r_0)$, and we claim
$ N m_c <= A_c B_c + N l_1 - a A_c. quad (1) $
Indeed $A_c B_c - a A_c = A_c (N - A_c - a) = (l_1 + r_1)(r_0 - l_1)$. If $l_1 <= r_0$, then $N m_c <= N l_1$ and this term is nonnegative. If $l_1 > r_0$, then $N m_c <= N r_0 = N l_1 - N (l_1 - r_0) <= N l_1 - A_c (l_1 - r_0)$, as $A_c <= N$.

We sum (1) over $c$. By Lemma 7(a) every edge of $F$ reads $(1,0)$ at exactly one coordinate, so $sum_c m_c = abs(F)$. Counting pairs of a vertex and a coordinate where its code has a $1$ gives $sum_c l_1 = K_L$ and $sum_c A_c = K_S$. With $h_c = cal(E)(A_c, B_c) \/ 4$, Lemma 8 gives $A_c B_c <= N h_c$. So
$ N abs(F) <= N sum_c h_c + N K_L - a K_S. quad (2) $
By Lemma 7(b), counting pairs of an edge and a coordinate that splits it, $sum_c sum_(e in F, c "splits" e) P_e = sum_(e in F) (2 - x_e) P_e$.

Suppose the conclusion fails. If $A_c = 0$ or $B_c = 0$, all vertices of $S$ have the same bit at $c$, no edge of $F$ is split by $c$ and $h_c = 0$. Hence $sum_(e in F, c "splits" e) P_e >= h_c$ for every $c$, strictly when $c$ is the index of the matching that contains an edge of $F$: its endpoints lie in $S$ and read $(1,0)$ at $c$, so $A_c, B_c > 0$. Summing over $c$, $sum_c h_c < sum_(e in F) (2 - x_e) P_e$. With (2) and $(star)$,
$ N abs(F) < N sum_(e in F) (2 - x_e) P_e + N K_L - a K_S <= N sum_(e in F) (2 - x_e) P_e + N sum_(e in F) (1 - (2 - x_e) P_e) = N abs(F), $
a contradiction. $square$

The left side of $(star)$ is $N^2$ times the covariance of the indicator of the left side and $K$, for a uniform vertex of $S$. Writing $N = a + (N - a)$ one finds
$ N K_L - a K_S = sum_(u in S inter L) sum_(w in S inter R) (K(u) - K(w)). $
So if $K(u) <= K(w) + D$ for all left $u$ and right $w$ in $S$, then $N K_L - a K_S <= a (N - a) D <= N^2 D \/ 4$; in particular it is at most $0$ if $K$ is constant on $S$. In probabilistic terms, (1) says that the fraction of vertices that carry a $(1,0)$ edge at $c$ is at most $q (1 - q)$ plus the covariance of side and bit, where $q = A_c \/ N$; by Lemma 8 this is at most $H_2 (q)\/4$ plus that covariance.

= Proof of Theorem 1

For a real $C >= 0$ let $f_C (N) = N log_2 N \/ 4 + C N$ for integers $N >= 0$. Then
$ f_C (A + B) = f_C (A) + f_C (B) + cal(E)(A, B) \/ 4, $
$f_C >= 0$, and $sum_j f_C (N_j) <= f_C (sum_j N_j)$ for every finite family, because $N_j log_2 N_j <= N_j log_2 (sum_i N_i)$.

*Lemma 10 (induction).* Let $C >= 0$, let $P_e$ be real weights on the edges, and let $cal(G)$ be a family of pairs $(S, F)$, $S$ a set of vertices and $F$ a set of edges with both endpoints in $S$, such that with $(S, F)$ the family contains $(S', F')$ for every $S' subset.eq S$, where $F'$ is the set of edges of $F$ with both endpoints in $S'$. Suppose that for every $(S, F) in cal(G)$ with $F$ nonempty, either $sum_(e in F) P_e <= f_C (abs(S))$, or $S$ is the disjoint union of nonempty sets $S'$ and $S''$ such that the edges of $F$ with one endpoint in each have total weight at most $cal(E)(abs(S'), abs(S'')) \/ 4$. Then $sum_(e in F) P_e <= f_C (abs(S))$ for all $(S, F) in cal(G)$.

*Proof.* Induction on $abs(S)$. If $F$ is empty the sum is $0 <= f_C (abs(S))$. Otherwise, in the second case, the edges of $F$ are those inside $S'$, those inside $S''$ and the crossing ones, and by induction and the identity for $f_C$ their total weight is at most $f_C (abs(S')) + f_C (abs(S'')) + cal(E)(abs(S'), abs(S''))\/4 = f_C (abs(S))$. $square$

*Weights.* Let $p(1) = 6\/7$, $p(0) = 1\/2$, $p(-1) = 2\/7$ and $p(x) = 0$ for other integers $x$, and give the edge $e$ the weight $P_e = p(x_e)$. The _slack_ $g_e = 1 - (2 - x_e) P_e$ equals $1\/7$, $0$, $1\/7$ for $x_e = 1, 0, -1$ and $1$ otherwise. So $g_e >= 0$ always, $g_e >= 1\/7$ when $x_e != 0$, and $P_e <= 6\/7$.

*Claim A.* If every edge of $F$ has $x_e = 0$, then $sum_(e in F) P_e <= f_0 (abs(S))$.

*Proof.* Apply Lemma 10 with $C = 0$ to the family of pairs $(S, F)$ in which every edge of $F$ has $x_e = 0$; it is closed under passing to subsets. Let $F$ be nonempty. If $K$ is constant on $S$, the left side of $(star)$ is at most $0$ and the right side is at least $0$, so Lemma 9 gives a coordinate $c$; let $S'$ and $S''$ be the vertices of $S$ with bit $1$ and $0$ at $c$. The crossing edges are those split by $c$, and their weight is at most $cal(E)(A_c, B_c)\/4$. If $K$ is not constant on $S$, let $S'$ be the set of vertices of $S$ with $K = k$ for a value $k$ taken on $S$, and $S'' = S without S'$. An edge with $x_e = 0$ has $K(u) = K(w)$ and does not cross, so the crossing weight is $0 <= cal(E)(abs(S'), abs(S''))\/4$. $square$

*Claim B.* If $K(y) <= K(z) + 7$ for all $y, z in S$, then $sum_(e in F) P_e <= f_(21\/2) (abs(S))$ for every $F$.

*Proof.* Apply Lemma 10 with $C = 21\/2$ to the family of such pairs. Let $F$ be nonempty, $N = abs(S)$, and let $F_1$ be the set of edges of $F$ with $x_e != 0$. If $4 abs(F_1) >= 49 N$, the right side of $(star)$ is at least $N abs(F_1) \/ 7 >= 7 N^2 \/ 4$, and the left side is at most $7 N^2 \/ 4$ by the covariance bound with $D = 7$. Lemma 9 gives a coordinate, which splits $S$ as in Claim A. If $4 abs(F_1) < 49 N$, then by Claim A applied to $F without F_1$,
$ sum_(e in F) P_e <= f_0 (N) + 6\/7 dot abs(F_1) < f_0 (N) + 6\/7 dot 49 N \/ 4 = f_(21\/2) (N), $
which is the first alternative of Lemma 10. $square$

*Proof of Theorem 1(a).* For an offset $o in {0, 1, dots, 7}$ put the vertex $y$ into the _band_ $floor((K(y) + o)\/8)$, and let $E_o$ be the set of edges whose endpoints lie in the same band. Inside a band $K$ varies by at most $7$. By Claim B, applied to each band and the edges of $E_o$ inside it, and by superadditivity,
$ sum_(e in E_o) P_e <= sum_"bands" f_(21\/2) (N_"band") <= f_(21\/2) (v). $
We sum over the eight offsets and count the contribution of each edge $e = u w$. If $x_e = 0$, then $K(u) = K(w)$ and $e$ lies in all eight sets $E_o$, contributing $8 dot 1\/2 = 4$. If $x_e = plus.minus 1$, the values $K(u)$, $K(w)$ are consecutive integers $k$, $k+1$, which lie in different bands only for the one offset with $8 | k + 1 + o$; so $e$ contributes at least $7 p(x_e)$, which is $6$ for $x_e = 1$ and $2$ for $x_e = -1$. If $x_e <= -2$, it contributes $0 >= 4 + 2 x_e$. Since $x_e <= 1$ by Lemma 7(b), every edge contributes at least $4 + 2 x_e$, and with Lemma 7(c)
$ 4 m <= 4 m + 2 sum_e x_e <= 8 f_(21\/2) (v) = 2 v log_2 v + 84 v. $
With $t v <= 4 m$ this gives $t <= 2 log_2 v + 84$. $square$

*Proof of Theorem 1(b).* The _bipartite double cover_ of $G$ has two copies $(x, 0)$ and $(x, 1)$ of every vertex and the edges $(u, 0)(w, 1)$ and $(w, 0)(u, 1)$ for every edge $u w$ of $G$. Lift $M_c$ to the set of edges $(u,0)(w,1)$ with $u w in M_c$. A lifted matching is a matching. It is induced: if $(u, 0)$ and $(w, 1)$ are covered by the lift of $M_c$ and adjacent, then $u$ and $w$ are covered by $M_c$ and adjacent, so $u w in M_c$. The lifts partition the edges of the double cover, which has $2 v$ vertices and $2 m$ edges, so $2 m >= t dot 2 v \/ 4$, and part (a) gives $t <= 2 log_2 (2v) + 84$. $square$

For the hypercube with the classes of Section 7 every edge has $x_e = 0$ and $K$ is constant, all edges have weight $1\/2$, and their total weight $m\/2 = v log_2 v \/ 4$ equals $f_0 (v)$; the main term of the argument has no slack. The constant $84$ comes from the cost $(6\/7)(49\/4) = 21\/2$ per vertex of discarding the edges with $x_e != 0$ in Claim B, multiplied by $8$; the slack of these edges is needed to pay for the covariance. Part of it is spent on the bands: the weights $6\/7$ and $2\/7$ are the values $3\/4$ and $1\/4$ of $1\/2 + x\/4$ at $x = plus.minus 1$, divided by the survival probability $7\/8$, and the sum of $1\/2 + x_e \/ 4$ over the edges is at least $m\/2$ by Lemma 7(c).

= The square-root bound, multicovers and the trade-off

*Proof of Theorem 2.* Let $G$ be bipartite; the general case follows with the double cover as in Theorem 1(b). Fix an ordering $sigma(1), dots, sigma(t)$ of the coordinates. Call an edge $e$ of $M_c$ _first-good_ for $sigma$ if, among the coordinates that split $e$, the one that comes first in the ordering is $c$.

_Lower bound._ For a uniformly random ordering, each of the $2 - x_e >= 1$ coordinates that split $e$ (Lemma 7(b)) is equally likely to come first, so $e$ is first-good with probability $1 \/ (2 - x_e)$. The function $1\/(2 - x)$ is convex for $x < 2$, and the mean of $x_e$ over the edges is at least $0$ by Lemma 7(c). By Jensen's inequality the expected number of first-good edges is at least $m \/ 2$, so some ordering has at least $m\/2$ first-good edges. Fix it.

_Upper bound._ For $1 <= j <= t$, a _node_ of depth $j - 1$ is a maximal set of vertices whose codes agree at $sigma(1), dots, sigma(j-1)$; the nodes of one depth partition the vertices. An edge whose first splitting coordinate is $sigma(j)$ has both endpoints in one node of depth $j - 1$. Let $S$ be such a node, with $N$ vertices, and $c = sigma(j)$. The first-good edges of $S$ at $c$ read $(1, 0)$ at $c$, so as in the proof of Lemma 9 their number is at most $min(l_1, r_0) <= N (q(1-q) + abs(kappa))$, where $q = A_c \/ N$ and $kappa = l_1 \/ N - (a \/ N) q$ is the covariance of the side indicator $Z$ and the bit $X$ at $c$ for a uniform vertex of $S$. Let $I$ be the mutual information of $Z$ and $X$ in bits. Given $X = 1$ and $X = 0$, the probability of the left side differs from $a\/N$ by $kappa \/ q$ and $-kappa\/(1-q)$. Pinsker's inequality for two-point distributions, $D(p || p') >= (2 \/ ln 2)(p - p')^2$ in bits \[3, Lemma 11.6.1\], gives
$ I >= q (2 \/ ln 2) (kappa\/q)^2 + (1 - q)(2 \/ ln 2)(kappa\/(1-q))^2 = 2 kappa^2 \/ (q (1 - q) ln 2), $
so $kappa^2 <= (ln 2 \/ 2) q (1 - q) I <= (ln 2 \/ 8) H_2 (q) I$ by Lemma 8. Hence the number of first-good edges at the node is at most $N (H_2 (q) \/ 4 + sqrt((ln 2 \/ 8) H_2 (q) I))$.

Let $Y$ be the code of a uniform vertex and $Z$ its side. Summed over the nodes of depth $j - 1$, $sum N H_2 (q) = v H(Y_(sigma(j)) | Y_(sigma(1)), dots, Y_(sigma(j-1)))$ and $sum N I = v I(Z; Y_(sigma(j)) | Y_(sigma(1)), dots, Y_(sigma(j-1)))$. By the chain rules, summing over $j$ gives $v H(Y) <= v log_2 v$ and $v I(Z; Y) <= v H(Z) <= v$. By the Cauchy–Schwarz inequality the number of first-good edges is at most
$ v (log_2 v \/ 4 + sqrt((ln 2 \/ 8) log_2 v)) = v (log_2 v \/ 4 + sqrt(ln v \/ 8)). $
With $m\/2 >= t v \/ 8$ this gives $t <= 2 log_2 v + 8 sqrt(ln v \/ 8) = 2 log_2 v + sqrt(8 ln v)$. $square$

*Proof of Proposition 6.* Again let $G$ be bipartite; the double cover doubles $v$ and keeps $t$ and $epsilon$. By the proof of Lemma 7(c) the mean of $x_e$ over the edges is at least $4m\/v - t = epsilon t$. For an integer $x <= 1$ we have $1\/(2 - x) >= (1 + x)\/2$, because $(1 + x)(2 - x) = 2 - x(x - 1) <= 2$. So the expected number of first-good edges for a random ordering is at least $sum_e (1 + x_e)\/2 >= m (1 + epsilon t)\/2$, and the upper bound in the proof of Theorem 2 gives $(1 + epsilon) t v (1 + epsilon t) \/ 8 <= v (log_2 v \/ 4 + sqrt(ln v \/ 8))$, which is the inequality. If $v -> infinity$, $t \/ log_2 v -> c$ and $epsilon log_2 v -> a$, then $epsilon -> 0$ and $epsilon t -> a c$; dividing by $log_2 v$ gives $c (1 + a c) <= 2$. $square$

*Proof of Theorem 4.* Let $G$ be bipartite; the general case follows with the double cover, where the lifts of the $r$ matchings cover every edge exactly $ell$ times. Codes now have $r$ coordinates, one for each matching of the list, defined as before, and $K(y)$ is the number of ones divided by $ell$. A matching covers a vertex by at most one edge and every edge at $u$ lies in exactly $ell$ matchings of the list, so $ell d_u$ matchings cover $u$, where $d_u$ is the degree. Hence $K(u) = d_u$ for $u in L$, $K(w) = T - d_w$ for $w in R$, and $x_e = K(u) - K(w) = d_u + d_w - T$. As in Lemma 7, the codes of $e$ read $(1,0)$ exactly at the $ell$ matchings containing $e$, the number of coordinates splitting $e$ is $ell (2 - x_e)$, so $x_e <= 1$, and $sum_e x_e = sum_x d_x^2 - m T >= 0$ if $m >= v T\/4$. In the proof of Lemma 9 the sums over the coordinates of $m_c$, $l_1$, $A_c$ and of the split weights are $ell$ times $abs(F)$, $K_L$, $K_S$ and $sum_e (2 - x_e) P_e$, so Lemma 9 holds verbatim with the new $K$, and so does the covariance bound. If $T$ is an integer, all $K(y)$ and $x_e$ are integers and the proof of Theorem 1(a) applies word for word.

For general $T$ let $a_0 = ceil(T) - T in [0, 1)$, $alpha = 1 \/ (5 - 2 a_0) in [1\/5, 1\/3)$ and $b(x) = 1\/2 + alpha x$. Then $sum_e b(x_e) >= m\/2$. Call an edge _retained_ if $b(x_e) > 0$; dropping the other edges does not decrease the sum. For a retained edge, $x_e - a_0 = d_u + d_w - ceil(T)$ is an integer, $x_e > -(5 - 2 a_0)\/2 >= -5\/2$, and
$ 1 - (2 - x) b(x) = alpha x (x - a_0 + 1\/2) >= abs(x) \/ 10 quad (x = x_e), $
since $x > 0$ forces $x - a_0 >= 0$ and $x < 0$ forces $x - a_0 <= -1$, while $alpha >= 1\/5$. All $K(y)$ are multiples of $1\/ell$. For an offset $o in {0, 1\/ell, dots, (20 ell - 1)\/ell}$ put $y$ into the band $floor((K(y) + o)\/20)$. A retained edge lies inside a band for exactly $20 ell - ell abs(x_e)$ of the $20 ell$ offsets, because $ell abs(x_e)$ is an integer less than $20 ell$. Give a retained edge the weight $P_e = b(x_e) \/ (1 - abs(x_e)\/20)$. Averaged over the offsets, the weight of the retained edges inside bands is $sum_"retained" b(x_e) >= m\/2$. We have $P_e <= 1$: for $x_e > 0$, $b <= 5\/6$ and $1 - abs(x_e)\/20 >= 19\/20$; for $x_e <= 0$, $b <= 1\/2$ and $1 - abs(x_e)\/20 > 7\/8$. With $s = abs(x_e)\/20$ the slack is $g_e = 1 - (2 - x_e) P_e >= 1 - (1 - 2s)\/(1 - s) >= s$, using $(1 - s)^2 >= 1 - 2s$; so $g_e >= abs(x_e)\/20$.

Let $h$ be an integer nearest to $T$ and $delta = h - T$, so $abs(delta) <= 1\/2$. Label $u in L$ by $d_u$ and $w in R$ by $h - d_w$. The endpoints of a retained edge have the same label exactly when $x_e = delta$; otherwise $x_e - delta = d_u + d_w - h$ is a nonzero integer and $abs(x_e) >= 1\/2$. In a set $S$ of vertices with one label $lambda$, $K = lambda$ on the left and $K = lambda - delta$ on the right, so the left side of $(star)$ is at most $N^2 abs(delta)\/4$ and every edge inside $S$ has $x_e = delta$.

_Claim A$'$: if all vertices of $S$ have the same label, then $sum_(e in F) P_e <= f_5 (abs(S))$ for every set $F$ of retained edges inside $S$._ Use Lemma 10 with $C = 5$. If $abs(F) < 5 N$, then $sum_F P_e <= abs(F) < f_5 (N)$. Otherwise $sum_F g_e >= 5 N abs(delta)\/20 = N abs(delta)\/4$, so $(star)$ holds, and Lemma 9 gives a coordinate split.

_Claim B$'$: if $S$ lies in one band, then $sum_(e in F) P_e <= f_205 (abs(S))$ for every set $F$ of retained edges inside $S$._ Use Lemma 10 with $C = 205$. On $S$ the values of $K$ differ by less than $20$, so the left side of $(star)$ is at most $5 N^2$. If $sum_F abs(x_e) >= 100 N$, then $sum_F g_e >= 5 N$, $(star)$ holds and Lemma 9 gives a coordinate split. Otherwise fewer than $200 N$ edges of $F$ have $x_e != delta$, of total weight less than $200 N$. The others join vertices with equal labels; grouping $S$ by labels, Claim A$'$ and superadditivity bound their weight by $f_5 (N)$, and the total by $f_205 (N)$.

Summing Claim B$'$ over the bands and averaging over the offsets, $m\/2 <= f_205 (v)$, so $v T \/ 8 <= v log_2 v \/ 4 + 205 v$ and $T <= 2 log_2 v + 1640$. $square$

= Between the Kneser graph and the cube

Let $q > 4 d >= 4$ be integers and let the $2q$ colours be divided into $q$ _pairs_. In a set $U$ of colours a pair is _double_, _single_ or _empty_ if $U$ contains both, one or none of its colours. Put $A = q - 2d$ and $B = q - 4d >= 1$. The vertices of the graph $G_(q,d)$ are pairs $(U, k)$ of a _label_ $U$, a set of colours, and a _copy_ index $k$, as follows; there are no other vertices.

#align(center)[#table(
  columns: 5,
  stroke: 0.4pt,
  inset: 5pt,
  [*Class*], [*Label size*], [*Double pairs*], [*Empty pairs*], [*Copies of each label*],
  [$cal(H)$], [$q + 1$], [$d + 1$], [$d$], [$B$],
  [$cal(L)_d$], [$q$], [$d$], [$d$], [$A$],
  [$cal(L)_(d+1)$], [$q$], [$d+1$], [$d+1$], [$B$],
)]

For each colour $i$ we pair up all vertices whose label contains $i$ so that the labels of two paired vertices intersect in exactly ${i}$, and put an edge of colour $i$ on each pair. Then: there are no loops, since labels have more than one element; no pair of vertices receives two colours, since its labels would intersect in two different singletons; so $G_(q,d)$ is a simple graph whose edges are partitioned by colour. Colour $i$ is a perfect matching of the vertices whose label contains $i$, and it is induced: an edge between two such vertices has some colour $j$, its labels intersect in ${j}$ and both contain $i$, so $j = i$.

*The pairing for colour $i$.* Let $P = {i, i'}$ be the pair of $i$. We write $U^c$ for the complement of $U$ in the set of colours.

+ A vertex $(U, k)$ of $cal(H)$ with $i in U$ is paired with $(U^c union {i}, k)$. The two labels intersect in ${i}$. Outside $P$, complementation exchanges double and empty pairs and keeps single pairs single. If $P$ is double in $U$, the new label has $P$ single, $d$ double and $d$ empty pairs, so it lies in $cal(L)_d$, and $k <= B <= A$. If $P$ is single in $U$, the new label has $P$ double, $d + 1$ double and $d + 1$ empty pairs, so it lies in $cal(L)_(d+1)$. The map $U |-> U^c union {i}$ is an involution on sets containing $i$, so this step uses exactly the copies $1, dots, B$ of every label of $cal(L)_d$ that contains $i$ and in which $P$ is single, and all vertices of $cal(L)_(d+1)$ in which $P$ is double.
+ A remaining vertex $(U, k)$ of $cal(L)_(d+1)$ with $i in U$ has $P$ single. It is paired with $(U', k)$, where $U'$ agrees with $U$ on $P$ and is the complement of $U$ on all other pairs. Then $U' in cal(L)_(d+1)$, the labels intersect in ${i}$, and $U |-> U'$ is an involution without fixed points.
+ The remaining vertices containing $i$ are those of $cal(L)_d$: all $A$ copies of each label with $P$ double, and the copies $B + 1, dots, A$, that is $A - B = 2d$ copies, of each label with $P$ single. A label $U$ of $cal(L)_d$ with $P$ double has $d - 1$ further double pairs, $d$ empty pairs and therefore exactly $A$ single pairs; index its $A$ copies by its single pairs $J$. A label $V$ of $cal(L)_d$ with $P$ single has $d$ empty pairs outside $P$; index its $2d$ remaining copies by the pairs $(J, j)$ of an empty pair $J$ of $V$ and a colour $j in J$. The copy $J$ of $U$, where $U inter J = {j}$, is paired with the copy $(J, j)$ of
  $ V = (U^c union {i}) without J. $
  Outside $P union J$, complementation turns the $d - 1$ double and $d$ empty pairs of $U$ into $d - 1$ empty and $d$ double pairs; $J$ becomes empty and $P$ single. So $V in cal(L)_d$, $P$ is single in $V$ and $J$ is an empty pair of $V$, and the labels intersect in ${i}$. Conversely $U$ is recovered from $(V, J, j)$ as the set consisting of $P$, of $j$, and of the complement of $V$ on the pairs other than $P$ and $J$; this is a label of $cal(L)_d$ with $P$ double and $J$ single. So this step is a bijection between the two kinds of remaining copies.

Every vertex whose label contains $i$ is paired exactly once. The bijections between copies and indices in steps 1 and 3 are arbitrary and may be chosen separately for each label and each colour; no compatibility between colours is needed.

*Counting.* Let $H_0$, $L_0$, $L_1$ be the numbers of labels in $cal(H)$, $cal(L)_d$, $cal(L)_(d+1)$. Choosing the double and the empty pairs and one colour of each single pair,
$ L_0 = binom(q, 2d) binom(2d, d) 2^(q - 2d), quad H_0 / L_0 = (q - 2d) / (2(d+1)), quad L_1 / H_0 = (q - 2d - 1) / (2(d+1)). $
The graph has $v = B H_0 + A L_0 + B L_1$ vertices and $t = 2q$ colours. Permutations of the pairs and exchanges inside pairs map the set of vertices of each class onto itself and act transitively on the colours, so every colour is contained in the same number of labels, counted with copies, and all matchings have the same size $r$. Counting pairs of a vertex and a colour of its label gives $2 r dot 2q = (q + 1) B H_0 + q A L_0 + q B L_1 = q v + B H_0$, that is,
$ r = v\/4 dot (1 + f \/ q), quad f = B H_0 \/ v. $
For example $(q, d) = (5, 1)$ gives $v = 660$, $t = 10$, $r = 171$; $(6, 1)$ gives $v = 3600$, $t = 12$, $r = 940$; $(7, 1)$ gives $v = 16800$, $t = 14$, $r = 4380$; and $(9, 2)$ gives $v = 154560$, $t = 18$, $r = 39200$. Here $t \/ log_2 v$ is $1.068$, $1.016$, $0.997$ and $1.044$.

*Proof of Theorem 5.* Fix $y in (0, 1\/2)$, let $d = floor(y q \/ 2)$ and let $q -> infinity$; then $d >= 1$ and $q > 4d$ for large $q$. By the displayed ratios
$ 1 / f = 1 + (2(d+1))/(q - 4d) + (q - 2d - 1)/(2(d+1)) -> 1 + y/(1 - 2y) + (1-y)/y = (1-y)^2 / (y (1 - 2y)). $
Since $A, B <= q$ and the ratios are at most $q$, $log_2 v = log_2 L_0 + O(log q)$. From $log_2 binom(n, k) = n H_2 (k\/n) + O(log n)$ and $2d\/q = y + O(1\/q)$ we get $log_2 L_0 = q H_2 (y) + 2d + (q - 2d) + O(log q)$, so $log_2 v = (1 + H_2 (y)) q + O(log q)$. Hence $t \/ log_2 v = 2q \/ log_2 v -> 2 \/ (1 + H_2 (y)) = c$ and $(4r\/v - 1) log_2 v = (f\/q) log_2 v -> (1 + H_2 (y)) y (1 - 2y)\/(1-y)^2 = a$. As $y$ runs through $(0, 1\/2)$, $H_2 (y)$ runs through $(0, 1)$ and $c$ through $(1, 2)$. The bipartite double cover, with every matching lifted to both orientations of its edges as in the proof of Theorem 1(b), doubles $v$ and $r$ and keeps $t$, so the limits are the same. $square$

The limits satisfy Proposition 6: $c + a c^2 <= 2$ is equivalent to $2 y (1 - 2y) \/ (1-y)^2 <= H_2 (y)$, which follows from $H_2 (y) >= 4 y (1-y)$ (Lemma 8) and $1 - 2y <= (1-y)^2 <= 2 (1-y)^3$. Numerically, on a grid of $y$, $c + a c^2 <= 1.998$ and $a <= 0.557 (2 - c)\/c^2$ (`Check.py`). As $y -> 0$ or $y -> 1\/2$ the coefficient $a$ tends to $0$, so the family approaches neither the Kneser graphs, which have $a = 1$ at $c = 1$, nor any family with a surplus at $c = 2$, which Proposition 6 excludes.

= Tightness, the threshold, and open problems

*The hypercube.* Let $Q_k$ have the vertices ${0,1}^k$, $n = 2^k$, and edges between vectors at Hamming distance $1$. For a direction $i$ and a parity $p$ let $M_(i,p)$ be the set of edges in direction $i$ whose endpoints have parity $p$ on the coordinates other than $i$. Two distinct edges of $M_(i,p)$ differ in an even, hence at least $2$, number of coordinates other than $i$, so no edge joins their endpoints: $M_(i,p)$ is an induced matching of size $n\/4$, and the $2k$ matchings partition the edges. So $Q_k$ is an $(n\/4, 2 log_2 n)$-RS graph \[1, Proposition 3.1\], it is bipartite, and the leading constant $2$ in Theorems 1, 2 and 4 cannot be lowered. If $k$ is even, the antipodal edges $u u'$ with $u + u' = (1, dots, 1)$ form two further induced matchings of size $n\/4$, according to the parity of the weight of $u$, which keep the other matchings induced; this gives a non-bipartite $(n\/4, 2 log_2 n + 2)$-RS graph \[1, Corollary 3.2\]. `Check.py` verifies both for $k <= 8$. We do not know a bipartite graph satisfying the hypotheses of Theorem 1 with $t > 2 log_2 v$.

*The threshold.* The hypothesis $m >= t v\/4$ is used only in Lemma 7(c). If $m = (1 - eta) t v\/4$, the same computation gives $sum_e x_e >= -eta t m$, and the proof of Theorem 1 gives nothing once $eta t >= 2$. This loss is genuine: for every constant $c < 1\/4$ there are $(c n, n^(Omega(1 \/ log log n)))$-RS graphs \[2\], \[1, Section 1\], so no bound of the form $O(log n)$ holds for matchings of size $c n$. For the regime between, with matchings of size $(1\/4 - o(1)) n$, we have no results.

*Problem 1* (suggested in \[1, Section 5\]). Does every $(n\/4, t)$-RS graph on $n$ vertices satisfy $t <= 2 log_2 n + 2$? Theorem 1 gives $2 log_2 n + 86$, and Theorem 2 gives $2 log_2 n + 2 + sqrt(8 ln (2 n))$.

*Problem 2.* Does every bipartite graph satisfying the hypotheses of Theorem 1 have $t <= 2 log_2 v$?

*Problem 3.* For $1 < c < 2$, is the largest surplus coefficient $a$ in Theorem 5 equal to $(2 - c)\/c^2$, the bound of Proposition 6?

= Lean formalization

The Lean 4 development, built on Mathlib, checks Theorem 1(a) and (b) and Lemmas 7, 8, 9 and 10 with Claims A and B. Each headline depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.

*Formal statements.* All names are in the namespace `InducedMatchingCovers`.

#show raw: set text(size: 7.6pt)
#table(
  columns: (1.9fr, 3.6fr, 1.6fr),
  stroke: 0.4pt,
  inset: 5pt,
  [*Statement*], [*Lean theorem*], [*File*],
  [Theorem 1(a)], [`headline` (from `bipartite_bound`)], [`Headline.lean`],
  [Theorem 1(b)], [`headline_general`], [`Headline.lean`],
  [Lemma 7(a)], [`ten_iff`, `card_ten`], [`Basic.lean`],
  [Lemma 7(b)], [`nsplit_eq`, `xe_le_one`], [`Basic.lean`],
  [Lemma 7(c)], [`sum_xe_nonneg`, `deg_left`, `deg_right`], [`Basic.lean`],
  [Lemma 8], [`four_log_two_mul_le_binEntropy`, \ `four_log_two_mul_le_Hn`], [`Numeric.lean`],
  [Inequality (1)], [`node_ineq`, `mc_le_left`, `mc_le_right`], [`Numeric.lean`, `Split.lean`],
  [Lemma 9], [`exists_good_coord`], [`Split.lean`],
  [Covariance bound], [`cov_le`], [`Split.lean`],
  [Properties of $f_C$], [`pot_add`, `pot_nonneg`, `sum_pot_le`], [`Numeric.lean`],
  [Lemma 10], [`pot_induction`], [`Induction.lean`],
  [Claims A and B], [`level0`, `levelB`], [`Induction.lean`],
  [Bands and offsets], [`sum_survive_le`, `card_offsets_ge`, `edge_contrib`, `four_card_le`], [`Bound.lean`, `Numeric.lean`],
  [Double cover], [`isInducedPartition_lift`, `card_lift`], [`DoubleCover.lean`],
)

#show raw: set text(size: 8.8pt)
*Definitions.* `Basic.lean`: a bipartite graph with sides `α` and `β` (finite types) is a set of edges `E : Finset (α × β)`; its vertices are all elements of `α ⊕ β`, so $v$ = `Fintype.card α + Fintype.card β`, isolated vertices included. For `M : Fin t → Finset (α × β)`, `IsInducedPartition E M` says: every `M c` is a subset of `E`; two edges of `M c` that share an endpoint are equal; if `e, f ∈ M c` and `(e.1, f.2) ∈ E`, then `(e.1, f.2) ∈ M c` (inducedness); every edge of `E` lies in exactly one `M c`. `bit`, `K` and `xe` are the code, its number of ones and $x_e$. The statement of `headline` is: for `E`, `M` with these four properties (spelled out as hypotheses), `0 < E.card` and `t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card`, we have `(t : ℝ) ≤ 2 * Real.logb 2 (Fintype.card α + Fintype.card β) + 84`. The statement of `headline_general` is: for a `SimpleGraph G` on a finite type `V` and `M : Fin t → Finset (Sym2 V)` such that every `M c` is a subset of `G.edgeFinset`, two edges of `M c` sharing a vertex are equal, an edge `s(u, w)` of `G` whose endpoints are both covered by `M c` lies in `M c`, and every edge lies in exactly one `M c`, if `0 < G.edgeFinset.card` and `t * Fintype.card V ≤ 4 * G.edgeFinset.card`, then `(t : ℝ) ≤ 2 * Real.logb 2 (2 * Fintype.card V) + 84`.

*Differences from the text.* The formal proof uses natural logarithms: `Hn a b` is $cal(E)(a, b) ln 2$ and `pot C n` is $n ln n \/ (4 ln 2) + C n = f_C (n)$, and Lemma 8 is stated for `Real.binEntropy`, the binary entropy in nats. Lemma 10 is stated for an arbitrary family `Good` of pairs closed under restriction, with the cut given by a subset `S' ⊆ S`. The weights $p$ are defined on all integers, with value $0$ outside ${-1, 0, 1}$, so the edges with $x_e <= -2$ are kept with weight $0$ instead of being dropped. The sum over the offsets is taken directly, without averaging.

*Scope.* Not formalized: Theorem 2, Theorem 4 beyond the case $ell = 1$ (which is Theorem 1), Corollary 3 (the hypercube is checked by `Check.py` for small $k$ only), Theorem 5 and the construction of Section 6, Proposition 6, and the examples of Section 7. The script `Check.py` uses only the standard library and runs in a few seconds. It verifies the hypercube examples for $k <= 8$; builds $G_(q,d)$ for $(q, d) = (5,1), (6,1), (7,1), (9,2)$ from the definitions and checks edge by edge that it is a simple graph partitioned into induced matchings of the stated size, together with the formulas for $L_0$, $H_0 \/ L_0$, $L_1 \/ H_0$, $v$ and $r$; checks Lemma 7, inequality (1) and Lemma 9 on hypercubes, double covers of the antipodal examples and $40$ random bipartite instances; runs the induction of Section 4 as an algorithm on these instances, finding at every node the coordinate or cut that the proof asserts and checking the bound of Claim A or B; and evaluates the trade-off of Section 6 on a grid. Weights and condition $(star)$ use exact fractions and the entropy terms floating point with tolerance $10^(-9)$; the script is not part of any proof.

= References

\[1\] J. Fox, H. Huang and B. Sudakov. #link("https://arxiv.org/abs/1512.07852")[_On graphs decomposable into induced matchings of linear sizes._] Bulletin of the London Mathematical Society 49(1), 2017, pp. 45–57; arXiv:1512.07852. Cited from the published version. \
\[2\] E. Fischer, E. Lehman, I. Newman, S. Raskhodnikova, R. Rubinfeld and A. Samorodnitsky. _Monotonicity testing over general poset domains._ STOC 2002, pp. 474–483. \
\[3\] T. M. Cover and J. A. Thomas. _Elements of Information Theory._ Second edition, Wiley, 2006. \
\[4\] I. Z. Ruzsa and E. Szemerédi. _Triple systems with no six points carrying three triangles._ Combinatorics (Keszthely, 1976), Colloquia Mathematica Societatis János Bolyai 18, 1978, pp. 939–945.
