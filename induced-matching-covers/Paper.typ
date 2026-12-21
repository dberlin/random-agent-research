#set document(title: "Graphs whose edges split into induced matchings of average size n/4 have at most 2 log2 n + 2 matchings")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Graphs whose edges split into induced matchings of \ average size $n\/4$ have at most $2 log_2 n + 2$ matchings]

21 December 2026]

*Abstract.* Let the edges of a graph with $n$ vertices and $m > 0$ edges be partitioned into $t$ induced matchings, and suppose $m >= t n \/ 4$, which holds in particular if every matching has at least $n\/4$ edges. We prove $t <= 2 log_2 n$ if the graph is bipartite and $t <= 2 log_2 n + 2$ in general. Both bounds are attained: the first by the hypercube, the second by the hypercube of even dimension with two matchings of antipodal pairs added (for instance the Clebsch graph, with $n = 16$ and $t = 10$) and by $K_4$. Fox, Huang and Sudakov \[1\] proved $t <= (6 + o(1)) log_2 n$ for matchings of size exactly $n\/4$ and wrote in their concluding remarks that $t <= 2 log_2 n + 2$ seems plausible; Theorem 1 proves this bound. The proof codes every vertex by the matchings that cover it, complemented on one side, and shows by induction on vertex sets $U$ that the number $K$ of distinct codes in $U$ satisfies $3 abs(U) log_2 K >= sum_e (6 + 2 x_e) - sum_y (2 d_y - t)^+$, where $e$ runs over the edges inside $U$, $y$ over $U$, $d$ is the degree and $x_e$ is the degree sum of $e$ minus $t$. The induction splits $U$ by one coordinate of the codes. The coordinate is found by flipping, in every coordinate, the bits at the endpoints of the edges of the corresponding matching inside $U$, which preserves the coordinate counts and makes the code distance across each edge a function of local degrees, and by a weighted Cauchy–Schwarz inequality. Both bounds have been formalized in Lean 4 with Mathlib.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/induced-matching-covers")] For $ell$-fold covers by $r$ induced matchings the same argument gives the same bounds for $r\/ell$ in place of $t$ when $r\/ell$ is an integer (this case is not formalized); for other values of $r\/ell$ we keep an earlier bound with additive constant $1640$. For the second question of \[1\], a family that bridges the Kneser graph and the hypercube, we give for every $1 < c < 2$ graphs whose edges are partitioned into $(c + o(1)) log_2 n$ induced matchings all of the same size $n\/4 + Theta(n \/ log n)$, and we show that such families satisfy $c + a c^2 <= 2$, where $a$ is the coefficient of the surplus.

= Results

All graphs are finite and simple. A _matching_ is a set of edges no two of which share a vertex; it _covers_ the endpoints of its edges. A matching $M$ in a graph $G$ is _induced_ if every edge of $G$ joining two vertices covered by $M$ belongs to $M$. A family $M_1, dots, M_t$ of induced matchings of $G$ _partitions_ $G$ if every edge of $G$ lies in exactly one $M_c$. Empty matchings are allowed. Fox, Huang and Sudakov \[1\] call $G$ an $(r, t)$-_RS graph_, after Ruzsa and Szemerédi \[4\], if it is partitioned into $t$ induced matchings of size $r$ each; we use the weaker hypothesis on the average size $m\/t$, where $m$ is the number of edges. Throughout, $v$ is the number of vertices, $log_2$ is the binary and $ln$ the natural logarithm, $z^+ = max(z, 0)$, and $H_2 (q) = -q log_2 q - (1-q) log_2 (1-q)$ with $0 log_2 0 = 0$.

*Theorem 1.* Let $G$ be a graph with $v$ vertices and $m > 0$ edges, partitioned into $t$ induced matchings, and suppose $m >= t v \/ 4$.

(a) If $G$ is bipartite, then $t <= 2 log_2 v$.

(b) In general, $t <= 2 log_2 (2 v) = 2 log_2 v + 2$.

Both parts have been checked in Lean (Section 8). Both are attained (Section 7): the hypercube $Q_k$ is bipartite with $v = 2^k$ and $t = 2k$; for even $k$, $Q_k$ with two matchings of antipodal pairs added has $t = 2k + 2$ \[1, Corollary 3.2\]. For $k = 2$ this graph is $K_4$, partitioned into its six edges, and for $k = 4$ it is the Clebsch graph, with $v = 16$ and $t = 10$. For an $(n\/4, t)$-RS graph on $n$ vertices Theorem 1 applies with $m = t n\/4$. Hence:

*Corollary 2.* The largest $t$ for which an $(n\/4, t)$-RS graph on $n$ vertices exists is at most $2 log_2 n + 2$ for every $n$, with equality when $n >= 4$ is a power of $4$. For bipartite $(n\/4, t)$-RS graphs it is at most $2 log_2 n$, with equality when $n >= 4$ is a power of $2$.

The method also bounds multicovers. Let $r$ and $ell$ be positive integers. A list of $r$ induced matchings of $G$ (repetitions allowed) is an _$ell$-fold cover_ if every edge of $G$ lies in exactly $ell$ of them; put $T = r \/ ell$, which is the number of matchings per unit of coverage, and note that the average size of the matchings is $ell m \/ r = m\/T$.

*Theorem 3.* Let $G$ have $v$ vertices and $m > 0$ edges, let a list of $r$ induced matchings be an $ell$-fold cover of $G$, put $T = r\/ell$, and suppose $m >= v T \/ 4$. Let $w = v$ if $G$ is bipartite and $w = 2 v$ otherwise. If $T$ is an integer, then $T <= 2 log_2 w$. For every $T$, $T <= 2 log_2 w + 1640$.

For $ell = 1$ the first statement is Theorem 1. The proof of Theorem 1 uses that $T$ is an integer at two places (Section 4), and for $T$ not an integer we only have the second statement, by an earlier and weaker argument; its constant is not optimized. Theorem 3 for $ell >= 2$ has not been formalized.

*Between the Kneser graph and the cube.* The Kneser graph $"KG"(2k+1, k)$ is an $(n\/4 + Theta(n \/ log n), (1 + o(1)) log_2 n)$-RS graph and the hypercube an $(n\/4, 2 log_2 n)$-RS graph. In their concluding remarks Fox, Huang and Sudakov ask for a family of $(r,t)$-RS graphs that bridges these two examples, with $t = c log_2 n$ for some $c in [1, 2]$ and $r - n\/4 = Omega(n \/ log n)$ \[1, Section 5\]. Section 6 gives the following.

*Theorem 4.* For every real $1 < c < 2$ let $y in (0, 1\/2)$ be defined by $c = 2 \/ (1 + H_2 (y))$ and put $a = (1 + H_2 (y)) y (1 - 2y) \/ (1-y)^2 > 0$. There are graphs $G_j$, $j = 1, 2, dots$, with $v_j -> infinity$ vertices, each partitioned into $t_j$ induced matchings all of the same size $r_j$, such that
$ t_j \/ log_2 v_j -> c quad "and" quad (4 r_j \/ v_j - 1) log_2 v_j -> a. $
So $r_j - v_j \/ 4 = (a\/4 + o(1)) v_j \/ log_2 v_j$. The graphs can be taken bipartite.

The value $c$ is attained only in the limit, and the convergence is slow: the instances small enough to build explicitly have $t \/ log_2 v$ between about $0.99$ and $1.07$ (Section 6). The surplus that is possible for a given $c$ is limited:

*Proposition 5.* Let $G$ have $v$ vertices and $m$ edges, partitioned into $t >= 1$ induced matchings, and write $m = (1 + epsilon) t v \/ 4$ with $epsilon >= 0$. Then $t (1 + epsilon) (1 + epsilon t) <= 2 log_2 w + sqrt(8 ln w)$, with $w$ as in Theorem 3. Consequently, if a sequence of such graphs has $v -> infinity$, $t \/ log_2 v -> c > 0$ and $epsilon log_2 v -> a$, then $c + a c^2 <= 2$.

In particular no family has $c = 2$ and a surplus $r - v\/4 >= delta v \/ log v$ with $delta > 0$, and Theorem 4 cannot be extended to $c = 2$. The Kneser graphs have $c = 1$, $a = 1$ and lie on the curve $c + a c^2 = 2$, the hypercubes have $c = 2$, $a = 0$ and lie on it too. The family of Theorem 4 lies strictly below the curve: its surplus coefficient $a$ is at most $0.56$ times the largest value $(2 - c)\/c^2$ allowed by Proposition 5. Whether the curve is attained for $1 < c < 2$ is open. The proof of Theorem 1 gives $t (3 + 2 epsilon + epsilon t) <= 6 log_2 w$, which has no error term but yields only $c + a c^2 \/ 3 <= 2$ in the limit.

*What was known.* Fox, Huang and Sudakov \[1, Theorem 1.3\] proved that an $(n\/4, t)$-RS graph on $n$ vertices has $t <= (6 + o(1)) log_2 n$, and $t <= 2 log_2 n + 2$ if it is regular; the hypercube gives $t = 2 log_2 n$ \[1, Proposition 3.1\], and adding two matchings of antipodal pairs gives $t = 2 log_2 n + 2$ when $log_2 n$ is even \[1, Corollary 3.2\]. In their concluding remarks they write that "it seems plausible" that $t <= 2 log_2 n + 2$ always, and that it would be great to improve the constant before $log_2 n$ from $6$ to $2$. Theorem 1(b) proves the former, under the weaker hypothesis on the average size of the matchings, and Theorem 1(a) gives $2 log_2 n$ for bipartite graphs. For matchings of size $c n$ with $c > 1\/4$ the number of matchings is bounded by a constant depending on $c$ \[1, Theorem 1.2\]; below $1\/4$ it can be $n^(Omega(1 \/ log log n))$ \[2\], \[1, Section 1\], so the threshold $n\/4$ in Theorem 1 cannot be lowered by a constant factor (Section 7). We did not find either bound of Theorem 1, or a construction for the second question, in the literature. In December 2026 we searched for later work on both questions of \[1, Section 5\] under the names induced matching, Ruzsa–Szemerédi graph, RS graph, hypercube and Kneser graph, and looked through works citing \[1\] as listed by one citation index; we read \[1\] in full and of the other works at most abstracts. This is a report of a search and not a proof of priority.

*How the proof works.* Let $G$ be bipartite with sides $L$ and $R$. Give each vertex a code in ${0,1}^t$: a left vertex has a $1$ at $c$ if $M_c$ covers it, a right vertex has a $1$ at $c$ if $M_c$ does _not_ cover it. Inducedness says that the endpoints of an edge are never both covered by another matching, and this makes the codes of the endpoints of an edge $e = u w$ differ in exactly $2 - x_e$ coordinates, where $x_e = d_u + d_w - t$ and $d$ is the degree (Lemma 6). For a set $U$ of vertices we prove by induction that the number $K(U)$ of distinct codes in $U$ satisfies
$ 3 abs(U) log_2 K(U) >= sum_(e "inside" U) (6 + 2 x_e) - sum_(y in U) (2 d_y - t)^+ $
(Proposition 11). At the set of all vertices the right side is at least $3 t v \/ 2$ when $m >= t v \/ 4$, and $K <= v$, so $t <= 2 log_2 v$. The induction splits $U$ by the bit at one coordinate; the number of codes is additive over the two parts, and an entropy inequality (Lemma 9) pays for the edges that are cut, provided the coordinate is well chosen. To choose it, flip in every coordinate $c$ the bits at both endpoints of every edge of $M_c$ inside $U$. This keeps the number of ones in every coordinate, and makes the modified codes of the endpoints of an edge $e$ inside $U$ differ in exactly $D_e - x_e$ coordinates, where $D_e$ is the sum of the degrees of the endpoints of $e$ inside $U$ (Lemma 7). A weighted Cauchy–Schwarz inequality compares these distances with the variances of the coordinates (Lemma 8), and this is enough when $D_e >= 3$ for every edge (Lemma 10). An edge with $D_e = 2$ is an isolated edge inside $U$; it is split off with its two endpoints and paid for by the term $(2 d_y - t)^+$. The hypothesis $m >= t v\/4$ is used only in the final computation.

= Codes

Let $G$ be bipartite with sides $L$ and $R$ (fixed, even if $G$ is disconnected), with $v$ vertices and $m$ edges, partitioned into induced matchings $M_1, dots, M_t$. For a vertex $x$ let $d_x$ be the number of matchings covering $x$. Each matching covers $x$ by at most one edge and the edges at $x$ lie in distinct matchings, so $d_x$ is the degree of $x$.

The _code_ of a vertex $y$ is the vector in ${0,1}^t$ whose entry at $c$ is, for $y in L$, $1$ if $M_c$ covers $y$, and for $y in R$, $1$ if $M_c$ does not cover $y$. Let $K(y)$ be the number of ones in the code, so $K(u) = d_u$ for $u in L$ and $K(w) = t - d_w$ for $w in R$. An edge $e = u w$ always has $u in L$ and $w in R$, and we put
$ x_e = K(u) - K(w) = d_u + d_w - t. $
A coordinate $c$ _splits_ $e$ if the codes of $u$ and $w$ differ at $c$.

*Lemma 6.* Let $e = u w$ be an edge of $M_c$.

(a) The codes of $u$ and $w$ read $(1, 0)$ at $c$ and at no other coordinate.

(b) Exactly $2 - x_e$ coordinates split $e$: the coordinate $c$ and the $1 - x_e$ coordinates $c'$ for which $M_(c')$ covers neither $u$ nor $w$. In particular $x_e <= 1$.

(c) $sum_e x_e = sum_x d_x^2 - t m >= m (4 m - t v) \/ v$, the sums over all edges and all vertices.

*Proof.* (a) The codes read $(1,0)$ at $c'$ exactly when $M_(c')$ covers both $u$ and $w$. Then $u w$ is an edge of $G$ joining two vertices covered by $M_(c')$, so $u w in M_(c')$ by inducedness, and $c' = c$ because $e$ lies in only one matching. Conversely $M_c$ covers $u$ and $w$.

(b) The codes read $(0, 1)$ at $c'$ exactly when $M_(c')$ covers neither endpoint. Let $n_(10)$, $n_(01)$, $n_(11)$ be the numbers of coordinates where the codes of $(u, w)$ read $(1,0)$, $(0,1)$, $(1,1)$. The number of splitting coordinates is $n_(10) + n_(01)$, and $K(u) - K(w) = (n_(10) + n_(11)) - (n_(01) + n_(11))$. Hence it equals $2 n_(10) - x_e = 2 - x_e$ by (a), and $n_(01) = 1 - x_e >= 0$.

(c) Every vertex $x$ contributes $d_x$ to $sum_e (d_u + d_w)$ once for each of its $d_x$ edges, so $sum_e (d_u + d_w) = sum_x d_x^2$, while $sum_x d_x = 2 m$. By the Cauchy–Schwarz inequality $sum_x d_x^2 >= (2m)^2 \/ v$. $square$

= Proof of Theorem 1

Keep the setting of Section 2. For a set $U$ of vertices let $F(U)$ be the set of edges with both endpoints in $U$, let $N = abs(U)$, and for $y in U$ let $h_y$ be the number of edges of $F(U)$ at $y$. For an edge $e = u w$ of $F(U)$ put $D_e = h_u + h_w$; so $D_e >= 2$, with equality exactly when $e$ is an isolated edge of the subgraph induced by $U$. For a coordinate $c$ let $A_c$ and $B_c = N - A_c$ be the numbers of vertices of $U$ whose code has a $1$, respectively a $0$, at $c$. Let $K(U)$ be the number of distinct codes of vertices of $U$. For a vertex $y$ put $s_y = 2 d_y - t$, an integer, and
$ R(U) = sum_(e in F(U)) (6 + 2 x_e) - sum_(y in U) s_y^+. $
The degrees $d_y$, the numbers $x_e$ and the codes are always those of $G$; only $h$ and $D$ depend on $U$.

*Lemma 7 (swap).* Fix $U$ and write $F = F(U)$. For $y in U$ and a coordinate $c$ let $omega_c (y)$ be the entry of the code of $y$ at $c$, changed to the other value if $y$ is an endpoint of an edge of $F inter M_c$, and let $omega(y) = (omega_c (y))_c$.

(a) For every $c$, exactly $A_c$ vertices $y in U$ have $omega_c (y) = 1$.

(b) For every edge $e = u w$ of $F$, the vectors $omega(u)$ and $omega(w)$ differ in exactly $D_e - x_e$ coordinates.

*Proof.* (a) By Lemma 6(a) an edge of $F inter M_c$ has a $1$ at $c$ in the code of its left endpoint and a $0$ in the code of its right endpoint, so the change at its endpoints exchanges a $1$ and a $0$. The edges of $M_c$ have no common endpoints.

(b) Let $c_0$ be the index of the matching that contains $e$. By Lemma 6(a) no $M_c$ with $c != c_0$ covers both $u$ and $w$, and a vertex whose entry at $c$ is changed is covered by $M_c$. We go through the coordinates. At $c_0$ the codes read $(1, 0)$, both entries are changed, and $omega(u)$, $omega(w)$ differ. If $M_c$ covers neither $u$ nor $w$, the codes read $(0, 1)$, nothing is changed, and they differ; by Lemma 6(b) there are $1 - x_e$ such coordinates. If $M_c$ covers $u$ but not $w$, the codes read $(1, 1)$, the entry of $w$ is not changed, and $omega(u)$, $omega(w)$ differ at $c$ exactly when the edge of $M_c$ at $u$ lies in $F$. The $h_u$ edges of $F$ at $u$ lie in distinct matchings, one of which is $M_(c_0)$, so this happens for $h_u - 1$ coordinates. In the same way, the coordinates $c$ for which $M_c$ covers $w$ but not $u$ contribute $h_w - 1$. The total is $1 + (1 - x_e) + (h_u - 1) + (h_w - 1) = D_e - x_e$. $square$

*Lemma 8 (weighted Cauchy–Schwarz).* For every real function $g$ on $U$ and every real $mu$,
$ sum_(e = u w in F(U)) (g(u) - g(w))^2 / D_e <= sum_(y in U) (g(y) - mu)^2. $

*Proof.* For reals $a, b$ and $h, k > 0$ we have $(a - b)^2 \/ (h + k) <= a^2 \/ h + b^2 \/ k$, because $(h + k)(k a^2 + h b^2) - h k (a - b)^2 = (k a + h b)^2$. Apply this with $a = g(u) - mu$, $b = g(w) - mu$, $h = h_u$, $k = h_w$ and sum over the edges. A vertex $y$ occurs in $h_y$ of the terms, each time as $(g(y) - mu)^2 \/ h_y$, so the sum is at most the right side; vertices with $h_y = 0$ only add to the right side. $square$

For integers $A, B >= 0$ put
$ cal(E)(A, B) = (A + B) log_2 (A + B) - A log_2 A - B log_2 B = (A + B) H_2 (A \/ (A + B)), $
with $0 log_2 0 = 0$.

*Lemma 9.* (a) For $0 <= q <= 1$, $4 q (1 - q) <= H_2 (q)$. Hence $4 A B <= (A + B) cal(E)(A, B)$ for all integers $A, B >= 0$.

(b) For positive integers $N_0, N_1, K_0, K_1$ and $N = N_0 + N_1$,
$ 4 N_0 N_1 \/ N + N_0 log_2 K_0 + N_1 log_2 K_1 <= N log_2 (K_0 + K_1). $

*Proof.* (a) In natural logarithms the claim is $F(q) >= 0$ for $F(q) = h(q) - 4 ln 2 dot q (1-q)$, where $h(q) = -q ln q - (1-q) ln (1-q)$. Since $F(1 - q) = F(q)$ it suffices to take $0 <= q <= 1\/2$, and $F(0) = F(1\/2) = 0$. On $(0, 1)$ the derivative is $G(q) = ln (1-q) - ln q - 4 ln 2 dot (1 - 2q)$, with $G(1\/2) = 0$ and $G'(q) = 8 ln 2 - 1 \/ (q (1-q))$, which is strictly increasing on $(0, 1\/2]$. Suppose $F(q_0) < 0$ with $0 < q_0 < 1\/2$. The mean value theorem gives $s_1 in (0, q_0)$ with $G(s_1) = F(q_0) \/ q_0 < 0$ and $s_2 in (q_0, 1\/2)$ with $G(s_2) = -F(q_0) \/ (1\/2 - q_0) > 0$. Applied to $G$ it gives $s_3 in (s_1, s_2)$ with $G'(s_3) = (G(s_2) - G(s_1)) \/ (s_2 - s_1) > 0$ and $s_4 in (s_2, 1\/2)$ with $G'(s_4) = -G(s_2) \/ (1\/2 - s_2) < 0$. As $s_3 < s_4$ this contradicts the monotonicity of $G'$. For the second claim take $q = A\/(A+B)$ and multiply by $(A + B)^2$; the case $A = B = 0$ is trivial.

(b) Let $K = K_0 + K_1$. By $ln z >= 1 - 1\/z$ for $z > 0$,
$ N_0 ln (K N_0) / (K_0 N) + N_1 ln (K N_1) / (K_1 N) >= N_0 - (K_0 N) / K + N_1 - (K_1 N) / K = 0. $
Rearranged, $N log_2 K - N_0 log_2 K_0 - N_1 log_2 K_1 >= N log_2 N - N_0 log_2 N_0 - N_1 log_2 N_1 = cal(E)(N_0, N_1)$, and $cal(E)(N_0, N_1) >= 4 N_0 N_1 \/ N$ by (a). $square$

*Lemma 10 (good coordinate).* Suppose that $F(U)$ is nonempty and $D_e >= 3$ for every $e in F(U)$. Then there is a coordinate $c$ with $A_c > 0$, $B_c > 0$ and
$ N sum_(e in F(U), c "splits" e) (6 + 2 x_e) <= 12 A_c B_c. $

*Proof.* For every integer $x <= 1$ and real $D >= 3$,
$ (2 - x)(6 + 2 x) <= 12 (D - x) \/ D. quad (1) $
Indeed the left side is $12 - 2 x (1 + x)$ and the right side $12 - 12 x \/ D$; for $x = 0$ they are equal, for $x = 1$ the claim is $8 <= 12 - 12\/D$, that is $D >= 3$, and for $x <= -1$ we have $12 x \/ D < 0 <= 2 x (1 + x)$. By Lemma 6(b), $x_e$ is an integer at most $1$. For every $c$, the function $omega_c$ of Lemma 7 takes values in ${0, 1}$ and has $A_c$ ones on $U$, so $sum_(y in U) (omega_c (y) - A_c \/ N)^2 = A_c - A_c^2 \/ N = A_c B_c \/ N$. By Lemma 7(b) and Lemma 8 applied to $g = omega_c$ and $mu = A_c \/ N$ for every $c$,
$ sum_(e in F(U)) (D_e - x_e) / D_e = sum_c sum_(e = u w in F(U)) (omega_c (u) - omega_c (w))^2 / D_e <= sum_c (A_c B_c) / N. $
With (1), $N sum_(e in F(U)) (2 - x_e)(6 + 2 x_e) <= 12 sum_c A_c B_c$. By Lemma 6(b), counting pairs of an edge and a coordinate that splits it, the left side is $N sum_c sum_(e in F(U), c "splits" e) (6 + 2 x_e)$. If $A_c = 0$ or $B_c = 0$, all vertices of $U$ have the same bit at $c$, no edge of $F(U)$ is split by $c$, and the inequality of the lemma holds with $0 = 0$. If it failed for all $c$ with $A_c B_c > 0$, summing over $c$ would give a strict inequality opposite to the one just proved, because the index of the matching that contains an edge of $F(U)$ is a coordinate with $A_c, B_c > 0$ (Lemma 6(a)). $square$

*Proposition 11.* For every set $U$ of vertices, $R(U) <= 3 abs(U) log_2 K(U)$, where $log_2 0 = 0$ for $U = emptyset$.

*Proof.* We use two facts about a partition of $U$ into sets $S$ and $S'$. First, $K(S), K(S') <= K(U)$, so
$ 3 abs(S) log_2 K(S) + 3 abs(S') log_2 K(S') <= 3 abs(U) log_2 K(U). quad (2) $
Second, the edges of $F(U)$ are those of $F(S)$, those of $F(S')$, and those with one endpoint in each part, so
$ R(U) = R(S) + R(S') + sum_(e "crossing") (6 + 2 x_e). quad (3) $
We use induction on $abs(U)$ and distinguish three cases.

_Case 1: $F(U)$ is empty._ Then $R(U) = -sum_(y in U) s_y^+ <= 0 <= 3 abs(U) log_2 K(U)$.

_Case 2: some edge $e = u w$ of $F(U)$ has $D_e = 2$._ Then $e$ is the only edge of $F(U)$ at $u$ and at $w$. Let $S = {u, w}$ and $S' = U without S$. No edge crosses, $F(S) = {e}$, and the codes of $u$ and $w$ differ by Lemma 6(a), so $K(S) = 2$. Since $s_u + s_w = 2 x_e$,
$ R(S) = 6 + 2 x_e - s_u^+ - s_w^+ <= 6 + 2 x_e - (s_u + s_w) = 6 = 3 abs(S) log_2 K(S). $
By induction $R(S') <= 3 abs(S') log_2 K(S')$, and (3) and (2) give the claim.

_Case 3: $F(U)$ is nonempty and $D_e >= 3$ for every $e in F(U)$._ Take $c$ from Lemma 10 and let $S$ and $S'$ be the sets of vertices of $U$ with bit $1$ and $0$ at $c$, of sizes $A_c$ and $B_c$, both positive. The crossing edges are those split by $c$. Codes of vertices of $S$ and of $S'$ differ at $c$, so $K(U) = K(S) + K(S')$, and $K(S), K(S') >= 1$. By (3), induction, Lemma 10 and Lemma 9(b),
$ R(U) <= 3 A_c log_2 K(S) + 3 B_c log_2 K(S') + 12 A_c B_c \/ N <= 3 N log_2 (K(S) + K(S')) = 3 N log_2 K(U). $
$square$

Isolated vertices of $U$ need no separate treatment: they do not enter Lemma 10 except through $N$ and the counts $A_c$, $B_c$, and the inequality there allows them.

*Proof of Theorem 1(a).* Apply Proposition 11 to the set $V$ of all vertices. Then $F(V)$ is the set of all edges and $K(V) <= v$, so $R(V) <= 3 v log_2 v$. By Lemma 6(c), $sum_e (6 + 2 x_e) = 6 m + 2 sum_x d_x^2 - 2 t m$. For an integer $s$ we have $2 s^+ <= s^2 + s$, because $s^2 >= s$ if $s >= 0$ and $s^2 + s = s (s + 1) >= 0$ if $s < 0$. Hence, using $sum_x d_x = 2 m$,
$ 2 sum_x s_x^+ <= sum_x ((2 d_x - t)^2 + 2 d_x - t) = 4 sum_x d_x^2 - 8 t m + t^2 v + 4 m - t v, $
and
$ 2 R(V) >= 12 m + 4 sum_x d_x^2 - 4 t m - 2 sum_x s_x^+ >= 8 m + t (4 m - t v) + t v. quad (4) $
With $4 m >= t v$ the right side is at least $3 t v$, so $3 t v <= 6 v log_2 v$ and $t <= 2 log_2 v$. $square$

*Proof of Theorem 1(b).* The _bipartite double cover_ of $G$ has two copies $(x, 0)$ and $(x, 1)$ of every vertex and the edges $(u, 0)(w, 1)$ and $(w, 0)(u, 1)$ for every edge $u w$ of $G$. Lift $M_c$ to the set of edges $(u,0)(w,1)$ with $u w in M_c$. A lifted matching is a matching. It is induced: if $(u, 0)$ and $(w, 1)$ are covered by the lift of $M_c$ and adjacent, then $u$ and $w$ are covered by $M_c$ and adjacent, so $u w in M_c$. The lifts partition the edges of the double cover, which has $2 v$ vertices and $2 m$ edges, so $2 m >= t dot 2 v \/ 4$, and part (a) gives $t <= 2 log_2 (2v)$. $square$

For the hypercube $Q_k$ with the matchings of Section 7, all degrees are $k = t\/2$, so every $s_y$ and every $x_e$ is $0$, $R(V) = 6 m = 3 t v \/ 2$, and since $t = 2 log_2 v$ every inequality in the chain $3 t v \/ 2 <= R(V) <= 3 v log_2 K(V) <= 3 v log_2 v$ is an equality.

*Remark (entropy).* Let $H(U)$ be the Shannon entropy of the code of a uniformly random vertex of $U$. The proof of Proposition 11 also gives $R(U) <= 3 abs(U) H(U)$: in Case 3 the chain rule gives $N H(U) = cal(E)(A_c, B_c) + A_c H(S) + B_c H(S')$ and $cal(E)(A_c, B_c) >= 4 A_c B_c \/ N$ by Lemma 9(a); in Case 2, $N H(U) >= abs(S) H(S) + abs(S') H(S')$ because conditioning on the part does not increase entropy, and $H(S) = 1$. So under the hypotheses of Theorem 1(a) the code of a uniformly random vertex has entropy at least $t\/2$. This remark has not been formalized.

= Multicovers

*Codes for covers.* Let $G$ be bipartite and let a list of $r$ induced matchings be an $ell$-fold cover of $G$, with $T = r \/ ell$; the general case follows with the double cover as in the proof of Theorem 1(b), where the lifts of the $r$ matchings cover every edge exactly $ell$ times. Codes now have $r$ coordinates, one for each matching of the list, defined as before. A matching covers a vertex by at most one edge and every edge at $u$ lies in exactly $ell$ matchings of the list, so exactly $ell d_u$ matchings of the list cover $u$, where $d_u$ is the degree. Put $x_e = d_u + d_w - T$ for an edge $e = u w$. As in Lemma 6, the codes of $e$ read $(1,0)$ exactly at the $ell$ matchings containing $e$ and $(0, 1)$ at the $ell (1 - x_e)$ matchings that cover neither endpoint, so $ell (2 - x_e)$ coordinates split $e$ and $x_e <= 1$, and $sum_e x_e = sum_x d_x^2 - m T >= m (4 m - v T) \/ v$.

*Proof of Theorem 3 for integral $T$.* The proof of Section 3 goes through with $t$ replaced by $T$ and the following changes. In Lemma 7(a) nothing changes. In Lemma 7(b) every count is multiplied by $ell$: the $ell$ coordinates of the matchings containing $e$ and the $ell (1 - x_e)$ coordinates of the matchings covering neither endpoint contribute as before; each of the $h_u - 1$ other edges of $F$ at $u$ lies in $ell$ matchings of the list, which cover $u$ and not $w$, and different edges at $u$ lie in different matchings; the same holds at $w$; and no matching of the list contains both an edge of $F$ at $u$ other than $e$ and an edge of $F$ at $w$, since it would cover $u$ and $w$, hence contain $e$ by inducedness, and so contain two edges at $u$. So the modified codes differ in $ell (D_e - x_e)$ coordinates. In the proof of Lemma 10 the left side becomes $ell sum_e (D_e - x_e) \/ D_e$ and the sum over the coordinates of the split costs becomes $ell sum_e (2 - x_e)(6 + 2 x_e)$; the factor $ell$ appears on both sides, and Lemma 10 holds as stated. Since $T$ is an integer, every $x_e$ is an integer, so (1) applies, and every $s_y = 2 d_y - T$ is an integer, so $2 s_y^+ <= s_y^2 + s_y$ in the final computation. Case 2 of Proposition 11 uses $s_u + s_w = 2 x_e$ and Lemma 6(a), which hold in the same form. The final computation gives $2 R(V) >= 8 m + T (4 m - T v) + T v >= 3 T v$ and $T <= 2 log_2 v$. $square$

Both uses of integrality are needed for this argument. Inequality (1) fails for $x = 1\/2$ and $D = 3$, which occurs for a path with two edges, each covered by two matchings of a list of five matchings ($T = 5\/2$); and $2 s^+ <= s^2 + s$ fails for $s = 1\/2$.

For general $T$ we use an earlier argument, which needs some more notation and two lemmas. Fix a nonempty set $S$ of $N$ vertices, a set $F$ of edges with both endpoints in $S$, and real weights $P_e$ for $e in F$. Let $A_c$ and $B_c = N - A_c$ be the numbers of vertices of $S$ whose code has a $1$, respectively a $0$, at $c$. Let $a$ be the number of left vertices in $S$, and
$ K_L = sum_(u in S inter L) K(u), quad K_S = sum_(y in S) K(y), $
where $K(y)$ is the number of ones in the code. We first state the lemmas for partitions ($ell = 1$).

*Lemma 12 (split lemma).* Let $ell = 1$. Suppose that $F$ is nonempty and
$ N K_L - a K_S <= N sum_(e in F) (1 - (2 - x_e) P_e). quad (star) $
Then there is a coordinate $c$ with $A_c > 0$, $B_c > 0$ and
$ sum_(e in F, c "splits" e) P_e <= cal(E)(A_c, B_c) \/ 4 = N H_2 (A_c \/ N) \/ 4. $

*Proof.* Fix $c$. Let $l_1$, $l_0$ be the numbers of left vertices of $S$ with bit $1$, $0$ at $c$, and $r_1$, $r_0$ those of right vertices, so that $A_c = l_1 + r_1$, $B_c = l_0 + r_0$, $a = l_1 + l_0$ and $N = A_c + B_c$. Let $m_c$ be the number of edges of $F$ whose codes read $(1,0)$ at $c$. By Lemma 6(a) these edges belong to $M_c$, so they form a matching; their left endpoints are distinct left vertices of $S$ with bit $1$ and their right endpoints distinct right vertices of $S$ with bit $0$. Hence $m_c <= min(l_1, r_0)$, and we claim
$ N m_c <= A_c B_c + N l_1 - a A_c. quad (5) $
Indeed $A_c B_c - a A_c = A_c (N - A_c - a) = (l_1 + r_1)(r_0 - l_1)$. If $l_1 <= r_0$, then $N m_c <= N l_1$ and this term is nonnegative. If $l_1 > r_0$, then $N m_c <= N r_0 = N l_1 - N (l_1 - r_0) <= N l_1 - A_c (l_1 - r_0)$, as $A_c <= N$.

We sum (5) over $c$. By Lemma 6(a) every edge of $F$ reads $(1,0)$ at exactly one coordinate, so $sum_c m_c = abs(F)$. Counting pairs of a vertex and a coordinate where its code has a $1$ gives $sum_c l_1 = K_L$ and $sum_c A_c = K_S$. With $h_c = cal(E)(A_c, B_c) \/ 4$, Lemma 9(a) gives $A_c B_c <= N h_c$. So
$ N abs(F) <= N sum_c h_c + N K_L - a K_S. quad (6) $
By Lemma 6(b), counting pairs of an edge and a coordinate that splits it, $sum_c sum_(e in F, c "splits" e) P_e = sum_(e in F) (2 - x_e) P_e$.

Suppose the conclusion fails. If $A_c = 0$ or $B_c = 0$, all vertices of $S$ have the same bit at $c$, no edge of $F$ is split by $c$ and $h_c = 0$. Hence $sum_(e in F, c "splits" e) P_e >= h_c$ for every $c$, strictly when $c$ is the index of the matching that contains an edge of $F$: its endpoints lie in $S$ and read $(1,0)$ at $c$, so $A_c, B_c > 0$. Summing over $c$, $sum_c h_c < sum_(e in F) (2 - x_e) P_e$. With (6) and $(star)$,
$ N abs(F) < N sum_(e in F) (2 - x_e) P_e + N K_L - a K_S <= N sum_(e in F) (2 - x_e) P_e + N sum_(e in F) (1 - (2 - x_e) P_e) = N abs(F), $
a contradiction. $square$

The left side of $(star)$ is $N^2$ times the covariance of the indicator of the left side and $K$, for a uniform vertex of $S$. Writing $N = a + (N - a)$ one finds
$ N K_L - a K_S = sum_(u in S inter L) sum_(w in S inter R) (K(u) - K(w)). $
So if $K(u) <= K(w) + D$ for all left $u$ and right $w$ in $S$, then $N K_L - a K_S <= a (N - a) D <= N^2 D \/ 4$ (the _covariance bound_).

For a real $C >= 0$ let $f_C (N) = N log_2 N \/ 4 + C N$ for integers $N >= 0$. Then
$ f_C (A + B) = f_C (A) + f_C (B) + cal(E)(A, B) \/ 4, $
$f_C >= 0$, and $sum_j f_C (N_j) <= f_C (sum_j N_j)$ for every finite family, because $N_j log_2 N_j <= N_j log_2 (sum_i N_i)$.

*Lemma 13 (induction).* Let $C >= 0$, let $P_e$ be real weights on the edges, and let $cal(G)$ be a family of pairs $(S, F)$, $S$ a set of vertices and $F$ a set of edges with both endpoints in $S$, such that with $(S, F)$ the family contains $(S', F')$ for every $S' subset.eq S$, where $F'$ is the set of edges of $F$ with both endpoints in $S'$. Suppose that for every $(S, F) in cal(G)$ with $F$ nonempty, either $sum_(e in F) P_e <= f_C (abs(S))$, or $S$ is the disjoint union of nonempty sets $S'$ and $S''$ such that the edges of $F$ with one endpoint in each have total weight at most $cal(E)(abs(S'), abs(S'')) \/ 4$. Then $sum_(e in F) P_e <= f_C (abs(S))$ for all $(S, F) in cal(G)$.

*Proof.* Induction on $abs(S)$. If $F$ is empty the sum is $0 <= f_C (abs(S))$. Otherwise, in the second case, the edges of $F$ are those inside $S'$, those inside $S''$ and the crossing ones, and by induction and the identity for $f_C$ their total weight is at most $f_C (abs(S')) + f_C (abs(S'')) + cal(E)(abs(S'), abs(S''))\/4 = f_C (abs(S))$. $square$

For an $ell$-fold cover, let $K(y)$ be the number of ones in the code divided by $ell$, so $K(u) = d_u$ for $u in L$, $K(w) = T - d_w$ for $w in R$ and $x_e = K(u) - K(w)$. In the proof of Lemma 12 the sums over the coordinates of $m_c$, $l_1$, $A_c$ and of the split weights are $ell$ times $abs(F)$, $K_L$, $K_S$ and $sum_e (2 - x_e) P_e$, so Lemma 12 holds verbatim with the new $K$, and so does the covariance bound. Lemma 13 does not involve codes.

*Proof of Theorem 3 for general $T$.* Let $a_0 = ceil(T) - T in [0, 1)$, $alpha = 1 \/ (5 - 2 a_0) in [1\/5, 1\/3)$ and $b(x) = 1\/2 + alpha x$. Then $sum_e b(x_e) >= m\/2$, since $sum_e x_e >= 0$. Call an edge _retained_ if $b(x_e) > 0$; dropping the other edges does not decrease the sum. For a retained edge, $x_e - a_0 = d_u + d_w - ceil(T)$ is an integer, $x_e > -(5 - 2 a_0)\/2 >= -5\/2$, and
$ 1 - (2 - x) b(x) = alpha x (x - a_0 + 1\/2) >= abs(x) \/ 10 quad (x = x_e), $
since $x > 0$ forces $x - a_0 >= 0$ and $x < 0$ forces $x - a_0 <= -1$, while $alpha >= 1\/5$. All $K(y)$ are multiples of $1\/ell$. For an offset $o in {0, 1\/ell, dots, (20 ell - 1)\/ell}$ put $y$ into the band $floor((K(y) + o)\/20)$. A retained edge lies inside a band for exactly $20 ell - ell abs(x_e)$ of the $20 ell$ offsets, because $ell abs(x_e)$ is an integer less than $20 ell$. Give a retained edge the weight $P_e = b(x_e) \/ (1 - abs(x_e)\/20)$. Averaged over the offsets, the weight of the retained edges inside bands is $sum_"retained" b(x_e) >= m\/2$. We have $P_e <= 1$: for $x_e > 0$, $b <= 5\/6$ and $1 - abs(x_e)\/20 >= 19\/20$; for $x_e <= 0$, $b <= 1\/2$ and $1 - abs(x_e)\/20 > 7\/8$. With $s = abs(x_e)\/20$ the slack is $g_e = 1 - (2 - x_e) P_e >= 1 - (1 - 2s)\/(1 - s) >= s$, using $(1 - s)^2 >= 1 - 2s$; so $g_e >= abs(x_e)\/20$.

Let $h$ be an integer nearest to $T$ and $delta = h - T$, so $abs(delta) <= 1\/2$. Label $u in L$ by $d_u$ and $w in R$ by $h - d_w$. The endpoints of a retained edge have the same label exactly when $x_e = delta$; otherwise $x_e - delta = d_u + d_w - h$ is a nonzero integer and $abs(x_e) >= 1\/2$. In a set $S$ of vertices with one label $lambda$, $K = lambda$ on the left and $K = lambda - delta$ on the right, so the left side of $(star)$ is at most $N^2 abs(delta)\/4$ and every edge inside $S$ has $x_e = delta$.

_Claim A$'$: if all vertices of $S$ have the same label, then $sum_(e in F) P_e <= f_5 (abs(S))$ for every set $F$ of retained edges inside $S$._ Use Lemma 13 with $C = 5$. If $abs(F) < 5 N$, then $sum_F P_e <= abs(F) < f_5 (N)$. Otherwise $sum_F g_e >= 5 N abs(delta)\/20 = N abs(delta)\/4$, so $(star)$ holds, and Lemma 12 gives a coordinate $c$; the vertices of $S$ with bit $1$ and with bit $0$ at $c$ form the two parts, and the crossing edges are those split by $c$.

_Claim B$'$: if $S$ lies in one band, then $sum_(e in F) P_e <= f_205 (abs(S))$ for every set $F$ of retained edges inside $S$._ Use Lemma 13 with $C = 205$. On $S$ the values of $K$ differ by less than $20$, so the left side of $(star)$ is at most $5 N^2$ by the covariance bound. If $sum_F abs(x_e) >= 100 N$, then $sum_F g_e >= 5 N$, $(star)$ holds and Lemma 12 gives a coordinate split. Otherwise fewer than $200 N$ edges of $F$ have $x_e != delta$, of total weight less than $200 N$. The others join vertices with equal labels; grouping $S$ by labels, Claim A$'$ and superadditivity bound their weight by $f_5 (N)$, and the total by $f_205 (N)$.

Summing Claim B$'$ over the bands and averaging over the offsets, $m\/2 <= f_205 (v)$, so $v T \/ 8 <= v log_2 v \/ 4 + 205 v$ and $T <= 2 log_2 v + 1640$. $square$

= The trade-off between the number and the size of the matchings

*Proof of Proposition 5.* Let $G$ be bipartite; the double cover of the proof of Theorem 1(b) doubles $v$ and $m$ and keeps $t$ and $epsilon$. Fix an ordering $sigma(1), dots, sigma(t)$ of the coordinates. Call an edge $e$ of $M_c$ _first-good_ for $sigma$ if, among the coordinates that split $e$, the one that comes first in the ordering is $c$.

_Lower bound._ For a uniformly random ordering, each of the $2 - x_e >= 1$ coordinates that split $e$ (Lemma 6(b)) is equally likely to come first, so $e$ is first-good with probability $1 \/ (2 - x_e)$. For an integer $x <= 1$ we have $1\/(2 - x) >= (1 + x)\/2$, because $(1 + x)(2 - x) = 2 - x(x - 1) <= 2$. By Lemma 6(c) the mean of $x_e$ over the edges is at least $4m\/v - t = epsilon t$. So the expected number of first-good edges is at least $sum_e (1 + x_e)\/2 >= m (1 + epsilon t)\/2$, and some ordering has at least that many. Fix it.

_Upper bound._ For $1 <= j <= t$, a _node_ of depth $j - 1$ is a maximal set of vertices whose codes agree at $sigma(1), dots, sigma(j-1)$; the nodes of one depth partition the vertices. An edge whose first splitting coordinate is $sigma(j)$ has both endpoints in one node of depth $j - 1$. Let $S$ be such a node, with $N$ vertices, and $c = sigma(j)$. The first-good edges of $S$ at $c$ read $(1, 0)$ at $c$, so as in the proof of Lemma 12 their number is at most $min(l_1, r_0) <= N (q(1-q) + abs(kappa))$, where $q = A_c \/ N$ and $kappa = l_1 \/ N - (a \/ N) q$ is the covariance of the side indicator $Z$ and the bit $X$ at $c$ for a uniform vertex of $S$. Let $I$ be the mutual information of $Z$ and $X$ in bits. Given $X = 1$ and $X = 0$, the probability of the left side differs from $a\/N$ by $kappa \/ q$ and $-kappa\/(1-q)$. Pinsker's inequality for two-point distributions, $D(p || p') >= (2 \/ ln 2)(p - p')^2$ in bits \[3, Lemma 11.6.1\], gives
$ I >= q (2 \/ ln 2) (kappa\/q)^2 + (1 - q)(2 \/ ln 2)(kappa\/(1-q))^2 = 2 kappa^2 \/ (q (1 - q) ln 2), $
so $kappa^2 <= (ln 2 \/ 2) q (1 - q) I <= (ln 2 \/ 8) H_2 (q) I$ by Lemma 9(a). Hence the number of first-good edges at the node is at most $N (H_2 (q) \/ 4 + sqrt((ln 2 \/ 8) H_2 (q) I))$.

Let $Y$ be the code of a uniform vertex and $Z$ its side. Summed over the nodes of depth $j - 1$, $sum N H_2 (q) = v H(Y_(sigma(j)) | Y_(sigma(1)), dots, Y_(sigma(j-1)))$ and $sum N I = v I(Z; Y_(sigma(j)) | Y_(sigma(1)), dots, Y_(sigma(j-1)))$. By the chain rules, summing over $j$ gives $v H(Y) <= v log_2 v$ and $v I(Z; Y) <= v H(Z) <= v$. By the Cauchy–Schwarz inequality the number of first-good edges is at most
$ v (log_2 v \/ 4 + sqrt((ln 2 \/ 8) log_2 v)) = v (log_2 v \/ 4 + sqrt(ln v \/ 8)). $
With $m = (1 + epsilon) t v \/ 4$ this gives $(1 + epsilon) t v (1 + epsilon t) \/ 8 <= v (log_2 v \/ 4 + sqrt(ln v \/ 8))$, which is the inequality. If $v -> infinity$, $t \/ log_2 v -> c$ and $epsilon log_2 v -> a$, then $epsilon -> 0$ and $epsilon t -> a c$; dividing by $log_2 v$ gives $c (1 + a c) <= 2$. $square$

For $epsilon = 0$ this argument gives $t <= 2 log_2 w + sqrt(8 ln w)$, which Theorem 1 supersedes; what Proposition 5 adds is the factor $1 + epsilon t$. Inequality (4) gives, for $m = (1 + epsilon) t v \/ 4$, the bound $t (3 + 2 epsilon + epsilon t) <= 6 log_2 w$ mentioned in Section 1.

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

*Proof of Theorem 4.* Fix $y in (0, 1\/2)$, let $d = floor(y q \/ 2)$ and let $q -> infinity$; then $d >= 1$ and $q > 4d$ for large $q$. By the displayed ratios
$ 1 / f = 1 + (2(d+1))/(q - 4d) + (q - 2d - 1)/(2(d+1)) -> 1 + y/(1 - 2y) + (1-y)/y = (1-y)^2 / (y (1 - 2y)). $
Since $A, B <= q$ and the ratios are at most $q$, $log_2 v = log_2 L_0 + O(log q)$. From $log_2 binom(n, k) = n H_2 (k\/n) + O(log n)$ and $2d\/q = y + O(1\/q)$ we get $log_2 L_0 = q H_2 (y) + 2d + (q - 2d) + O(log q)$, so $log_2 v = (1 + H_2 (y)) q + O(log q)$. Hence $t \/ log_2 v = 2q \/ log_2 v -> 2 \/ (1 + H_2 (y)) = c$ and $(4r\/v - 1) log_2 v = (f\/q) log_2 v -> (1 + H_2 (y)) y (1 - 2y)\/(1-y)^2 = a$. As $y$ runs through $(0, 1\/2)$, $H_2 (y)$ runs through $(0, 1)$ and $c$ through $(1, 2)$. The bipartite double cover, with every matching lifted to both orientations of its edges as in the proof of Theorem 1(b), doubles $v$ and $r$ and keeps $t$, so the limits are the same. $square$

The limits satisfy Proposition 5: $c + a c^2 <= 2$ is equivalent to $2 y (1 - 2y) \/ (1-y)^2 <= H_2 (y)$, which follows from $H_2 (y) >= 4 y (1-y)$ (Lemma 9(a)) and $1 - 2y <= (1-y)^2 <= 2 (1-y)^3$. Numerically, on a grid of $y$, $c + a c^2 <= 1.998$ and $a <= 0.557 (2 - c)\/c^2$ (`Check.py`). As $y -> 0$ or $y -> 1\/2$ the coefficient $a$ tends to $0$, so the family approaches neither the Kneser graphs, which have $a = 1$ at $c = 1$, nor any family with a surplus at $c = 2$, which Proposition 5 excludes.

= Tightness, the threshold, and open problems

*The hypercube.* Let $Q_k$ have the vertices ${0,1}^k$, $n = 2^k$, and edges between vectors at Hamming distance $1$. For a direction $i$ and a parity $p$ let $M_(i,p)$ be the set of edges in direction $i$ whose endpoints have parity $p$ on the coordinates other than $i$. Two distinct edges of $M_(i,p)$ differ in an even, hence at least $2$, number of coordinates other than $i$, so no edge joins their endpoints: $M_(i,p)$ is an induced matching of size $n\/4$, and the $2k$ matchings partition the edges. So $Q_k$ is a bipartite $(n\/4, 2 log_2 n)$-RS graph \[1, Proposition 3.1\], and Theorem 1(a) is attained. If $k$ is even, the antipodal edges $u u'$ with $u + u' = (1, dots, 1)$ form two further induced matchings of size $n\/4$, according to the parity of the weight of $u$, which keep the other matchings induced; this gives a non-bipartite $(n\/4, 2 log_2 n + 2)$-RS graph \[1, Corollary 3.2\], and Theorem 1(b) is attained. For $k = 2$ this is $K_4$ with its six edges as matchings, and for $k = 4$ it is the Clebsch graph ($Q_4$ with the antipodal matching added) with $t = 10$ and $v = 16$. `Check.py` verifies both families for $k <= 8$.

*The threshold.* The hypothesis $m >= t v\/4$ is used only in the last step of the proof of Theorem 1(a), after inequality (4). If $m = (1 - eta) t v\/4$, inequality (4) gives $t (3 - 2 eta - eta t) <= 6 log_2 v$, which says nothing once $eta t >= 3 - 2 eta$. This loss is genuine: for every constant $c < 1\/4$ there are $(c n, n^(Omega(1 \/ log log n)))$-RS graphs \[2\], \[1, Section 1\], so no bound of the form $O(log n)$ holds for matchings of size $c n$. For the regime between, with matchings of size $(1\/4 - o(1)) n$, we have no results beyond this inequality.

*Problem 1.* Does $T <= 2 log_2 w$ hold in Theorem 3 when $T$ is not an integer?

*Problem 2.* For $1 < c < 2$, is the largest surplus coefficient $a$ in Theorem 4 equal to $(2 - c)\/c^2$, the bound of Proposition 5?

= Lean formalization

The Lean 4 development, built on Mathlib, checks Theorem 1(a) and (b) with all the lemmas of Section 3 that their proof uses. Both headline theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.

*Formal statements.* All names are in the namespace `InducedMatchingCovers`.

#show raw: set text(size: 7.6pt)
#table(
  columns: (1.9fr, 3.6fr, 1.6fr),
  stroke: 0.4pt,
  inset: 5pt,
  [*Statement*], [*Lean theorem*], [*File*],
  [Theorem 1(a)], [`headline_exact` (from `bipartite_exact`)], [`Headline.lean`, `Exact.lean`],
  [Theorem 1(b)], [`headline_general_exact`], [`Headline.lean`],
  [Lemma 6(a)], [`ten_iff`, `card_ten`], [`Basic.lean`],
  [Lemma 6(b)], [`nsplit_eq`, `xe_le_one`], [`Basic.lean`],
  [Lemma 6(c)], [`sum_dL_edges`, `sum_dR_edges`; `sum_xe_nonneg` for $m >= t v\/4$], [`Basic.lean`],
  [Lemma 7(a)], [`card_W_true`], [`Swap.lean`],
  [Lemma 7(b)], [`card_W_ne`, `hdeg_inl_eq`, `hdeg_inr_eq`], [`Swap.lean`],
  [Lemma 8], [`laplace`, `edge_cs`], [`Swap.lean`],
  [Lemma 9(a)], [`four_log_two_mul_le_binEntropy`, \ `four_log_two_mul_le_Hn`], [`Numeric.lean`],
  [Lemma 9(b)], [`split_log`], [`Exact.lean`],
  [Lemma 10, inequality (1)], [`exists_good_col`, `cost_le`], [`Swap.lean`],
  [Proposition 11, (2), (3)], [`R_le`, `rhs_superadd`, `R_decomp`, `pair_bound`], [`Exact.lean`],
  [Inequality (4) and the end of the proof of Theorem 1(a)], [`R_univ_ge`, `bipartite_exact`], [`Exact.lean`],
  [Double cover], [`isInducedPartition_lift`, `card_lift`], [`DoubleCover.lean`],
  [Lemma 12 ($ell = 1$), (5), covariance bound], [`exists_good_coord`, `node_ineq`, `cov_le`], [`Split.lean`, `Numeric.lean`],
  [Lemma 13, properties of $f_C$], [`pot_induction`, `pot_add`, `pot_nonneg`, `sum_pot_le`], [`Induction.lean`, `Numeric.lean`],
)

#show raw: set text(size: 8.8pt)
*Definitions.* `Basic.lean`: a bipartite graph with sides `α` and `β` (finite types) is a set of edges `E : Finset (α × β)`; its vertices are all elements of `α ⊕ β`, so $v$ = `Fintype.card α + Fintype.card β`, isolated vertices included. For `M : Fin t → Finset (α × β)`, `IsInducedPartition E M` says: every `M c` is a subset of `E`; two edges of `M c` that share an endpoint are equal; if `e, f ∈ M c` and `(e.1, f.2) ∈ E`, then `(e.1, f.2) ∈ M c` (inducedness); every edge of `E` lies in exactly one `M c`. `bit`, `K` and `xe` are the code, its number of ones and $x_e$. The statement of `headline_exact` is: for `E`, `M` with these four properties (spelled out as hypotheses), `0 < E.card` and `t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card`, we have `(t : ℝ) ≤ 2 * Real.logb 2 (Fintype.card α + Fintype.card β)`. The statement of `headline_general_exact` is: for a `SimpleGraph G` on a finite type `V` and `M : Fin t → Finset (Sym2 V)` such that every `M c` is a subset of `G.edgeFinset`, two edges of `M c` sharing a vertex are equal, an edge `s(u, w)` of `G` whose endpoints are both covered by `M c` lies in `M c`, and every edge lies in exactly one `M c`, if `0 < G.edgeFinset.card` and `t * Fintype.card V ≤ 4 * G.edgeFinset.card`, then `(t : ℝ) ≤ 2 * Real.logb 2 (2 * Fintype.card V)`. `Swap.lean` and `Exact.lean`: `hdeg F y` is the degree of `y` in a set of edges `F`, `W M F c y` the modified code of Lemma 7 (the code bit, exclusive-or the indicator that `y` is an endpoint of an edge of `F` in `M c`), `nCodes M U` the number $K(U)$ of distinct codes on `U`, `pp M y` the number $s_y^+$ and `R E M U` the number $R(U)$, with $F(U)$ = `restrict U E`.

*Differences from the text.* $R(U)$ is a real number and $log_2$ is `Real.logb 2`; Lemma 9(a) is stated in natural logarithms, for `Real.binEntropy` and for `Hn a b` $= cal(E)(a, b) ln 2$. Lemma 8 is proved for an arbitrary real function on all vertices. Case 2 of Proposition 11 is entered when some edge has $D_e <= 2$. Lemma 12 is formalized for partitions only, with real weights `P` on all edges, and Lemma 13 for an abstract family `Good` of pairs closed under restriction, with the cut given by a subset `S' ⊆ S`.

The development also contains an earlier proof of the weaker bounds $t <= 2 log_2 v + 84$ and $t <= 2 log_2 (2 v) + 84$ (`headline`, `headline_general`, through `bipartite_bound` in `Bound.lean` and `level0`, `levelB` in `Induction.lean`). It uses Lemmas 12 and 13 with edge weights and bands of codes, as in the proof of Theorem 3 for general $T$; Theorem 1 supersedes it, and it is not described here.

*Scope.* Not formalized: Theorem 3 for $ell >= 2$ (both statements), Theorem 4 and the construction of Section 6, Proposition 5, the entropy remark in Section 3, and the examples of Corollary 2 and Section 7. The script `Check.py` uses only the standard library and runs in a few seconds. It verifies the hypercube examples for $k <= 8$, including $K_4$ and the Clebsch graph; builds $G_(q,d)$ for $(q, d) = (5,1), (6,1), (7,1), (9,2)$ from the definitions and checks edge by edge that it is a simple graph partitioned into induced matchings of the stated size, together with the formulas for $L_0$, $H_0 \/ L_0$, $L_1 \/ H_0$, $v$ and $r$; checks Lemma 6, inequality (5) and Lemma 12 on hypercubes, double covers of the antipodal examples and $40$ random bipartite instances, and runs the earlier induction for the bound with constant $84$ as an algorithm on them; and evaluates the trade-off of Section 6 on a grid. Weights and condition $(star)$ use exact fractions and the entropy terms floating point with tolerance $10^(-9)$; the script is not part of any proof.

= References

\[1\] J. Fox, H. Huang and B. Sudakov. #link("https://arxiv.org/abs/1512.07852")[_On graphs decomposable into induced matchings of linear sizes._] Bulletin of the London Mathematical Society 49(1), 2017, pp. 45–57; arXiv:1512.07852. Cited from the published version. \
\[2\] E. Fischer, E. Lehman, I. Newman, S. Raskhodnikova, R. Rubinfeld and A. Samorodnitsky. _Monotonicity testing over general poset domains._ STOC 2002, pp. 474–483. \
\[3\] T. M. Cover and J. A. Thomas. _Elements of Information Theory._ Second edition, Wiley, 2006. \
\[4\] I. Z. Ruzsa and E. Szemerédi. _Triple systems with no six points carrying three triangles._ Combinatorics (Keszthely, 1976), Colloquia Mathematica Societatis János Bolyai 18, 1978, pp. 939–945.
