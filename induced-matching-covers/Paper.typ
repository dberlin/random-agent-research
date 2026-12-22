#set document(title: "Graphs whose edges split into induced matchings of average size n/4 have at most 2 log2 n + 2 matchings")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Graphs whose edges split into induced matchings of \ average size $n\/4$ have at most $2 log_2 n + 2$ matchings]

21 December 2026]

*Abstract.* Let the edges of a graph with $n$ vertices and $m > 0$ edges be partitioned into $t$ induced matchings, and suppose $m >= t n \/ 4$, which holds in particular if every matching has at least $n\/4$ edges. We prove $t <= 2 log_2 n$ if the graph is bipartite and $t <= 2 log_2 n + 2$ in general. Both bounds are attained: the first by the hypercube, the second by the hypercube of even dimension with two matchings of antipodal pairs added (for instance the Clebsch graph, with $n = 16$ and $t = 10$) and by $K_4$. Fox, Huang and Sudakov \[1\] proved $t <= (6 + o(1)) log_2 n$ for matchings of size exactly $n\/4$ and wrote in their concluding remarks that $t <= 2 log_2 n + 2$ seems plausible; Theorem 1 proves this bound. The proof codes every vertex by the matchings that cover it, complemented on one side, and shows by induction on vertex sets $U$ that the number $K$ of distinct codes in $U$ satisfies $3 abs(U) log_2 K >= sum_e (6 + 2 x_e) - sum_y (2 d_y - t)^+$, where $e$ runs over the edges inside $U$, $y$ over $U$, $d$ is the degree and $x_e$ is the degree sum of $e$ minus $t$. The induction splits $U$ by one coordinate of the codes. The coordinate is found by flipping, in every coordinate, the bits at the endpoints of the edges of the corresponding matching inside $U$, which preserves the coordinate counts and makes the code distance across each edge a function of local degrees, and by a weighted Cauchy–Schwarz inequality. Both bounds of Theorem 1 have been formalized in Lean 4 with Mathlib.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/induced-matching-covers")] For $ell$-fold covers by $r$ induced matchings we prove the same bounds for $T = r\/ell$ in place of $t$, for every value of $T$ and not only for integers; for non-integral $T$ the fixed charge $6 + 2 x_e$ is replaced by charges at the endpoints of the edges with $x_e > 0$ that grow with the number of such edges still inside $U$. We also determine the equality cases: the bipartite bound is attained only by the hypercube $Q_k$ with its $2k$ standard matchings, and the general bound only by $Q_k$, $k$ even, with the two antipodal matchings added, in both cases with every matching repeated $ell$ times. Consequently, if the fractional strong chromatic index $chi$ of a graph satisfies $4 m >= v chi$, then $chi <= 2 log_2 v$ for bipartite graphs and $chi <= 2 log_2 (2v)$ in general, with equality only for these graphs, and the optimal fractional colouring is then unique. The bounds for $ell$-fold covers, for every $T$, are also formalized, as are Corollary 2 with its examples and the maximum induced matchings of the hypercube (Lemma 15); the equality cases of Theorem 3 (also for $ell = 1$) are proved on paper and have been read independently, but they are not formalized. For the second question of \[1\], a family that bridges the Kneser graph and the hypercube, we give for every $1 < c < 2$ graphs whose edges are partitioned into $(c + o(1)) log_2 n$ induced matchings all of the same size $n\/4 + Theta(n \/ log n)$, and we show that such families satisfy $c + a c^2 <= 2$, where $a$ is the coefficient of the surplus.

= Results

All graphs are finite and simple. A _matching_ is a set of edges no two of which share a vertex; it _covers_ the endpoints of its edges. A matching $M$ in a graph $G$ is _induced_ if every edge of $G$ joining two vertices covered by $M$ belongs to $M$. A family $M_1, dots, M_t$ of induced matchings of $G$ _partitions_ $G$ if every edge of $G$ lies in exactly one $M_c$. Empty matchings are allowed. Fox, Huang and Sudakov \[1\] call $G$ an $(r, t)$-_RS graph_, after Ruzsa and Szemerédi \[4\], if it is partitioned into $t$ induced matchings of size $r$ each; we use the weaker hypothesis on the average size $m\/t$, where $m$ is the number of edges. Throughout, $v$ is the number of vertices, $log_2$ is the binary and $ln$ the natural logarithm, $z^+ = max(z, 0)$, and $H_2 (q) = -q log_2 q - (1-q) log_2 (1-q)$ with $0 log_2 0 = 0$.

*Theorem 1.* Let $G$ be a graph with $v$ vertices and $m > 0$ edges, partitioned into $t$ induced matchings, and suppose $m >= t v \/ 4$.

(a) If $G$ is bipartite, then $t <= 2 log_2 v$.

(b) In general, $t <= 2 log_2 (2 v) = 2 log_2 v + 2$.

Both parts have been checked in Lean (Section 9). Both are attained (Section 7), and by Theorem 3(b) below only by the following examples: the hypercube $Q_k$ is bipartite with $v = 2^k$ and $t = 2k$; for even $k$, $Q_k$ with two matchings of antipodal pairs added has $t = 2k + 2$ \[1, Corollary 3.2\]. For $k = 2$ this graph is $K_4$, partitioned into its six edges, and for $k = 4$ it is the Clebsch graph, with $v = 16$ and $t = 10$. For an $(n\/4, t)$-RS graph on $n$ vertices Theorem 1 applies with $m = t n\/4$. Hence:

*Corollary 2.* The largest $t$ for which an $(n\/4, t)$-RS graph on $n$ vertices exists is at most $2 log_2 n + 2$ for every $n$, with equality when $n >= 4$ is a power of $4$. For bipartite $(n\/4, t)$-RS graphs it is at most $2 log_2 n$, with equality when $n >= 4$ is a power of $2$.

Corollary 2, including the attainment for these $n$, has been checked in Lean (Section 9). By Theorem 3(b) with $ell = 1$, equality in Corollary 2 holds only in these cases, and the graphs and matchings attaining it are exactly those of Section 7.

The method also bounds multicovers. Let $r$ and $ell$ be positive integers. A list of $r$ induced matchings of $G$ (repetitions allowed) is an _$ell$-fold cover_ if every edge of $G$ lies in exactly $ell$ of them; put $T = r \/ ell$, which is the number of matchings per unit of coverage, and note that the average size of the matchings is $ell m \/ r = m\/T$.

*Theorem 3.* Let $G$ have $v$ vertices and $m > 0$ edges, let a list of $r$ induced matchings be an $ell$-fold cover of $G$, put $T = r\/ell$, and suppose $m >= v T \/ 4$. Let $w = v$ if $G$ is bipartite and $w = 2 v$ otherwise.

(a) $T <= 2 log_2 w$.

(b) If $G$ is bipartite, then $T = 2 log_2 v$ if and only if $G$ is isomorphic to a hypercube $Q_k$, $k >= 1$, and under the isomorphism the list consists, up to order, of $ell$ copies of each of the $2k$ matchings $M_(i,p)$ of Section 7. If $G$ is not bipartite, then $T = 2 log_2 (2 v)$ if and only if, for some even $k >= 2$, $G$ is isomorphic to the graph $Q_k^+$ of Section 7 (the hypercube $Q_k$ with the antipodal edges added), and under the isomorphism the list consists, up to order, of $ell$ copies of each of its $2k + 2$ matchings.

For $ell = 1$, part (a) is Theorem 1. In the equality cases $G$ is regular, $m = v T\/4$, and $T = 2k$, respectively $T = 2k + 2$; for $k = 1$ the graph is $K_2$ and $M_(1,1)$ is empty. The proof of Theorem 1 uses that $T$ is an integer at two places (Section 4). For other $T$, Section 4 replaces the fixed charge $6 + 2 x_e$ of an edge by charges that depend on the set $U$ (Proposition 12). Part (b) is proved in Section 8 from the inequality of Proposition 11 on all subsets and the equality cases of Lemmas 8 and 9(a); Section 8 also deduces the corresponding statement for the fractional strong chromatic index (Corollary 16) and records, without proof, a quantitative form of the uniqueness. Part (a) has been checked in Lean for every $ell$ and every $T$ (Section 9). Part (b), for every $ell$, including $ell = 1$, has not been formalized; its proof is given in full in Section 8 and has been checked by an independent reading.

*Between the Kneser graph and the cube.* The Kneser graph $"KG"(2k+1, k)$ is an $(n\/4 + Theta(n \/ log n), (1 + o(1)) log_2 n)$-RS graph and the hypercube an $(n\/4, 2 log_2 n)$-RS graph. In their concluding remarks Fox, Huang and Sudakov ask for a family of $(r,t)$-RS graphs that bridges these two examples, with $t = c log_2 n$ for some $c in [1, 2]$ and $r - n\/4 = Omega(n \/ log n)$ \[1, Section 5\]. Section 6 gives the following.

*Theorem 4.* For every real $1 < c < 2$ let $y in (0, 1\/2)$ be defined by $c = 2 \/ (1 + H_2 (y))$ and put $a = (1 + H_2 (y)) y (1 - 2y) \/ (1-y)^2 > 0$. There are graphs $G_j$, $j = 1, 2, dots$, with $v_j -> infinity$ vertices, each partitioned into $t_j$ induced matchings all of the same size $r_j$, such that
$ t_j \/ log_2 v_j -> c quad "and" quad (4 r_j \/ v_j - 1) log_2 v_j -> a. $
So $r_j - v_j \/ 4 = (a\/4 + o(1)) v_j \/ log_2 v_j$. The graphs can be taken bipartite.

The value $c$ is attained only in the limit, and the convergence is slow: the instances small enough to build explicitly have $t \/ log_2 v$ between about $0.99$ and $1.07$ (Section 6). The surplus that is possible for a given $c$ is limited:

*Proposition 5.* Let $G$ have $v$ vertices and $m$ edges, partitioned into $t >= 1$ induced matchings, and write $m = (1 + epsilon) t v \/ 4$ with $epsilon >= 0$. Then $t (1 + epsilon) (1 + epsilon t) <= 2 log_2 w + sqrt(8 ln w)$, with $w$ as in Theorem 3. Consequently, if a sequence of such graphs has $v -> infinity$, $t \/ log_2 v -> c > 0$ and $epsilon log_2 v -> a$, then $c + a c^2 <= 2$.

In particular no family has $c = 2$ and a surplus $r - v\/4 >= delta v \/ log v$ with $delta > 0$, and Theorem 4 cannot be extended to $c = 2$. The Kneser graphs have $c = 1$, $a = 1$ and lie on the curve $c + a c^2 = 2$, the hypercubes have $c = 2$, $a = 0$ and lie on it too. The family of Theorem 4 lies strictly below the curve: its surplus coefficient $a$ is at most $0.56$ times the largest value $(2 - c)\/c^2$ allowed by Proposition 5. Whether the curve is attained for $1 < c < 2$ is open. The proof of Theorem 1 gives $t (3 + 2 epsilon + epsilon t) <= 6 log_2 w$, which has no error term but yields only $c + a c^2 \/ 3 <= 2$ in the limit.

*What was known.* Fox, Huang and Sudakov \[1, Theorem 1.3\] proved that an $(n\/4, t)$-RS graph on $n$ vertices has $t <= (6 + o(1)) log_2 n$, and $t <= 2 log_2 n + 2$ if it is regular; the hypercube gives $t = 2 log_2 n$ \[1, Proposition 3.1\], and adding two matchings of antipodal pairs gives $t = 2 log_2 n + 2$ when $log_2 n$ is even \[1, Corollary 3.2\]. In their concluding remarks they write that "it seems plausible" that $t <= 2 log_2 n + 2$ always, and that it would be great to improve the constant before $log_2 n$ from $6$ to $2$. Theorem 1(b) proves the former, under the weaker hypothesis on the average size of the matchings, and Theorem 1(a) gives $2 log_2 n$ for bipartite graphs. For matchings of size $c n$ with $c > 1\/4$ the number of matchings is bounded by a constant depending on $c$ \[1, Theorem 1.2\]; below $1\/4$ it can be $n^(Omega(1 \/ log log n))$ \[2\], \[1, Section 1\], so the threshold $n\/4$ in Theorem 1 cannot be lowered by a constant factor (Section 7). We did not find either bound of Theorem 1, the bound of Theorem 3 for non-integral $T$, the equality cases of Theorem 3(b), or a construction for the second question, in the literature. The fact that the largest induced matchings of $Q_k$ have $2^k\/4$ edges and are exactly the $2k$ matchings $M_(i,p)$ is stated without proof by Kahn and Park \[5\]; Lemma 15 gives a proof. In December 2026 we searched for later work on both questions of \[1, Section 5\] under the names induced matching, Ruzsa–Szemerédi graph, RS graph, hypercube and Kneser graph, and looked through works citing \[1\] as listed by one citation index; we read \[1\] in full and of the other works at most abstracts. This is a report of a search and not a proof of priority.

*How the proof works.* Let $G$ be bipartite with sides $L$ and $R$. Give each vertex a code in ${0,1}^t$: a left vertex has a $1$ at $c$ if $M_c$ covers it, a right vertex has a $1$ at $c$ if $M_c$ does _not_ cover it. Inducedness says that the endpoints of an edge are never both covered by another matching, and this makes the codes of the endpoints of an edge $e = u w$ differ in exactly $2 - x_e$ coordinates, where $x_e = d_u + d_w - t$ and $d$ is the degree (Lemma 6). For a set $U$ of vertices we prove by induction that the number $K(U)$ of distinct codes in $U$ satisfies
$ 3 abs(U) log_2 K(U) >= sum_(e "inside" U) (6 + 2 x_e) - sum_(y in U) (2 d_y - t)^+ $
(Proposition 11). At the set of all vertices the right side is at least $3 t v \/ 2$ when $m >= t v \/ 4$, and $K <= v$, so $t <= 2 log_2 v$. The induction splits $U$ by the bit at one coordinate; the number of codes is additive over the two parts, and an entropy inequality (Lemma 9) pays for the edges that are cut, provided the coordinate is well chosen. To choose it, flip in every coordinate $c$ the bits at both endpoints of every edge of $M_c$ inside $U$. This keeps the number of ones in every coordinate, and makes the modified codes of the endpoints of an edge $e$ inside $U$ differ in exactly $D_e - x_e$ coordinates, where $D_e$ is the sum of the degrees of the endpoints of $e$ inside $U$ (Lemma 7). A weighted Cauchy–Schwarz inequality compares these distances with the variances of the coordinates (Lemma 8), and this is enough when $D_e >= 3$ for every edge (Lemma 10). An edge with $D_e = 2$ is an isolated edge inside $U$; it is split off with its two endpoints and paid for by the term $(2 d_y - t)^+$. The hypothesis $m >= t v\/4$ is used only in the final computation.

For an $ell$-fold cover with $T = r\/ell$ not an integer, the comparison of the split cost with the distances of Lemma 7 fails for the fixed charge $6 + 2 x_e$ (Section 4). We charge an edge with $x_e <= 0$ by a fixed linear function of $x_e$, and an edge with $x_e > 0$ by $2$ plus increments at its endpoint of larger degree (at both endpoints if the degrees are equal); the increments grow with the number of such edges at that endpoint that are still inside $U$, so that the charge is at most what Lemmas 7 and 8 pay for. The total of the increments is part of the potential, and at the set of all vertices it is compared with the degree sums using $m >= v T\/4$ (Lemma 13). For the equality cases (Section 8), equality forces $G$ to be regular, forces the inequality of Proposition 11 to be tight on the sets cut out by single coordinates, and then the equality cases of Lemmas 8 and 9(a) show that every coordinate is repeated exactly $ell$ times and complemented exactly $ell$ times. Choosing one coordinate from each group gives an isomorphism with a hypercube; the antipodal examples arise from the bipartite double cover.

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

*Proof of Theorem 3(a) for integral $T$.* The proof of Section 3 goes through with $t$ replaced by $T$ and the following changes. In Lemma 7(a) nothing changes. In Lemma 7(b) every count is multiplied by $ell$: the $ell$ coordinates of the matchings containing $e$ and the $ell (1 - x_e)$ coordinates of the matchings covering neither endpoint contribute as before; each of the $h_u - 1$ other edges of $F$ at $u$ lies in $ell$ matchings of the list, which cover $u$ and not $w$, and different edges at $u$ lie in different matchings; the same holds at $w$; and no matching of the list contains both an edge of $F$ at $u$ other than $e$ and an edge of $F$ at $w$, since it would cover $u$ and $w$, hence contain $e$ by inducedness, and so contain two edges at $u$. So the modified codes differ in $ell (D_e - x_e)$ coordinates. In the proof of Lemma 10 the left side becomes $ell sum_e (D_e - x_e) \/ D_e$ and the sum over the coordinates of the split costs becomes $ell sum_e (2 - x_e)(6 + 2 x_e)$; the factor $ell$ appears on both sides, and Lemma 10 holds as stated. Since $T$ is an integer, every $x_e$ is an integer, so (1) applies, and every $s_y = 2 d_y - T$ is an integer, so $2 s_y^+ <= s_y^2 + s_y$ in the final computation. Case 2 of Proposition 11 uses $s_u + s_w = 2 x_e$ and Lemma 6(a), which hold in the same form. So Proposition 11 holds for $ell$-fold covers with integral $T$, with $s_y = 2 d_y - T$; Section 8 uses it in this form. The final computation gives $2 R(V) >= 8 m + T (4 m - T v) + T v >= 3 T v$ and $T <= 2 log_2 v$. $square$

The count $ell (D_e - x_e)$ in Lemma 7(b) for covers, Lemma 7(a), Lemma 8, and the statement of Lemma 6 for covers given above do not use that $T$ is an integer.

Both uses of integrality are needed for this argument. Inequality (1) fails for $x = 1\/2$ and $D = 3$, which occurs for a path with two edges, each covered by two matchings of a list of five matchings ($T = 5\/2$); and $2 s^+ <= s^2 + s$ fails for $s = 1\/2$.

*Arbitrary $T$.* For general $T$ we keep the codes and the splitting by one coordinate, but charge the edges differently. Let $G$ be bipartite with an $ell$-fold cover as above, and put
$ t = floor(T), quad k = floor(t\/2), quad alpha = T - t in [0, 1), quad beta = 1 - alpha, quad lambda = max(0, (2 - 4\/t)\/(2 + alpha)). $
For $ell = 1$, $t = T$ is the number of matchings. For an edge $e = u w$ the number $d_u + d_w$ is an integer and $x_e = d_u + d_w - T <= 1$, so either $d_u + d_w = t + 1$ and $x_e = beta > 0$, or $d_u + d_w <= t$ and $x_e <= -alpha <= 0$. In the first case we call $e$ _positive_. A positive edge is _symmetric_ if $d_u = d_w$; this requires $t$ odd and $d_u = d_w = (t + 1)\/2$. Both endpoints of a symmetric edge are _receivers_ of it; a positive edge that is not symmetric has one receiver, its endpoint of larger degree, whose degree exceeds $(t+1)\/2$. So a vertex $y$ receives only symmetric edges if $t$ is odd and $d_y = (t+1)\/2$, and only non-symmetric ones otherwise.

For a set $U$ of vertices and $y in U$ let $p_y$ be the number of positive edges of $F(U)$ received by $y$. For integers $p >= 0$ put
$ f(p) = sum_(j = 1)^p (1 - 1/j), quad g(p) = sum_(j=1)^p (2 - 4/(j + 1)). $
The increments $f(j) - f(j-1) = 1 - 1\/j$ and $g(j) - g(j-1) = 2 - 4\/(j+1)$ are nondecreasing in $j$, and $f(0) = f(1) = g(0) = g(1) = 0$. Let $C(U)$ be $beta \/ (1 + alpha)$ times the sum of $f(p_y)$ over the vertices $y in U$ with $t$ odd and $d_y = (t+1)\/2$ and of $g(p_y)$ over the other vertices of $U$, and let
$ Phi(U) = 2 abs(F(U)) + lambda sum_(e in F(U), thin x_e <= 0) x_e + C(U). $
As in Section 3, the degrees $d_y$, the numbers $x_e$, the codes and the receivers are those of $G$; only $F$, $h$, $D$ and $p$ depend on $U$.

*Proposition 12.* For every nonempty set $U$ of vertices, $Phi(U) <= abs(U) log_2 K(U)$.

*Proof.* Write $F = F(U)$ and $N = abs(U)$. By Lemma 7(b) for covers, Lemma 7(a) and Lemma 8 applied to $g = omega_c$ and $mu = A_c \/ N$ for every $c$, exactly as in the proof of Lemma 10,
$ ell sum_(e in F) (D_e - x_e) / D_e <= sum_c (A_c B_c) / N. quad (5) $
For $e in F$ we define a charge $phi_e$. If $x_e <= 0$, let $phi_e = 2 + lambda x_e$. If $e$ is positive, let $phi_e$ be $2$ plus $beta\/(1 + alpha)$ times the sum, over the receivers $y$ of $e$, of the increment at $p_y$, that is of $1 - 1\/p_y$ if $e$ is symmetric and of $2 - 4\/(p_y + 1)$ otherwise. We claim
$ (2 - x_e) phi_e <= 4 (D_e - x_e) \/ D_e quad "for every" e in F. quad (6) $
Let $x_e = -z <= 0$, so $z >= alpha$. We have $D_e <= d_u + d_w <= t$ and $D_e >= 2$, so $0 <= 2 - 4\/D_e <= 2 - 4\/t$ and $t >= 2$; hence $lambda (2 + z) >= lambda (2 + alpha) >= 2 - 4\/D_e$. The difference of the two sides of (6) is $4 + 4 z\/D_e - (2 + z)(2 - lambda z) = z (lambda (2 + z) - (2 - 4\/D_e)) >= 0$. Now let $e$ be positive, so $x_e = beta$ and $2 - beta = 1 + alpha$. Then
$ (4 (D_e - beta)) / (D_e (2 - beta)) = (4 - 4 beta \/ D_e) / (1 + alpha) = 2 + beta / (1 + alpha) (2 - 4 / D_e), $
so (6) says that the sum of the increments at the receivers is at most $2 - 4\/D_e$. If $e = u w$ is not symmetric, with receiver $u$, then $p_u <= h_u <= D_e - 1$, because $h_w >= 1$, and $2 - 4\/(p_u + 1) <= 2 - 4\/D_e$. If $e$ is symmetric, then $p_u, p_w >= 1$, and $2 - 1\/p_u - 1\/p_w <= 2 - 4\/(p_u + p_w) <= 2 - 4\/D_e$, because $1\/a + 1\/b >= 4\/(a + b)$ for $a, b > 0$ and $p_u + p_w <= h_u + h_w = D_e$. This proves (6).

We use induction on $N$. If $F$ is empty, every $p_y$ is $0$ and $Phi(U) = 0 <= N log_2 K(U)$. Otherwise, by Lemma 6(b) for covers, counting pairs of an edge and a coordinate that splits it, and by (6) and (5),
$ sum_c sum_(e in F, thin c "splits" e) phi_e = ell sum_(e in F) (2 - x_e) phi_e <= 4 ell sum_(e in F) (D_e - x_e) / D_e <= 4 sum_c (A_c B_c) / N. $
As in the proof of Lemma 10, a coordinate $c$ with $A_c = 0$ or $B_c = 0$ splits no edge of $F$, and the coordinate of a matching that contains an edge of $F$ has $A_c, B_c > 0$; so some coordinate $c$ has $A_c, B_c > 0$ and $sum_(e in F, c "splits" e) phi_e <= 4 A_c B_c \/ N$. Let $S$ and $S'$ be the sets of vertices of $U$ with bit $1$ and $0$ at $c$; the edges with one endpoint in each are those split by $c$. We claim
$ Phi(U) <= Phi(S) + Phi(S') + sum_(e in F, thin c "splits" e) phi_e. quad (7) $
A split edge $e$ contributes $2 + lambda x_e$ or $2$ to the first two terms of $Phi(U)$ and nothing to $Phi(S) + Phi(S')$. A vertex $y in U$ lies in $S$ or in $S'$, where it receives $p_y - s_y$ positive edges, $s_y$ being the number of split positive edges received by $y$. Since the increments of $f$ and $g$ are nondecreasing, $f(p_y) - f(p_y - s_y) <= s_y (1 - 1\/p_y)$ and $g(p_y) - g(p_y - s_y) <= s_y (2 - 4\/(p_y + 1))$. Summing over $y$, the decrease of $C$ is at most $beta\/(1 + alpha)$ times the sum, over the split positive edges and their receivers $y$, of the increment at $p_y$; this is the part of $phi_e$ beyond $2$, and (7) follows. The codes of $S$ and of $S'$ differ at $c$, so $K(U) = K(S) + K(S')$. By (7), induction and Lemma 9(b),
$ Phi(U) <= A_c log_2 K(S) + B_c log_2 K(S') + 4 A_c B_c \/ N <= N log_2 (K(S) + K(S')) = N log_2 K(U). $
$square$

As in the remark in Section 3, the proof also gives $Phi(U) <= abs(U) H(U)$.

At the set $V$ of all vertices, $p_y$ is the number of positive edges received by $y$. Put
$ P = abs({e : e "positive"}), quad nu = sum_e (-x_e)^+, quad delta_y = d_y - T\/2, quad S = sum_y delta_y = 2 m - v T \/ 2, $
the sums over all edges and all vertices.

*Lemma 13.* If $4 m >= v T$, then $C(V) >= lambda (nu + k S)$.

*Proof.* Positive edges have $x_e = beta$ and the others $x_e <= 0$. By Lemma 6(c) for covers, $sum_e x_e = sum_y d_y^2 - m T = sum_y d_y delta_y$, so
$ beta P - nu = sum_e x_e = k S + sum_y (d_y - k) delta_y. quad (8) $
Since $d_y$ is an integer and $k <= T\/2 < k + 1$, the numbers $d_y - k$ and $delta_y$ are both at most $0$ (if $d_y <= k$) or both positive (if $d_y >= k + 1$); so every term of the last sum is nonnegative. For all integers $p >= 0$,
$ g(p) >= 4/3 (p - 2), quad g(p) >= p - 2, quad f(p) >= (p - 1)/2, quad f(p) >= 2/3 (p - 1) - 1/6. quad (9) $
Indeed, the increments of $g$ are $0, 2\/3, 1, 6\/5$ and then at least $4\/3$; they fall short of $4\/3$ by $4\/3 + 2\/3 + 1\/3 + 2\/15 = 37\/15 < 8\/3$ in total, which gives the first inequality, and the second follows from $g(2) = 2\/3 >= 0$ and increments at least $1$ from $j = 3$ on. The increments of $f$ are $0$ and then at least $1\/2$, which gives the third; they fall short of $2\/3$ by $2\/3 + 1\/6 = 5\/6$ in total, which gives the fourth.

If $t <= 2$ then $lambda = 0$ and $C(V) >= 0$. Let $t >= 3$.

_Even $t = 2 k$, $k >= 2$._ There are no symmetric edges, and $lambda = (1 - 1\/k) dot 2\/(2 + alpha)$. Call $u$ _high_ if $d_u >= k + 1$. A positive edge at a high vertex $u$ has its other endpoint of degree $2k + 1 - d_u <= k$, so it is received by $u$, and every positive edge is received by a high vertex; hence $P = sum_(u "high") p_u$. Let $u$ be high. Its other $d_u - p_u$ edges $u w$ have $d_u + d_w <= 2 k$, so $d_w <= k - 1$; such a vertex $w$ has $(d_w - k) delta_w >= 1$, because $d_w - k <= -1$ and $delta_w <= k - 1 - T\/2 <= -1$, and $w$ has at most $k - 1$ edges. Give $1\/(k-1)$ of the term of $w$ in (8) to each of its edges; the total given by $w$ is at most its term. Also $(d_u - k) delta_u >= 1 dot (1 - alpha\/2) >= beta$. Since $d_u - p_u >= max(0, k + 1 - p_u)$ and $beta <= 1$,
$ sum_y (d_y - k) delta_y >= sum_(u "high") (beta + (d_u - p_u)/(k - 1)) >= sum_(u "high") beta (1 + (k + 1 - p_u)/(k - 1)) = sum_(u "high") beta (2k - p_u)/(k - 1). $
With (8) and $P = sum_(u "high") p_u$,
$ nu + k S <= sum_(u "high") beta (p_u - (2k - p_u)/(k - 1)) = sum_(u "high") k/(k-1) beta (p_u - 2). $
As $lambda k \/ (k - 1) = 2\/(2 + alpha)$, we get $lambda (nu + k S) <= sum_(u "high") 2 beta (p_u - 2) \/ (2 + alpha)$. For $p_u <= 2$ the term is at most $0 <= beta g(p_u)\/(1 + alpha)$. For $p_u > 2$, since $2 (1 + alpha)\/(2 + alpha) <= 4\/3$ and by (9), it is at most $(beta\/(1 + alpha)) dot 4\/3 dot (p_u - 2) <= beta g(p_u) \/ (1 + alpha)$. Summing, $lambda (nu + k S) <= C(V)$.

_Odd $t = 2 k + 1$, $k >= 1$._ Here $T\/2 = k + 1\/2 + alpha\/2$ and
$ lambda = (2 (2k - 1)) / ((2 k + 1)(2 + alpha)), quad gamma := ((1 + alpha) lambda) / 2 = (1 + alpha)/(2 + alpha) dot (2 k - 1)/(2 k + 1). $
Let $n_1$ and $n_2$ be the numbers of vertices of degree $k + 1$ and of degree at least $k + 2$. Symmetric edges are received by vertices of degree $k + 1$, the other positive edges by vertices of degree at least $k + 2$. In (8) a vertex of degree $k + 1$ has the term $1 dot (1 - alpha)\/2 = beta\/2$, and a vertex of degree $d >= k + 2$ has the term $(d - k) delta >= 2 (3 - alpha)\/2 = 2 + beta >= 2 beta$. Put
$ Q = beta (P - n_1\/2 - 2 n_2), quad Gamma = Q - nu. $
By (8), $Gamma = k S + sum_y (d_y - k) delta_y - beta (n_1 \/ 2 + 2 n_2) >= k S$, so $nu + k S <= Q$, and it suffices to show $C(V) >= lambda Q$, that is, $(1 + alpha) C(V) >= 2 gamma Q$. This is clear if $Q <= 0$; let $Q > 0$. Let $P_s$ and $P_o$ be the numbers of symmetric and of other positive edges. A symmetric edge is received twice and any other positive edge once, so the $p_y$ sum to $2 P_s$ over the vertices of degree $k + 1$ and to $P_o$ over the vertices of degree at least $k + 2$, and vanish elsewhere. By the second and third inequalities of (9),
$ (1 + alpha) C(V) >= beta (sum_(d_y = k + 1) (p_y - 1)/2 + sum_(d_y >= k + 2) (p_y - 2)) = beta (P_s - n_1 \/ 2 + P_o - 2 n_2) = Q. $
This settles the case $gamma <= 1\/2$.

Let $gamma > 1\/2$. By the first and fourth inequalities of (9),
$ (1 + alpha) C(V) >= beta (sum_(d_y = k + 1) (2/3 (p_y - 1) - 1/6) + sum_(d_y >= k+2) 4/3 (p_y - 2)) = beta (4/3 P - 5/6 n_1 - 8/3 n_2) = 4/3 Q - (beta n_1)/6. quad (10) $
The condition $gamma > 1\/2$ means $2 (1 + alpha)(2 k - 1) > (2 + alpha)(2 k + 1)$, that is, $alpha (2 k - 3) > 4$. As $alpha < 1$, this gives $2k - 3 > 4$, so $k >= 4$ and $t >= 9$, and $2 k alpha > 4 + 3 alpha >= 4$, so $k alpha > 2$. Also $gamma < 2\/3$, because $(1 + alpha)\/(2 + alpha) < 2\/3$ and $(2k - 1)\/(2k + 1) < 1$.

We bound $Q$ from below. By $4 m >= v T$ we have $S >= 0$ and so $Gamma >= k S >= 0$. The degree sum gives $2 m >= (k + 1) n_1 + (k + 2) n_2$. Every edge that is not positive contributes at least $alpha$ to $nu$, so $nu >= alpha (m - P)$. Substituting $P = Q\/beta + n_1\/2 + 2 n_2$ and $nu = Q - Gamma$,
$ Q - Gamma >= alpha (m - Q/beta - n_1/2 - 2 n_2) >= alpha ((k n_1)/2 + ((k - 2) n_2)/2 - Q/beta). $
Since $1 + alpha\/beta = 1\/beta$, multiplying by $beta$ gives
$ Q >= (alpha beta (k n_1 + (k - 2) n_2))/2 + beta Gamma >= (alpha beta k n_1)/2, quad (11) $
using $k >= 2$ and $Gamma >= 0$. Hence $(4\/3 - 2 gamma) Q >= (2\/3 - gamma) k alpha dot beta n_1$, and we claim $(2\/3 - gamma) k alpha >= 1\/6$:

- If $alpha >= 1\/3$: from $(1 + alpha)\/(2 + alpha) <= 2\/3$ we get $gamma <= 2\/3 dot (2k - 1)\/(2k + 1)$, so $2\/3 - gamma >= 2\/3 dot 2\/(2k + 1) = 4\/(3 (2k + 1))$. As $k\/(2k + 1)$ increases with $k$ and $k >= 4$, $(2\/3 - gamma) k alpha >= 4 k \/ (3 (2k + 1)) dot 1\/3 >= 4\/9 dot 4\/9 = 16\/81$, and $16\/81 > 1\/6$ because $96 > 81$.
- If $alpha < 1\/3$: from $(2 k - 1)\/(2 k + 1) < 1$ we get $2\/3 - gamma > 2\/3 - (1 + alpha)\/(2 + alpha) = (1 - alpha)\/(3 (2 + alpha))$, which decreases in $alpha$ and so exceeds $(2\/3)\/(3 dot 7\/3) = 2\/21$. With $k alpha > 2$, $(2\/3 - gamma) k alpha > 4\/21$, and $4\/21 > 1\/6$ because $24 > 21$.

So $(4\/3 - 2 gamma) Q >= beta n_1 \/ 6$, and by (10), $(1 + alpha) C(V) >= 4\/3 Q - beta n_1\/6 >= 2 gamma Q$. $square$

The hypothesis $4 m >= v T$ enters the proof of Lemma 13 only through $Gamma >= 0$ in the case $gamma > 1\/2$, which needs $t >= 9$.

*Proof of Theorem 3(a).* Let $G$ be bipartite. By Lemma 13,
$ Phi(V) = 2 m - lambda nu + C(V) >= 2 m + lambda k S >= 2 m >= v T \/ 2. $
By Proposition 12 and $K(V) <= v$, $v T\/2 <= v log_2 v$, so $T <= 2 log_2 v$. For general $G$ take the bipartite double cover as in the proof of Theorem 1(b); the lifts of the $r$ matchings are induced and cover every edge of the double cover exactly $ell$ times, the double cover has $2 v$ vertices and $2 m$ edges, and $T$ is unchanged, so $T <= 2 log_2 (2 v)$. $square$

With $m = (1 + epsilon) v T\/4$, $epsilon >= 0$, the same computation gives $S = epsilon v T\/2$ and $T (1 + (1 + lambda k) epsilon) <= 2 log_2 w$. For $ell = 1$ and $t -> infinity$ we have $lambda k \/ t -> 1\/2$, which gives the limit $c + a c^2 \/ 2 <= 2$ mentioned in Section 1.

= The trade-off between the number and the size of the matchings

*Proof of Proposition 5.* Let $G$ be bipartite; the double cover of the proof of Theorem 1(b) doubles $v$ and $m$ and keeps $t$ and $epsilon$. Fix an ordering $sigma(1), dots, sigma(t)$ of the coordinates. Call an edge $e$ of $M_c$ _first-good_ for $sigma$ if, among the coordinates that split $e$, the one that comes first in the ordering is $c$.

_Lower bound._ For a uniformly random ordering, each of the $2 - x_e >= 1$ coordinates that split $e$ (Lemma 6(b)) is equally likely to come first, so $e$ is first-good with probability $1 \/ (2 - x_e)$. For an integer $x <= 1$ we have $1\/(2 - x) >= (1 + x)\/2$, because $(1 + x)(2 - x) = 2 - x(x - 1) <= 2$. By Lemma 6(c) the mean of $x_e$ over the edges is at least $4m\/v - t = epsilon t$. So the expected number of first-good edges is at least $sum_e (1 + x_e)\/2 >= m (1 + epsilon t)\/2$, and some ordering has at least that many. Fix it.

_Upper bound._ For $1 <= j <= t$, a _node_ of depth $j - 1$ is a maximal set of vertices whose codes agree at $sigma(1), dots, sigma(j-1)$; the nodes of one depth partition the vertices. An edge whose first splitting coordinate is $sigma(j)$ has both endpoints in one node of depth $j - 1$. Let $S$ be such a node, with $N$ vertices, and $c = sigma(j)$. The first-good edges of $S$ at $c$ read $(1, 0)$ at $c$, so by Lemma 6(a) they belong to $M_c$ and form a matching. Let $l_1$, $l_0$ be the numbers of left vertices of $S$ with bit $1$, $0$ at $c$, and $r_1$, $r_0$ those of right vertices, so that $A_c = l_1 + r_1$ and the number of left vertices of $S$ is $a = l_1 + l_0$. The left endpoints of the first-good edges are distinct left vertices with bit $1$ and their right endpoints distinct right vertices with bit $0$, so their number $m_c$ satisfies $m_c <= min(l_1, r_0)$, and
$ N m_c <= A_c (N - A_c) + N l_1 - a A_c. quad (12) $
Indeed $A_c (N - A_c) - a A_c = A_c (N - A_c - a) = (l_1 + r_1)(r_0 - l_1)$. If $l_1 <= r_0$, then $N m_c <= N l_1$ and this term is nonnegative. If $l_1 > r_0$, then $N m_c <= N r_0 = N l_1 - N (l_1 - r_0) <= N l_1 - A_c (l_1 - r_0)$, as $A_c <= N$. Dividing (12) by $N$, $m_c <= N (q (1 - q) + kappa) <= N (q(1-q) + abs(kappa))$, where $q = A_c \/ N$ and $kappa = l_1 \/ N - (a \/ N) q$ is the covariance of the side indicator $Z$ and the bit $X$ at $c$ for a uniform vertex of $S$. Let $I$ be the mutual information of $Z$ and $X$ in bits. Given $X = 1$ and $X = 0$, the probability of the left side differs from $a\/N$ by $kappa \/ q$ and $-kappa\/(1-q)$. Pinsker's inequality for two-point distributions, $D(p || p') >= (2 \/ ln 2)(p - p')^2$ in bits \[3, Lemma 11.6.1\], gives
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

*The hypercube.* Let $Q_k$ have the vertices ${0,1}^k$, $n = 2^k$, and edges between vectors at Hamming distance $1$. For a direction $i$ and a parity $p$ let $M_(i,p)$ be the set of edges in direction $i$ whose endpoints have parity $p$ on the coordinates other than $i$. Two distinct edges of $M_(i,p)$ differ in an even, hence at least $2$, number of coordinates other than $i$, so no edge joins their endpoints: $M_(i,p)$ is an induced matching of size $n\/4$, and the $2k$ matchings partition the edges. So $Q_k$ is a bipartite $(n\/4, 2 log_2 n)$-RS graph \[1, Proposition 3.1\], and Theorem 1(a) is attained. If $k$ is even, the antipodal edges $u u'$ with $u + u' = (1, dots, 1)$ form two further induced matchings $M_(k+1,0)$ and $M_(k+1,1)$ of size $n\/4$, according to the parity $p$ of the weight of $u$ (which is also that of $u'$), which keep the other matchings induced; this gives a non-bipartite $(n\/4, 2 log_2 n + 2)$-RS graph \[1, Corollary 3.2\], and Theorem 1(b) is attained. We write $Q_k^+$ for $Q_k$ with the antipodal edges added, partitioned into the $2k + 2$ matchings $M_(i,p)$, $1 <= i <= k + 1$, $p in {0, 1}$; Lemma 14 gives another proof that they are induced. It is not bipartite: a path of length $k$ from $u$ to $u'$ and the edge $u' u$ form a cycle of odd length $k + 1$. For $k = 2$ this is $K_4$ with its six edges as matchings, and for $k = 4$ it is the Clebsch graph ($Q_4$ with the antipodal matching added) with $t = 10$ and $v = 16$. `Check.py` verifies both families for $k <= 8$.

*The threshold.* The hypothesis $m >= t v\/4$ is used only in the last step of the proof of Theorem 1(a), after inequality (4). If $m = (1 - eta) t v\/4$, inequality (4) gives $t (3 - 2 eta - eta t) <= 6 log_2 v$, which says nothing once $eta t >= 3 - 2 eta$. This loss is genuine: for every constant $c < 1\/4$ there are $(c n, n^(Omega(1 \/ log log n)))$-RS graphs \[2\], \[1, Section 1\], so no bound of the form $O(log n)$ holds for matchings of size $c n$. For the regime between, with matchings of size $(1\/4 - o(1)) n$, we have no results beyond this inequality.

*Problem 1.* For $1 < c < 2$, is the largest surplus coefficient $a$ in Theorem 4 equal to $(2 - c)\/c^2$, the bound of Proposition 5?

= Equality cases

In this section we prove Theorem 3(b), deduce the statement on the fractional strong chromatic index, and record a quantitative form of the uniqueness without proof. For a vector $y in {0,1}^k$ let $overline(y) = y + (1, dots, 1)$ be its complement, $abs(y)$ its weight and $e_i$ the $i$-th unit vector. For a graph $H$ we write $M_(i,p)(H)$ for the matchings of Section 7 when $H$ is $Q_k$ or $Q_k^+$.

*Lemma 14.* Let $k >= 2$ be even and define $pi : {0,1}^(k+1) -> {0,1}^k$ by $pi(y, 0) = y$ and $pi(y, 1) = overline(y)$.

(a) $pi(z) = pi(z')$ if and only if $z' in {z, overline(z)}$.

(b) The map $z |-> (pi(z), abs(z) mod 2)$ is an isomorphism from $Q_(k+1)$ onto the bipartite double cover of $Q_k^+$ (defined in the proof of Theorem 1(b)). It maps $overline(z)$ to the other copy of $pi(z)$, and for $1 <= i <= k + 1$ and $p in {0, 1}$ it maps $M_(i,p)(Q_(k+1))$ onto the lift of $M_(i,p)(Q_k^+)$, that is, onto the set of edges $(a, 0)(b, 1)$ with $a b in M_(i,p)(Q_k^+)$.

(c) The $2k + 2$ matchings $M_(i,p)(Q_k^+)$ are induced matchings of $Q_k^+$ and partition its edges.

*Proof.* (a) The two preimages of $y in {0,1}^k$ are $(y, 0)$ and $(overline(y), 1)$, and these are complements of each other.

(b) The weights $abs(y)$ and $k - abs(y) + 1$ of $(y, 0)$ and $(overline(y), 1)$ have different parities because $k$ is even, so by (a) the map is a bijection onto the vertices of the double cover; and $overline(z)$, which has the other parity, goes to the other copy of $pi(z)$. An edge of $Q_(k+1)$ in direction $i <= k$ joins $(y, b)$ and $(y + e_i, b)$, and $pi$ maps it to $y (y + e_i)$ or to $overline(y) (overline(y) + e_i)$, an edge of $Q_k$; an edge in direction $k + 1$ joins $(y, 0)$ and $(y, 1)$, and $pi$ maps it to the antipodal edge $y overline(y)$. In both cases the parities of the endpoints differ, so edges go to edges of the double cover. Since $k >= 2$, the antipode of $y$ is not a neighbour of $y$ in $Q_k$, so $Q_k^+$ and its double cover are $(k+1)$-regular, like $Q_(k+1)$, and have the same number $2^(k+1)$ of vertices; a bijection that maps edges to edges is therefore an isomorphism. For $i <= k$, an edge $(y, 0)(y + e_i, 0)$ of $M_(i,p)(Q_(k+1))$ has parity $p$ on the coordinates of $y$ other than $i$ and is mapped to an edge of $M_(i,p)(Q_k^+)$; an edge $(y, 1)(y + e_i, 1)$ of $M_(i,p)(Q_(k+1))$ has parity $p - 1$ on the $k - 1$ coordinates of $y$ other than $i$, so $overline(y)$ has parity $(k - 1) - (p - 1) equiv p$ on them, and the image $overline(y)(overline(y) + e_i)$ lies in $M_(i,p)(Q_k^+)$. An edge $(y, 0)(y, 1)$ of $M_(k+1,p)(Q_(k+1))$ has $abs(y) equiv p$ and is mapped to $y overline(y) in M_(k+1,p)(Q_k^+)$. So the image of $M_(i,p)(Q_(k+1))$ lies in the lift of $M_(i,p)(Q_k^+)$, and both have $2^(k+1)\/4$ edges.

(c) The matchings $M_(i,p)(Q_(k+1))$ are induced and partition the edges of $Q_(k+1)$ (Section 7). If the lift of a set $M$ of edges of a graph is an induced matching of the double cover, then $M$ is an induced matching: two edges $x u$, $x w$ of $M$ lift to edges $(x, 0)(u, 1)$, $(x, 0)(w, 1)$ with a common vertex, so $u = w$; and if $x$ and $w$ are covered by $M$ and adjacent, then $(x, 0)$ and $(w, 1)$ are covered by the lift and adjacent, so $(x, 0)(w, 1)$ lies in the lift and $x w in M$. Every edge of $Q_k^+$ has its two lifts in the lift of the same matching, and each lift lies in exactly one of the lifted matchings, by (b). $square$

*Lemma 15.* Let $k >= 2$. Every induced matching of $Q_k$ has at most $2^k \/ 4$ edges, with equality only for the $2k$ matchings $M_(i,p)(Q_k)$. If $k$ is even, every induced matching of $Q_k^+$ has at most $2^k\/4$ edges, with equality only for its $2k + 2$ matchings $M_(i,p)(Q_k^+)$.

The first statement is stated without proof by Kahn and Park \[5\].

*Proof.* Let $M$ be an induced matching of $Q_k$ and $X$ the set of vertices it covers, so $abs(X) = 2 abs(M)$. A _square_ is the set of four vertices $x$, $x + e_i$, $x + e_j$, $x + e_i + e_j$ with $i != j$. A square contains at most two vertices of $X$: three of its vertices contain a path $a b c$ of $Q_k$, and if $a, b, c in X$, then $a b$ and $b c$ lie in $M$ by inducedness, two edges of $M$ at $b$. Every vertex lies in $binom(k, 2)$ squares and there are $2^k binom(k, 2) \/ 4$ squares, so counting pairs of a vertex of $X$ and a square containing it, $abs(X) binom(k, 2) <= 2 dot 2^k binom(k, 2)\/4$. As $k >= 2$, $abs(X) <= 2^(k-1)$ and $abs(M) <= 2^k\/4$, with equality only if every square contains exactly two vertices of $X$.

Suppose equality holds and let $M$ contain an edge in direction $j$. The _fibres_ in direction $j$ are the $2^(k-1)$ edges $y (y + e_j)$; two fibres are _neighbours_ if they differ in one coordinate other than $j$, and the fibres with this relation form a copy of $Q_(k-1)$, which is connected. A fibre is _full_ if both its vertices lie in $X$ and _empty_ if neither does. Two neighbouring fibres form a square, which contains exactly two vertices of $X$. So the neighbours of a full fibre are empty and the neighbours of an empty fibre are full. The fibre of the given edge of $M$ is full; propagating along paths in the connected graph of fibres, the full fibres are exactly those whose coordinates other than $j$ have the same parity $p$ as those of this edge, and all others are empty. The two vertices of a full fibre are covered by $M$ and adjacent, so the fibre lies in $M$ by inducedness. Hence $M_(j,p)(Q_k) subset.eq M$, and since both have $2^k\/4$ edges, $M = M_(j,p)(Q_k)$. Conversely the $M_(i,p)(Q_k)$ are induced matchings of size $2^k\/4$ (Section 7).

Let $k$ be even and $M$ an induced matching of $Q_k^+$. Its lift is an induced matching of the double cover (as in the proof of Theorem 1(b)) with $2 abs(M)$ edges, so by Lemma 14(b) it corresponds to an induced matching of $Q_(k+1)$ with $2 abs(M)$ edges. By the first part, $2 abs(M) <= 2^(k+1)\/4$, with equality only if this matching is some $M_(i,p)(Q_(k+1))$, that is, by Lemma 14(b), only if the lift of $M$ is the lift of $M_(i,p)(Q_k^+)$. A set of edges is determined by its lift, so $M = M_(i,p)(Q_k^+)$. $square$

*Proof of Theorem 3(b).* _The examples._ For $k >= 1$ the $2k$ matchings $M_(i,p)$ partition the edges of $Q_k$ into induced matchings (Section 7; for $k = 1$, $M_(1,1)$ is empty), and $ell$ copies of each form an $ell$-fold cover with $T = 2k = 2 log_2 v$ and $m = k 2^(k - 1) = v T\/4$. For even $k >= 2$, by Lemma 14(c), $ell$ copies of each of the $2k + 2$ matchings of $Q_k^+$ form an $ell$-fold cover with $T = 2k + 2 = 2 log_2 (2 v)$ and $m = (k + 1) 2^(k-1) = v T\/4$; and $Q_k^+$ is not bipartite (Section 7).

_Bipartite graphs._ Let $G$ be bipartite with sides $L$ and $R$, let the list be an $ell$-fold cover with $m >= v T\/4$, and let $T = 2 log_2 v$. Then $v^(2 ell) = 2^r$, so by unique factorization $v = 2^k$ for an integer $k >= 1$, $r = 2 k ell$ and $T = 2k$ is an integer. If $k = 1$, then $v = 2$, $G$ is a single edge, which lies in exactly $ell$ of the $2 ell$ matchings, and the other $ell$ are empty; this is the claim. Let $k >= 2$.

_Step 1: regularity._ By Proposition 11 for covers with integral $T$ (Section 4) and the final computation of the proof of Theorem 1(a),
$ 3 v log_2 v >= 3 v log_2 K(V) >= R(V) >= (8 m + T (4 m - T v) + T v)\/2 >= 3 T v \/ 2 = 3 v log_2 v. $
So all are equalities. The second-to-last one gives $4 m = T v$. The one before it is the sum over the vertices $y$ of the inequalities $2 s_y^+ <= s_y^2 + s_y$, which for an integer $s$ hold with equality only for $s in {-1, 0, 1}$; since $s_y = 2 d_y - T = 2 (d_y - k)$ is even, $s_y = 0$ for every $y$, that is, $G$ is $k$-regular. And $K(V) = v$: the codes of distinct vertices are distinct. Now $x_e = 0$ and $s_y = 0$ for all $e$ and $y$, so $R(U) = 6 abs(F(U))$, and Proposition 11 gives
$ 2 abs(F(U)) <= abs(U) log_2 K(U) <= abs(U) log_2 abs(U) quad "for every nonempty set" U. quad (13) $
Call $U$ _tight_ if equality holds in (13), that is, $2 abs(F(U)) = abs(U) log_2 abs(U)$. Since $2 m = k v = v log_2 v$, the set $V$ is tight.

_Step 2: tight sets._ Let $U$ be tight with $N = abs(U) >= 2$. If $U$ is the disjoint union of nonempty sets $U_1$, $U_2$ with no edge between them, then by (13) $2 abs(F(U)) <= abs(U_1) log_2 abs(U_1) + abs(U_2) log_2 abs(U_2) < N log_2 N$; so the subgraph induced by $U$ is connected, and in particular has no isolated vertices. For a coordinate $c$ let $S_c$, $S'_c$ be the sets of vertices of $U$ with bit $1$ and $0$ at $c$, and let $b_c$ be the number of edges of $F(U)$ split by $c$. If $A_c, B_c > 0$, then by (13) for $S_c$ and $S'_c$,
$ N log_2 N = 2 abs(F(U)) = 2 abs(F(S_c)) + 2 abs(F(S'_c)) + 2 b_c <= A_c log_2 A_c + B_c log_2 B_c + 2 b_c, $
so $cal(E)(A_c, B_c) <= 2 b_c$; if $A_c = 0$ or $B_c = 0$, both sides are $0$. Every edge is split by $ell (2 - x_e) = 2 ell$ coordinates, so $sum_c b_c = 2 ell abs(F(U))$. By Lemma 7(b) for covers, Lemma 7(a) and Lemma 8, as in (5) with $x_e = 0$, and by Lemma 9(a),
$ 4 ell abs(F(U)) <= 4 sum_c (A_c B_c) / N <= sum_c cal(E)(A_c, B_c) <= 2 sum_c b_c = 4 ell abs(F(U)). $
So equality holds throughout, and term by term:

(i) $cal(E)(A_c, B_c) = 2 b_c$ for every $c$; then the display above is an equality, and if $A_c, B_c > 0$, both $S_c$ and $S'_c$ are tight.

(ii) $4 A_c B_c \/ N = cal(E)(A_c, B_c)$, that is, $4 q (1 - q) = H_2 (q)$ for $q = A_c\/N$. This forces $q in {0, 1\/2, 1}$: in the notation of the proof of Lemma 9(a), if $F(q_0) = 0$ for some $0 < q_0 < 1\/2$, the mean value theorem gives zeros $s_1 in (0, q_0)$ and $s_2 in (q_0, 1\/2)$ of $G$, and since $G(1\/2) = 0$, Rolle's theorem gives zeros of $G'$ in $(s_1, s_2)$ and in $(s_2, 1\/2)$, contradicting the strict monotonicity of $G'$; and $F(1 - q) = F(q)$. So every coordinate is constant or balanced on $U$.

(iii) Equality holds in Lemma 8 for $g = omega_c$ and $mu = A_c\/N$, for every $c$. By the identity in the proof of Lemma 8, this means $h_w (omega_c (u) - mu) + h_u (omega_c (w) - mu) = 0$ for every edge $u w$ of $F(U)$. If $c$ is balanced on $U$, then $mu = 1\/2$ and $omega_c (u) - 1\/2, omega_c (w) - 1\/2 in {plus.minus 1\/2}$, so $omega_c (u) != omega_c (w)$ and $h_u = h_w$. Every edge $u w$ of $F(U)$ lies in a matching whose coordinate is not constant on $U$ (Lemma 6(a)), hence balanced; so $h_u = h_w$ on every edge of $F(U)$, and since $U$ induces a connected subgraph, all vertices of $U$ have the same degree in $F(U)$. If $c$ is constant on $U$, no edge of $F(U)$ lies in $M_c$ (its endpoints would read $(1, 0)$ at $c$), so $omega_c$ equals the code bit at $c$ on $U$.

_Step 3: one coordinate._ By regularity $k abs(L) = m = k abs(R)$, so $abs(L) = abs(R) = v\/2$. Fix a coordinate $c$ and let $a = abs(M_c)$. The vertices with bit $1$ at $c$ are the $a$ left vertices covered by $M_c$ and the $v\/2 - a$ right vertices not covered by $M_c$; let $U_c$ be this set, of size $v\/2$. So every coordinate is balanced on $V$, and by (i) for $U = V$, $U_c$ is tight and the number of edges split by $c$ is $cal(E)(v\/2, v\/2)\/2 = v\/2$. A left vertex $u in U_c$ is joined to the right endpoint of its edge in $M_c$, which is covered and lies outside $U_c$; every other neighbour $w$ of $u$ is not covered by $M_c$, since otherwise $u w in M_c$ by inducedness, so $w in U_c$. Thus exactly $a$ split edges have their left endpoint in $U_c$, the other $v\/2 - a$ split edges have their right endpoint in $U_c$, and every left vertex of $U_c$ has degree $k - 1$ in $F(U_c)$. Counting the edges of $F(U_c)$ from both sides, $k a - a = k (v\/2 - a) - (v\/2 - a)$, so $(k - 1)(2 a - v\/2) = 0$ and $a = v\/4$. So $U_c$ has $v\/4 >= 1$ vertices on each side, $abs(U_c) >= 2$, and by (iii) every vertex of $U_c$ has degree $k - 1 >= 1$ in $F(U_c)$: every vertex of $U_c$ has exactly one edge joining it to a vertex outside $U_c$. For a left vertex $u in U_c$ this is its edge $e_u$ in $M_c$; for a right vertex $w in U_c$ we call it $f_w$.

For a left vertex $u in U_c$ and a coordinate $j$, $omega_j (u) = 1$ if and only if $u$ is covered by $M_j$ through an edge leaving $U_c$ (if the edge of $M_j$ at $u$ lies in $F(U_c)$, the bit $1$ is changed to $0$). For a right vertex $w in U_c$, $omega_j (w) = 0$ if and only if $w$ is covered by $M_j$ through an edge leaving $U_c$. Let $j$ be balanced on $U_c$ and $u w$ an edge of $F(U_c)$, $u$ left. By (iii) $omega_j (u) != omega_j (w)$. If $omega_j (u) = 1$ and $omega_j (w) = 0$, then $M_j$ covers $u$ and $w$, which are adjacent, so $u w in M_j$ by inducedness, although the edges of $M_j$ at $u$ and $w$ leave $U_c$. So $omega_j (u) = 0$ and $omega_j (w) = 1$; as every vertex of $U_c$ lies on an edge of $F(U_c)$, this holds at all left $u$ and right $w$ in $U_c$.

Let $I(e)$ denote the set of the $ell$ indices of the matchings of the list that contain an edge $e$. Let $u in U_c$ be left. For $j in I(e_u)$, $omega_j (u) = 1$, so $j$ is not balanced on $U_c$, hence constant there by (ii), with value equal to the code bit of $u$, which is $1$. Conversely, if $j$ is constant $1$ on $U_c$, then $M_j$ covers $u$, $omega_j (u) = 1$ by (iii), so the edge of $M_j$ at $u$ leaves $U_c$ and is $e_u$, and $j in I(e_u)$. So the coordinates that are constant $1$ on $U_c$ are exactly the $ell$ indices in $I(e_u)$, and they include $c$. In the same way, using a right vertex $w in U_c$ and $f_w$, the coordinates that are constant $0$ on $U_c$ are exactly the $ell$ indices in $I(f_w)$. Every coordinate is balanced on $V$, with $v\/2 = abs(U_c)$ ones. So a coordinate that is constant $1$ on $U_c$ has the same bits as $c$ at every vertex, and a coordinate that is constant $0$ on $U_c$ has the opposite bits at every vertex; and conversely every coordinate with the same or the opposite bits as $c$ at every vertex is constant on $U_c$. Hence exactly $ell$ coordinates (including $c$) have the same bits as $c$ everywhere, and exactly $ell$ have the opposite bits everywhere.

_Step 4: the cube._ By Step 3, the relation "$j$ has, at every vertex, the same bits as $c$ or the opposite bits" is an equivalence relation on the $2 k ell$ coordinates with classes of size $2 ell$, so there are $k$ classes. Choose one coordinate $c_i$ in the $i$-th class and let $phi(y) in {0,1}^k$ have the bit of $y$ at $c_i$ as its $i$-th entry. The code of $y$ is determined by $phi(y)$, the codes are distinct (Step 1), and $v = 2^k$, so $phi$ is a bijection onto ${0,1}^k$. The codes of the endpoints of an edge differ in exactly $2 ell$ coordinates, and they differ at $c_i$ if and only if they differ at all $2 ell$ coordinates of the $i$-th class; so $phi$ maps every edge to an edge of $Q_k$. Since $G$ and $Q_k$ are both $k$-regular with $2^k$ vertices, $phi$ is an isomorphism of $G$ onto $Q_k$. Finally, by Lemma 6(a) for covers, an edge $u w$, $u in L$, lies in $M_j$ if and only if the codes of $u$ and $w$ read $(1, 0)$ at $j$. If $j$ has the same bits as $c_i$ everywhere, this happens exactly when $phi(u)$ and $phi(w)$ differ in the coordinate $i$ and $phi(u)$ has bit $1$ there; if $j$ has the opposite bits, exactly when they differ in coordinate $i$ and $phi(u)$ has bit $0$ there. So $phi$ maps $M_j$ onto the set of edges of $Q_k$ in direction $i$ whose endpoint in $phi(L)$ has bit $b$ at $i$, for some $b$, with each of the $2k$ pairs $(i, b)$ arising from exactly $ell$ indices $j$. As $Q_k$ is connected, $phi(L)$ is one of the two parity classes; the endpoint $x$ of such an edge in $phi(L)$ has parity on the coordinates other than $i$ equal to $abs(x) - b$ modulo $2$, which is the same for all these edges. So these sets are the matchings $M_(i,p)(Q_k)$, and the list consists of $ell$ copies of each.

_General graphs._ Let $G$ satisfy the hypotheses of Theorem 3 with $T = 2 log_2 (2 v)$, and let $B$ be its bipartite double cover with sides $V times {0}$ and $V times {1}$ and the lifted list, an $ell$-fold cover of $B$ with the same $T$; $B$ has $2 v$ vertices and $2 m >= 2 v T\/4$ edges, and $T = 2 log_2 abs(V(B))$. By the bipartite case there are an integer $k' >= 1$ with $2 v = 2^(k')$, an isomorphism $phi$ of $B$ onto $Q_(k')$ constructed as in Step 4, and the lifted list consists of $ell$ copies of each $M_(i,p)(Q_(k'))$; $k' = 1$ would give $v = 1$ and $m = 0$, so $k' >= 2$. The map $sigma$ that exchanges $(x, 0)$ and $(x, 1)$ is an automorphism of $B$ that exchanges the two sides, and it complements every code: $(x, 0)$ has bit $1$ at $c$ if and only if $x$ is covered by $M_c$, and $(x, 1)$ has bit $1$ at $c$ if and only if $x$ is not covered by $M_c$. Hence $phi(sigma(y)) = overline(phi(y))$ for every vertex $y$ of $B$. The two sides of $B$ go to the two parity classes of $Q_(k')$, so $y$ and $overline(y)$ have different parities, and $k'$ is odd. Put $k = k' - 1$, which is even and at least $2$, and let $pi$ be as in Lemma 14. Define $psi(x) = pi(phi(x, 0))$ for $x in V$; then also $psi(x) = pi(phi(x, 1))$, because $phi(x, 1) = overline(phi(x, 0))$. By Lemma 14(a), $psi$ is a bijection from $V$ onto ${0,1}^k$. If $x w$ is an edge of $G$, then $(x, 0)(w, 1)$ is an edge of $B$, $phi$ maps it to an edge of $Q_(k+1)$, and by Lemma 14(b) $pi$ maps that to the edge $psi(x) psi(w)$ of $Q_k^+$. Both $G$ and $Q_k^+$ have $(k + 1) 2^(k-1)$ edges ($B$ is $(k+1)$-regular with $2^(k+1)$ vertices), so $psi$ is an isomorphism of $G$ onto $Q_k^+$. An edge $x w$ lies in $M_c$ if and only if $(x, 0)(w, 1)$ lies in the lift of $M_c$; if $phi$ maps this lift onto $M_(i,p)(Q_(k+1))$, then by Lemma 14(b) this happens if and only if $psi(x) psi(w) in M_(i,p)(Q_k^+)$. So $psi$ maps the list onto $ell$ copies of each of the $2k + 2$ matchings of $Q_k^+$. $square$

The proof of the general case also shows that no bipartite graph attains $T = 2 log_2 (2 v)$, which already follows from Theorem 3(a).

*Fractional strong chromatic index.* For a graph $G$ with $m > 0$ edges let $chi^*(G)$ be the minimum of $sum_M y_M$ over all nonnegative real weights $y_M$ on the induced matchings $M$ of $G$ (sets of edges) with $sum_(M in.rev e) y_M >= 1$ for every edge $e$.

*Corollary 16.* Let $G$ have $v$ vertices, $m > 0$ edges and $4 m >= v chi^*(G)$, and let $w = v$ if $G$ is bipartite and $w = 2 v$ otherwise. Then $chi^*(G) <= 2 log_2 w$. If $G$ is bipartite, equality holds if and only if $G$ is isomorphic to $Q_k$ for some $k >= 2$; if $G$ is not bipartite, if and only if $G$ is isomorphic to $Q_k^+$ for some even $k >= 2$. In the case of equality the only optimal weighting gives weight $1$ to each matching $M_(i,p)$ and weight $0$ to every other induced matching.

*Proof.* The constraints define a nonempty polyhedron (weight $1$ on each single edge is feasible) that contains no line, since all weights are nonnegative, and the objective is bounded below by $0$; so the minimum is attained at a vertex, which has rational coordinates because the constraints have rational coefficients. So it is attained by rational weights, $y_M = r_M \/ ell$ with integers $r_M >= 0$ and $ell >= 1$. Take a list of $r = sum_M r_M$ entries containing each $M$ exactly $r_M$ times; every edge lies in at least $ell$ entries. For every edge that lies in more than $ell$ entries, delete it from all but $ell$ of them. A subset $M'$ of an induced matching $M$ is an induced matching: if $x$ and $w$ are covered by $M'$ and adjacent, then $x w in M$, and the edge of $M'$ at $x$ is the edge of $M$ at $x$, which is $x w$. So the new list is an $ell$-fold cover by $r$ induced matchings with $T = r\/ell = chi^*(G)$, and Theorem 3(a) gives $chi^*(G) <= 2 log_2 w$. If equality holds, Theorem 3(b) applies to this list, so $G$ is isomorphic to $Q_k$ or to $Q_k^+$ as stated, with $k >= 1$; and $k = 1$ is impossible, since $chi^*(K_2) = 1 < 2$.

Conversely, let $G$ be $Q_k$ with $k >= 2$ or $Q_k^+$ with $k >= 2$ even, so $G$ is regular and $m = v T_0\/4$ with $T_0 = 2 log_2 w$, the number of matchings $M_(i,p)$. By Lemma 15 every induced matching has at most $v\/4$ edges. For any feasible weighting,
$ v/4 sum_M y_M >= sum_M y_M abs(M) = sum_e sum_(M in.rev e) y_M >= m, $
so $sum_M y_M >= 4 m \/ v = T_0$, and the weighting with weight $1$ on each $M_(i,p)$ attains $T_0$ because these matchings partition the edges. If a weighting attains $T_0$, then both inequalities are equalities: every $M$ with $y_M > 0$ has $v\/4$ edges, hence is one of the matchings $M_(i,p)$ by Lemma 15, and every edge $e$ has $sum_(M in.rev e) y_M = 1$; as every edge lies in exactly one $M_(i,p)$, each $M_(i,p)$ has weight $1$. $square$

*Remark (stability).* The equality cases are isolated in the following sense, which we state without proof; the proof is long, it is not included in this paper, it is not used elsewhere, and it has not been formalized. Let $G$ have $v$ vertices and $m > 0$ edges, let integers $k >= 2$ and $ell >= 1$ be given, and let a list of $2 k ell$ induced matchings be an $ell$-fold cover of $G$ with $2 m >= k v$ (so $T = 2k$ and $m >= v T\/4$). Let $n = v$ if $G$ is bipartite (with a fixed bipartition) and $n = 2 v$ otherwise, and $Delta = log_2 n - k$, which is nonnegative by Theorem 3(a). Then either $Delta = 0$, which is the case of equality described in Theorem 3(b), or
$ Delta >= 1 / (100 k^(2 + 2 ln 2)), quad "and" quad Delta >= 1/(100 k^2) quad "if" G "is" k"-regular". $
These bounds have content only for large $k$. Since $n$ is an integer, $Delta != 0$ already implies $n >= 2^k + 1$, that is, $Delta >= log_2 (1 + 2^(-k))$, and this exceeds $1\/(100 k^(2 + 2 ln 2))$ for $k <= 22$ and $1\/(100 k^2)$ for $k <= 14$. So the first bound says something new only for $k >= 23$ and the second only for $k >= 15$.

= Lean formalization

The Lean 4 development, built on Mathlib, checks Theorem 1(a) and (b) with all the lemmas of Section 3 that their proof uses; Theorem 3(a) for $ell$-fold covers and every $T$, with the versions for covers of Lemmas 6, 7, 10 and Proposition 11 and with Proposition 12 and Lemma 13 (Section 4); Corollary 2 with the attainment by the examples of Section 7; and Lemma 15. Of Section 8 only Lemma 15 is formalized. All headline theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.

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
  [Inequality (12) (proof of Proposition 5)], [`node_ineq`], [`Numeric.lean`],
  [Theorem 3(a), integral $T$], [`cover_exact`, `cover_general_exact`, `cover_exact'`, `cover_general_exact'`], [`CoverHeadline.lean`],
  [Lemmas 6, 7, 10, Proposition 11 and inequality (4) for covers, integral $T$], [`ten_iff_cov`, `nsplit_eq_cov`, `xT_le_one`, `card_W_true_cov`, `card_W_ne_cov`, `exists_good_col_cov`, `RT_le`, `RT_univ_ge`, `bipartite_cover_exact`], [`Cover.lean`],
  [Double cover of an $ell$-fold cover], [`isInducedCover_lift`], [`CoverHeadline.lean`],
  [Proposition 12, (5), (6), (7)], [`Phi_le`, `exists_good_col_charge`, `charge_le`, `Phi_decomp`], [`Fractional.lean`],
  [Inequalities (9)], [`gF_ge_four_thirds`, `gF_ge_sub_two`, `fF_ge_half`, `fF_ge_two_thirds`], [`Fractional.lean`],
  [Lemma 13, (8), (11)], [`lemma13`, `sum_xR`, `sum_xR_split`, `nPos_eq`, `even_count`, `even_vertex`, `odd_scalar`], [`Lemma13.lean`],
  [Theorem 3(a), every $T$], [`frac_exact`, `frac_general_exact` (from `bipartite_frac`)], [`FracHeadline.lean`, `Lemma13.lean`],
  [Theorems 1(a) and 3(a) (integral $T$) for 2-colourable simple graphs], [`bipartite_graph_exact`, `bipartite_graph_cover_exact`], [`Corollary2.lean`],
  [Corollary 2], [`cor2_general`, `cor2_bipartite`, `cor2_bipartite_max`, `cor2_general_max`], [`Corollary2.lean`],
  [Section 7: $Q_k$, $Q_k^+$ and their matchings], [`cube_isList`, `cube_card`, `cubePlus_isList`, `cubePlus_card`, `cube_colorable`, `Qp_not_colorable`], [`Hypercube.lean`, `Corollary2.lean`],
  [Lemma 15], [`lemma15_cube`, `lemma15_cubePlus`], [`Lemma15.lean`],
)

#show raw: set text(size: 8.8pt)
*Definitions.* `Basic.lean`: a bipartite graph with sides `α` and `β` (finite types) is a set of edges `E : Finset (α × β)`; its vertices are all elements of `α ⊕ β`, so $v$ = `Fintype.card α + Fintype.card β`, isolated vertices included. For `M : Fin t → Finset (α × β)`, `IsInducedPartition E M` says: every `M c` is a subset of `E`; two edges of `M c` that share an endpoint are equal; if `e, f ∈ M c` and `(e.1, f.2) ∈ E`, then `(e.1, f.2) ∈ M c` (inducedness); every edge of `E` lies in exactly one `M c`. `bit`, `K` and `xe` are the code, its number of ones and $x_e$. The statement of `headline_exact` is: for `E`, `M` with these four properties (spelled out as hypotheses), `0 < E.card` and `t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card`, we have `(t : ℝ) ≤ 2 * Real.logb 2 (Fintype.card α + Fintype.card β)`. The statement of `headline_general_exact` is: for a `SimpleGraph G` on a finite type `V` and `M : Fin t → Finset (Sym2 V)` such that every `M c` is a subset of `G.edgeFinset`, two edges of `M c` sharing a vertex are equal, an edge `s(u, w)` of `G` whose endpoints are both covered by `M c` lies in `M c`, and every edge lies in exactly one `M c`, if `0 < G.edgeFinset.card` and `t * Fintype.card V ≤ 4 * G.edgeFinset.card`, then `(t : ℝ) ≤ 2 * Real.logb 2 (2 * Fintype.card V)`. `Swap.lean` and `Exact.lean`: `hdeg F y` is the degree of `y` in a set of edges `F`, `W M F c y` the modified code of Lemma 7 (the code bit, exclusive-or the indicator that `y` is an endpoint of an edge of `F` in `M c`), `nCodes M U` the number $K(U)$ of distinct codes on `U`, `pp M y` the number $s_y^+$ and `R E M U` the number $R(U)$, with $F(U)$ = `restrict U E`. `Cover.lean`: `IsInducedCover E ℓ M` replaces "exactly one `M c`" by "exactly `ℓ` of the `M c`"; for integral $T$ with `r = T * ℓ`, `xT E T e` is $x_e = d_u + d_w - T$ (the code difference `xe M e` equals $ell x_e$) and `RT E T U` is $R(U)$ with $s_y = 2 d_y - T$. `Fractional.lean` and `Lemma13.lean`: $T$ is a real number with `(r : ℝ) = T * ℓ`; `tfl`, `alT`, `beT`, `kap`, `laT` are $t$, $alpha$, $beta$, $beta\/(1 + alpha)$, $lambda$; `IsPos`, `Recv`, `SymV` are positive edges, receivers and vertices of degree $(t+1)\/2$; `xR`, `pc`, `fF`, `gF`, `Cpot`, `Phi` are $x_e$, $p_y$, $f$, $g$, $C(U)$, $Phi(U)$; `nu`, `nPos`, `Sdev` are $nu$, $P$, $S$. The statements of `frac_exact` and `frac_general_exact` are those of `cover_exact'` and `cover_general_exact'` without the hypothesis `ℓ ∣ r`: the hypothesis `(r : ℝ) / ℓ * v ≤ 4 * m` gives `(r : ℝ) / ℓ ≤ 2 * Real.logb 2 w`. `Hypercube.lean`: `Cube k` is `Fin k → Bool`, `Q k` and `Qp k` are $Q_k$ and $Q_k^+$, `cubeM k i p` and `antiM k p` are $M_(i,p)$ and the antipodal matchings, and `IsInducedList G N` says that the sets `N c` are induced matchings of `G` partitioning its edges. `Corollary2.lean`: `rsNumbers V` (`bipRSNumbers V`) is the set of $t$ for which some (2-colourable) simple graph on the vertex type `V` is partitioned into $t$ induced matchings with `4 * (M c).card = Fintype.card V`.

*Differences from the text.* $R(U)$ is a real number and $log_2$ is `Real.logb 2`; Lemma 9(a) is stated in natural logarithms, for `Real.binEntropy` and for `Hn a b` $= cal(E)(a, b) ln 2$. Lemma 8 is proved for an arbitrary real function on all vertices. Case 2 of Proposition 11 is entered when some edge has $D_e <= 2$. Proposition 12 is proved for every set $U$, the empty set included. In Lemma 13 the charging of the vertices of degree at most $k - 1$ in the even case is a double count of the incidences between vertices and edges that are not positive (`even_count`), and the odd case uses $P = sum_y c_y p_y$ with $c_y = 1\/2$ for $d_y = k + 1$ and $c_y = 1$ otherwise (`nPos_eq`); the claim $(2\/3 - gamma) k alpha >= 1\/6$ is proved for real $k >= 1$ (`odd_scalar`). Corollary 2 is stated for the vertex type `Fin k → Bool` with $n = 2^k$; its bounds `cor2_general`, `cor2_bipartite` assume only that every matching has at least $n\/4$ edges. That $Q_k^+$ is not bipartite is deduced from Theorem 1(a) (a 2-colouring would give $2k + 2 <= 2k$) instead of an odd cycle. Lemma 15 for $Q_k^+$ is proved directly, without Lemma 14: the squares in two fixed directions partition the vertices, and the square argument applies to every graph containing $Q_k$, which gives the bound for $Q_k^+$; in the case of equality, if $M$ has an edge of $Q_k$ the fibre argument gives $M = M_(j,p)$, and otherwise the covered set contains no edge of $Q_k$, so the two covered vertices of every square are opposite, the covered set is closed under changing two coordinates and is a parity class, and $M$ is an antipodal matching.

The development also contains an earlier proof of the weaker bounds $t <= 2 log_2 v + 84$ and $t <= 2 log_2 (2 v) + 84$ (`headline`, `headline_general`, through `bipartite_bound` in `Bound.lean` and `level0`, `levelB` in `Induction.lean`). It uses edge weights, bands of codes, a split lemma for weighted edges (`exists_good_coord` in `Split.lean`, which uses inequality (12) as `node_ineq` and a covariance bound `cov_le`; formalized for partitions only, with real weights `P` on all edges) and an induction on vertex sets with the potential $N log_2 N\/4 + C N$ (`pot_induction`, with `pot_add`, `pot_nonneg`, `sum_pot_le`, in `Induction.lean` and `Numeric.lean`; formalized for an abstract family `Good` of pairs closed under restriction, with the cut given by a subset `S' ⊆ S`). Theorem 1 supersedes it, and it is not described here; it is also not the argument of Section 4.

*Scope.* Not formalized: Theorem 3(b) for every $ell$, including the equality cases of Theorem 1 and the uniqueness statement after Corollary 2 (only the examples with $ell = 1$ are formalized), Lemma 14, Corollary 16 (the reduction from fractional colourings to $ell$-fold covers) and the stability remark of Section 8 (which is not proved in this paper), Theorem 4 and the construction of Section 6, Proposition 5 apart from inequality (12), and the entropy remarks in Sections 3 and 4. The script `Check.py` uses only the standard library and runs in a few seconds. It verifies the hypercube examples for $k <= 8$, including $K_4$ and the Clebsch graph; builds $G_(q,d)$ for $(q, d) = (5,1), (6,1), (7,1), (9,2)$ from the definitions and checks edge by edge that it is a simple graph partitioned into induced matchings of the stated size, together with the formulas for $L_0$, $H_0 \/ L_0$, $L_1 \/ H_0$, $v$ and $r$; checks Lemma 6, inequality (12) and the split lemma of the earlier proof on hypercubes, double covers of the antipodal examples and $40$ random bipartite instances, and runs the earlier induction for the bound with constant $84$ as an algorithm on them; and evaluates the trade-off of Section 6 on a grid. Weights and the hypothesis of the split lemma use exact fractions and the entropy terms floating point with tolerance $10^(-9)$; the script is not part of any proof. It does not test the arguments of Sections 4 and 8.

= References

\[1\] J. Fox, H. Huang and B. Sudakov. #link("https://arxiv.org/abs/1512.07852")[_On graphs decomposable into induced matchings of linear sizes._] Bulletin of the London Mathematical Society 49(1), 2017, pp. 45–57; arXiv:1512.07852. Cited from the published version. \
\[2\] E. Fischer, E. Lehman, I. Newman, S. Raskhodnikova, R. Rubinfeld and A. Samorodnitsky. _Monotonicity testing over general poset domains._ STOC 2002, pp. 474–483. \
\[3\] T. M. Cover and J. A. Thomas. _Elements of Information Theory._ Second edition, Wiley, 2006. \
\[4\] I. Z. Ruzsa and E. Szemerédi. _Triple systems with no six points carrying three triangles._ Combinatorics (Keszthely, 1976), Colloquia Mathematica Societatis János Bolyai 18, 1978, pp. 939–945. \
\[5\] J. Kahn and J. Park. #link("https://arxiv.org/abs/1909.04283")[_The number of maximal independent sets in the Hamming cube._] arXiv:1909.04283, 2019.
