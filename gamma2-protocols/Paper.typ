#set document(title: "Leaves of γ₂ protocols: a weighted inequality, two-round protocols and a hard monotone game", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show table: set par(justify: false)
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 1): it => { counter(math.equation).update(0); it }
#set math.equation(supplement: none)
#set math.equation(numbering: n => { let h = counter(heading).get().first(); "(" + str(h) + "." + str(n) + ")" })

#let rk = math.op("rank")
#let supp = math.op("supp")
#let GL = $Gamma_2"L"$
#let GD = $Gamma_2"D"$
#let ip(a, b) = $lr(chevron.l #a, #b chevron.r)$

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Leaves of $gamma_2$ protocols: a weighted inequality, \ two-round protocols and a hard monotone game]

Daniel Berlin \
22 December 2026]

*Abstract.* We study the $gamma_2$ protocols of Dvořák, Loff and Sherif, a semidefinite relaxation of deterministic communication in which each leaf of a protocol tree carries a matrix of inner products instead of a rectangle. We prove that for any real weights $c_ell$ on the leaves, $gamma_2(sum_ell c_ell M_ell)^2 <= sum_ell c_ell^2$. For a Boolean function with sign matrix $S$ and $g = gamma_2(S)$ this gives $g^2 <= GL(f)$, and a two-round protocol (one multi-way message from Alice, one bit from Bob) gives $GL(f) <= 2(1 + ceil(g^2))$; so the leaf complexity is $gamma_2(S)^2$ up to a factor at most six, and the depth is $2 log g + O(1)$. Consequences: inner product on $n$ bits needs depth $n$ (and $n + 2$ suffices); equality has at most $20$ leaves; and $GL(f) <= 2(1 + rk S)$. For relations we prove the analogous two-sided bound in terms of a signed partition price $P$ (the least total $gamma_2$ norm of matrices that sum to the all-ones matrix and vanish where their label is illegal), with a two-round upper bound $2^b (1 + ceil(P^2))$ and, for relations whose legality depends on $x + y$ over $bb(F)_2^n$, the lower bound $P^2$, where $P$ becomes a minimum of total Walsh $ell_1$ norms. Using a dual functional on the Walsh basis we show that for a suitable (nonuniform) linear code with $m = Theta(d)$ coordinates over $bb(F)_2^2$, finding a coordinate where two codewords agree (each leaf certifying agreement in a coordinate of its own) needs $16 dot 9^(floor(d\/256))$ leaves; the same bound holds for the monotone Karchmer–Wigderson game of every monotone function separating the one-hot encodings, a game on $4m$ bits that needs depth $Omega(m)$ in this model, while the ordinary Karchmer–Wigderson game on the same inputs can be solved with $2 + ceil(log 4m)$ bits. The weighted inequality, the simplex and completion identities of the protocols, the dual-functional bound, the lower bounds for inner product and for the agreement game (conditionally on the code properties) and the Walsh norm of equality are formalized in Lean 4 with Mathlib;#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/gamma2-protocols")] existence of minima, the rank bound and the random code are not, among other steps (see Section 9).

= Results

Throughout, $X, Y$ are finite nonempty sets, logarithms are to base two unless written $ln$, $J$ is the all-ones matrix, and $gamma_2$ is the factorization norm used by Dvořák, Loff and Sherif \[1, Definition 4.1\]:
$ gamma_2(A) = min { r(U) r(V) : A = U V^T }, $
where $r(U)$ is the largest Euclidean norm of a row of $U$. Equivalently $gamma_2(A)$ is the least $max_x norm(u_x) max_y norm(v_y)$ over vectors with $A(x, y) = ip(u_x, v_y)$. The model is stated in full in Section 3; briefly, a _$gamma_2$ protocol_ is a binary protocol tree whose nodes carry vectors $alpha_v (x), beta_v (y)$, all root vectors equal to one unit vector, where at an Alice node $alpha_v (x)$ is split into two orthogonal summands for each $x$ and $beta_v$ is copied (symmetrically at Bob's nodes); the leaf matrix is $M_ell (x, y) = ip(alpha_ell (x), beta_ell (y))$ and must vanish where the leaf's output is illegal. $GL(f)$ and $GD(f)$ are the least number of leaves and the least depth.

*Theorem 1 (weighted leaves).* For every $gamma_2$ protocol and all real weights $c_ell$ on its leaves,
$ gamma_2 (sum_ell c_ell M_ell)^2 <= sum_ell c_ell^2. $

*Theorem 2 (Boolean functions).* Let $f : X times Y -> {0, 1}$, let $S(x, y) = (-1)^(f(x, y))$ and $g = gamma_2(S)$. Then
$ g^2 <= GL(f) <= 2(1 + ceil(g^2)), quad 2 log g <= GD(f) <= 1 + ceil(log(1 + ceil(g^2))). $
The upper bounds are achieved by two-round protocols: Alice sends one of $h = 1 + ceil(g^2)$ messages (one multi-way node, realized by a binary subtree with $h$ leaves) and Bob answers with one bit, which is the output.

Since $g >= 1$, Theorem 2 gives $g^2 <= GL(f) <= 6 g^2$ and $2 log g <= GD(f) <= 2 log g + 4$.

*Corollary 1.* (a) _Inner product._ For $"IP"_n (x, y) = x dot y mod 2$ on $n$ bits, $GL("IP"_n) >= 2^n$ and $n <= GD("IP"_n) <= n + 2$.
(b) _Equality._ For equality on $n$-bit strings, $GL <= 20$ and $GD <= 5$ for every $n$. For equality on $[D]$ and every $h >= 10$ the construction of Theorem 2 gives a protocol in which Alice sends one of $h$ messages and Bob one bit.
(c) _Rank._ $GL(f) <= 2(1 + rk S)$ and $GD(f) <= 1 + ceil(log(1 + rk S))$, where $rk$ is the real rank.

Part (a) improves the bound $GD("IP"_n) >= n\/2 - 1$ of \[1, Corollary 4.6\] to $n$. Part (b) has the shape of the equality protocol of \[1, Theorem 4.8\] (STACS version \[1, Theorem 5\]), which uses $ell >= 11$ messages.

For relations, let $Z$ be a set of $q$ outputs encoded injectively by strings of length $b >= 1$, and let $f subset.eq X times Y times Z$ be total (every pair has a legal output). Define the _signed partition price_
$ P(f) = min { sum_(z in Z) gamma_2(B_z) : sum_z B_z = J, med B_z (x, y) = 0 "whenever" (x, y, z) in.not f }, $ <price>
over real matrices with no sign condition. The minimum exists (Section 6) and $P(f) >= gamma_2(J) = 1$.

*Theorem 3 (relations).* (a) $P^2\/q <= GL(f) <= 2^b (1 + ceil(P^2))$ and $GD(f) <= b + ceil(log(1 + ceil(P^2)))$; the upper bounds are achieved by two-round protocols (Alice one of $1 + ceil(P^2)$ messages, Bob the $b$ output bits).
(b) Suppose $X = Y = bb(F)_2^n$ and legality depends only on $x + y$: $(x, y, z) in f$ iff $x + y in E_z$. Then
$ P(f) = min { sum_z A(W_z) : W_z : bb(F)_2^n -> bb(R), med supp W_z subset.eq E_z, med sum_z W_z = 1 }, $
where $A(W) = sum_u abs(hat(W)(u))$ is the Walsh $ell_1$ norm, and $GL(f) >= P(f)^2$. The lower bound holds for every protocol each of whose leaves vanishes off ${(x, y) : x + y in E_z}$ for some $z$, whatever the leaf outputs.

*Theorem 4 (a hard monotone game).* For every $d >= 256$ put $m = 2^(ceil(log 64 d))$ (so $64 d <= m < 128 d$) and $t = floor(d\/256)$. There are linear maps $A_1, dots, A_m : bb(F)_2^d -> bb(F)_2^2$ such that the code $c(x) = (A_1 x, dots, A_m x)$ is injective and any two codewords agree in some coordinate, and:
(a) every $gamma_2$ protocol on $bb(F)_2^d times bb(F)_2^d$ in which every leaf $ell$ vanishes off the pairs agreeing in a coordinate $i(ell)$, which may depend on the leaf, has at least $16 dot 9^t$ leaves and depth at least $4 + 2 t log 3$. In particular this holds for the relation "output an $i$ with $A_i x = A_i y$" and for "output $i$ and the common symbol".
(b) Let $p_x in {0, 1}^(4m)$ be the one-hot encoding, $p_x (i, s) = 1$ iff $A_i x = s$, and $q_y = bold(1) - p_y$. Monotone $G : {0,1}^(4m) -> {0,1}$ with $G(p_x) = 1$ and $G(q_y) = 0$ for all $x, y$ exist, and for each of them the monotone Karchmer–Wigderson game (Alice holds $u in G^(-1)(1)$, Bob $w in G^(-1)(0)$, output $k$ with $u_k = 1$, $w_k = 0$) needs $16 dot 9^t$ leaves and depth $4 + 2 t log 3 = Omega(m)$.
(c) The ordinary Karchmer–Wigderson game on the same inputs $(p_x, q_y)$ (output any $k$ with $u_k != w_k$) can be solved with $2 + ceil(log 4m)$ bits by an ordinary deterministic protocol, hence also by a $gamma_2$ protocol of that depth.

For comparison, Dvořák, Loff and Sherif show that every (ordinary) Karchmer–Wigderson relation of a function on $n$ bits has a $gamma_2$ protocol of depth $O(log n)$, by binary search with their equality protocol \[1, Section 1, the paragraph on $gamma_2$ communication; STACS version, the remark after Theorem 5\]. Theorem 4 shows that the monotone games do not share this property: here $n = 4m$ and the depth is $Omega(n)$.

= Scope

_Ordinary communication._ For ordinary deterministic protocols (scalar vectors in ${0, 1}$) the leaves are disjoint rectangles and $gamma_2(S)^2 <= rk S <=$ the number of leaves is known (Section 8). Theorems 1 to 3 concern the larger class of $gamma_2$ protocols, whose leaf matrices need not have rank one. They say nothing about the log-rank conjecture or about ordinary communication; in particular Corollary 1(c) is not a bound on ordinary protocols.

_The code of Theorem 4 is not explicit._ It is obtained by a union bound (Lemma 9) for each $d$; we give no efficient construction. The constants ($t = floor(d\/256)$, $m < 128 d$) are crude.

_Relations._ The general lower bound of Theorem 3 loses a factor $q$; for sum-dependent relations it does not. The upper bound of Theorem 3 is weaker than Theorem 2 for Boolean functions, since there $P <= 1 + g$ only.

_Monotone games._ Theorem 4(b) is a lower bound in the $gamma_2$ model for one family of monotone games; it gives no circuit lower bound for an explicit function.

= The model and preliminaries

== The norm $gamma_2$

*Lemma 1.* (a) The minimum defining $gamma_2(A)$ is attained, and $gamma_2(A) = 0$ only for $A = 0$. (b) $abs(A(x, y)) <= gamma_2(A)$, and $gamma_2(J) = 1$, $gamma_2(I) <= 1$. (c) $gamma_2(c A) = abs(c) gamma_2(A)$ and $gamma_2(A + B) <= gamma_2(A) + gamma_2(B)$; $gamma_2$ is continuous. (d) For $A != 0$ and any $lambda > 0$ there is a factorization with left row norms at most $sqrt(lambda)$ and right row norms at most $gamma_2(A)\/sqrt(lambda)$.

_Proof._ (b) Cauchy–Schwarz gives $abs(ip(u_x, v_y)) <= norm(u_x) norm(v_y)$; $J$ factors through the scalar $1$ and $I$ through coordinate vectors. (d) Rescale $u$ by $s$ and $v$ by $s^(-1)$. (a) Projecting every $u_x$ orthogonally onto the span of the $v_y$, and then every $v_y$ onto the span of the new $u_x$, changes no inner product and increases no norm, so it suffices to consider vectors in a fixed space $bb(R)^(abs(Y))$. By rescaling (as in the proof of (d), which uses no minimum) we may restrict to factorizations whose row norms are all at most $sqrt(c_0)$, where $c_0$ is the cost of one factorization (rows of $A$ against coordinate vectors). This set is compact and the cost is continuous, so the minimum is attained; if it is $0$ then all entries vanish by (b). (c) Homogeneity is clear. Concatenating balanced optimal factorizations of $A$ and $B$ (row norms $sqrt(gamma_2(A))$ and $sqrt(gamma_2(B))$, by (d)) factors $A + B$ with all squared row norms at most $gamma_2(A) + gamma_2(B)$. A norm on a finite-dimensional space is continuous. $square$

== The model

*Definition 1* (\[1, Section 4.1\])*.* A _protocol tree_ is a finite rooted tree in which every internal node has two children, labelled $0$ and $1$, and is owned by Alice or by Bob. A _$gamma_2$ protocol_ on $X times Y$ assigns to every node $v$ vectors $alpha_v (x), beta_v (y) in bb(R)^D$ ($x in X$, $y in Y$; the dimension $D$ is arbitrary and free) such that:
- (R) $alpha_"root" (x) = beta_"root" (y) = e$ for all $x, y$, for one unit vector $e$;
- (A) at an Alice node $v$ with children $v 0, v 1$: for every $x$, $alpha_v (x) = alpha_(v 0)(x) + alpha_(v 1)(x)$ with $ip(alpha_(v 0)(x), alpha_(v 1)(x)) = 0$, and $beta_(v 0)(y) = beta_(v 1)(y) = beta_v (y)$ for every $y$;
- (B) at a Bob node the same with the roles of the players exchanged.
The matrix of a node is $M_v (x, y) = ip(alpha_v (x), beta_v (y))$. Let $f subset.eq X times Y times Z$ with $Z subset.eq {0, 1}^b$. The protocol _computes_ $f$ if every leaf has depth at least $b$ and $M_ell (x, y) = 0$ whenever $(x, y, z_ell) in.not f$, where $z_ell$ is the string of the last $b$ edges on the path to $ell$. A Boolean function is the relation ${(x, y, f(x, y))}$ with $b = 1$. $GL(f)$ and $GD(f)$ denote the least number of leaves and the least depth of a protocol computing $f$ (written $Gamma_2 L^"cc"$ and $Gamma_2 D^"cc"$ in \[1\]).

Dvořák, Loff and Sherif state (R), (A), (B) as equalities between inner products and squared norms of these vectors \[1, Section 4.1\]; expanding the squared norm of $alpha_v (x) - alpha_(v 0)(x) - alpha_(v 1)(x)$ shows that they are equivalent to the form above. With scalar vectors in ${0, 1}$, Definition 1 is exactly a deterministic protocol; hence $GL$ and $GD$ are at most the ordinary leaf number and depth, and they are finite for total relations. Since a binary tree of depth $D$ has at most $2^D$ leaves, $GD >= log GL$.

_Multi-way messages._ As in \[1, Section 4.3\], a node may have $h >= 2$ children $v_1, dots, v_h$ with $alpha_v (x) = sum_j alpha_(v_j)(x)$, the summands pairwise orthogonal for each $x$, and $beta$ copied. Reference \[1\] does not fix a depth convention for such nodes; we binarize them by Lemma 2.

*Lemma 2.* A multi-way node with $h$ children can be replaced by a binary subtree with $h$ leaves and depth $ceil(log h)$.

_Proof._ Split the list of children into consecutive parts of sizes $ceil(h\/2)$ and $floor(h\/2)$, give each internal node the sum of the vectors of its part, and recurse. Sums over disjoint parts of an orthogonal family are orthogonal and add up to the parent's vector; the other player copies. The depth satisfies $1 + ceil(log ceil(h\/2)) = ceil(log h)$. $square$

== Conservation and energy

*Lemma 3.* For every node $v$ with children $v 0, v 1$, $M_v = M_(v 0) + M_(v 1)$; hence $sum_ell M_ell = J$. Every node vector has norm at most one, so $gamma_2(M_v) <= 1$.

_Proof._ At an Alice node $ip(alpha_v (x), beta_v (y)) = ip(alpha_(v 0)(x), beta_(v 0)(y)) + ip(alpha_(v 1)(x), beta_(v 1)(y))$ since $beta$ is copied; expand from the root, where $M = J$. By Pythagoras and copying, norms do not increase along a path, and the node vectors themselves factor $M_v$. $square$

*Lemma 4 (energy identity).* For all weights $mu : X -> bb(R)$ and $nu : Y -> bb(R)$,
$ sum_ell (sum_x mu_x norm(alpha_ell (x))^2) (sum_y nu_y norm(beta_ell (y))^2) = (sum_x mu_x) (sum_y nu_y). $ <energy>

_Proof._ Let $D_v$ be the product at node $v$. At an Alice node the first factor splits additively by Pythagoras and the second is copied, so $D_(v 0) + D_(v 1) = D_v$; symmetrically at Bob's nodes. At the root the product is $(sum mu)(sum nu)$. $square$

== Walsh analysis

On $G = bb(F)_2^n$, $N = 2^n$, write $chi_u (x) = (-1)^(u dot x)$, $hat(H)(u) = N^(-1) sum_x H(x) chi_u (x)$ and $A(H) = sum_u abs(hat(H)(u))$. The characters are orthogonal ($sum_x chi_u (x) = N [u = 0]$), which gives inversion $H = sum_u hat(H)(u) chi_u$ and Parseval $sum_u hat(H)(u)^2 = N^(-1) sum_x H(x)^2$. The _sum-diagonal average_ of a matrix $M$ on $G times G$ is
$ P_M (z) = N^(-1) sum_x M(x, x + z). $

*Lemma 5.* (a) If $M(x, y) = ip(a(x), b(y))$, then $hat(P_M)(u) = ip(hat(a)(u), hat(b)(u))$ (coordinatewise transforms) and
$ A(P_M)^2 <= (N^(-1) sum_x norm(a(x))^2)(N^(-1) sum_y norm(b(y))^2); $ <proj>
in particular $A(P_M) <= gamma_2(M)$. (b) For $M(x, y) = H(x + y)$ we have $P_M = H$ and $gamma_2(M) = A(H)$.

_Proof._ (a) Substituting $y = x + z$ and $chi_u (z) = chi_u (x) chi_u (y)$,
$hat(P_M)(u) = N^(-2) sum_(x, y) ip(a(x), b(y)) chi_u (x) chi_u (y) = ip(hat(a)(u), hat(b)(u))$. By Cauchy–Schwarz over the pairs (frequency, coordinate) and Parseval, $(sum_u abs(ip(hat(a)(u), hat(b)(u))))^2 <= (sum_u norm(hat(a)(u))^2)(sum_u norm(hat(b)(u))^2)$, which is #ref(<proj>). (b) $P_M = H$ is immediate. The vectors with coordinates $sqrt(abs(hat(H)(u))) chi_u (x)$ and $"sgn"(hat(H)(u)) sqrt(abs(hat(H)(u))) chi_u (y)$ factor $M$ by inversion, and all their squared norms equal $A(H)$; so $gamma_2(M) <= A(H) = A(P_M) <= gamma_2(M)$. $square$

The identity $gamma_2(H(x + y)) = A(H)$ is well known (compare the treatment of diagonal Fourier coefficients in \[4, Section 4.3\]); we include the proof because #ref(<proj>) itself is used below.

= The weighted inequality

_Proof of Theorem 1._ For a node $v$ let $T_v = sum_(ell "below" v) c_ell M_ell$ and $s_v = sum_(ell "below" v) c_ell^2$ (for a leaf, the leaf itself). We construct by induction from the leaves a factorization $T_v (x, y) = ip(U_v (x), V_v (y))$ with
$ norm(U_v (x))^2 <= norm(alpha_v (x))^2, quad norm(V_v (y))^2 <= s_v norm(beta_v (y))^2. $ <induct>
At a leaf take $U = alpha_ell$, $V = c_ell beta_ell$. At an Alice node take direct sums $U_v = U_(v 0) plus.o U_(v 1)$, $V_v = V_(v 0) plus.o V_(v 1)$: the left squared norms add to at most $norm(alpha_(v 0)(x))^2 + norm(alpha_(v 1)(x))^2 = norm(alpha_v (x))^2$, and since $beta$ is copied the right ones add to at most $(s_(v 0) + s_(v 1)) norm(beta_v (y))^2$. At a Bob node, if $s_v = 0$ all weights below $v$ vanish and $T_v = 0$; otherwise, for each child $u$ with $s_u > 0$ multiply $U_u$ by $sqrt(s_u\/s_v)$ and $V_u$ by $sqrt(s_v\/s_u)$, drop the children with $s_u = 0$ (their $T_u$ vanish), and take direct sums. The products are unchanged; since $alpha$ is copied the left squared norm is at most $sum_u (s_u\/s_v) norm(alpha_v (x))^2 <= norm(alpha_v (x))^2$, and the right one is at most $s_v sum_u norm(beta_u (y))^2 = s_v norm(beta_v (y))^2$ by Pythagoras. At the root, where all vectors equal the unit vector $e$, #ref(<induct>) gives $gamma_2(T_"root")^2 <= max_x norm(U(x))^2 max_y norm(V(y))^2 <= sum_ell c_ell^2$. $square$

The factorization certifies a bound on the norm; it is not itself a protocol. With one weight equal to $1$ and the others $0$, Theorem 1 gives $gamma_2(M_ell) <= 1$ again.

_Proof of the lower bounds of Theorem 2._ Take $c_ell = (-1)^(z_ell)$, where $z_ell$ is the output bit of leaf $ell$. At a pair $(x, y)$ the only nonzero $M_ell (x, y)$ are those with $z_ell = f(x, y)$, and by Lemma 3 they sum to one; so $sum_ell c_ell M_ell = S$. Theorem 1 gives $g^2 <= sum_ell c_ell^2 = $ the number of leaves, and $GD >= log GL >= 2 log g$. $square$

*Lemma 6.* The sign matrix $H(x, y) = (-1)^(x dot y)$ of $"IP"_n$ has $gamma_2(H) = 2^(n\/2)$.

_Proof._ The rows of $H$ against coordinate vectors give $gamma_2 <= sqrt(N)$. Conversely let $H = U V^T$ with row norms at most $a$ and $b$ and put $w_y = sum_x H(x, y) u_x$. Then $N^2 = sum_(x, y) H(x, y)^2 = sum_y ip(w_y, v_y) <= (sum_y norm(w_y)^2)^(1\/2) (N b^2)^(1\/2)$, and $sum_y norm(w_y)^2 = N sum_x norm(u_x)^2 <= N^2 a^2$ by orthogonality of the rows of $H$. Hence $N^4 <= N^3 a^2 b^2$, that is $a b >= sqrt(N)$. $square$

= Two-round protocols

*Lemma 7 (simplex).* For $h >= 2$ let $rho_j = sqrt(h\/(h - 1)) (e_j - bold(1)\/h) in bb(R)^h$, $j = 1, dots, h$. Then $sum_j rho_j = 0$, $norm(rho_j) = 1$ and $ip(rho_j, rho_l) = -1\/(h - 1)$ for $j != l$.

_Proof._ $ip(e_j - bold(1)\/h, e_l - bold(1)\/h) = [j = l] - 1\/h$; multiply by $h\/(h - 1)$. $square$

_Proof of the upper bounds of Theorem 2._ By Lemma 1(d) there are vectors with $S(x, y) = ip(U_x, V_y)$ and all norms at most $sqrt(g)$. Divide by $sqrt(g)$ and pad each side in its own new direction to obtain unit vectors $u_x, v_y$ with $ip(u_x, v_y) = S(x, y)\/g$. Let $h = 1 + ceil(g^2)$ (any integer $h$ with $h - 1 >= g^2$ works) and $lambda = g\/sqrt(h - 1) <= 1$. Work in the orthogonal sum of two unit directions $e, e'$ and the tensor space $bb(R)^h times.o bb(R)^k$, where inner products of tensors multiply. All root vectors are $e$. Alice splits $e$ into
$ a_j (x) = (e + sqrt(h - 1) med rho_j times.o u_x)\/h, quad j = 1, dots, h. $
These sum to $e$ (Lemma 7), and for $j != l$, $ip(a_j (x), a_l (x)) = (1 + (h - 1) dot (-1\/(h - 1)) dot 1)\/h^2 = 0$. Bob, who holds $e$ at the child $j$, splits it into
$ b_(j, c)(y) = 1/2 (e + (-1)^c [lambda rho_j times.o v_y + sqrt(1 - lambda^2) e']), quad c = 0, 1. $
The bracket is a unit vector orthogonal to $e$, so the two vectors are orthogonal and sum to $e$; Alice copies $a_j$. The leaf $(j, c)$ outputs $c$ and its entry is
$ ip(a_j (x), b_(j, c)(y)) = (1 + (-1)^c sqrt(h - 1) lambda ip(u_x, v_y))\/(2h) = (1 + (-1)^c S(x, y))\/(2h) = [f(x, y) = c]\/h. $
Thus the protocol computes $f$. Refining Alice's $h$-way message by Lemma 2 gives a binary tree with $2h$ leaves and depth $1 + ceil(log h)$. $square$

_Proof of Corollary 1._ (a) By Lemma 6, $g^2 = 2^n$; and $1 + ceil(log(1 + 2^n)) = n + 2$. (b) On $n$-bit strings $S(x, y) = F(x + y)$ with $F(z) = 1 - 2[z = 0]$, whose Walsh coefficients are $1 - 2\/N$ at $0$ and $-2\/N$ elsewhere; so $g = A(F) = 3 - 4\/N < 3$ by Lemma 5(b), $ceil(g^2) <= 9$, $GL <= 20$ and $GD <= 1 + ceil(log 10) = 5$. On $[D]$, $S = J - 2 I$ has $g <= 3$ by Lemma 1, so every $h >= 10$ satisfies $h - 1 >= g^2$. (c) For sign matrices $gamma_2(S)^2 <= rk S$ (Linial, Mendelson, Schechtman and Shraibman \[2\]; see \[4, Theorem 2.8\]); since $rk S$ is an integer, $ceil(g^2) <= rk S$. $square$

= Relations

_Existence of the minimum in #ref(<price>)._ Choosing one legal output at each pair gives feasible indicator matrices. On the set of feasible families of cost at most a given $c$, every entry is bounded by $c$ (Lemma 1(b)); the constraints are closed and the cost is continuous (Lemma 1(c)), so the minimum is attained. By the triangle inequality $P >= gamma_2(J) = 1$.

_Proof of the lower bound in Theorem 3(a)._ Group the leaves by their output, let $B_z$ be the sum of the matrices of the $L_z$ leaves with output $z$ (zero if there are none; leaves whose string encodes no output have zero matrices). By Lemma 3 the $B_z$ sum to $J$, and they vanish where $z$ is illegal. Theorem 1 with the indicator weights of the group gives $gamma_2(B_z) <= sqrt(L_z)$. Hence $P <= sum_z sqrt(L_z) <= sqrt(q L)$. $square$

*Lemma 8 (completion).* Let $p$ be a probability vector on a finite set $Lambda$, let $v_lambda$ ($lambda in Lambda$) be pairwise orthogonal vectors with $norm(v_lambda)^2 <= P^2 p_lambda$, let $V = sum_lambda v_lambda$, $v'_lambda = v_lambda - p_lambda V$, let $H$ be the Gram matrix of the $v'_lambda$ and $C = "diag"(p) - p p^T$. Then for every real vector $d$,
$ d^T H d <= P^2 d^T C d. $ <quad>
Consequently, if $h - 1 >= P^2$, the matrix $C - H\/(h - 1)$ is positive semidefinite, and vectors $z_lambda$ with this Gram matrix satisfy $sum_lambda z_lambda = 0$.

_Proof._ With $overline(d) = sum_lambda p_lambda d_lambda$, $sum_lambda d_lambda v'_lambda = sum_lambda (d_lambda - overline(d)) v_lambda$, whose squared norm is $sum_lambda (d_lambda - overline(d))^2 norm(v_lambda)^2 <= P^2 sum_lambda p_lambda (d_lambda - overline(d))^2 = P^2 d^T C d$. In particular $d^T C d >= 0$, and $d^T H d \/(h - 1) <= d^T C d$. Finally $norm(sum z_lambda)^2 = bold(1)^T C bold(1) - bold(1)^T H bold(1)\/(h - 1) = 0$, since $C bold(1) = 0$ and $sum_lambda v'_lambda = 0$. $square$

_Proof of the upper bounds in Theorem 3(a)._ Take an optimal family $(B_z)$ in #ref(<price>), extend it by zero matrices to all $2^b$ strings, put $p_z = gamma_2(B_z)\/P$ and $h = 1 + ceil(P^2)$. For $p_z > 0$, Lemma 1(d) gives a factorization of $B_z$, in a private block, with left norms at most $sqrt(p_z)$ and right norms at most $P sqrt(p_z)$. Concatenate the left factors and pad to a unit vector $u_x$ in a further direction (possible since $sum p_z = 1$), and let $v_z (y)$ be the right factor of $B_z$ in its block. Then $ip(u_x, v_z (y)) = B_z (x, y)$ and $ip(u_x, V(y)) = 1$ for $V = sum_z v_z$. For each $y$ let $v'_z (y)$, $H_y$, $C$ be as in Lemma 8, and let $z_z (y)$ be vectors in a separate space of dimension $2^b$ with Gram matrix $C - H_y\/(h - 1)$ (a square root of this positive semidefinite matrix). Alice splits $e$ exactly as in Section 5. At the child $j$, Bob splits $e$ into
$ b_(j, z)(y) = p_z e + (rho_j times.o v'_z (y))\/sqrt(h - 1) + z_z (y), quad z in {0, 1}^b. $
These sum to $e$, and their Gram matrix is $p p^T + H_y\/(h - 1) + C - H_y\/(h - 1) = "diag"(p)$: one orthogonal decomposition into $2^b$ parts, which Bob sends as $b$ bits by grouping the strings by prefixes (Lemma 2). Alice copies. The leaf entry is
$ ip(a_j (x), b_(j, z)(y)) = (p_z + ip(u_x, v'_z (y)))\/h = (p_z + B_z (x, y) - p_z)\/h = B_z (x, y)\/h, $
which vanishes where $z$ is illegal. The tree has $h 2^b$ leaves and depth at most $ceil(log h) + b$. $square$

_Proof of Theorem 3(b)._ If $(B_z)$ is feasible, then $W_z = P_(B_z)$ vanishes off $E_z$ (every term $B_z (x, x + w)$ with $w in.not E_z$ vanishes), the $W_z$ sum to $P_J = 1$, and $A(W_z) <= gamma_2(B_z)$ by Lemma 5(a). Conversely feasible tables give $B_z (x, y) = W_z (x + y)$ with $gamma_2(B_z) = A(W_z)$ by Lemma 5(b). This proves the formula for $P$. For a protocol with leaves $ell$, let $W_ell = P_(M_ell)$; each vanishes off the set $E_z$ of a label $z$ attached to $ell$, and $sum_ell W_ell = 1$ by Lemma 3. Grouping the $W_ell$ by label gives a feasible family, so by the triangle inequality for $A$, then Cauchy–Schwarz, #ref(<proj>) and #ref(<energy>) with uniform weights,
$ P <= sum_ell A(W_ell) <= sqrt(L) (sum_ell A(W_ell)^2)^(1\/2) <= sqrt(L) (sum_ell (N^(-1) sum_x norm(alpha_ell (x))^2)(N^(-1) sum_y norm(beta_ell (y))^2))^(1\/2) = sqrt(L). quad square $

= A hard monotone game

== The code

A _description_ of $a in bb(F)_2^d$ is a list $(c_1, dots, c_m)$, $c_i in bb(F)_2^2$, with $a = sum_i A_i^T c_i$; its _weight_ is the number of nonzero $c_i$. The _stack condition through $K$ blocks_ says that no nonzero list of weight at most $K$ describes $0$, that is, the $2k times d$ matrix stacking any $k <= K$ distinct $A_i$ has full row rank.

*Lemma 9.* For every $d >= 256$, with $m$ and $t$ as in Theorem 4 and $K = 2t + 2$, there are $A_1, dots, A_m$ such that (S) the stack condition holds through $K$ blocks, (I) $x |-> c(x)$ is injective, and (T) for every $z in bb(F)_2^d$ some $i$ has $A_i z = 0$.

_Proof._ Choose all entries independently and uniformly. (S) For a fixed nonzero list with $c_i != 0$, the vector $A_i^T c_i$ is a nonzero combination of the two independent uniform rows of $A_i$, hence uniform and independent of the other terms; the sum is $0$ with probability $2^(-d)$. There are $binom(m, j) 3^j$ lists of weight $j$; with $a = 2^(-15)$, $sum_(j = 1)^K binom(m, j) 3^j <= a^(-K) (1 + 3 a)^m <= 2^(15 K) e^(3 a m)$. Since $K <= d\/128 + 2 <= d\/64$ and $3 a m < 384 d\/2^(15) = 3 d\/256$, and $e^(3d\/256) <= 2^(3 d\/128)$ (as $ln 2 >= 1\/2$), the failure probability is at most $2^(-d + 15 d\/64 + 3 d\/128) = 2^(-95 d\/128)$. (I) A fixed $z != 0$ has $A_i z$ uniform in $bb(F)_2^2$, independently over $i$, so it lies in all kernels with probability $4^(-m)$; the union over $z$ costs at most $2^(d - 2m)$. (T) A fixed $z != 0$ avoids all kernels with probability $(3\/4)^m$; the union costs at most $2^d (3\/4)^m <= 2^(d - 0.41 dot 64 d) < 2^(-25 d)$. The three bounds sum to less than one. $square$

Since $A_i x = A_i y$ if and only if $x + y in E_i = ker A_i$, (T) says that any two codewords agree in some coordinate.

== The dual functional

Assume (S) through $2t + 2$ blocks. Two descriptions of weight at most $t + 1$ of the same vector differ by a list of weight at most $2t + 2$ describing $0$, so they are equal: _descriptions of weight at most $t + 1$ are unique_. Define the linear functional $cal(F)$ on functions $bb(F)_2^d -> bb(R)$ by its values on characters,
$ cal(F)(chi_a) = cases((-1\/3)^j quad & "if" a "has a description of weight" j <= t, 0 & "otherwise,") $
so that $cal(F)(T) = sum_a hat(T)(a) cal(F)(chi_a)$ and $cal(F)(1) = 1$ (zero has the empty description and no other short one).

*Lemma 10.* For every table $T$ and every $i$,
$ abs(cal(F)(T dot 1_(E_i))) <= 1/4 dot 3^(-t) A(T). $ <functional>

_Proof._ By character cancellation on $bb(F)_2^2$, $1_(E_i)(z) = 1/4 sum_(c in bb(F)_2^2) chi_(A_i^T c)(z)$, so $chi_a 1_(E_i)$ is the average of the four characters $chi_(a + A_i^T c)$. If none of the four frequencies has a description of weight at most $t$, the value is $0$. Otherwise take such a description of one of them and remove its block $i$, leaving $j <= t$ nonzero blocks. Changing block $i$ through all of $bb(F)_2^2$ gives a description of each of the four frequencies, of weight $j$ (block $i$ zero) or $j + 1$; by uniqueness through weight $t + 1$ these are their only descriptions of weight at most $t + 1$. If $j < t$ the average is $(-1\/3)^j (1 + 3 dot (-1\/3))\/4 = 0$. If $j = t$ only the frequency with block $i$ zero contributes, and the value is $(-1\/3)^t\/4$. Expanding $T$ in characters proves #ref(<functional>). $square$

The same functional (with general block weights) appears in the companion paper \[6\].

== Proof of Theorem 4

Fix the maps of Lemma 9. (a) Let a protocol have $L$ leaves, each vanishing off the pairs agreeing in a coordinate $i(ell)$, that is off ${x + y in E_(i(ell))}$. As in the proof of Theorem 3(b), $W_ell = P_(M_ell)$ satisfies $W_ell = W_ell 1_(E_(i(ell)))$, $sum_ell W_ell = 1$ and $sum_ell A(W_ell) <= sqrt(L)$. By Lemma 10,
$ 1 = cal(F)(1) = sum_ell cal(F)(W_ell 1_(E_(i(ell)))) <= 1/4 dot 3^(-t) sum_ell A(W_ell) <= 1/4 dot 3^(-t) sqrt(L), $
so $L >= 16 dot 9^t$ and the depth is at least $log L >= 4 + 2 t log 3$. A leaf with output $i$, or with output $(i, s)$, of a protocol for the two relations vanishes off the agreement set of $i$. Since $t >= d\/256 - 1 > m\/2^(15) - 1$, the depth is $Omega(m)$.

(b) By (T), for all $x, y$ there is $(i, s)$ with $p_x (i, s) = 1$ and $q_y (i, s) = 0$, so no $p_x$ lies coordinatewise below any $q_y$, and the indicator of the upward closure of ${p_x}$ is a monotone separator. Let $G$ be any monotone separator. The words $p_x$ are distinct by (I), and restricting a protocol for the monotone game of $G$ to the inputs $p_x in G^(-1)(1)$, $q_y in G^(-1)(0)$ preserves (R), (A), (B), since each constraint involves one input of the speaker. On these inputs a legal output $(i, s)$ means $A_i x = s = A_i y$, so every leaf vanishes off the agreement set of its index, and (a) applies.

(c) Alice sends $A_1 x$ (two bits). Bob chooses, by a fixed rule, a symbol $s in.not {A_1 x, A_1 y}$ (at least two remain) and sends the coordinate $(1, s)$ in $ceil(log 4m)$ bits as the output. This solves the game with $2 + ceil(log 4m)$ bits: $u_(1, s) = p_x (1, s) = 0$ and $w_(1, s) = q_y (1, s) = 1$. $square$

The functional detects that every leaf must certify agreement through a coordinate of its own; the ordinary game is easy because it may also exhibit a coordinate where the two one-hot words are both zero, which never certifies agreement.

= Related work

The norm $gamma_2$ was introduced to communication complexity by Linial, Mendelson, Schechtman and Shraibman \[2\], and Linial and Shraibman \[3\] showed that factorization norms, $gamma_2$ among them, lower-bound randomized and quantum communication. For sign matrices $rk(S) >= gamma_2(S)^2$ (see the survey of Lee and Shraibman \[4, Theorem 2.8\]); since an ordinary deterministic protocol with $L$ leaves writes $S$ as a sum of $L$ signed rectangles, $gamma_2(S)^2 <= rk S <= L$ is known for ordinary protocols. Dvořák, Loff and Sherif \[1\] introduced $gamma_2$ protocols as a semidefinite relaxation of deterministic protocols; they proved $GL(f) >= gamma_2(M_f)$ for the bit matrix $M_f$ \[1, Theorem 4.3; STACS Theorem 4\], a discrepancy lower bound, $GD("IP"_n) >= n\/2 - 1$ \[1, Corollary 4.6\], a two-round equality protocol \[1, Theorem 4.8; STACS Theorem 5\], and depth $O(log n)$ for every Karchmer–Wigderson relation. Karchmer and Wigderson \[5\] related circuit depth to these communication games and monotone depth to their monotone versions.

For $gamma_2$ protocols, whose leaf matrices are not of rank one, we did not find in the literature the weighted inequality of Theorem 1 or its consequence $GL(f) >= gamma_2(S)^2$, the two-round upper bounds of Theorems 2 and 3, the relation version of Theorem 3, or the monotone game of Theorem 4.

= Lean formalization

The Lean 4 / Mathlib files (namespace `Gamma2Protocols`) formalize the finite and algebraic core. Vectors are real functions on a finite index type, with `ip u v = ∑ k, u k * v k` and `nsq u = ∑ k, u k ^ 2`. A protocol is the inductive type `VTree X Y κ` (leaves carry a weight `c`), and `Valid` states (A) and (B) at every node. `Fact T α β` is an explicit factorization of `T` with left squared row norms at most `α x` and right ones at most `β y`; the theorems are phrased with these factorizations, so no minimum is needed. $bb(F)_2^d$ is `Cube d := Fin d → ZMod 2`, `wc g u` is $hat(g)(u)$ and `wnorm g` is $A(g)$. All listed theorems use only `propext`, `Classical.choice` and `Quot.sound` (the file `Axioms.lean` prints them); there is no `sorry`, no added axiom and no `native_decide`.

#table(
  columns: (2.1fr, 2.6fr, 1.2fr),
  inset: 5pt,
  [*Statement*], [*Lean theorem*], [*File*],
  [Theorem 1: the induction #ref(<induct>) and the root statement], [`VTree.weighted_fact`, `VTree.theorem1`], [`Tree.lean`],
  [Lemma 3 (conservation); Lemma 4 (energy identity)], [`VTree.lsum_eq`, `VTree.energy_eq`], [`Tree.lean`],
  [Lower bound of Theorem 2: $S$ factors with bounds $1$ and the number of leaves], [`VTree.sign_fact`], [`Tree.lean`],
  [Lemma 6 and Corollary 1(a) (leaves)], [`hadamard_fact`, `ip_leaves`], [`Hadamard.lean`],
  [Lemma 7 (simplex)], [`simplex_ip`, `simplex_self`, `simplex_ne`, `simplex_sum`], [`TwoRound.lean`],
  [Theorem 2, upper bound: the splits and the leaf entries; unit vectors from a factorization], [`alice_sum`, `alice_orth`, `bob_sum`, `bob_orth`, `leaf_entry`, `leaf_entry_sign`, `leaf_entry_pm`, `lam_sq_le`, `Fact.balance`, `unit_vectors`], [`TwoRound.lean`],
  [Lemma 8: #ref(<quad>), positivity, zero sum], [`variance_eq`, `quad_le`, `completion_psd`, `zsum_zero`], [`Completion.lean`],
  [Theorem 3, upper bound: Bob's family and the leaf entries], [`bob_family_gram`, `bob_family_sum`, `alice_family_orth`, `alice_family_sum`, `family_leaf`, `family_leaf_value`], [`Completion.lean`],
  [Lemma 5: #ref(<proj>) and the XOR factorization], [`wc_proj`, `parseval_wc`, `proj_bound`, `proj_xor`, `xor_fact`], [`XorBound.lean`],
  [Uniqueness of short descriptions; Lemma 10], [`desc_unique`, `core_prod`, `dual_bound`], [`Agreement.lean`],
  [Price bound $sum A(W) >= 4 dot 3^t$ (conditional on (S))], [`agreement_price`], [`Agreement.lean`],
  [Theorem 4(a): $L >= 16 dot 9^t$ (conditional on (S))], [`VTree.agreement_leaves`], [`XorBound.lean`],
  [Corollary 1(b): $A(F) = 3 - 4\/2^n$], [`wnorm_eq_sign`], [`Walsh.lean`],
)

*How the statements match.* `VTree.theorem1` takes a valid tree whose root vectors all equal `e` with `nsq e = 1` and returns `Fact t.wsum (fun _ => 1) (fun _ => t.sqw)`, where `wsum` is $sum_ell c_ell M_ell$ and `sqw` is $sum_ell c_ell^2$. `VTree.sign_fact` assumes `SignLeaves S`: every leaf has weight $plus.minus 1$ and vanishes where its weight differs from $S(x, y)$. In `TwoRound.lean` the protocol space is `Unit ⊕ Unit ⊕ (Fin h × κ)` (directions $e$, $e'$ and the tensor space), `aliceVec` and `bobVec` are $a_j$ and $b_(j, c)$ with sign $sigma = (-1)^c$, and `leaf_entry_pm` states that the entry is $1\/h$ if $sigma = S$ and $0$ otherwise, given $ip(u, v) = S\/g$ and $lambda = g\/sqrt(h - 1)$. In `Completion.lean` the space is `Unit ⊕ ((Fin h × κ) ⊕ ζ)`, `centered p v` is $v'$, and `bob_family_gram` takes the Gram matrix of the $z_lambda$ as a hypothesis. `agreement_price` and `VTree.agreement_leaves` take the maps $A_i$ together with their transposes and the stack condition `StackRank At (2 * t + 2)` as hypotheses; `KerLeaves A` says that each leaf vanishes off the pairs with $A_i (x + y) = 0$ for some $i$. `ip_leaves` is $GL("IP"_n) >= 2^n$ for binary trees computing inner product.

*Not formalized.* Lemma 1 (existence of the minimum, the norm properties) and the existence of the minimum in #ref(<price>); Lemma 2 (multi-way nodes; the Lean trees are binary) and the assembly of the two-round protocols as trees (only the splits, their orthogonality and the leaf entries are formalized); the existence of a square root of the positive semidefinite matrix in Theorem 3 (taken as a hypothesis); the grouping step and the general lower bound of Theorem 3(a); the minimum formula of Theorem 3(b) (its two inequalities `proj_bound` and `xor_fact` are formalized); the rank bound $gamma_2(S)^2 <= rk S$ used in Corollary 1(c); Lemma 9 (the random code); Theorem 4(b), (c); the logarithmic depth consequences. These proofs are given in full in the text.

_Finite checks._ The script `Check.py` uses only the Python standard library and runs in about three seconds. It checks Theorem 1, conservation and the energy identity on random trees with input-dependent orthogonal splits; builds and verifies the two-round protocol of Theorem 2 for equality on one to four bits, equality on $[3]$ and $[5]$ with $h = 10, 11$, and inner product on one to three bits; verifies #ref(<quad>), the Gram matrix, the sum and the leaf entries of Theorem 3 on random total relations; checks uniqueness, the translate sums and #ref(<functional>) (with equality attained) on a code with $d = 8$, $m = 5$, $t = 1$ satisfying the stack condition; evaluates the union bound of Lemma 9 for $256 <= d <= 4096$; checks the separation and the ordinary protocol of Theorem 4(b), (c) on a small total code; and checks $A(F) = 3 - 4\/2^n$. It is not part of any proof.

= References

\[1\] P. Dvořák, B. Loff and S. Sherif. _A quantum pigeonhole principle and two semidefinite relaxations of communication complexity._ arXiv:2409.04592 (v1), 2024 (full version; theorem numbers refer to it unless marked STACS); 43rd Symposium on Theoretical Aspects of Computer Science (STACS 2026), LIPIcs 364, article 35, doi:10.4230/LIPIcs.STACS.2026.35. \
\[2\] N. Linial, S. Mendelson, G. Schechtman and A. Shraibman. _Complexity measures of sign matrices._ Combinatorica 27(4):439–463, 2007. \
\[3\] N. Linial and A. Shraibman. _Lower bounds in communication complexity based on factorization norms._ Proceedings of the 39th ACM Symposium on Theory of Computing (STOC), 2007; Random Structures & Algorithms 34, 2009. \
\[4\] T. Lee and A. Shraibman. _Lower bounds in communication complexity._ Foundations and Trends in Theoretical Computer Science 3(4), 2009. \
\[5\] M. Karchmer and A. Wigderson. _Monotone circuits for connectivity require super-logarithmic depth._ Proceedings of the 20th ACM Symposium on Theory of Computing (STOC), 1988; SIAM Journal on Discrete Mathematics 3(2), 1990. \
\[6\] _Walsh norms of reciprocals on the binary cube: a dual bound and the critical profile._ Companion paper in the same repository, #link("https://github.com/dberlin/random-agent-research/tree/main/walsh-inverse-norm")[`walsh-inverse-norm/Paper.pdf`], 2026.
