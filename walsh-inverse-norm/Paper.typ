#set document(title: "Walsh norms of reciprocals on the binary cube: a dual bound and the critical profile")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 1): it => { counter(math.equation).update(0); it }
#set math.equation(supplement: none)
#set math.equation(numbering: n => { let h = counter(heading).get().first(); "(" + str(h) + "." + str(n) + ")" })

#let supp = math.op("supp")
#let wt = math.op("wt")

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Walsh norms of reciprocals on the binary cube: \ a dual bound and the critical profile]

22 December 2026]

*Abstract.* On $G_n = bb(F)_2^n$ let $A(g) = sum_a |hat(g)(a)|$ be the Walsh $ell^1$ norm, and for $0 < delta < 1$ let $M_n (delta)$ be the largest value of $A(1\/g)$ over real $g >= delta$ with $A(g) <= 1$; let $I_n (delta)$ be the same maximum over normalized autocorrelations $g_X (z) = |X inter (X + z)| \/ |X|$ of sets $X$. Above the floor $1\/2$ both are at most $1\/(2 delta - 1)$; this constant and the critical role of $1\/2$ are due to Nikolski and, for uniform control on all compact abelian groups, to Ohrysko. We prove a single upper bound for every floor: if $0 < lambda < 1\/2$, $phi = (1 - 2 lambda)^(1 - 2 lambda) (2 lambda)^(2 lambda)$ and $delta > (1 - delta) phi$, then $M_n (delta) <= 2^(lambda n) \/ (delta - (1 - delta) phi)$. It comes from pairing the resolvent identity $(delta I + (1 - delta) S) hat((1\/g)) = e_0$, with $S$ positive semidefinite, against an $ell^p$-normalized vector. Writing $D = n \/ log_2 n$, we then determine the critical behaviour. At $delta = 1\/2 + c\/D$ with $c$ bounded, $M_n$ and $I_n$ are both $(Phi(c) + o(1)) D$ with $Phi(c) = (1 - e^(-2 c))\/(2 c)$; in particular $M_n (1\/2)$ and $I_n (1\/2)$ are $(1 + o(1)) n \/ log_2 n$. For $delta = 1\/2 + s$ both are of order $min(D, 1\/(2s))$, and indicator autocorrelations attain Nikolski's constant $1\/(2 delta - 1)$ in the limit. Below the floor, at $delta = 1\/2 - epsilon$ with $0 < epsilon <= 1\/64$, both lie between $c_0 D exp(c_0 epsilon n \/ ell)$ and $C_0 D exp(C_0 epsilon n \/ ell)$, $ell = log_2 (1\/epsilon)$, for absolute constants. The lower bounds use sets that are unions of polynomially many affine subspaces, chosen at random. We also prove a lower bound for signed weights subordinate to a fixed affine partition, and a rank inequality. The dual bound, the finite linear algebra, the level-tracking and shell recursions, the summation steps and the dual-functional inequalities (conditionally on a rank condition) are formalized in Lean 4 with Mathlib;#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/walsh-inverse-norm")] the limits and the probabilistic constructions are not.

= Results

Throughout, $G_n = bb(F)_2^n$ with uniform averaging $bb(E)_x$, $chi_a (x) = (-1)^(a dot x)$, $hat(h)(a) = bb(E)_x h(x) chi_a (x)$ and $A(h) = sum_a |hat(h)(a)|$. Here $log = log_2$, $ln$ is the natural logarithm, $N = log n$ and $D = n \/ N$ for $n >= 2$; $n$ is the number of bits. For a nonempty $X subset.eq G_n$ let $alpha = |X| \/ 2^n$ and
$ g_X (z) = (|X inter (X + z)|) / (|X|), quad hat(g_X)(a) = hat(1_X)(a)^2 \/ alpha >= 0, quad A(g_X) = g_X (0) = 1 $ <acf>
(Lemma 3.2). For $0 < delta < 1$ let
$ M_n (delta) &= max { A(1\/g) : g : G_n -> bb(R), g >= delta, A(g) <= 1 }, \
I_n (delta) &= max { A(1\/g_X) : X != emptyset, g_X >= delta }, $
and let $I_(n, P)(delta)$ be the maximum over sets $X$ that are disjoint unions of at most $P$ affine subspaces. The feasible set for $M_n$ is compact and $g |-> A(1\/g)$ is continuous on it, so the maxima exist; $g = 1$ is feasible, and by @acf
$ 1 <= I_(n, P) (delta) <= I_n (delta) <= M_n (delta) quad (P >= 1). $
All three are nonincreasing in $delta$. A bound on the number of pieces refers to the exhibiting set, not to every maximizer.

*Theorem 1 (dual bound).* Let $n >= 0$, $0 < delta < 1$, $0 < lambda < 1\/2$ and $phi = (1 - 2 lambda)^(1 - 2 lambda) (2 lambda)^(2 lambda)$. If $delta > (1 - delta) phi$ then
$ M_n (delta) <= (2^(lambda n)) / (delta - (1 - delta) phi). $ <dual>

*Corollary 2.* (a) If $delta > 1\/2$ then $M_n (delta) <= 1\/(2 delta - 1)$ (let $lambda -> 0$). (b) If $delta >= 1\/2$ and $n >= 16$ then $M_n (delta) <= 8 n \/ (3 ln(n\/2))$ (take $lambda = 1\/n$). (c) If $1\/3 < delta < 1$ then $M_n (delta) <= 2^(n\/4) dot 2\/(3 delta - 1)$ (take $lambda = 1\/4$); this improves the elementary bound $2^(n\/2)\/delta$ when $delta$ is not close to $1\/3$, and it is vacuous for $delta <= 1\/3$. (d) If $n >= 16$ and $0 < epsilon <= 1\/64$ then, with $ell = log(1\/epsilon)$, $M_n (1\/2 - epsilon) <= 24 D exp(24 epsilon n \/ ell)$.

*Theorem 3 (above one half).* There are absolute constants $c_1, C_1 > 0$ such that for all sufficiently large $n$ and all $0 <= s < 1\/2$, with $delta = 1\/2 + s$ and $1\/0 = +oo$,
$ c_1 min(D, 1/(2 s)) <= I_(n, 4 n^3)(delta) <= I_n (delta) <= M_n (delta) <= C_1 min(D, 1/(2 s)). $
Along every sequence with $s D -> oo$, both $I_n (1\/2 + s)$ and $M_n (1\/2 + s)$ are $(1 + o(1))\/(2 s)$, with the lower bound attained with at most $4 n^3$ pieces. For each fixed $0 < s < 1\/2$ there are $kappa_s > 0$ and $n_s$ such that $I_n (1\/2 + s) >= 1\/(2 s) - exp(-kappa_s sqrt(n))$ for $n >= n_s$. In particular $sup_n I_n (delta) = sup_n M_n (delta) = 1\/(2 delta - 1)$ for every $1\/2 < delta < 1$.

*Theorem 4 (the critical profile).* Fix $C > 0$, put $delta = 1\/2 + c\/D$ and
$ Phi(c) = 2 integral_0^(1\/2) e^(-4 c x) d x = (1 - e^(-2 c)) / (2 c) quad (Phi(0) = 1). $
For each $J_n in {M_n, I_n, I_(n, 8 n^3)}$,
$ lim_(n -> oo) sup_(|c| <= C) |J_n (1\/2 + c\/D) \/ D - Phi(c)| = 0. $
In particular $M_n (1\/2)$ and $I_n (1\/2)$ are both $(1 + o(1)) n \/ log n$. Here $8 n^3$ counts affine pieces; the exhibiting sets use fewer than $2 n^2$ tags (Section 8).

*Theorem 5 (the window below one half).* With $c_0 = 1\/4096$, $C_0 = 24$ and $K = 32$ there is $n_0$ such that for every $n >= n_0$ and every $0 < epsilon <= 1\/64$, with $ell = log(1\/epsilon)$,
$ c_0 D exp(c_0 epsilon n \/ ell) <= I_(n, floor(K n^3))(1\/2 - epsilon) <= I_n (1\/2 - epsilon) <= M_n (1\/2 - epsilon) <= C_0 D exp(C_0 epsilon n \/ ell). $
The exhibiting sets use at most $4 n^3$ pieces when $epsilon <= 1\/D$ and fewer than $32 n \/ epsilon^2 <= 32 n^3$ pieces when $1\/D < epsilon <= 1\/64$. Consequently $I_n (delta) = 2^(Theta_delta (n))$ for every fixed $delta < 1\/2$ (by monotonicity), and for $delta <= 1\/2 - 1\/64$ one has $I_n (delta) >= c_0 D exp(c_0 n \/ 384)$ for $n >= n_0$.

*Theorem 6 (signed piece weights).* Let $0 < delta < 1\/2$. There are $c'_delta > 0$, $K_delta$ and $n'_delta$ such that for every $n >= n'_delta$ there is a set $X$ with density $alpha > delta$ and $g_X >= delta$, together with a fixed partition $X = D_1 union.sq dots.c union.sq D_J$ into $J <= K_delta n$ affine subspaces, such that every family of real functions $W_j : G_n -> bb(R)$ with
$ sum_(j=1)^J W_j = 1 quad "pointwise" quad "and" quad supp W_j subset.eq D_j + X quad (1 <= j <= J) $
satisfies $sum_j A(W_j) >= 2^(c'_delta n)$.

The partition is fixed before the weights; Theorem 6 fails if one may use the single piece $X$ (then $W = 1$ is allowed, since $X + X = G_n$ when $g_X > 0$). The canonical weights $q_j \/ g_X$ with $q_j (z) = alpha^(-1) bb(E)_x 1_(D_j)(x) 1_X (x + z)$ are admissible and satisfy $sum_j A(q_j \/ g_X) <= sqrt(J) A(1\/g_X)$ (Remark 9.2); Theorem 6 bounds all admissible weights.

*Proposition 7 (rank inequality).* Let $X != emptyset$ with $g_X > 0$ everywhere, $f : G_n -> {-1, 1}$, and $r$ the real rank of $(f(x + y))_(x, y in X)$. Then $A(f g_X) <= sqrt(r)$ and $A(f) <= sqrt(r) A(1\/g_X)$.

*Remark (an entropy inequality at the floor $1\/2$).* Every real $g >= 1\/2$ with $A(g) <= 1$ has $L = A(1\/g)$ with $L (log L - 5) <= 2 n$ (Section 4.3). This gives $L <= (2 + o(1)) D$. It is not implied by Theorem 1: at $delta = 1\/2$ the best choice $lambda = 1\/(n ln 2)$ in @dual gives $(e + o(1)) D$. Both are superseded asymptotically by Theorem 4, which gives $(1 + o(1)) D$.

_What is known and what is new._ Corollary 2(a), the threshold $1\/2$ for norm-controlled inversion, and the sharpness of $1\/(2 delta - 1)$ over real positive-definite witnesses are due to Nikolski \[1\]; Ohrysko \[2\] proved uniform control for every $delta > 1\/2$ for Fourier algebras of compact abelian groups and for measure algebras of every locally compact abelian group (for complex functions), and failure of norm control at $delta = 1\/2$ on every infinite compact abelian group, the Cantor group included, by complex examples. The bound $2^(n\/2)\/delta$ is Nikolski's elementary estimate for finite groups \[1, Lemma 4.1.1\]. Theorem 1 with its corollaries (b)–(d), the restricted sharpness in Theorem 3 (indicator autocorrelations attain $1\/(2 delta - 1)$), the profile of Theorem 4, the window of Theorem 5, Theorem 6 and the entropy inequality we did not find in the literature.

= Scope and limits

_Nonuniform constructions._ The sets in Theorems 3–6 are shown to exist by the probabilistic method: random linear maps satisfy rank and floor conditions with positive probability, separately at each length and each floor. We give no explicit family and no efficient way to produce one.

_Constants and thresholds._ The thresholds $n_0$, $n_s$, $n'_delta$ and the constants $kappa_s$, $c'_delta$ are not evaluated; the proofs show they exist. The only explicit thresholds are $n >= 16$ in Corollary 2(b) and (d), whose proofs are exact for every such $n$ (and Corollary 2(b) is formalized). Convergence in Theorem 4 is slow: the cutoffs used in the proofs are $(1\/2 + o(1)) D$ with errors of order $log log n \/ log n$ and $(log n)^(-1\/3)$; `Check.py` tabulates them. The main loss is in the lower bound: the density shift $a - delta >= 10000\/n$ of Section 8.2 makes $r_a^(k_-) approx exp(-2 dot 10^4 \/ log n)$ at $c = 0$, a relative error $O(1\/log n)$ with a very large constant. In multiprecision arithmetic (`Check.py`) the lower sum at $c = 0$ is about $0.05$, $0.15$ and $0.43$ of $Phi(0)$ at $n = 2^(1000)$, $2^(3000)$ and $2^(10000)$, so the lower bound approaches the profile only for astronomically large $n$.

_Open problems._ (i) Explicit constructions attaining Theorems 3–5. (ii) Explicit values of $n_0$ and $kappa_s$. (iii) For fixed $delta < 1\/2$, the exponent: Theorem 5 gives $2^(Theta_delta (n))$ but the constants in the exponent are far apart, and the correct exponent constant is unknown. (iv) Other groups, such as $bb(Z) \/ N bb(Z)$ or $bb(F)_p^n$. (v) Complex $g$ with $|g| >= delta$: we only know the Parseval bound and Ohrysko's qualitative failure at $1\/2$.

_Real positivity is used._ Theorem 1 and the upper bound of Theorem 4 need $g$ real and pointwise at least $delta$; they use neither nonnegativity of the coefficients of $g$ nor any assumption on $1\/g$.

_Proposition 7_ relates the Walsh norm of a sign, the rank of its XOR table on $X times X$, and $A(1\/g_X)$. It is not a rank-versus-sparsity theorem, and it is neither refuted nor confirmed by Theorems 3–5: below $1\/2$, $A(1\/g_X)$ can be $2^(Omega(n))$ while $f = 1$ has $r = 1$ and $A(f) = 1$, so this particular inequality is exponentially lossy there and no bound polynomial in $r$ follows from it by estimating $A(1\/g_X)$ separately. This says nothing about other methods. At and above $1\/2$ the inequality is useful only for dense sets: $g_X >= 1\/2$ forces $|X| >= 2^(n - 1) + 1$ (Lemma 3.2). A companion paper, _Fourier support versus rank for XOR tables on unions of affine pieces_ (same repository), studies restricted XOR tables under an ambient floor $|X inter (z + Y)| >= delta 2^n$; here the floor is relative, $|X inter (X + z)| >= delta |X|$.

_Theorem 6_ is a lower bound on the total Walsh norm of weights subordinate to the given pieces, not on their Walsh support.

= Preliminaries

*Lemma 3.1 (Walsh facts).* (a) $sum_a hat(h)(a) chi_a = h$ and $sum_a hat(h)(a)^2 = bb(E) h^2$. (b) $hat(h k)(a) = sum_b hat(h)(b) hat(k)(a + b)$, hence $A(h k) <= A(h) A(k)$; also $|h(x)| <= A(h)$. (c) If $E : G_e -> G_n$ is linear with transpose $E^T$, then $A(h compose E) <= A(h)$. (d) $A(h)^2 <= 2^n bb(E) h^2$. (e) Any assignment $|f_a| <= 1$ defines a functional $F(u) = sum_a f_a hat(u)(a)$ with $|F(u)| <= A(u)$ and $F(chi_a) = f_a$.

_Proof._ (a) is orthogonality of characters. (b) Expand by (a) and use $chi_b chi_(a + b) = chi_a$. (c) $h(E x) = sum_kappa hat(h)(kappa) chi_(E^T kappa)(x)$, so each coefficient of $h compose E$ is a sum of some $hat(h)(kappa)$, disjointly in $kappa$. (d) is Cauchy–Schwarz with (a). (e) is the triangle inequality. $square$

In particular, restricting a function on $G_p times G_d$ to the slice of tag $0$ does not increase $A$: the slice has coefficient $sum_(u in G_p) hat(f)(u, v)$ at $v$.

*Lemma 3.2 (autocorrelations).* For real $H, K$ the transform of $z |-> bb(E)_x H(x) K(x + z)$ is $hat(H) hat(K)$. Hence @acf holds, $bb(E) g_X = alpha$ and $0 <= g_X <= 1$. If $g_X >= 1\/2$ then $|X| >= 2^(n - 1) + 1$.

_Proof._ Substitute $y = x + z$. With $H = K = 1_X$ the function is $alpha g_X$; so $hat(g_X) = hat(1_X)^2 \/ alpha >= 0$ and $A(g_X) = sum_a hat(g_X)(a) = g_X (0) = 1$. For the last claim, with $M = 2^n$, every pair in $X times X$ has one difference, so $|X|^2 = sum_z |X inter (X + z)| = |X| sum_z g_X (z) >= |X| (1 + (M - 1)\/2)$, using $g_X (0) = 1$. Thus $|X| >= (M + 1)\/2$, and $|X| >= M\/2 + 1$ by integrality. $square$

*Lemma 3.3 (the floor matrix).* Let $0 < delta < 1$, $g >= delta$ real with $A(g) <= 1$, $h = (g - delta)\/(1 - delta)$, $S_(i j) = hat(h)(i + j)$ ($i, j in G_n$) and $v = hat((1\/g))$. Then $S$ is symmetric and positive semidefinite, every column of $S$ has absolute sum $q = (A(g) - delta)\/(1 - delta) <= 1$, and
$ delta v + (1 - delta) S v = e_0, $ <res>
where $e_0$ is the unit vector at the zero frequency. Moreover $v_0 = bb(E)(1\/g) > 0$.

_Proof._ $sum_(i, j) y_i y_j S_(i j) = bb(E)_x h(x) (sum_i y_i chi_i (x))^2 >= 0$ as $h >= 0$. Since $hat(g)(0) = bb(E) g >= delta$, $A(h) = (hat(g)(0) - delta + sum_(a != 0) |hat(g)(a)|)\/(1 - delta) = q$, and column sums are $A(h)$ after the substitution $i |-> i + j$. By Lemma 3.1(b), $(S v)_i = hat((h\/g))(i)$, and $delta \/ g + (1 - delta) h \/ g = 1$. $square$

*Lemma 3.4 (above one half).* If $A(g) < 2 hat(g)(0)$ then $g > 0$ and $A(1\/g) <= 1\/(2 hat(g)(0) - A(g))$. In particular $g >= delta > 1\/2$ and $A(g) <= 1$ give $A(1\/g) <= 1\/(2 delta - 1)$.

_Proof._ Put $a = hat(g)(0) > 0$ and $k = 1 - g\/a$, so $A(k) = (A(g) - a)\/a < 1$ and $|k| < 1$. The function $Q = a\/g$ satisfies $Q = 1 + k Q$, so $A(Q) <= 1 + A(k) A(Q)$, i.e. $A(Q) <= a\/(2a - A(g))$. $square$

This is the Neumann series in closed form; Theorem 1 recovers it in the limit $lambda -> 0$. Lemma 3.1(d) gives the elementary bound $A(1\/g) <= 2^(n\/2)\/delta$ when $|g| >= delta$.

= The dual bound

== Proof of Theorem 1

Fix an admissible $g$ and let $S, q, v$ be as in Lemma 3.3. Choose $s_i in {-1, 1}$ with $v_i = s_i |v_i|$, and let $T_(i j) = s_i S_(i j) s_j$; $T$ is symmetric, positive semidefinite, and $|T_(i j)| = |S_(i j)|$. Let $p = 1\/(1 - lambda)$, $P_i = |v_i|^p \/ norm(v)_p^p$, so $sum_i P_i = 1$ and $|v_i| = norm(v)_p P_i^(1 - lambda)$. Split $T = T^+ - T^-$ into positive and negative parts and put
$ a = sum_(i, j) T^-_(i j) P_j, quad b = sum_(i, j) T^-_(i j) sqrt(P_i P_j). $

_Charge budget._ Positivity of $T$ against $(sqrt(P_i))_i$ gives $b <= sum T^+_(i j) sqrt(P_i P_j)$. With $2 sqrt(P_i P_j) <= P_i + P_j$ and symmetry of $T^+$ this is at most $sum T^+_(i j) P_j$. Since $sum_i |T_(i j)| = q$ for every $j$, $sum T^+_(i j) P_j + a = q$. Hence
$ b <= q - a <= 1 - a. $ <budget>

_Hölder step._ Termwise $T^-_(i j) P_i^lambda P_j^(1 - lambda) = (T^-_(i j) P_j)^(1 - 2 lambda) (T^-_(i j) sqrt(P_i P_j))^(2 lambda)$, so by Hölder's inequality with exponents $1\/(1 - 2 lambda)$ and $1\/(2 lambda)$, then @budget,
$ sum_(i, j) T^-_(i j) P_i^lambda P_j^(1 - lambda) <= a^(1 - 2 lambda) b^(2 lambda) <= a^(1 - 2 lambda) (1 - a)^(2 lambda) <= phi. $
The last step is the two-point maximum: on $[0, 1]$ the function $a^theta (1 - a)^(1 - theta)$, $theta = 1 - 2 lambda$, is maximal at $a = theta$ (weighted AM–GM: $(a\/theta)^theta ((1 - a)\/(1 - theta))^(1 - theta) <= a + (1 - a) = 1$).

_Pairing._ Pair @res with the vector $(s_i P_i^lambda)_i$. Since $s_i v_i = |v_i|$ and $s_i S_(i j) v_j = T_(i j) |v_j|$,
$ norm(v)_p (delta + (1 - delta) sum_(i, j) T_(i j) P_i^lambda P_j^(1 - lambda)) = s_0 P_0^lambda <= 1. $
The double sum is at least $-phi$ (drop $T^+$), so $norm(v)_p (delta - (1 - delta) phi) <= 1$.

_Comparison of norms._ By Hölder, $A(1\/g) = norm(v)_1 <= (2^n)^(1 - 1\/p) norm(v)_p = 2^(lambda n) norm(v)_p$. This proves @dual. Positivity of the entrywise absolute matrix $|S|$ is not used. $square$

== Parameter choices: proof of Corollary 2

For $0 < lambda <= 1\/16$ put $x = 2 lambda ln(1\/(2 lambda))$. Since $(1 - 2 lambda)^(1 - 2 lambda) <= 1$ we have $phi <= (2 lambda)^(2 lambda) = e^(-x)$, and $0 < x <= 1\/e$ (maximize $y ln(1\/y)$). Integrating $e^(-u) >= 1 - u$ gives
$ 1 - phi >= 1 - e^(-x) >= x - x^2 \/ 2 >= (3\/2) lambda ln(1\/(2 lambda)), $ <phibound>
as $1 - 1\/(2e) > 3\/4$. For $delta >= 1\/2$ the denominator in @dual satisfies $delta - (1 - delta) phi - (1 - phi)\/2 = (delta - 1\/2)(1 + phi) >= 0$.

(a) As $lambda -> 0$, $phi -> 1$ and $2^(lambda n) -> 1$, so the bound tends to $1\/(2 delta - 1)$.

(b) With $lambda = 1\/n <= 1\/16$, @phibound gives $1 - phi >= (3\/(2n)) ln(n\/2)$ and the bound is $2 \/ ((1 - phi)\/2) <= 8 n \/ (3 ln(n\/2))$.

(c) At $lambda = 1\/4$, $phi = (1\/2)^(1\/2) (1\/2)^(1\/2) = 1\/2$ and $delta - (1 - delta)\/2 = (3 delta - 1)\/2$.

(d) Let $delta = 1\/2 - epsilon$, $u = ln(1\/epsilon) >= ln 64$ and $lambda = max(1\/n, 8 epsilon \/ u)$. The second candidate is at most $8\/(64 ln 64) < 1\/16$, and $lambda <= 1\/16$ for $n >= 16$. At $lambda' = 8 epsilon\/u$, $ln(1\/(2 lambda')) = u + ln(u\/16) >= u\/2$ because $u e^(u\/2) >= 8 ln 64 > 16$. The function $lambda ln(1\/(2 lambda))$ increases on $(0, 1\/16]$ (its derivative is $ln(1\/(2 lambda)) - 1 > 0$), so @phibound at the larger candidate gives both $1 - phi >= 6 epsilon$ and $1 - phi >= (3\/(2n)) ln(n\/2)$. Hence
$ delta - (1 - delta) phi = (1 - phi)\/2 - epsilon (1 + phi) >= (1 - phi)\/6 >= ln(n\/2) \/ (4 n). $
Since $u = ell ln 2$, $2^(lambda n) <= 2 exp(8 epsilon n \/ ell)$. So $M_n (1\/2 - epsilon) <= (8 n \/ ln(n\/2)) exp(8 epsilon n\/ell)$, and $8n\/ln(n\/2) <= 16 n \/ ln n = (16\/ln 2) D < 24 D$ for $n >= 4$. $square$

The upper bounds of Theorem 3 follow: $M_n (1\/2 + s) <= min(1\/(2s), 8 n\/(3 ln(n\/2))) <= (16\/(3 ln 2)) min(1\/(2s), D)$ for $n >= 16$.

== An entropy inequality at the floor one half

*Proposition 4.1.* If $g >= 1\/2$ is real with $A(g) <= 1$ and $L = A(1\/g)$, then $L >= 1$ and $L(log L - 5) <= 2n$.

_Proof._ $L >= |1\/g(x)| >= 1$ since $g <= A(g) <= 1$. Take $delta = 1\/2$ in Lemma 3.3, so $S = (hat((2g - 1))(i + j))$ and $v + S v = 2 e_0$. Let $P_i = |v_i|\/L$, $s_i$ the signs of $v$ ($s_0 = 1$), $B = |S| + (1 - q) I$ (symmetric, nonnegative, unit column sums; it is the convolution by the probability vector $b_t = B_(t, 0)$), $Q = B P$, and $C = B + "diag"(s) S "diag"(s)$, which is entrywise nonnegative.

_Step 1._ Taking absolute values in @res, $P_i <= Q_i + 2[i = 0]\/L$; as $P$ and $Q$ have mass one, $eta := norm(Q - P)_1 \/ 2 <= 2\/L$.

_Step 2._ For $u = sqrt(P)$: $u^T B u <= u^T C u <= sum_(i, j) C_(i j) P_j = 2\/L$, by positivity of the conjugated $S$, $2 u_i u_j <= P_i + P_j$ with symmetry, and @res with $s_0 = 1$.

_Step 3._ Let $T$ be random with law $b$ and $P_T (i) = P(i + T)$. Then $bb(E) P_T = Q$, $bb(E) sqrt(P_T) = B u$, and with $(sqrt(x) - sqrt(y))^2 <= |x - y|$,
$ bb(E) chevron.l sqrt(P_T), sqrt(Q) chevron.r = chevron.l B u, u chevron.r + bb(E) chevron.l sqrt(P_T), sqrt(Q) - u chevron.r <= 2\/L + sqrt(2 eta) <= 4 \/ sqrt(L). $

_Step 4._ For $b_t > 0$, $Q >= b_t P_t$, and Jensen gives $D(R || Q) >= -2 log chevron.l sqrt(R), sqrt(Q) chevron.r$. Averaging over $T$ and using convexity of $-log$, $log L - 4 <= bb(E) D(P_T || Q) = H(Q) - H(P)$, since translation preserves entropy and the cross entropy against $Q$ averages to $H(Q)$.

_Step 5._ Couple $Y tilde P$, $Z tilde Q$ with $Pr[Y = Z] = 1 - eta$. Then $H(Q) - H(P) <= H(Z | Y) <= 1 + eta n <= 1 + 2n\/L$. Combining, $log L - 4 <= 1 + 2n\/L$. $square$

Consequently $L <= (2 + o(1)) D$: either $L < D\/8$, or $log L - 5 >= N - log N - 8$ and $L <= 2n\/(N - log N - 8)$.

= Tagged masks

Write $G_n = G_p times G_d$ with $d = n - p$ and $m = 2^p$; elements of $G_p$ are _tags_. Fix $E subset G_b$ of density $0 < a < 1$ and linear maps $A_i : G_d -> G_b$, $i in G_p$, with transposes $A_i^T$. Put
$ X = {(i, x) : A_i x in E}, quad h_E = (g_E - a)\/(1 - a), quad H(z) = 1/m sum_(i in G_p) h_E (A_i z). $

*Lemma 5.1.* (a) $hat(h_E)(0) = 0$, $hat(h_E)(u) = hat(1_E)(u)^2 \/ (a (1 - a)) >= 0$ for $u != 0$, and $sum_u hat(h_E)(u) = h_E (0) = 1$; so $|h_E| <= 1$ and $hat(h_E)$ is a probability law on nonzero symbols. For every choice of maps, $hat(H)$ is the law of $A_i^T u$ for an independent uniform tag $i$ and symbol $u tilde hat(h_E)$, $hat(H^j)$ is the law of a sum of $j$ independent such steps, and $A(H^j) = 1$ for all $j >= 0$.
(b) If every $A_i$ and every pair $(A_i, A_k)$, $i != k$, is onto, then $alpha = a$, $g_X (k, z) = a$ for $k != 0$, and
$ g(z) := g_X (0, z) = 1/m sum_i g_E (A_i z) = a + (1 - a) H(z). $ <zero>
(c) If $g_X > 0$ then $A(1\/g_X) >= A(1\/g)$.
(d) If $E$ is a disjoint union of $R$ affine subspaces, $X$ is a disjoint union of at most $m R$ affine subspaces.

_Proof._ (a) Lemma 3.2 on $G_b$ gives $hat(g_E) = hat(1_E)^2 \/ a$ with $hat(g_E)(0) = a$ and $A(g_E) = g_E (0) = 1$. Substituting $h_E (A_i z) = sum_u hat(h_E)(u) chi_(A_i^T u)(z)$ into $H$ gives the law, and products of $H$ convolve laws. (b) Uniform $x$ makes $A_i x$ uniform, so $X$ has density $a$. For $k != 0$, $(A_i x, A_(i + k)(x + z))$ is uniform on $G_b^2$ by surjectivity of the pair and translation, so the joint density is $a^2$. For $k = 0$ the joint density at tag $i$ is $a g_E (A_i z)$. (c) is the remark after Lemma 3.1. (d) Each preimage $\{x : A_i x in E_r\}$ of an affine piece is a translate of a subspace or empty. $square$

_Descriptions._ A block vector $w = (w_i)_(i in G_p) in G_b^m$ has value $L_A (w) = sum_i A_i^T w_i in G_d$ and weight $wt(w) = |{i : w_i != 0}|$. A word of $j$ steps of Lemma 5.1(a) combines into a block vector of weight at most $j$, and exactly $j$ if its tags are distinct. The _stack condition through $h$_ says that no nonzero $w$ of weight at most $h$ has $L_A (w) = 0$; equivalently, every stack of at most $h$ distinct maps has full row rank. It implies the hypothesis of Lemma 5.1(b) when $h >= 2$.

*Lemma 5.2.* (a) Under the stack condition through $2t + 2$, two block vectors of weight at most $t + 1$ with the same value are equal. (b) If all entries of all $A_i$ are independent and unbiased, then $Pr[L_A (w) = 0] = 2^(-d)$ for each fixed $w != 0$, and for $1 <= h <= m$ the stack condition through $h$ fails with probability at most
$ 2^(-d) sum_(j = 1)^h binom(m, j) (2^b - 1)^j <= 2^(-d) h (e m 2^b \/ h)^h. $ <stack>
(c) For fixed $z != 0$ the symbols $A_i z$ are independent and uniform; hence for $phi : G_b -> [0, 1]$ of mean $mu$ and $tau > 0$, $Pr[m^(-1) sum_i phi(A_i z) < mu - tau] <= e^(-2 m tau^2)$.

_Proof._ (a) The difference has weight at most $2t + 2$ and value $0$. (b) Coordinate $k$ of $L_A (w)$ is a nontrivial parity of the independent entries in column $k$ of the maps with $w_i != 0$; different coordinates use disjoint columns. Sum over the $binom(m, j)(2^b - 1)^j$ vectors of weight $j$, and use $binom(m, j) <= (e m \/ j)^j$ and that $x ln(e m 2^b \/ x)$ increases on $(0, m 2^b]$. (c) Each row of $A_i$ dotted with $z$ is an unbiased bit, independent across rows and tags; the bound is Hoeffding's inequality (the log-moment generating function of a $[0,1]$ variable is at most $t^2\/8$ after centering). $square$

The bounds @stack and (c) are unconditional; when their sum is below one, a single draw satisfies both.

*Lemma 5.3 (a flat symbol set).* For even $b = 2v$ let $E_0 = {(u, w) in G_v^2 : u dot w = 1}$. Then $a_0 = |E_0| 2^(-b) = (1 - 2^(-v))\/2$, all nonconstant coefficients of $1_(E_0)$ have modulus $2^(-v - 1)$, $hat(h_(E_0))$ is uniform on the $2^b - 1$ nonzero symbols, $g_(E_0)(y) = a_0 - (1 - a_0)\/(2^b - 1)$ for $y != 0$, and $E_0$ is the disjoint union of $2^v - 1$ affine subspaces.

_Proof._ For $sigma(u, w) = (-1)^(u dot w)$, summing first over $w$ gives $hat(sigma)(r, s) = 2^(-v) (-1)^(r dot s)$, and $1_(E_0) = (1 - sigma)\/2$. By Lemma 5.1(a) the law is uniform; at $y != 0$ the nontrivial characters sum to $-1$, so $g_(E_0)(y) = a_0 + (1 - a_0) h_(E_0)(y) = a_0 - (1 - a_0)\/(2^b - 1)$. For each $u != 0$, ${u} times {w : u dot w = 1}$ is affine. $square$

= Above one half: proof of Theorem 3

*Lemma 6.1.* Let $a > 1\/2$, $r_a = (1 - a)\/a$, and suppose the stack condition through $2 t + 2$ holds. Then, with $g$ as in @zero,
$ A(1\/g) >= (1 - 2 r_a^(t + 1)) / (2 a - 1) - (2 (1 - a)^2) / (m (2 a - 1)^3). $ <above>

_Proof._ Assign $(-1)^j$ to each frequency that is the value of a block vector of weight $j <= t$, and $0$ to the others; this is well defined by Lemma 5.2(a), and Lemma 3.1(e) gives a functional $F$ with $|F(u)| <= A(u)$. For $j <= t$, a word sampled for $hat(H^j)$ has weight exactly $j$ unless two tags coincide, which has probability at most $binom(j, 2)\/m$; a bad word loses at most $2$. Hence $f_j := (-1)^j F(H^j) >= 1 - j(j - 1)\/m$ for $j <= t$, and $|f_j| <= A(H^j) = 1$ for all $j$. Since $r_a < 1$ and $A(H^j) = 1$, $1\/g = a^(-1) sum_(j >= 0) (-r_a)^j H^j$ converges in $A$, so $A(1\/g) >= F(1\/g) = a^(-1) sum_j r_a^j f_j$. With $sum_(j <= t) j (j - 1) r^j <= 2 r^2 \/ (1 - r)^3$ and the geometric tail $sum_(j > t) r^j = r^(t + 1)\/(1 - r)$,
$ sum_j r^j f_j >= (1 - 2 r^(t + 1)) / (1 - r) - (2 r^2) / (m (1 - r)^3). $
Dividing by $a$ and using $1 - r_a = (2a - 1)\/a$ gives @above. $square$

The collision sum has the closed form $(1 - r)^3 sum_(j <= t) j (j - 1) r^j = 2 r^2 - r^(t + 1) (2 r^2 + 2 (t + 1) r (1 - r) + t (t + 1)(1 - r)^2)$, by induction on $t$.

_Uniform order and the relative asymptotic._ Let $n$ be large, $0 <= s < 1\/2$, $delta = 1\/2 + s$, and
$ b = ceil(N), quad p = ceil(log(n^3 \/ N)), quad t = floor(D \/ 64), quad h = 2 t + 2, quad tau = 2 sqrt(N) \/ n. $
Let $a$ be $max(delta + tau, 1\/2 + 128\/D)$ rounded up to a multiple of $2^(-b)$; the increase is less than $2^(-b) <= 1\/n$. For large $n$, $1\/2 + 128\/D <= 1 - 2^(-b)$; since $1$ is a grid point, $a >= 1$ holds exactly when $delta + tau > 1 - 2^(-b)$. In that case take $X = G_n$: then $1 - 2 s = 2 (1 - delta) < 2 (tau + 2^(-b)) = o(1\/D)$, $A(1\/g_X) = 1$, and one piece suffices.

Otherwise let $E$ be the first $a 2^b$ binary strings in increasing integer order. The interval $[0, a 2^b)$ is a union of at most $b$ aligned dyadic intervals (one per binary digit of its length), each fixing a prefix, so $X$ has at most $m b < 2 (n^3 \/ N)(N + 1) <= 4 n^3$ pieces. Here $n^3\/N <= m < 2n^3\/N$, $h <= D\/32 + 2 <= m$ and $log h >= N - log N - 5$, so the binary logarithm of @stack is at most
$ -n + p + log h + h (log e + p + b - log h) <= -n + (D\/32 + 2)(3 N + 9) + O(N) = -(29\/32) n + O(n \/ log n). $
For the floor, $g(z) = m^(-1) sum_i g_E (A_i z)$ by @zero, an average of values in $[0, 1]$ with mean $a >= delta + tau$; by Lemma 5.2(c) and a union bound over $z != 0$ the floor fails with probability at most $2^n e^(-2 m tau^2) <= 2^n e^(-8n)$, since $m tau^2 >= 4 n$. At nonzero tag shifts $g_X = a >= delta$, and $g_X (0, 0) = 1$. So for large $n$ a draw satisfies the stack condition through $h$ and $g_X >= delta$, uniformly in $s$.

Write $Delta = 2a - 1$ and $R = max(2 s, 1\/D)$. Then $max(2s, 256\/D) <= Delta <= max(2s + 2 tau, 256\/D) + 2\/n <= 262 R$, using $2 tau D = 4\/sqrt(N)$ and $2D\/n = 2\/N$. For $0 < Delta < 1$, $ln r_a = ln((1 - Delta)\/(1 + Delta)) <= -2 Delta$, so $r_a^(t + 1) <= e^(-2 Delta D\/64) <= e^(-8)$. The collision term in @above relative to $1\/Delta$ is at most $2\/(m Delta^2) = O(D^2 N \/ n^3) = o(1)$. Hence $A(1\/g_X) >= 1\/(2 Delta) >= 1\/(524 R)$ for large $n$, and the full-cube case also satisfies this. With Section 4.2 this proves the two-sided bound with $c_1 = 1\/524$ and $C_1 = 16\/(3 ln 2)$.

If $s D -> oo$, eventually $2s > 256\/D$, so $a$ is $delta + tau$ rounded and $0 <= Delta - 2s <= 2 tau + 2\/n = o(1\/D)$; then $Delta\/(2s) -> 1$, $r_a^(t + 1) <= e^(-s D\/16) -> 0$, and the collision term is negligible. With the upper bound $1\/(2s)$ of Corollary 2(a) and the full-cube alternative, this gives $(1 + o(1))\/(2 s)$.

_Fixed floor._ Fix $0 < s < 1\/2$, let $k = floor(sqrt(n)\/10)$, $b = t = k$, $p = 4 k$, $h = 2k + 2$, and round $delta + 2^(-k)$ up to the grid $2^(-k) bb(Z)$, so $2^(-k) <= a - delta < 2^(1 - k)$ and $a < 1$ for large $n$; take the same initial interval $E$. The binary logarithm of @stack is at most $-n + 4k + log h + h(5k + 2) <= -0.9 n + O(sqrt(n))$, and $m (a - delta)^2 >= 2^(2k)$ makes the floor failure at most $2^n exp(-2^(2k + 1)) -> 0$. In @above, $Delta >= 2s$, $1\/(2s) - 1\/Delta = 2(a - delta)\/(2 s Delta) = O_s (2^(-k))$, $r_a^(k + 1) <= e^(-4 s (k + 1))$, and the collision term is $O_s (2^(-4k))$. Their total is at most $exp(-kappa_s sqrt(n))$ for some $kappa_s > 0$ and large $n$. Letting $n -> oo$ gives $sup_n I_n (delta) >= 1\/(2 delta - 1)$, and Corollary 2(a) gives equality. $square$

= Below one half: proof of Theorem 5

The upper bound is Corollary 2(d). For the lower bound let $n$ be large and $0 < epsilon <= 1\/64$.

_First branch, $epsilon <= 1\/D$._ Then $ell >= log D = N - log N >= N\/2$ and $epsilon n \/ ell <= N \/ ell <= 2$. The set of Section 6 at $s = 0$ has floor $1\/2 >= 1\/2 - epsilon$, at most $4 n^3$ pieces and $A(1\/g_X) >= D\/524 >= c_0 D e^(2 c_0) >= c_0 D exp(c_0 epsilon n\/ell)$.

_Second branch, $1\/D < epsilon <= 1\/64$._ Then $6 <= ell < N$. Let $b = 2 ceil(ell)$, so $eta := 2^(-1 - b\/2) in (epsilon\/4, epsilon\/2]$ and $b <= 2 ell + 2$. Take $E = E_0$ (Lemma 5.3), so $a = 1\/2 - eta$, and let $B = 2^b - 1$. Then $1\/B = 4 eta^2 \/ (1 - 4 eta^2) <= eta$, and $g_E >= a - 1\/B >= 1\/2 - 2 eta >= 1\/2 - epsilon$; nonzero tag shifts give $a$. So under the stack condition $g_X >= 1\/2 - epsilon$ with no further probabilistic requirement. Choose
$ p = ceil(log(8 n \/ epsilon)), quad t = floor(n \/ (128 ell)), quad h = 2 t + 2. $
Then $8n\/epsilon <= m < 16 n \/ epsilon$, $p <= N + ell + 4$, and $n\/(128 ell) <= h <= 3 n \/(128 ell) <= m$ for large $n$. As $m\/h <= 2048 ell \/ epsilon$ and $b <= 2 ell + 2$, $log(e m 2^b \/ h) <= 3 ell + log ell + 16 <= 8 ell$, so the binary logarithm of @stack is at most $-n + O(N) + 24 n \/ 128 -> -oo$ uniformly. Fix such maps. The pieces of Lemma 5.3 give at most $m (2^(b\/2) - 1) < (16 n\/epsilon)(2 \/ epsilon) = 32 n \/ epsilon^2 <= 32 n^3$ pieces.

_Shells._ By Lemma 5.2(a), every frequency that is the value of a block vector of weight at most $t + 1$ has a unique such vector; call its weight the _length_. Let $xi$ have length $j <= t$ and add one step of $hat(H)$: the tag is new with probability $1 - x$, $x = j\/m$, giving length $j + 1$; at an occupied tag the uniform nonzero symbol erases the block with probability $1\/B$ (length $j - 1$) and otherwise leaves a nonzero block (length $j$). Set $u_(-1) = 0$, $u_0 = 1$ and, for $0 <= j < t$,
$ (1 - x) u_(j + 1) = (a / (1 - a) + x (1 - 1\/B)) u_j - x / B u_(j - 1). $ <shell>

*Lemma 7.1.* For $0 <= j < t$: $u_j\/2 <= u_(j + 1) <= (1 - eta) u_j$. Hence $0 < u_j <= (1 - eta)^j$.

_Proof._ Here $x <= t\/m <= epsilon\/(1024 ell) <= eta\/8$ and $1 - 4 eta <= a\/(1 - a) = 1 - 4 eta\/(1 + 2 eta) <= 1 - 3 eta$. Inductively $0 <= u_(j - 1) <= 2 u_j$. The right side of @shell divided by $u_j$ lies between $1 - 4 eta - 2 x >= 1 - 17 eta\/4 > (1 - x)\/2$ and $1 - 3 eta + x <= (1 - eta)(1 - x)$ (as $2 eta - 2x + eta x >= 0$). Divide by $1 - x$. $square$

Let $w_j = min(1, 2(t - j)\/t)$ and give each frequency of length $j <= t$ the value $(-1)^j u_j w_j$, and all others $0$; by Lemma 3.1(e) this defines $F$ with $|F(u)| <= A(u)$ (as $0 <= u_j w_j <= 1$), $F(1) = 1$, and $w_t = 0$.

*Lemma 7.2.* For every character $chi$, $|F(g chi)| <= (1 - a)(2\/t)(1 - eta)^(floor(t\/2) - 1)$.

_Proof._ By @zero, $F(g chi_xi) = a F(chi_xi) + (1 - a) bb(E) F(chi_(xi + "step"))$. Let $xi$ have length $j < t$ and write $phi_l = (-1)^l u_l w_l$. The one-step transition gives
$ F(g chi_xi) = a phi_j + (1 - a)((1 - x) phi_(j + 1) + x (1 - 1\/B) phi_j + (x \/ B) phi_(j - 1)). $
Subtract $(-1)^j (1 - a) w_j$ times @shell (rearranged to vanish, using $a = (1 - a) dot a\/(1 - a)$): what remains is $(-1)^(j + 1)(1 - a)((1 - x) u_(j + 1)(w_(j + 1) - w_j) + (x\/B) u_(j - 1)(w_(j - 1) - w_j))$. Each difference of $w$ has modulus at most $2\/t$, and is nonzero only if the neighbour index is at least $floor(t\/2) - 1$, since $w$ is constant on $2 l <= t$; by Lemma 7.1 the neighbour's $u$ is then at most $(1 - eta)^(floor(t\/2) - 1)$, and the two probabilities sum to at most one. At length $t$, $phi_t = phi_(t + 1) = 0$ and only the inward move contributes, with $w_(t - 1) = 2\/t$. A frequency with no description of weight at most $t$ has value zero, and in one step it can reach only frequencies of length $t$, where the weight is $0$: adding the same step back to a vector of weight at most $t - 1$ would give one of weight at most $t$. $square$

Expanding $1\/g$ in characters, $1 = F(g dot 1\/g) <= A(1\/g) max_chi |F(g chi)|$. Since $t >= n\/(256 ell) >= D\/256 -> oo$, for $n >= n_0$ we have $t >= 6$, hence $floor(t\/2) - 1 >= (t - 1)\/2 - 1 >= t\/4$, and $-ln(1 - eta) >= eta > epsilon\/4$, so with Lemma 5.1(c)
$ A(1\/g_X) >= t/(2 (1 - a)) (1 - eta)^(-(floor(t\/2) - 1)) >= t/2 exp(epsilon t \/ 16) >= D/512 exp((epsilon n) / (4096 ell)), $
using $ell <= N$. This proves Theorem 5 with $c_0 = 1\/4096$, $C_0 = 24$, $K = 32$. For $delta <= 1\/2 - 1\/64$, monotonicity and $epsilon = 1\/64$, $ell = 6$ give the last claim. $square$

= The critical profile: proof of Theorem 4

Fix $C > 0$, $|c| <= C$ and $delta = 1\/2 + c\/D$. Subscripts $C$ on error terms mean bounds uniform in $|c| <= C$ and in the feasible $g$. If $a = 1\/2 + c\/D + o_C (1\/D)$ and $r_a = (1 - a)\/a$, then with $z = 2a - 1$, $ln r_a = ln(1 - z) - ln(1 + z) = -2z + O(|z|^3) = -4c\/D + o_C (1\/D)$; so $r_a^j = O_C (1)$ for $0 <= j <= 2D$, and for integers $J$ with $J\/D -> 1\/2$,
$ 1/(a D) sum_(j = 0)^(J - 1) r_a^j = Phi(c) + o_C (1). $ <riemann>
Indeed each $r_a^j$ is $e^(-4 c j \/ D) (1 + o_C (1))$, the left Riemann sum of $e^(-4 c x)$ on $[0, J\/D]$ differs from the integral by $O_C (1\/D)$, moving the endpoint to $1\/2$ costs $O_C (|J\/D - 1\/2|)$, and $1\/a = 2 + o_C (1)$. This includes $c = 0$ and both signs without dividing by $c$.

== Upper bound by level tracking

Let $g$ be feasible, $v, S, q, s_i, T$ as in Section 4.1, $L = norm(v)_1$, $P_i = |v_i| \/ L$, $u_i = sqrt(P_i)$, $r = (1 - delta)\/delta$, and $B = |S| + (1 - q) I$ (nonnegative, symmetric, unit column sums), $Q = B P$. Since $Phi(c) >= e^(-2C)$ we may assume $L >= D e^(-2C)\/2$, so $1\/L = O_C (1\/D)$. Taking absolute values in @res and using $B >= |S|$,
$ P_i <= r Q_i + [i = 0] \/ (delta L). $ <pointwise>
Sample an edge $j -> i$ with probability $P_j B_(i j)$; its start has law $P$ and its end law $Q$. Then
$ bb(E) sqrt(P_i \/ P_j) = u^T B u <= u^T (B + T) u <= bold(1)^T (B + T) P = 1 - 1/r + 1/((1 - delta) L) = O_C (1\/D), $ <edges>
by positivity of $T$, $2 u_i u_j <= P_i + P_j$ with symmetry (as $B + T >= 0$ entrywise), and the identity $delta P + (1 - delta) T P = e_0 \/ L$ obtained by multiplying @res by $"diag"(s)\/L$; finally $|1 - 1\/r| = |1 - 2 delta|\/(1 - delta) = O_C (1\/D)$. Neither positivity of $B$ nor stationarity of $P$ is needed.

Let $Z_i = -log P_i$ ($+oo$ if $P_i = 0$), $w = 2N - 6 log N$ and $K = ceil((n + N)\/w)$; for large $n$, $w >= 2$, $2^(w\/2) = D\/N^2$ and $K\/D = 1\/2 + o(1)$. Let $U_k = Pr[Z_j <= k w]$ for the start and, for $1 <= k <= K$, $b_k = Pr[Z_i <= k w, Z_j > (k - 1) w]$. As $|v_i| <= bb(E)(1\/g) <= 1\/delta$, $max_i P_i < 1$ for large $n$, so $U_0 = 0$; and $1 - U_K <= 2^n 2^(-K w) <= 1\/n$.

_Sum of crossings._ An edge with finite end contributes to $b_k$ exactly for the integers $k in [Z_i \/ w, 1 + Z_j \/ w) inter [1, K]$. There are none unless $y = w + Z_j - Z_i > 0$, and then at most $1 + y\/w <= 1 + y\/2 <= 3 dot 2^(y\/2)$ (as $2^(y\/2) >= 1 + (ln 2) y\/2$). Since $2^(y\/2) = 2^(w\/2) sqrt(P_i \/ P_j)$, taking expectations and using @edges,
$ sum_(k = 1)^K b_k <= 3 dot 2^(w\/2) u^T B u = O_C (N^(-2)). $ <crossings>
This bounds the sum over all levels at once, including edges that go back many levels.

_Recursion._ Summing @pointwise over $i$ with $Z_i <= k w$ and splitting the end event by whether $Z_j <= (k - 1) w$ gives $U_k <= 1\/(delta L) + r (U_(k - 1) + b_k)$. From $U_0 = 0$,
$ 1 - 1/n <= U_K <= 1/(delta L) sum_(j = 0)^(K - 1) r^j + sum_(k = 1)^K r^(K - k + 1) b_k. $
The last sum is $o_C (1)$ by $r^j = O_C (1)$ for $j <= K + 1$ and @crossings, also when $r > 1$. Rearranging and using @riemann with $a = delta$, $J = K$ gives $L \/ D <= Phi(c) + o_C (1)$. This is the upper bound for $M_n$, hence for $I_n$ and $I_(n, 8 n^3)$.

== Lower bound by a random construction

Let $b = 2 ceil(N\/2)$, $B = 2^b in [n, 4n)$, $p = ceil(2N)$ (so $n^2 <= m < 2n^2$), $d = n - p$, and $a = B^(-1) ceil(B (delta + 10000\/n))$, so $10000\/n <= a - delta < 10001\/n = o(1\/D)$ and $2\/5 <= a <= 3\/5$. With $a_0 = (1 - B^(-1\/2))\/2$ for $E_0$ (Lemma 5.3), $|a - 1\/2| = o_C (B^(-1\/2))$ gives $0 <= B(a - a_0) <= sqrt(B)$ for large $n$; add that many points to $E_0$ to form $E$ of density $a$.

_Low variance._ Let $h = h_E$, so $h(0) = 1$, $bb(E) h = 0$, $|h| <= 1$. Changing at most $sqrt(B)$ points changes each $|E inter (E + y)|\/B$ by at most $2\/sqrt(B)$, so $|g_E - g_(E_0)| <= 3\/(a sqrt(B))$, and by Lemma 5.3, for $y != 0$, $|g_E (y) - a| <= 10\/sqrt(B)$ for large $B$. Thus $|h(y)| <= 25\/sqrt(B)$ for $y != 0$ and
$ bb(E) h^2 <= 1\/B + 625\/B <= 1000 \/ n. $ <variance>

_Rank, floor and pieces._ Draw the maps as in Lemma 5.2. The stack condition through $2$ fails with probability $O(m^2 B^2 2^(-d)) = o(1)$; on success @zero holds and nonzero tag shifts give $a$. Partitioning $X$ by tag and exact symbol gives $m |E| <= m B < 8 n^3$ affine pieces. For every draw use the formal $H$ of Section 5. For fixed $z != 0$, $Y = m H(z)$ is a sum of $m$ independent copies of $h$ at uniform symbols; since the terms of degree at least two of $e^(t y)$ total at most $t^2 y^2$ for $|t|, |y| <= 1$, @variance and $bb(E) h = 0$ give
$ bb(E)_A e^(t Y) <= exp(1000 m t^2 \/ n) quad (|t| <= 1). $ <mgf>
With $t = -1$, Markov's inequality gives $Pr[H(z) < -10000\/n] <= e^(-9000 m \/ n)$, and the union over $z != 0$ is at most $2^d e^(-9000 n) = o(1)$. On the success events, $g >= a - (1 - a) 10000\/n >= delta$ everywhere, and $g_X >= delta$.

_Typical shortest lengths._ Let $rho = N^(-1\/3)$ and $k_(plus.minus) = floor((1 plus.minus rho) D\/2)$. For a draw, the _shortest length_ of a frequency is the least weight of a block vector with that value (all nonzero symbols allowed). Let $F$ give the value $(-1)^l$ to frequencies of shortest length $l <= k_-$ and $0$ to the others; $F(1) = 1$ and $|F(u)| <= A(u)$. For $j <= k_-$ sample a word of $j$ steps independently of the maps. A repeated tag has probability at most $j^2\/(2m) = O(N^(-2))$. A word with distinct tags gives a block vector $w$ of weight $j$; for each $w'$ of smaller weight, $Pr[L_A (w - w') = 0] = 2^(-d)$, and the number of such $w'$ is at most
$ sum_(l = 0)^(k_-) binom(m, l) B^l <= (k_- + 1)(e m B \/ k_-)^(k_-) <= 2^((1 - rho\/2) n), $
because $log(e m B\/k_-) = 2 N + log N + O(1)$ and $k_- (2N + log N + O(1)) <= (1 - rho) n + O(n log N \/ N)$, with $log N\/N = o(rho)$. Let $p_j (A)$ be the probability over the word that its value has shortest length less than $j$. Then $bb(E)_A p_j (A) <= k_-^2\/(2m) + 2^(p - rho n\/2) =: beta_n = o(1)$, uniformly in $j$ and in the symbol law. Since $hat(H^j)$ is the law of the value, $0 <= 1 - (-1)^j F(H^j) <= 2 p_j (A)$. By Markov's inequality, outside probability $sqrt(beta_n)$,
$ sum_(j < k_-) |1 - (-1)^j F(H^j)| <= 2 k_- sqrt(beta_n) = o(D). $ <typical>
This bounds the total loss; it does not claim uniqueness for all words simultaneously.

_The remainder._ Let $k = k_+$ and $t = 1\/ln n$. From $|y|^(2k) <= (2k)! t^(-2k)(e^(t y) + e^(-t y))$, $(2k)! <= (2k)^(2k)$ and @mgf,
$ bb(E)_A sum_(z != 0) |H(z)|^(2k) <= 2^(d + 1) ((2k)/(m t))^(2k) exp(1000 m t^2 \/ n). $
Here $2k\/(m t) <= 2 ln 2 \/ n$ and $m t^2 \/ n <= 2n\/ln^2 n$, and $2 k N >= (1 + rho) n - 2N$, so the binary logarithm of the right side is at most $-rho n + O(N + n\/N + n\/ln^2 n) <= -rho n\/2$. By Markov's inequality the sum exceeds $2^(-rho n\/4)$ with probability at most $2^(-rho n\/4)$. The total exceptional probability of the four requirements is $o_C (1)$; fix a draw passing all of them. On it $g(0) = H(0) = 1$, and since $A(f) <= (sum_z |f(z)|^2)^(1\/2)$ on $G_d$ (Lemma 3.1(d)),
$ A(H^k \/ g) <= (1 + delta^(-2) sum_(z != 0) |H(z)|^(2k))^(1\/2) = O_C (1). $ <remainder>
The $1$ is the value at $z = 0$, which the moment bound does not cover.

_Recovering the profile._ With $r_a = (1 - a)\/a$, multiplying by $g = a (1 + r_a H)$ verifies the finite identity
$ 1/g = 1/a sum_(j = 0)^(k - 1) (-r_a)^j H^j + (-r_a)^k H^k / g, $ <pairing>
valid also when $r_a >= 1$. Pair it with $F$: by @typical the terms $j < k_-$ lose $o_C (D)$ in total; the terms $k_- <= j < k$ cost $O_C (k - k_-) = o_C (D)$ since $|F(H^j)| <= 1$; the remainder costs $O_C (1)$ by @remainder. Hence, with Lemma 5.1(c) and @riemann at $J = k_-$,
$ A(1\/g_X) >= F(1\/g) >= 1/a sum_(j < k_-) r_a^j - o_C (D) = D (Phi(c) - o_C (1)). $
The set has fewer than $8 n^3$ pieces and $m < 2 n^2$ tags. With the upper bound this proves Theorem 4. $square$

= Signed piece weights: proof of Theorem 6

_The product functional._ Let $nu$ be a real function on $G_b$ with $sum_y nu(y) = 1$, $psi(c) = sum_y nu(y) chi_c (y)$ (so $psi(0) = 1$), and suppose $|psi(c)| <= rho$ for $c != 0$. Under the stack condition through $2t + 2$, let $cal(F)$ assign to a frequency the weight $product_i psi(w_i)$ of its unique block vector $w$ of weight at most $t$, and $0$ if there is none; by Lemma 3.1(e) and $|psi| <= 1$, $|cal(F)(P)| <= A(P)$ when $rho <= 1$, and $cal(F)(1) = 1$. By Lemma 3.1(b),
$ cal(F)(P dot h(A_i dot)) = sum_a hat(P)(a) sum_(v in G_b) hat(h)(v) cal(F)(chi_(a + A_i^T v)). $ <coset>

*Lemma 9.1.* Under the stack condition through $2t + 2$, for every tag $i$, every $h : G_b -> bb(R)$ vanishing on $supp nu$, and every $P$: $|cal(F)(P dot h(A_i dot))| <= rho^t A(h) A(P)$.

_Proof._ By @coset it suffices that $|sum_v hat(h)(v) cal(F)(chi_(a + A_i^T v))| <= rho^t A(h)$ for each $a$. If no $a + A_i^T v$ has a description of weight at most $t$ the sum is zero. Otherwise take one, $w$, for $a + A_i^T v_0$; let $w'$ be $w$ with block $i$ set to $0$, $j = wt(w') <= t$, $kappa = product_l psi(w'_l)$ (so $|kappa| <= rho^j$) and $e = w_i + v_0$. For every $v$, $w'$ with block $i$ replaced by $e + v$ has value $a + A_i^T v$ and weight $j$ or $j + 1 <= t + 1$, so by Lemma 5.2(a) it is the unique short description, and $cal(F)(chi_(a + A_i^T v)) = kappa psi(e + v)$ when its weight is at most $t$, else $0$. If $j < t$ the sum is $kappa sum_y nu(y) chi_e (y) h(y) = 0$. If $j = t$ only $v = e$ survives and the sum is $kappa hat(h)(e)$. $square$

_The ball._ Fix $0 < delta < 1\/2$ and an even $b >= 4$ such that the Hamming ball $S_0 subset G_b$ of radius $b\/2 - 1$ has density $a_0 = (1 - 2^(-b) binom(b, b\/2))\/2 > delta$ (possible since $2^(-2k) binom(2k, k) -> 0$). Its sumset $S_0 + S_0$ is the ball of radius $b - 2$, whose complement consists of the $b + 1$ words of weight at least $b - 1$; let $nu$ be uniform on them. For $|c| = w$ one finds $psi(c) = (-1)^w (1 - 2w\/(b + 1))$, so $rho = (b - 1)\/(b + 1)$.

_The set._ Let $C = ceil((a_0 - delta)^(-2))$, $p = ceil(log(C n))$, $k_0 = ceil(log(2 e C 2^b)) + 5$, $epsilon_0 = 2^(-k_0)$, $t = floor(epsilon_0 n)$, $E = S_0$, and draw the maps as in Lemma 5.2. As $n -> oo$, $h\/n -> 2 epsilon_0$, so the logarithm of @stack divided by $n$ tends to at most $-1 + 2^(1 - k_0)(2 k_0 - 6) < -1\/2$. By Lemma 5.2(c) with $mu = a_0$ and $tau = a_0 - delta$, the floor $g = m^(-1) sum_i g_(S_0)(A_i dot) >= delta$ fails with probability at most $2^d e^(-2n) = o(1)$. So for large $n$ a draw has the stack condition and $g_X >= delta$; $X$ has density $a_0 > delta$ and the $J = m |S_0| < 2^(b + 1) C n$ pieces $D_(i, y) = {i} times {x : A_i x = y}$, $y in S_0$.

_The bound._ Let $W_(i, y)$ be admissible and $P_(i, y)(z) = W_(i, y)(0, z)$. If $W_(i, y)(0, z) != 0$ then $(0, z) = (i, x) + (i', x')$ with $A_i x = y$ and $(i', x') in X$; the tags force $i' = i$, so $A_i z in S_0 + S_0$. With $H_0 = 1_(S_0 + S_0)$ (which vanishes on $supp nu$ and has $A(H_0) <= 2^(b\/2)$) we get $P_(i, y) = P_(i, y) dot H_0 (A_i dot)$, and $sum P_(i, y) = 1$. By Lemma 9.1 and Lemma 3.1(c),
$ 1 = cal(F)(1) <= rho^t 2^(b\/2) sum_(i, y) A(P_(i, y)) <= rho^t 2^(b\/2) sum_(i, y) A(W_(i, y)), $
so $sum A(W_(i, y)) >= rho^(-t) 2^(-b\/2) >= 2^((epsilon_0 \/ 4) log(1\/rho) n)$ for large $n$. The argument uses no sign or size restriction on the weights, and also applies to the coarser grouping of all symbols of one tag. $square$

*Remark 9.2.* For $q_j (z) = alpha^(-1) bb(E)_x 1_(D_j)(x) 1_X (x + z)$ one has $sum_j q_j = g_X$, $supp q_j subset.eq D_j + X$, and by Lemma 3.2 and Cauchy–Schwarz $A(q_j) <= sqrt(|D_j| \/ |X|)$. So $W_j = q_j \/ g_X$ is admissible with $sum_j A(W_j) <= sqrt(J) A(1\/g_X)$.

= The rank inequality: proof of Proposition 7

Put $M = 2^n$, $Y_(x y) = 1_X (x) 1_X (y) f(x + y)$ on $G_n times G_n$, and $U_(a x) = M^(-1\/2) chi_a (x)$, an orthogonal matrix. The rank of $Y$ is $r$ and its Frobenius norm is $|X|$. The diagonal of $U Y U^T$ is $(U Y U^T)_(a a) = M^(-1) sum_z chi_a (z) f(z) |X inter (X + z)| = |X| hat((f g_X))(a)$. For a singular value decomposition $Y = sum_j sigma_j u_j v_j^T$, $sum_a |(U Y U^T)_(a a)| <= sum_j sigma_j <= sqrt(r) |X|$. So $A(f g_X) <= sqrt(r)$, and $A(f) <= sqrt(r) A(1\/g_X)$ by Lemma 3.1(b). $square$

With Theorems 3 and 4: if $g_X >= 1\/2 + s$ then $A(f) <= C_1 sqrt(r) min(D, 1\/(2s))$ for large $n$.

= Related work

Nikolski \[1\] introduced visibility constants for the inversion problem in commutative Banach algebras. For the measure algebra of an infinite locally compact abelian group his Theorem 3.2.2 shows $sup ||mu^(-1)|| >= 1\/(2 delta - 1)$ over measures of norm at most one with real Fourier transform in $[delta, 1]$, $1\/2 < delta <= 1$; by his Remark 3.2.3 the witnesses can be taken finitely supported, of the form $delta e + (1 - delta) tau * tilde(tau)$. Applied to $plus.o.big_(k >= 1) bb(F)_2$, whose finitely supported measures live on finite subgroups, this gives (as we read it) $sup_n M_n (delta) >= 1\/(2 delta - 1)$. Theorem 3 shows that the narrower class of normalized autocorrelations of sets with the same floor also attains this. His Lemma 4.1.1 gives $(|G|)^(1\/2)\/delta$ on finite abelian groups, and his Section 4 discusses exact visibility constants on finite groups. Ohrysko \[2\] solved Nikolski's norm-controlled inversion problem: for every $delta > 1\/2$ there is a bound independent of the group, for Fourier algebras of compact abelian groups (Theorem 2.9) and for measure algebras of every locally compact abelian group (Theorem 2.24), and norm control fails at $delta = 1\/2$ on every infinite compact abelian group (Theorem 3.1), by complex examples, with an explicit dyadic construction for infinite $2$-torsion. We did not find dimension-dependent rates on $bb(F)_2^n$ at or near $1\/2$ there. Ohrysko and Wasilewski \[3\] had earlier proved qualitative invertibility above $1\/2$ in measure algebras (as cited in \[2\]).

The stack condition asks that the stacked maps form a code of large dual distance; our constructions combine it with a pointwise floor, and in Section 8 with a sampled-word count that only needs pairwise rank. We are not aware of earlier uses of such tagged constructions or of local dual functionals for reciprocal norms.

= Lean formalization

The Lean 4 / Mathlib files (namespace `WalshInverseNorm`) formalize the finite and algebraic core. $bb(F)_2^d$ is `Cube d := Fin d → ZMod 2`, `wc g u` $= 2^(-d) sum_x g(x) chi_u (x)$ and `wnorm g` $= A(g)$. All listed theorems use only `propext`, `Classical.choice` and `Quot.sound` (`Axioms.lean` prints them); there is no `sorry`, no added axiom and no `native_decide`. Entries marked _(abstract form)_ are stated over an arbitrary finite index type, or for abstract sequences, rather than for the objects of the paper.

#table(
  columns: (2.3fr, 2.7fr, 0.9fr),
  inset: 4.5pt,
  [*Statement*], [*Lean theorem*], [*File*],
  [Lemma 3.1 (a)–(d)], [`sum_chi`, `inversion`, `wc_mul`, `wnorm_mul_le`, `abs_le_wnorm`, `wnorm_chi_sum`, `wnorm_comp_le`, `parseval`, `wnorm_sq_le`], [`Walsh`],
  [Lemma 3.2 and @acf], [`wc_corr`, `ac_eq_card`, `wc_ac`, `wc_ac_nonneg`, `wc_ac_zero`, `wnorm_ac`], [`Autocorr`],
  [Lemma 3.4; the elementary bound], [`wnorm_inv_le`, `wnorm_inv_le_of_floor`, `wnorm_inv_le_sqrt`], [`Neumann`],
  [Lemma 3.3], [`resolvent_identity`, `Smat_psd`, `Smat_colsum`], [`Endpoint`],
  [Theorem 1: Hölder, two-point maximum, termwise identity], [`holder_two`, `two_point_max`, `rpow_split`], [`DualBound`],
  [Theorem 1 (abstract form); Theorem 1 on the cube], [`dual_abstract`; `wnorm_inv_dual`], [`DualBound`],
  [Corollary 2 (b), (c)], [`dual_half_arith`, `wnorm_inv_le_half_floor`, `wnorm_inv_quarter`], [`DualBound`],
  [@pointwise, @edges (abstract form); Proposition 4.1, Steps 1–2 (abstract form)], [`endpoint_quadratic`; `endpoint_half`], [`Endpoint`],
  [Recursion for $U_K$ (abstract form); @crossings (abstract form)], [`level_recursion`; `crossing_count`, `crossing_sum`], [`Profile`],
  [@pairing], [`pairing_identity`, `pairing_identity_fun`], [`Profile`],
  [Lemma 6.1: summation (abstract form), collision sum, final algebra], [`series_lower`; `collision_sum`, `collision_le`; `above_algebra`], [`Above`],
  [Lemma 5.2(a); the functionals of Lemma 3.1(e) on descriptions; @coset], [`desc_unique`, `dualF_const`, `dualF_abs_le`, `dualF_pull`], [`Dual`],
  [Lemma 9.1; Theorem 6 on the tag-zero slice], [`core_prod`, `sub_dual_bound`; `signed_weights`], [`Dual`],
  [Lemma 7.1], [`shell_ratio`], [`Shell`],
  [Lemma 7.2 and its consequence, on the tag-zero slice], [`core_shell_tag`, `core_shell_none`, `shell_tags`, `shell_functional`, `shell_lower`, `shell_taper`, `window_lower_core`], [`Shell`],
)

*How the statements match.* `Smat δ g i j` is `wc ((g - δ)/(1 - δ)) (i + j)`; `resolvent_identity` states $delta v_i + (1 - delta) sum_j S_(i j) v_j = [i = 0]$ for $g$ without zeros; `Smat_psd` assumes $delta < 1$ and $g >= delta$; `Smat_colsum` assumes $0 <= delta <= hat(g)(0)$, $delta < 1$ and gives $sum_i |S_(i j)| = (A(g) - delta)\/(1 - delta)$. `dual_abstract` assumes, over a finite type `ι` with index $i_0$: $S$ symmetric positive semidefinite, $sum_i |S_(i j)| <= 1$, $delta v + (1 - delta) S v = e_(i_0)$, $delta < 1$, $0 < lambda < 1\/2$ and $(1 - delta) phi < delta$ (`phiL lam` is $phi$), and concludes $norm(v)_1 <= |iota|^lambda \/ (delta - (1 - delta) phi)$; `wnorm_inv_dual` is @dual. `dual_half_arith n` (for $n >= 16$, $delta >= 1\/2$) gives $(1 - delta) phi(1\/n) < delta$ and $(2^n)^(1\/n) \/ (delta - (1 - delta) phi(1\/n)) <= 8n\/(3 ln(n\/2))$; `wnorm_inv_le_half_floor` combines them, and `wnorm_inv_quarter` is Corollary 2(c). `endpoint_quadratic` assumes symmetric positive semidefinite $S$, symmetric $B >= |S|$ with unit column sums, $delta v + (1 - delta) S v = e_(i_0)$ with $v_(i_0) > 0$ and $0 < delta < 1$, and concludes $C >= 0$, $u^T B u <= u^T C u <= 1 - delta\/(1 - delta) + 1\/((1 - delta) L)$ and $delta P <= (1 - delta) B P + e_(i_0)\/L$, with $C = B + "diag"(s) S "diag"(s)$; `endpoint_half` is the case $delta = 1\/2$ with $u^T B u <= 2\/L$ and $sum_i (P_i - (B P)_i)_+ <= 2\/L$. `level_recursion` assumes $U_0 <= 0$, $r >= 0$ and $U_(k + 1) <= c + r(U_k + b_(k + 1))$. `crossing_count` bounds the number of integers $1 <= k <= K$ with $z_i <= k w$ and $(k - 1) w < z_j$ by $3 dot 2^((w + z_j - z_i)\/2)$ for $w >= 2$, and `crossing_sum` sums it against weights $mu_(i j) >= 0$. `series_lower` assumes $0 <= r < 1$, $m > 0$, $|f_j| <= 1$ and $f_j >= 1 - j(j - 1)\/m$ for $j <= t$, and bounds $sum' r^j f_j$ from below; `above_algebra` converts the bound to @above. In `Dual.lean` and `Shell.lean` the tags form a finite type `ι`, the maps are `A i : Cube d → Cube b` with transposes `At i : Cube b →+ Cube d`; `StackRank At (2*t+2)` is the stack condition; `dualF` is the functional of descriptions; `prodW (cmean ν)` are the product weights of Section 9 and `lenW φ` weights depending only on the length. `shell_functional` assumes the stack condition, $phi_l = 0$ for $l >= t$, $hat(h)(0) = 0$ and $hat(h)(v) = kappa$ for $v != 0$, and a bound $K_0$ on the one-step expressions, and concludes $|cal(F)(P (alpha_0 + beta_0 sum_i h(A_i dot)))| <= K_0 A(P)$; `shell_taper` proves that bound for the tapered weights from @shell, and `window_lower_core` combines them into $1 <= (1 - a)(2\/t)(1 - eta)^(floor(t\/2) - 1) A(1\/g)$ with $m = |iota|$ and $hat(h)(v) = 1\/(2^b - 1)$; besides the stack condition, @shell and $u_0 = 1$, it assumes $3 <= t <= m$ and $0 <= u_(j - 1)$, $0 <= u_j <= (1 - eta)^j$ for $j <= t$. These bounds follow from the conclusion of `shell_ratio` (Lemma 7.1), but the two theorems are not chained in Lean. `shell_ratio` is Lemma 7.1 for a sequence stored with a shift ($U(j + 1) = u_j$). `signed_weights` assumes $sum_j W_j = 1$ and $W_j = W_j dot H(A_(tau(j)) dot)$ and concludes $1 <= rho^t A(H) sum_j A(W_j)$.

*Not formalized.* The limits: @riemann, the asymptotic estimates in Sections 6–8 and the choice of parameters there; Corollary 2(a) as a limit (Lemma 3.4 is formalized) and Corollary 2(d); Steps 3–5 of Proposition 4.1; the probabilistic existence of maps (Lemma 5.2(b),(c), the union bounds, Hoeffding's inequality, @mgf, Markov's inequality, the sampled-word count and the moment bound for the remainder); the collision estimate $(-1)^j F(H^j) >= 1 - j(j - 1)\/m$ and the law of $hat(H^j)$ (Lemma 5.1(a)); the geometry of tagged masks (Lemma 5.1(b)–(d)) and the identification of $A(1\/g_X)$ with a function on $G_p times G_d$; the facts about $E_0$ (Lemma 5.3) and about the Hamming ball, which `Check.py` verifies for small $b$; the reduction of Theorem 6 to the tag-zero slice; Remark 9.2; Proposition 7; and the results of \[1, 2\]. These proofs are given in full in the text.

_Finite checks._ The script `Check.py` uses only the Python standard library, exact rational arithmetic where no roots or logarithms occur, and runs in about two seconds. It checks @acf; Lemma 3.4 and the elementary bound; Proposition 4.1 step by step on random admissible tables of two to five bits; all masks on three bits with $g_X >= 1\/2$; every step of the proof of Theorem 1 (exact @res and positivity, then @budget, the Hölder step, the two-point maximum, the pairing and @dual) on random admissible tables for six floors and five values of $lambda$; the parameter arithmetic of Corollary 2(b) for $16 <= n < 3000$ and $n = 10^4, dots, 10^(12)$, and of Corollary 2(d) on a grid of $epsilon$ (evaluated in floating point, as a check of the exact proofs); @pointwise and the identity in @edges exactly, and the recursion and @crossings in floating point, on random tables near $1\/2$; the sums in @riemann against the integral up to the actual cutoffs for $n = 2^(20), dots, 2^(200)$, together with the cutoffs $J\/D$; Lemma 5.3 for $b = 2, 4, 6$ and Lemmas 7.1–7.2 numerically for $b = 14, dots, 20$; the algebra of Lemma 6.1 exactly; Lemma 9.1 on two small instances; the ball facts for $b <= 10$; and Proposition 7. It is not part of any proof.

= References

\[1\] N. Nikolski. _In search of the invisible spectrum._ Annales de l'Institut Fourier 49(6), 1999, pp. 1925–1998. \
\[2\] P. Ohrysko. #link("https://arxiv.org/abs/2609.27714")[_Norm-controlled inversion in measure algebras._] arXiv:2609.27714, 2026. \
\[3\] P. Ohrysko and M. Wasilewski. #link("https://arxiv.org/abs/1808.06225")[_Inversion problem in measure and Fourier–Stieltjes algebras._] Journal of Functional Analysis, doi:10.1016/j.jfa.2019.108399; arXiv:1808.06225, 2018.
