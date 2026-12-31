#set document(title: "Walsh norms of reciprocals on the binary cube: a dual bound and the critical profile", author: "Daniel Berlin")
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

Daniel Berlin \
22 December 2026]

*Abstract.* On $G_n = bb(F)_2^n$ let $A(g) = sum_a |hat(g)(a)|$ be the Walsh $ell^1$ norm, and for $0 < delta < 1$ let $M_n (delta)$ be the largest value of $A(1\/g)$ over real $g >= delta$ with $A(g) <= 1$; let $I_n (delta)$ be the same maximum over normalized autocorrelations $g_X (z) = |X inter (X + z)| \/ |X|$ of sets $X$. Above the floor $1\/2$ both are at most $1\/(2 delta - 1)$; this constant and the critical role of $1\/2$ are due to Nikolski and, for uniform control on all compact abelian groups, to Ohrysko. We prove a dual bound: if $0 < lambda < 1\/2$, $phi = (1 - 2 lambda)^(1 - 2 lambda) (2 lambda)^(2 lambda)$ and $delta > (1 - delta) phi$, then $M_n (delta) <= 2^(lambda n) \/ (delta - (1 - delta) phi)$. It comes from pairing the resolvent identity $(delta I + (1 - delta) S) hat((1\/g)) = e_0$, with $S$ positive semidefinite, against an $ell^p$-normalized vector. Since $phi >= 1\/2$ this needs $delta > 1\/3$; a sharper pointwise estimate replaces $phi$ by $Psi(lambda) = sup_(t >= 1) ((t^(1 - lambda) - t^lambda)\/(1 + t))^2$, which decreases strictly from $1$ to $0$, so the improved bound applies at every floor; for instance $Psi(1\/6) = 1\/4$, which gives $M_n (delta) <= 2^(n\/6) \/ (delta - (1 - delta)\/4)$ for $delta > 1\/5$. Writing $D = n \/ log_2 n$, we then determine the critical behaviour. At $delta = 1\/2 + c\/D$ with $c$ bounded, $M_n$ and $I_n$ are both $(Phi(c) + o(1)) D$ with $Phi(c) = (1 - e^(-2 c))\/(2 c)$; in particular $M_n (1\/2)$ and $I_n (1\/2)$ are $(1 + o(1)) n \/ log_2 n$. For $delta = 1\/2 + s$ both are of order $min(D, 1\/(2s))$, and indicator autocorrelations attain Nikolski's constant $1\/(2 delta - 1)$ in the limit. Below the floor, at $delta = 1\/2 - epsilon$ with $0 < epsilon <= 1\/64$, both lie between $c_0 D exp(c_0 epsilon n \/ ell)$ and $C_0 D exp(C_0 epsilon n \/ ell)$, $ell = log_2 (1\/epsilon)$, for absolute constants. For $M_n$ the constant in the exponent is $2$ in the iterated limit: the $liminf$ and the $limsup$ as $n -> oo$ of $(ell \/ (epsilon n)) ln M_n (1\/2 - epsilon)$ both tend to $2$ as $epsilon -> 0$. For each fixed $delta < 1\/2$ we prove $liminf_n n^(-1) log_2 M_n (delta) >= E_q (delta)$ for an explicit variational quantity $E_q$; in floating-point evaluation it lies within $2.5$ to $6.5$ percent of the upper exponent given by $Psi$. These lower bounds come from a lifting lemma that turns one-dimensional sequences into dual functionals, applied to random linear maps; the lower bounds for $I_n$ use sets that are unions of polynomially many affine subspaces, chosen at random. We also prove an upper bound at the floor $1\/2$ valid for every $n$, compute $I_n (1\/2)$ for $n <= 4$, give an exact formula for $A(1\/g)$ on a product family, prove a lower bound for signed weights subordinate to a fixed affine partition, and prove a rank inequality with a tight family and a rank-one characterization. Both dual bounds (the improved one for any constant in place of $Psi(lambda)$ that satisfies the pointwise inequality defining it, in particular at $lambda = 1\/6$ and $1\/4$), the finite linear algebra, the level-tracking and shell recursions, the summation steps and the dual-functional inequalities (conditionally on a rank condition) are formalized in Lean 4 with Mathlib;#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/walsh-inverse-norm")] the limits, the probabilistic constructions, the lifting lemma and the exponent theorems are not.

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

*Corollary 2.* (a) If $delta > 1\/2$ then $M_n (delta) <= 1\/(2 delta - 1)$ (let $lambda -> 0$). (b) If $delta >= 1\/2$ and $n >= 16$ then $M_n (delta) <= 8 n \/ (3 ln(n\/2))$ (take $lambda = 1\/n$). (c) If $1\/3 < delta < 1$ then $M_n (delta) <= 2^(n\/4) dot 2\/(3 delta - 1)$ (take $lambda = 1\/4$); this improves the elementary bound $2^(n\/2)\/delta$ when $delta$ is not close to $1\/3$, and it is vacuous for $delta <= 1\/3$ (Theorem 1′ below replaces $2\/(3 delta - 1)$ by $8\/(9 delta - 1)$, valid for $delta > 1\/9$). (d) If $n >= 16$ and $0 < epsilon <= 1\/64$ then, with $ell = log(1\/epsilon)$, $M_n (1\/2 - epsilon) <= 24 D exp(24 epsilon n \/ ell)$.

Theorem 1 gives nothing for $delta <= 1\/3$: the minimum of $phi$ over $0 < lambda < 1\/2$ is $phi(1\/4) = 1\/2$, and $delta > (1 - delta)\/2$ means $delta > 1\/3$. This is a limitation of the Hölder step in its proof, not of the problem.

*Theorem 1′ (improved dual bound).* For $0 < lambda < 1\/2$ let
$ Psi(lambda) = sup_(t >= 1) ((t^(1 - lambda) - t^lambda) / (1 + t))^2 = sup_(u >= 0) (cosh((1 - 2 lambda) u) - 1) / (cosh u + 1). $
If $0 < delta < 1$ and $(1 - delta) Psi(lambda) < delta$, then
$ M_n (delta) <= (2^(lambda n)) / (delta - (1 - delta) Psi(lambda)). $ <dualpsi>
Moreover $Psi(lambda) < phi(lambda)$; $Psi$ is strictly decreasing with $Psi(0+) = 1$ and $Psi(lambda) <= (1 - 2 lambda)\/(2 e lambda)$, so $Psi(lambda) -> 0$ as $lambda -> 1\/2$; and $Psi(1\/6) = 1\/4$, $Psi(1\/4) = 1\/8$, with equality at $t = ((1 + sqrt(5))\/2)^6 = 9 + 4 sqrt(5)$ and at $t = 7 + 4 sqrt(3)$ respectively. Consequently @dualpsi applies at every floor $0 < delta < 1$ for $lambda$ close to $1\/2$; $M_n (delta) <= 2^(n\/6) \/ (delta - (1 - delta)\/4)$ for $delta > 1\/5$ and $M_n (delta) <= 2^(n\/4) dot 8\/(9 delta - 1)$ for $delta > 1\/9$; and at $delta = 1\/5$, where the first of these fails, @dualpsi holds with exponent $lambda$ for every $lambda > 1\/6$.

With $lambda^* (delta) = inf{lambda : (1 - delta) Psi(lambda) < delta}$, Theorem 1′ gives $limsup_n n^(-1) log M_n (delta) <= lambda^* (delta)$ for every $0 < delta < 1$; for example $lambda^* (0.4) approx 0.03978$, $lambda^* (1\/5) = 1\/6$ and $lambda^* (0.01) approx 0.42459$. The gain over Theorem 1 is away from $1\/2$: near $1\/2$ both $1 - phi$ and $1 - Psi$ are $2 lambda ln(1\/lambda) (1 + o(1))$ as $lambda -> 0$ (Lemma 4.4(f)), so Corollary 2(b), (d) and the upper bounds in Theorems 3–5 are not improved to first order.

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

*Theorem 8 (exponents below one half).* Let $0 < delta < 1\/2$. For an integer $b >= 2$ with $kappa = 1\/(2^b - 1) < 1 - 2 delta$ put $c = (delta + kappa)\/(1 - delta)$, $s_b = (1 - c)\/(2 (1 - kappa))$, let $rho_+ (s)$ be the larger root of $(1 - s) r^2 - (c + (1 - kappa) s) r + kappa s$, and let
$ E_q (delta) = sup_b sup_(0 < tau < s_b) (integral_0^tau log(1\/rho_+ (s)) d s) / (H(tau) + tau log(2^b - 1)), $
with $H$ the binary entropy. Then $E_q (delta) > 0$ and
$ E_q (delta) <= liminf_(n -> oo) 1/n log M_n (delta) <= limsup_(n -> oo) 1/n log M_n (delta) <= lambda^* (delta). $
In floating-point evaluation (Table 1) the ratio $E_q (delta) \/ lambda^* (delta)$ lies between $0.93$ and $0.98$ on $0.01 <= delta <= 0.49$.

#figure(
  table(
    columns: 6,
    inset: 4pt,
    [$delta$], [$E_q (delta)$], [$b$], [$tau$], [$lambda^* (delta)$], [ratio],
    [$0.49$], [$0.002547$], [$10$], [$0.0025$], [$0.002612$], [$0.975$],
    [$0.45$], [$0.01664$], [$7$], [$0.0154$], [$0.01717$], [$0.969$],
    [$0.40$], [$0.03833$], [$6$], [$0.0329$], [$0.03978$], [$0.963$],
    [$1\/3$], [$0.07229$], [$5$], [$0.0569$], [$0.07550$], [$0.958$],
    [$0.25$], [$0.1223$], [$5$], [$0.0797$], [$0.1289$], [$0.949$],
    [$0.20$], [$0.1576$], [$4$], [$0.1054$], [$1\/6$], [$0.946$],
    [$0.10$], [$0.2484$], [$4$], [$0.1249$], [$0.2627$], [$0.946$],
    [$0.05$], [$0.3124$], [$4$], [$0.1265$], [$0.3317$], [$0.942$],
    [$0.01$], [$0.3968$], [$5$], [$0.0684$], [$0.4246$], [$0.935$],
  ),
  caption: [Floating-point evaluation of the two exponents of Theorem 8 (`Check.py`). $E_q$ is a lower Riemann sum of the integral at the displayed $b$ and $tau$, maximized over $b <= 27$ and a grid of $tau$; $lambda^*$ is obtained by bisection from a numerical maximization of $Psi$. These are not proofs of the digits shown.],
)

*Theorem 9 (the window constant).* Let $ell = log(1\/epsilon)$. (a) For $M_n$,
$ lim_(epsilon -> 0) liminf_(n -> oo) ell/(epsilon n) ln M_n (1\/2 - epsilon) = lim_(epsilon -> 0) limsup_(n -> oo) ell/(epsilon n) ln M_n (1\/2 - epsilon) = 2. $
(b) For $I_n$, with $epsilon_b = 1\/(2^(b\/2 + 1) - 2)$ for even $b$ and $ell_b = log(1\/epsilon_b)$,
$ liminf_(b -> oo) liminf_(n -> oo) ell_b/(epsilon_b n) ln I_n (1\/2 - epsilon_b) >= 4/3, quad liminf_(epsilon -> 0) liminf_(n -> oo) ell/(epsilon n) ln I_n (1\/2 - epsilon) >= 2/3, $
and $limsup_(epsilon -> 0) limsup_(n -> oo) ell/(epsilon n) ln I_n (1\/2 - epsilon) <= 2$.

The upper half of (a), and the upper bound in (b), follow from Theorem 1; the lower halves are the content. Theorem 5 gives the constants $1\/4096$ and $24$ in place of $2$ (for every large $n$, not only in the limit). We do not know whether $lim_n$ exists in Theorems 8 and 9.

*Proposition 10 (the floor one half for every $n$).* (a) For all $n >= 1$, integers $K >= 1$ and reals $w >= 2$ with $K w > n$,
$ M_n (1\/2) <= max(2, (2 K + 2^(1 + w\/2)) / (1 - 2^(n - K w))). $ <allhalf>
(b) $M_1 (1\/2) = 2$, and $I_n (1\/2) = 1, 7\/4, 7\/4, 9\/4$ for $n = 1, 2, 3, 4$.

With $2^(w\/2) = D\/N$ and $K = ceil((n + N)\/w)$, @allhalf gives $(1 + o(1)) D$, an effective form of the upper bound of Theorem 4 at $c = 0$; at $n = 16, 64, 256$ the best choice gives $19.1$, $39.5$, $97.7$.

*Proposition 11 (an exact formula).* Let $b, m >= 1$, $B = 2^b$, $0 < delta < 1$, and on $G_(b m) = G_b^m$ let $g(z) = delta + ((1 - delta)\/m) |{i : z_i = 0}|$. Then $g >= delta$, $A(g) = 1$, and with $alpha = 2(1 - 1\/B)$, $beta = 1 - 2\/B$,
$ A(1\/g) = integral_0^oo e^(-tau delta) (alpha - beta e^(-tau (1 - delta)\/m))^m d tau = sum_(k = 0)^m binom(m, k) (alpha^(m - k) (-beta)^k) / (delta + k (1 - delta)\/m). $ <intformula>

*Proposition 12 (rank, continued).* Let $X$, $f$, $r$ be as in Proposition 7 and $Y = (f(x + y))_(x, y in X)$.
(a) $A(f g_X) <= norm(Y)_"tr" \/ |X| <= gamma_2 (Y) <= sqrt(r)$, where $norm(dot)_"tr"$ is the trace norm and $gamma_2$ the factorization norm; hence $A(f) <= gamma_2 (Y) A(1\/g_X)$.
(b) For $k >= 1$, nonempty $S subset.eq G_k$, $X = G_k times S subset.eq G_(2 k)$ and $f(a, b) = (-1)^(a dot b)$: $A(f g_X) = |S| = sqrt(r)$ and $A(f) = 2^k = sqrt(r) \/ alpha$. Here $g_X > 0$ everywhere, as Proposition 7 requires, exactly when $S + S = G_k$.
(c) If $g_X > 1\/2$ everywhere and $r = 1$, then $f(0) f$ is a character.

*Remark (an entropy inequality at the floor $1\/2$).* Every real $g >= 1\/2$ with $A(g) <= 1$ has $L = A(1\/g)$ with $L (log L - 5) <= 2 n$ (Section 4.3). This gives $L <= (2 + o(1)) D$. It is not implied by Theorem 1: at $delta = 1\/2$ the best choice $lambda = 1\/(n ln 2)$ in @dual gives $(e + o(1)) D$. Both are superseded asymptotically by Theorem 4, which gives $(1 + o(1)) D$.

_What is known and what is new._ Corollary 2(a), the threshold $1\/2$ for norm-controlled inversion, and the sharpness of $1\/(2 delta - 1)$ over real positive-definite witnesses are due to Nikolski \[1\]; Ohrysko \[2\] proved uniform control for every $delta > 1\/2$ for Fourier algebras of compact abelian groups and for measure algebras of every locally compact abelian group (for complex functions), and failure of norm control at $delta = 1\/2$ on every infinite compact abelian group, the Cantor group included, by complex examples. The bound $2^(n\/2)\/delta$ is Nikolski's elementary estimate for finite groups \[1, Lemma 4.1.1\]. Theorems 1 and 1′ with their corollaries, the restricted sharpness in Theorem 3 (indicator autocorrelations attain $1\/(2 delta - 1)$), the profile of Theorem 4, the window of Theorem 5, Theorems 6, 8 and 9, Propositions 10 and 11, the entropy inequality, and parts (b) and (c) of Proposition 12 we did not find in the literature; the inequality $gamma_2 <= sqrt("rank")$ in Proposition 12(a) is due to Linial, Mendelson, Schechtman and Shraibman \[4\].

= Scope and limits

_Nonuniform constructions._ The sets in Theorems 3–6 and 9(b), and the functions in Theorems 8 and 9(a), are shown to exist by the probabilistic method: random linear maps satisfy rank and floor conditions with positive probability, separately at each length and each floor. We give no explicit family and no efficient way to produce one.

_Constants and thresholds._ The thresholds $n_0$, $n_s$, $n'_delta$ and the constants $kappa_s$, $c'_delta$ are not evaluated; the proofs show they exist. The only explicit thresholds are $n >= 16$ in Corollary 2(b) and (d), whose proofs are exact for every such $n$ (and Corollary 2(b) is formalized); Theorems 1, 1′ and Proposition 10(a) hold for every $n$. Theorems 8 and 9 are asymptotic statements only, about $liminf$ and $limsup$ in $n$. Convergence in Theorem 4 is slow: the cutoffs used in the proofs are $(1\/2 + o(1)) D$ with errors of order $log log n \/ log n$ and $(log n)^(-1\/3)$; `Check.py` tabulates them. The main loss is in the lower bound: the density shift $a - delta >= 10000\/n$ of Section 8.2 makes $r_a^(k_-) approx exp(-2 dot 10^4 \/ log n)$ at $c = 0$, a relative error $O(1\/log n)$ with a very large constant. In multiprecision arithmetic (`Check.py`) the lower sum at $c = 0$ is about $0.05$, $0.15$ and $0.43$ of $Phi(0)$ at $n = 2^(1000)$, $2^(3000)$ and $2^(10000)$, so the lower bound approaches the profile only for astronomically large $n$.

_Open problems._ (i) Explicit constructions attaining Theorems 3–5. (ii) Explicit values of $n_0$ and $kappa_s$. (iii) For fixed $delta < 1\/2$, the exact growth rate: for $M_n$ Theorem 8 places $n^(-1) log M_n (delta)$ asymptotically between $E_q (delta)$ and $lambda^* (delta)$, which differ by $2.5$ to $6.5$ percent in Table 1, and whether $lim_n n^(-1) log M_n (delta)$ exists, and what it is, remains open; for $I_n$ only Theorems 5 and 9(b) are known, and whether $I_n$ and $M_n$ have the same exponent is open. The same questions apply to the window constant of Theorem 9(b), which lies between $2\/3$ (or $4\/3$ along $epsilon_b$) and $2$. (iv) Other groups, such as $bb(Z) \/ N bb(Z)$ or $bb(F)_p^n$. (v) Complex $g$ with $|g| >= delta$: we only know the Parseval bound and Ohrysko's qualitative failure at $1\/2$.

_Real positivity is used._ Theorem 1 and the upper bound of Theorem 4 need $g$ real and pointwise at least $delta$; they use neither nonnegativity of the coefficients of $g$ nor any assumption on $1\/g$.

_Proposition 7_ relates the Walsh norm of a sign, the rank of its XOR table on $X times X$, and $A(1\/g_X)$. It is not a rank-versus-sparsity theorem, and it is neither refuted nor confirmed by Theorems 3–5: below $1\/2$, $A(1\/g_X)$ can be $2^(Omega(n))$ while $f = 1$ has $r = 1$ and $A(f) = 1$, so this particular inequality is exponentially lossy there and no bound polynomial in $r$ follows from it by estimating $A(1\/g_X)$ separately. This says nothing about other methods; Remark 10.2 compares it with the companion paper below. At and above $1\/2$ the inequality is useful only for dense sets: $g_X >= 1\/2$ forces $|X| >= 2^(n - 1) + 1$ (Lemma 3.2). A companion paper, _Fourier support versus rank for XOR tables on unions of affine pieces_ (same repository), studies restricted XOR tables under an ambient floor $|X inter (z + Y)| >= delta 2^n$; here the floor is relative, $|X inter (X + z)| >= delta |X|$.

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

== The improved dual bound: proof of Theorem 1′

The proof of Theorem 1 used the negative part $T^-$ only through the Hölder step. The following pointwise estimate uses the cancellation between $T^+$ and $T^-$ instead.

*Lemma 4.2 (pointwise estimate).* Let $0 < lambda < 1\/2$ and $Psi >= 0$ with $(t^(1 - lambda) - t^lambda)^2 <= Psi (1 + t)^2$ for all $t >= 1$. Then for all $p, q >= 0$
$ sqrt(p q) <= (p^lambda q^(1 - lambda) + q^lambda p^(1 - lambda))\/2 <= sqrt(p q) + (Psi\/2) (sqrt(p) + sqrt(q))^2. $

_Proof._ The first inequality is the arithmetic–geometric mean inequality, since the product of the two terms is $p q$. For the second, by symmetry let $q >= p$. If $p = 0$ the middle term is $0$. Otherwise put $t = sqrt(q\/p) >= 1$ and divide by $p$: the claim becomes $t^(2 - 2 lambda) + t^(2 lambda) - 2 t <= Psi (1 + t)^2$, and the left side is $(t^(1 - lambda) - t^lambda)^2$. $square$

*Lemma 4.3 (the key inequality).* Let $T$ be a real symmetric positive semidefinite matrix on a finite index set whose columns have absolute sums at most $1$, let $P >= 0$ with $sum_i P_i = 1$, and let $lambda$, $Psi$ be as in Lemma 4.2. Then $sum_(i, j) T_(i j) P_i^lambda P_j^(1 - lambda) >= -Psi$.

_Proof._ Define $a$, $b$ as in Section 4.1. The charge budget there gives $b <= q - a$, with $q <= 1$ the largest absolute column sum, so $a + b <= 1$. By symmetry of $T$ the sum equals $sum_(i, j) T_(i j) m_(i j)$ with $m_(i j) = (P_i^lambda P_j^(1 - lambda) + P_j^lambda P_i^(1 - lambda))\/2$. Apply the lower bound of Lemma 4.2 to the $T^+$ terms and the upper bound to the $T^-$ terms:
$ sum_(i, j) T_(i j) m_(i j) >= sum_(i, j) T_(i j) sqrt(P_i P_j) - Psi/2 sum_(i, j) T^-_(i j) (P_i + P_j + 2 sqrt(P_i P_j)) = sum_(i, j) T_(i j) sqrt(P_i P_j) - Psi (a + b), $
using the symmetry of $T^-$. The first sum is nonnegative by positivity of $T$, and $a + b <= 1$. $square$

_Proof of Theorem 1′._ Repeat the pairing of Section 4.1 with Lemma 4.3 in place of the Hölder step: $norm(v)_p (delta - (1 - delta) Psi) <= 1$, and $A(1\/g) <= 2^(lambda n) norm(v)_p$. The supremum $Psi(lambda)$ satisfies the hypothesis of Lemma 4.2 by definition. $square$

*Lemma 4.4 (the function $Psi$).* Let $0 < lambda < 1\/2$ and $theta = 1 - 2 lambda$.
(a) The two expressions for $Psi(lambda)$ agree, and the supremum is attained.
(b) $Psi(lambda) < phi(lambda)$.
(c) $Psi(lambda) <= theta \/ ((1 - theta) e) = (1 - 2 lambda)\/(2 e lambda)$.
(d) $Psi$ is strictly decreasing, and $Psi(lambda) -> 1$ as $lambda -> 0$.
(e) $Psi(1\/6) = 1\/4$ and $Psi(1\/4) = 1\/8$.
(f) $1 - Psi(lambda) <= 2 lambda ln(1\/lambda) + 4 lambda + lambda^2$.

_Proof._ (a) With $t = e^u$, $(t^(1 - lambda) - t^lambda)\/(1 + t) = sinh(theta u\/2) \/ cosh(u\/2)$, whose square is $(cosh(theta u) - 1)\/(cosh u + 1)$. This is continuous in $u$, vanishes at $u = 0$, is positive for $u > 0$ and tends to $0$ as $u -> oo$ because $theta < 1$; so the supremum is attained. (b) The function $ln cosh$ is convex, even and zero at $0$, so $cosh(theta u) <= C^theta$ with $C = cosh u >= 1$. Hence the expression is at most $(C^theta - 1)\/(C + 1) < C^theta \/ (1 + C)$, and $C |-> C^theta\/(1 + C)$ is maximal on $(0, oo)$ at $C = theta\/(1 - theta)$, with value $theta^theta (1 - theta)^(1 - theta) = phi(lambda)$. Strictness survives the supremum by (a). (c) With $x = C^theta >= 1$, $x - 1 <= x ln x$ gives $(C^theta - 1)\/(C + 1) <= theta C^theta ln C \/ C = theta ln C \/ C^(1 - theta) <= theta\/((1 - theta) e)$. (d) For $lambda < lambda'$ and $u > 0$, $cosh((1 - 2 lambda) u) > cosh((1 - 2 lambda') u)$; evaluating at a maximizing $u$ for $lambda'$ gives $Psi(lambda) > Psi(lambda')$. By (b), $Psi < 1$; for fixed $u$ the expression tends to $(cosh u - 1)\/(cosh u + 1)$ as $lambda -> 0$, and this tends to $1$ as $u -> oo$. (e) For $lambda = 1\/6$ put $u = t^(1\/6) >= 1$; the claim $(u^5 - u)^2 <= (1 + u^6)^2\/4$ follows from $2(u^5 - u) <= 1 + u^6$, which is
$ u^6 - 2 u^5 + 2 u + 1 = (u^2 - u - 1)^2 (u^2 + 1) >= 0, $
with equality at the golden ratio $u = (1 + sqrt(5))\/2$, where $t = u^6 = 8 u + 5 = 9 + 4 sqrt(5)$. For $lambda = 1\/4$ put $u = t^(1\/4)$; then $(1 + u^4)^2 - 8 (u^3 - u)^2 = (u^4 - 4 u^2 + 1)^2 >= 0$, with equality at $u^2 = 2 + sqrt(3)$, $t = 7 + 4 sqrt(3)$. (f) Take $u = ln(1\/lambda)$ in the second expression. Then $cosh u + 1 = (1 + lambda)^2 \/ (2 lambda)$ and $cosh(theta u) - 1 >= lambda^(-theta)\/2 - 1$, so $Psi(lambda) >= (lambda^(2 lambda) - 2 lambda)\/(1 + lambda)^2$ and $(1 + lambda)^2 (1 - Psi(lambda)) <= 1 - lambda^(2 lambda) + 4 lambda + lambda^2$. Finally $1 - lambda^(2 lambda) <= 2 lambda ln(1\/lambda)$ and $(1 + lambda)^2 >= 1$. $square$

*Remark 4.5 (no gain near one half).* At $delta = 1\/2 - epsilon$ the condition $(1 - delta) Psi(lambda) < delta$ reads $1 - Psi(lambda) > 4 epsilon\/(1 + 2 epsilon)$, and by Lemma 4.4(f) this forces $lambda >= (2 - o(1)) epsilon \/ ln(1\/epsilon)$ as $epsilon -> 0$, the same first-order threshold as for $phi$ (proof of Theorem 9(a)). At $delta = 1\/2$ the same holds for the choice of $lambda$ in Corollary 2(b). The improvement of Theorem 1′ is for floors away from $1\/2$, and it is largest below $1\/3$, where Theorem 1 says nothing.

*Remark 4.6 (Lemma 4.3 is sharp up to discreteness).* For integers $k, L >= 1$ let $t = sqrt(k)$ and consider the complete $k$-ary tree of depth $L$ with edge weight $w = 1\/(1 + t)^2$, adjacency matrix $W$, $u_x = t^(-"level"(x))$, $T = "diag"(W u \/ u) - W$ and $P_x = u_x^2 \/ sum_y u_y^2$. Then $T u = 0$ and $y^T T y = sum_("edges" x y) w u_x u_y (y_x\/u_x - y_y\/u_y)^2 >= 0$. The absolute column sums are $w (1 + t)^2 = 1$ at internal vertices, $w (t + t^2) <= 1$ at the root and $w (1 + t) <= 1$ at the leaves. Every level carries mass $1\/(L + 1)$, and summing edge by edge,
$ sum_(x, y) T_(x y) P_x^lambda P_y^(1 - lambda) = -L/(L + 1) ((t^(1 - lambda) - t^lambda) / (1 + t))^2 $
exactly. So the best constant in Lemma 4.3 lies between $sup_(k >= 1) ((k^((1 - lambda)\/2) - k^(lambda\/2))\/(1 + sqrt(k)))^2$ and $Psi(lambda)$, which differ only because $t$ is restricted to square roots of integers; at $lambda = 1\/6$ the choice $k = 322$ is within $10^(-12)$ of $Psi(1\/6)$ (`Check.py`). These trees are configurations for Lemma 4.3, not floor matrices of functions on $G_n$; they do not show that Theorem 1′ is sharp for $M_n$.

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

== The floor one half for every $n$: proof of Proposition 10

_Crossings with constant one._ In @crossings the count $3 dot 2^(y\/2)$ can be replaced by $2^(y\/2)$ when $w >= 2$. The integers $k$ with $Z_i <= k w$ and $(k - 1) w < Z_j$ lie in the half-open interval $[Z_i \/ w, Z_i\/w + y\/w)$, $y = w + Z_j - Z_i$, so there are at most $ceil(y\/w)$ of them when $y > 0$. If $y <= w$ this is at most $1 <= 2^(y\/2)$; if $y > w >= 2$ it is less than $1 + y\/w <= 1 + y\/2 <= 2^(y\/2)$, by convexity of $2^(y\/2)$, which agrees with $1 + y\/2$ at $y = 0$ and $y = 2$. Hence $sum_k b_k <= 2^(w\/2) u^T B u$.

_Proof of Proposition 10._ (a) Let $g >= 1\/2$ be real with $A(g) <= 1$ and $L = A(1\/g)$; we may assume $L > 2$. Use the notation of Section 8.1 with $delta = 1\/2$, so $r = 1$, @pointwise reads $P_i <= Q_i + 2 [i = 0] \/ L$, and @edges gives $u^T B u <= 2\/L$. Since $|v_i| <= bb(E)(1\/g) <= 2$, every $P_i <= 2\/L < 1$, so $U_0 = 0$; and $1 - U_K < 2^n 2^(-K w)$, since each of the at most $2^n$ indices with $Z_i > K w$ has $P_i < 2^(-K w)$. The recursion $U_k <= 2\/L + U_(k - 1) + b_k$ and the crossing bound give
$ 1 - 2^(n - K w) <= U_K <= (2 K) / L + 2^(w\/2) dot 2 / L, $
which is @allhalf. (b) On $G_1$ a function $g >= 0$ has $A(g) = |g_0 + g_1|\/2 + |g_0 - g_1|\/2 = max(g_0, g_1)$, so the feasible set for $M_1 (1\/2)$ is $1\/2 <= g <= 1$, and $A(1\/g) = max(1\/g_0, 1\/g_1) <= 2$ with equality at $g = (1, 1\/2)$. The values of $I_n (1\/2)$ for $n <= 4$ are an exhaustive exact computation in `Check.py`: by translation invariance of $g_X$ one may assume $0 in X$, and by Lemma 3.2 only sets with $|X| > 2^(n - 1)$ occur. $square$

*Remark 8.1 (small values of $M_n (1\/2)$).* The functions $g = 1\/2 + [x = 0]\/2$ give $A(1\/g) = 3 - 2^(1 - n)$, hence $M_2 (1\/2) >= 5\/2$ and $M_3 (1\/2) >= 11\/4$; on $G_4$ the function equal to $13\/18$ on ${0010, 0100, 1000, 1010, 1011, 1111}$ and $1\/2$ elsewhere has $A(g) = 1$ and $A(1\/g) = 38\/13$. These are the best values found by numerical local search and are checked exactly in `Check.py`; only $M_1 (1\/2) = 2$ is proved to be the maximum. For comparison $I_n (1\/2) = 7\/4, 7\/4, 9\/4$ for $n = 2, 3, 4$.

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

_Proof of Proposition 12._ (a) The proof above gives $A(f g_X) <= norm(Y)_"tr" \/ |X|$, with $Y$ viewed as an $|X| times |X|$ matrix. If $Y = U V^T$ with all rows of $U$ and of $V$ of Euclidean norm at most $sqrt(gamma)$, then $norm(Y)_"tr" <= norm(U)_F norm(V)_F <= |X| gamma$; minimizing over factorizations gives $norm(Y)_"tr" <= |X| gamma_2 (Y)$. For a matrix with entries $plus.minus 1$, $gamma_2 (Y) <= sqrt("rank" Y)$ by \[4\]. The last claim follows by Lemma 3.1(b) as before. (b) Write $x = (a, b)$ with $a in G_k$, $b in S$. Then $g_X (z_1, z_2) = g_S (z_2)$, and the coefficient of $f g_X$ at $(c, e)$ is $bb(E)_(a, b) (-1)^(a dot b + c dot a + e dot b) g_S (b) = 2^(-k) (-1)^(c dot e) g_S (c)$, so $A(f g_X) = sum_c g_S (c) = |S|$ (every pair in $S times S$ has one difference). Since $(a + a') dot (b + b') = a dot b + a' dot b' + a dot b' + a' dot b$, $Y = Delta M Delta$ with $Delta = "diag"((-1)^(a dot b))$ and $M_((a, b), (a', b')) = (-1)^(a dot b') (-1)^(a' dot b)$; up to a permutation of columns $M$ is the Kronecker product $H_S times.o H_S^T$ of $H_S = ((-1)^(a dot b))_(a in G_k, b in S)$, whose $|S|$ columns are orthogonal. Hence $r = ("rank" H_S)^2 = |S|^2$. Clearly $A(f) = 2^k$ and $alpha = |S| \/ 2^k$. Finally $g_X > 0$ everywhere if and only if $X + X = G_(2 k)$, that is $S + S = G_k$. (c) Let $z, w in G_n$. The sets $X inter (X + z)$ and $X inter (X + z + w)$ are subsets of $X$ with more than $|X|\/2$ elements each, so they contain a common $x$: $x, x + z, x + z + w in X$. The $2 times 2$ minor of $Y$ with rows $x, x + z$ and columns $x, x + z + w$ has entries $f(0), f(z + w)$ in the first row and $f(z), f(w)$ in the second; it vanishes as $r = 1$, so $f(0) f(w) = f(z) f(z + w)$, that is $f(z) f(w) = f(0) f(z + w)$. Thus $chi = f(0) f$ satisfies $chi(z + w) = chi(z) chi(w)$ and $chi(0) = 1$. $square$

*Remark 10.1 (rank one below one half).* Part (c) fails at the floor $1\/3$. The set $X = {0, 3, 4, 6, 8, 9} subset G_4$ (binary expansions, addition is bitwise) is a Sidon set: its $15$ pairwise sums are distinct and nonzero, so they exhaust $G_4 without {0}$, $g_X = 1\/3$ off zero and $A(1\/g_X) = 19\/4$. For each of the $64$ signings $sigma : X -> {plus.minus 1}$ put $f(x + y) = sigma(x) sigma(y)$ for $x != y$ and $f(0) = 1$; then $Y = sigma sigma^T$ has rank one. The $32$ signings that are restrictions of characters give $f = chi$ and $A(f) = 1$; the other $32$ give $A(f) = 7\/2$ (`Check.py`).

*Remark 10.2 (comparison with an ambient-floor bound).* With $Y = X$ the companion paper's representation floor $|X inter (z + X)| >= delta' 2^n$ holds with $delta' = delta alpha$ whenever $g_X >= delta$, and $alpha = bb(E) g_X >= delta$. Its Theorem 6 then gives $log k <= 2^(18) (w_0 \/ (delta alpha)) (8 w_0 + log r)$, $w_0 = ceil(log(8 s\/(delta alpha)))$, for the Walsh support size $k$ of $f$ when $X$ is a union of $s$ affine pieces; and $A(f) <= sqrt(k)$ for a sign $f$ by Cauchy–Schwarz and Parseval. For the sets of Theorems 3–5, $s <= 32 n^3$, so $w_0 = O(log n)$ for fixed $delta$, and $log A(f) = O(log n (log n + log r))$. Compared with $A(f) <= sqrt(r) A(1\/g_X)$, where $A(1\/g_X) = 2^(Omega(n))$ for the sets of Theorem 5 at a fixed floor below $1\/2$, Proposition 7 is therefore exponentially lossy on those sets, for every sign $f$ with $log r = o(n \/ log n)$. This is an asymptotic statement with a large constant, it relies on the companion theorem, and it says nothing at or above $1\/2$, where $A(1\/g_X)$ is at most polynomial.

= Exponents below one half

== A lifting lemma

Let $b, m, d >= 1$, $B = 2^b$, $kappa = 1\/(B - 1)$, and let $A_1, dots, A_m : G_d -> G_b$ be linear. On $G_b$ let $k(y) = (B [y = 0] - 1)\/(B - 1)$, so $hat(k)(0) = 0$ and $hat(k)(u) = kappa$ for $u != 0$; put $K(z) = m^(-1) sum_i k(A_i z)$ and, for $0 < a <= 1$, $g = a + (1 - a) K$. All coefficients of $g$ are nonnegative with sum $a + (1 - a) = 1 = g(0)$, so $A(g) = 1$; and $k >= -kappa$ gives $g >= a - (1 - a) kappa$. For a _word_ $w = (w_1, dots, w_m) in G_b^m$ let $wt(w)$ be the number of nonzero blocks and $L(w) = sum_i A_i^T w_i in G_d$ its value, and let $nu_j (xi)$ be the number of words of weight $j$ and value $xi$.

When $m = 2^p$, the maps are indexed by tags and $E subset G_b$ is $E_0$ or its complement, $hat(h_E)$ is uniform on the nonzero symbols (Lemmas 5.1(a), 5.3), so $H = K$ and @zero says that $g_X (0, dot)$ is this $g$ with $a = |E| 2^(-b)$.

*Lemma 11.1 (lifting).* Let $f_0, dots, f_m$ be real, $f_(-1) = f_(m + 1) = 0$, $x_j = j\/m$, and
$ R_j = a f_j + (1 - a) ((1 - x_j) f_(j + 1) + x_j (1 - kappa) f_j + x_j kappa f_(j - 1)) quad (0 <= j <= m). $
If $g$ has no zeros, then $|sum_j f_j nu_j (0)| <= A(1\/g) max_xi |sum_j R_j nu_j (xi)|$.

_Proof._ Let $Phi(xi) = sum_j f_j nu_j (xi)$ and $Lambda(u) = sum_xi Phi(xi) hat(u)(xi)$, a linear functional with $Lambda(1) = Phi(0)$. Expanding $1 = g dot (1\/g)$ in characters gives $Lambda(1) = sum_xi hat((1\/g))(xi) Lambda(g chi_xi)$, so $|Phi(0)| <= A(1\/g) max_xi |Lambda(g chi_xi)|$. By the coefficients of $g$,
$ Lambda(g chi_xi) = a Phi(xi) + (1 - a) kappa / m sum_(i = 1)^m sum_(u != 0) Phi(xi + A_i^T u). $
Count the triples $(w', i, u)$ with $u != 0$ and $L(w') = xi + A_i^T u$ through $w = w' + u e_i$, which has value $xi$. Conversely, from a word $w$ of value $xi$ and weight $j$, the pairs $(i, u)$ give $w' = w + u e_i$ of weight $j + 1$ for the $(m - j)(B - 1)$ pairs with $w_i = 0$, weight $j - 1$ for the $j$ pairs with $u = w_i != 0$, and weight $j$ for the remaining $j (B - 2)$ pairs. Dividing by $m (B - 1)$, the double sum times $kappa\/m$ equals $sum_w ((1 - x_j) f_(j + 1) + x_j (1 - kappa) f_j + x_j kappa f_(j - 1))$ over words $w$ of value $xi$, $j = wt(w)$. Hence $Lambda(g chi_xi) = sum_j R_j nu_j (xi)$. $square$

No condition on the maps is needed. Section 7 is the case of unique descriptions, where $nu_j (xi) in {0, 1}$ for small $j$.

== The exact formula: proof of Proposition 11

$g >= delta$ is clear. The function $[y = 0]$ on $G_b$ has all coefficients $1\/B$, so $g$ has nonnegative coefficients and $A(g) = g(0) = 1$. Write $1\/g = integral_0^oo e^(-tau g) d tau$ and $sigma = tau (1 - delta)\/m$. Then $e^(-tau g(z)) = e^(-tau delta) product_i (1 + (e^(-sigma) - 1)[z_i = 0])$, and the factor has coefficient $c_0 = 1 - (1 - e^(-sigma))\/B > 0$ at $0$ and $c_1 = -(1 - e^(-sigma))\/B <= 0$ at every $u != 0$. So the coefficient of $e^(-tau g)$ at a frequency with $j$ nonzero blocks is $e^(-tau delta) c_0^(m - j) c_1^j$, whose sign $(-1)^j$ does not depend on $tau$. Integrating, the coefficient of $1\/g$ there has modulus $integral_0^oo e^(-tau delta) c_0^(m - j) |c_1|^j d tau$, and summing over the $binom(m, j) (B - 1)^j$ such frequencies,
$ A(1\/g) = integral_0^oo e^(-tau delta) (c_0 + (B - 1) |c_1|)^m d tau, quad c_0 + (B - 1)|c_1| = alpha - beta e^(-sigma). $
Expanding the $m$-th power and integrating termwise gives the sum in @intformula. $square$

Substituting $tau = m t$, $A(1\/g) = m integral_0^oo h(t)^m d t$ with $h(t) = alpha e^(-delta t) - beta e^(-t) > 0$. Since $h <= alpha e^(-delta t)$ is continuous, $m^(-1) ln A(1\/g) -> ln max_(t >= 0) h(t)$ as $m -> oo$ for fixed $b$ and $delta$; as $h(0) = 1$ and $h'$ changes sign at most once, the limit is positive exactly when $h'(0) > 0$, that is $delta < (B - 2)\/(2 (B - 1))$. Per bit the exponent is $b^(-1) log max h$; maximized over $b$ it is about $0.0068$, $0.070$ and $0.26$ at $delta = 0.4$, $0.2$, $0.01$ (floating point), well below the values of $E_q$ in Table 1.

== The ratio lemma and random maps: proof of Theorem 8

Fix $0 < delta < 1\/2$ and $b$ with $kappa = 1\/(2^b - 1) < 1 - 2 delta$, and let $a = (delta + kappa)\/(1 + kappa)$, so that $a - (1 - a) kappa = delta$ and $c = a\/(1 - a) = (delta + kappa)\/(1 - delta)$ satisfies $kappa < c < 1$. Let $Q(r, s) = (1 - s) r^2 - (c + (1 - kappa) s) r + kappa s$ for $0 <= s < 1$, let $s_b = (1 - c)\/(2 (1 - kappa))$, and define $u_(-1) = 0$, $u_0 = 1$ and
$ (1 - x_j) u_(j + 1) = (c + (1 - kappa) x_j) u_j - kappa x_j u_(j - 1), quad x_j = j\/m. $ <qshell>

*Lemma 11.2 (ratios).* (a) $Q(kappa, s) = kappa (kappa - c) < 0$, so $Q(dot, s)$ has real roots $rho_- (s) < kappa < rho_+ (s)$; $rho_+ (0) = c$, $rho_+$ is increasing, and $rho_+ (s) < 1$ for $s < s_b$. (b) If $x_j < s_b$ for $j <= J$, then $u_j > 0$ and $c <= u_(j + 1)\/u_j <= rho_+ (x_j)$ for $0 <= j <= J$.

_Proof._ (a) The value at $kappa$ is direct. At $s = 0$ the roots are $0$ and $c$. Implicit differentiation, with $partial_s Q = -(r + 1)(r - kappa)$ and $partial_r Q = (1 - s)(rho_+ - rho_-)$ at $r = rho_+$, gives $rho_+' = (rho_+ + 1)(rho_+ - kappa)\/((1 - s)(rho_+ - rho_-)) > 0$. Finally $Q(1, s) = 1 - c - 2 s (1 - kappa) > 0$ for $s < s_b$ while $1 > kappa > rho_-$, so $1 > rho_+$. (b) Let $r_j = u_(j + 1)\/u_j$; then $r_0 = c = rho_+ (0)$ and $r_j = F_(x_j)(r_(j - 1))$ for $j >= 1$, with $F_s (r) = (c + (1 - kappa) s - kappa s \/ r)\/(1 - s)$ increasing in $r > 0$. The fixed points of $F_s$ are the roots of $Q(dot, s)$. If $c <= r_(j - 1) <= rho_+ (x_(j - 1)) <= rho_+ (x_j)$ then $r_j <= F_(x_j)(rho_+ (x_j)) = rho_+ (x_j)$, and $r_j >= F_(x_j)(c) >= c$ because $(1 - kappa) + c - kappa\/c = (c - kappa)(1 + 1\/c) > 0$. Positivity of $u_(j + 1)$ follows. $square$

*Lemma 11.3 (from shells to a lower bound).* In the setting of Lemma 11.1 with this $a$, let $2 <= t < m$ with $(t - 1)\/m < s_b$, and suppose (i) no nonzero word of weight at most $t$ has value $0$, and (ii) $nu_t (xi) + nu_(t + 1)(xi) <= Lambda$ for every $xi$. Then $g >= delta$, $A(g) = 1$ and
$ A(1\/g) >= 1/(2 Lambda) product_(j = 0)^(t - 2) 1/(rho_+ (j\/m)). $

_Proof._ Take $f_j = (-1)^j u_j$ for $j <= t$ and $f_j = 0$ for $j > t$. Since $a = (1 - a) c$, @qshell gives $R_j = 0$ for $j < t$. As $(1 - a)(1 + c) = 1$, $|R_t| <= (1 - a)((c + x_t) u_t + x_t kappa u_(t - 1)) <= u_t + u_(t - 1) <= 2 u_(t - 1)$, using $u_t <= rho_+ (x_(t - 1)) u_(t - 1) <= u_(t - 1)$; also $|R_(t + 1)| = (1 - a) x_(t + 1) kappa u_t <= u_(t - 1)$ and $R_j = 0$ for $j >= t + 2$. By (i), $sum_j f_j nu_j (0) = 1$; by (ii), $|sum_j R_j nu_j (xi)| <= 2 Lambda u_(t - 1)$. Lemma 11.1 and Lemma 11.2(b) give the claim, as $u_(t - 1) = product_(j <= t - 2) r_j$. $square$

*Lemma 11.4 (random maps).* Let the linear map $L : G_b^m -> G_d$ be uniformly random (equivalently, the $A_i$ are independent and uniform), let $t + 1 <= m$, let $W = sum_(j = 0)^(t + 1) binom(m, j) (B - 1)^j$, and suppose $W <= 2^((1 - rho) d)$ with $0 < rho < 1$. Then with probability at least $1 - 2 dot 2^(-rho d)$, (i) holds and (ii) holds with $Lambda = 2^(floor(1\/rho))$.

_Proof._ For a fixed word $w != 0$, $L(w)$ is uniform, so (i) fails with probability at most $W 2^(-d) <= 2^(-rho d)$. Put $K' = floor(1\/rho)$. A set of more than $2^(K')$ words is not contained in an affine subspace of dimension $K'$, so a fibre violating (ii) contains $K' + 2$ affinely independent words $w_0, dots, w_(K' + 1)$ of weight at most $t + 1$, and $L$ vanishes on the $K' + 1$ linearly independent differences $w_k - w_0$; for a fixed tuple this has probability $2^(-d (K' + 1))$. There are at most $W^(K' + 2)$ tuples, so (ii) fails with probability at most $2^(d ((1 - rho)(K' + 2) - (K' + 1))) = 2^(d (1 - rho (K' + 2))) <= 2^(-rho d)$, as $rho (K' + 2) >= 1 + rho$. $square$

_Proof of Theorem 8._ The upper bound: for every $lambda > lambda^* (delta)$, $(1 - delta) Psi(lambda) < delta$ by monotonicity of $Psi$ (Lemma 4.4(d)), and Theorem 1′ gives $limsup_n n^(-1) log M_n (delta) <= lambda$. For the lower bound fix $b$ as above, $0 < tau < s_b$ and $0 < rho < 1$, let $V(tau) = H(tau) + tau log(B - 1)$, and take $d = n$,
$ m = floor((1 - rho) n \/ V(tau)), quad t = floor(tau m) - 1. $
For large $n$, $2 <= t < m$, $(t - 1)\/m < tau < s_b$, and $(t + 1)\/m <= tau < 1\/2 <= (B - 1)\/B$. The volume bound $sum_(j <= sigma m) binom(m, j) (B - 1)^j <= 2^(m V(sigma))$ for $sigma <= (B - 1)\/B$ (multiply the terms by $(sigma\/(B - 1))^j (1 - sigma)^(m - j)$, which is smallest at $j = sigma m$, and compare with the binomial theorem) and monotonicity of $V$ on $[0, (B - 1)\/B]$ give $W <= 2^(m V(tau)) <= 2^((1 - rho) n)$. By Lemma 11.4 some maps satisfy (i) and (ii), and Lemma 11.3 gives $g$ feasible for $M_n (delta)$ with
$ log A(1\/g) >= -1 - floor(1\/rho) + sum_(j = 0)^(t - 2) log(1\/rho_+ (j\/m)) >= -1 - 1\/rho + m integral_0^((t - 1)\/m) log(1\/rho_+ (s)) d s, $
since $log(1\/rho_+)$ is positive and decreasing on $[0, s_b)$. As $n -> oo$, $m\/n -> (1 - rho)\/V(tau)$ and $(t - 1)\/m -> tau$, so $liminf_n n^(-1) log M_n (delta) >= (1 - rho) integral_0^tau log(1\/rho_+) \/ V(tau)$. Let $rho -> 0$ and take the supremum over $tau$ and $b$. Finally $E_q (delta) > 0$: $kappa < 1 - 2 delta$ for large $b$, and then $rho_+ < 1$ on $[0, tau]$. $square$

== The window constant: proof of Theorem 9

(a) _Upper bound._ Fix $eta > 0$ and let $lambda = 2 (1 + eta) epsilon \/ ln(1\/epsilon)$ and $x = 2 lambda ln(1\/(2 lambda))$. When $ln(1\/epsilon) >= 4 (1 + eta)$, $ln(1\/(2 lambda)) >= ln(1\/epsilon)$, so $x >= 4 (1 + eta) epsilon$, and @phibound gives $1 - phi >= x - x^2\/2 >= 4 (1 + eta) epsilon (1 - 2 (1 + eta) epsilon) > 4 epsilon$ for small $epsilon$, as $y - y^2\/2$ increases on $[0, 1]$. Then $(1 - delta) phi < delta$ at $delta = 1\/2 - epsilon$, and Theorem 1 gives $limsup_n (ell\/(epsilon n)) ln M_n (1\/2 - epsilon) <= (ell \/ epsilon) lambda ln 2 = 2 (1 + eta)$.

_Lower bound._ Let $b = ceil(log(ell\/epsilon)) + 1$ and $tau = epsilon\/ell$, so $kappa <= 2^(1 - b) <= epsilon\/ell$ and $1 - c = (4 epsilon - 2 kappa)\/(1 + 2 epsilon) >= (4 - 2\/ell) epsilon\/(1 + 2 epsilon)$; for small $epsilon$, $tau < s_b$. The number $r^* = (c + s)\/(1 - s)$ satisfies $Q(r^*, s) = kappa s (1 + r^*) > 0$ and $r^* > kappa$, so $rho_+ (s) <= r^*$ and $ln(1\/rho_+ (s)) >= ln(1 - s) - ln(c + s) >= 1 - c - 3 s$ for $s <= 1\/2$. Hence $integral_0^tau ln(1\/rho_+) >= tau (1 - c) - 3 tau^2\/2$. Also $H(tau) <= tau log(e\/tau)$ and $log(B - 1) < b <= log(ell\/epsilon) + 2$, so $V(tau) <= tau (2 ell + 2 log ell + 4)$. By Theorem 8, which in natural logarithms reads $liminf_n n^(-1) ln M_n (delta) >= integral_0^tau ln(1\/rho_+) \/ V(tau)$,
$ liminf_n ell/(epsilon n) ln M_n (1\/2 - epsilon) >= ell/epsilon dot (tau (1 - c) - 3 tau^2 \/ 2) / V(tau) >= ((4 - 2\/ell)\/(1 + 2 epsilon) - 3\/(2 ell)) / (2 (1 + (log ell + 2)\/ell)), $
which tends to $2$ as $epsilon -> 0$.

(b) Let $b = 2 v >= 4$ be even, $E = E_0$, $a_0 = (1 - 2^(-v))\/2$; then $a_0 - (1 - a_0) kappa = (2^(v - 1) - 1)\/(2^v - 1) = 1\/2 - epsilon_b$, so in the notation above $delta = 1\/2 - epsilon_b$ and $a = a_0$. Take tags $G_p$, $m = 2^p$, $d = n - p$ and uniform maps $A_i : G_d -> G_b$. If (i) holds with $t >= 2$, the stack condition through $2$ holds, and Lemma 5.1(b), (c) and the identification above give $g_X >= 1\/2 - epsilon_b$ and $A(1\/g_X) >= A(1\/g)$; so Lemmas 11.3 and 11.4 apply with $d$ in place of $n$, except that $m$ must be a power of two. Let $tau_0 = epsilon_b \/ ell_b$, fix $rho$, choose $p$ with $(1 - rho) d \/ m in [V(tau_0), 3 V(tau_0))$ (possible for large $n$: take the largest $p$ with value at least $V(tau_0)$; then $2^p <= n\/V(tau_0)$, so $n - p > 3$, and one more step divides the value by $2 (n - p)\/(n - p - 1) < 3$), define $tau$ by $V(tau) = (1 - rho) d\/m$ and $t = floor(tau m) - 1$. Since $V(sigma) >= sigma (b - 1)$ and $V(tau_0) <= tau_0 (log(e\/tau_0) + b)$, $tau_0 <= tau <= tau_1 := 3 tau_0 (log(e\/tau_0) + b)\/(b - 1)$. As in (a), for every $tau in [tau_0, tau_1]$,
$ (integral_0^tau ln(1\/rho_+)) / V(tau) >= (1 - c - 3 tau_1 \/ 2) / (log(e\/tau_0) + b). $
Here $kappa <= 8 epsilon_b^2$, so $1 - c = (4 - o(1)) epsilon_b$; $b <= 2 ell_b$ and $log(e\/tau_0) = ell_b + O(log ell_b)$, so the denominator is $(3 + o(1)) ell_b$; and $tau_1 = O(epsilon_b \/ ell_b)$, which also gives $tau_1 < s_b$ for large $b$. Hence $liminf_n (ell_b\/(epsilon_b n)) ln I_n (1\/2 - epsilon_b) >= (1 - rho)(4\/3 - o(1))$ as $b -> oo$. For general small $epsilon$ take the even $b$ with $epsilon_b <= epsilon < epsilon_(b - 2)$; then $I_n (1\/2 - epsilon) >= I_n (1\/2 - epsilon_b)$ by monotonicity, $epsilon_b \/ epsilon > epsilon_b \/ epsilon_(b - 2) -> 1\/2$ and $ell_b \/ ell -> 1$, which gives $2\/3$. The upper bound is (a) and $I_n <= M_n$. $square$

The loss from $2$ to $4\/3$ comes from the alphabet: the floor $1\/2 - epsilon_b$ of $E_0$ forces $kappa approx 4 epsilon^2$, that is $b approx 2 ell$, whereas the optimal choice in (a) is $b approx ell + log ell$.

== Certificates at the floor one half

*Remark 11.5 (Reed–Solomon certificates).* Identify $G_b$ with the field of $B = 2^b$ elements, let $m = B$ and, for each field element $omega$, let $A_omega : G_b^h -> G_b$ be $x |-> sum_(k < h) omega^k x_k$. By the Vandermonde determinant every stack of at most $h$ of these maps is onto, which is the stack condition through $h$. If $2 t + 2 <= h$, Lemma 5.2(a) gives $nu_j (xi) <= 1$ for $j <= t + 1$, at most one such $j$ per $xi$, and $nu_j (0) = 0$ for $1 <= j <= t + 1$; so for $f$ supported on ${0, dots, t}$ Lemma 11.1 gives $A(1\/g) >= |f_0| \/ max_(j <= t + 1) |R_j|$. With $a = (B + 1)\/(2 B)$ the floor is exactly $1\/2$ and $g$ lives on $G_(h b)$ ($M$-type); with tags $G_b$ and $E$ the complement of $E_0$, $a = (1 + 2^(-b\/2))\/2$, the floor of $g_X$ is $(2^(b\/2) + 2)\/(2 (2^(b\/2) + 1)) > 1\/2$ on $G_(b + h b)$ ($I$-type). Optimizing $f$ by linear programming and rounding to rationals gives, in exact rational arithmetic (`Check.py`, which contains the vectors $f$),
#align(center, table(
  columns: 4,
  inset: 4pt,
  [$n$], [$(b, h, t)$ for $I_n$ / $M_n$], [lower bound for $I_n (1\/2)$], [lower bound for $M_n (1\/2)$],
  [$16$], [$(2, 4, 1)$ / $(4, 4, 1)$], [$1.7699$], [$3.4726$],
  [$64$], [$(8, 7, 2)$ / $(6, 10, 4)$], [$4.9825$], [$8.5334$],
  [$256$], [$(12, 20, 9)$ / $(9, 28, 13)$], [$17.0705$], [$24.4918$],
))
(the entries are truncated; both $I_n$ and $M_n$ are nondecreasing in $n$, via $X |-> X times G_1$ and $g |-> g compose pi$ for a coordinate projection $pi$). At $n = 16$ the $I$-certificate is weaker than $I_16 (1\/2) >= I_4 (1\/2) = 9\/4$, which holds since $X |-> X times G_1$ preserves $g_X$. For comparison, $D = 4, 10.7, 32$ and Proposition 10(a) gives $19.1$, $39.5$, $97.7$.

= Related work

Nikolski \[1\] introduced visibility constants for the inversion problem in commutative Banach algebras. For the measure algebra of an infinite locally compact abelian group his Theorem 3.2.2 shows $sup ||mu^(-1)|| >= 1\/(2 delta - 1)$ over measures of norm at most one with real Fourier transform in $[delta, 1]$, $1\/2 < delta <= 1$; by his Remark 3.2.3 the witnesses can be taken finitely supported, of the form $delta e + (1 - delta) tau * tilde(tau)$. Applied to $plus.o.big_(k >= 1) bb(F)_2$, whose finitely supported measures live on finite subgroups, this gives (as we read it) $sup_n M_n (delta) >= 1\/(2 delta - 1)$. Theorem 3 shows that the narrower class of normalized autocorrelations of sets with the same floor also attains this. His Lemma 4.1.1 gives $(|G|)^(1\/2)\/delta$ on finite abelian groups, and his Section 4 discusses exact visibility constants on finite groups. Ohrysko \[2\] solved Nikolski's norm-controlled inversion problem: for every $delta > 1\/2$ there is a bound independent of the group, for Fourier algebras of compact abelian groups (Theorem 2.9) and for measure algebras of every locally compact abelian group (Theorem 2.24), and norm control fails at $delta = 1\/2$ on every infinite compact abelian group (Theorem 3.1), by complex examples, with an explicit dyadic construction for infinite $2$-torsion. We did not find dimension-dependent rates on $bb(F)_2^n$ at or near $1\/2$ there. Ohrysko and Wasilewski \[3\] had earlier proved qualitative invertibility above $1\/2$ in measure algebras (as cited in \[2\]).

The stack condition asks that the stacked maps form a code of large dual distance; our constructions combine it with a pointwise floor, and in Section 8 with a sampled-word count that only needs pairwise rank. We are not aware of earlier uses of such tagged constructions or of local dual functionals for reciprocal norms.

= Lean formalization

The Lean 4 / Mathlib files (namespace `WalshInverseNorm`) formalize the finite and algebraic core. $bb(F)_2^d$ is `Cube d := Fin d → ZMod 2`, `wc g u` $= 2^(-d) sum_x g(x) chi_u (x)$ and `wnorm g` $= A(g)$. All $72$ listed theorems use only `propext`, `Classical.choice` and `Quot.sound` (`Axioms.lean` prints them); there is no `sorry`, no added axiom and no `native_decide`. Entries marked _(abstract form)_ are stated over an arbitrary finite index type, or for abstract sequences, rather than for the objects of the paper.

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
  [Section 4.1 split: charge budget, Hölder step, pairing], [`charge_budget`, `sigma_lower_phi`, `dual_of_sigma`], [`DualBound`],
  [Lemma 4.2; Lemma 4.3 (abstract form); Theorem 1′ (abstract form); Theorem 1′ on the cube], [`psi_pointwise`; `sigma_lower_psi`; `dual_abstract_psi`; `wnorm_inv_dual_psi`], [`DualBound`],
  [Lemma 4.4(e) (for $lambda = 1\/4$ only $Psi <= 1\/8$) and the bounds of Theorem 1′ for $delta > 1\/5$, $delta > 1\/9$], [`sixth_identity`, `psi_sixth`, `psi_sixth_attained`, `wnorm_inv_sixth`, `quarter_identity`, `psi_quarter`, `wnorm_inv_quarter_psi`], [`DualBound`],
  [@pointwise, @edges (abstract form); Proposition 4.1, Steps 1–2 (abstract form)], [`endpoint_quadratic`; `endpoint_half`], [`Endpoint`],
  [Recursion for $U_K$ (abstract form); @crossings (abstract form)], [`level_recursion`; `crossing_count`, `crossing_sum`], [`Profile`],
  [Proposition 10(a): crossings with constant one, closing algebra (abstract form)], [`crossing_count_one`, `crossing_sum_one`, `half_level_final`], [`Profile`],
  [@pairing], [`pairing_identity`, `pairing_identity_fun`], [`Profile`],
  [Lemma 6.1: summation (abstract form), collision sum, final algebra], [`series_lower`; `collision_sum`, `collision_le`; `above_algebra`], [`Above`],
  [Lemma 5.2(a); the functionals of Lemma 3.1(e) on descriptions; @coset], [`desc_unique`, `dualF_const`, `dualF_abs_le`, `dualF_pull`], [`Dual`],
  [Lemma 9.1; Theorem 6 on the tag-zero slice], [`core_prod`, `sub_dual_bound`; `signed_weights`], [`Dual`],
  [Lemma 7.1], [`shell_ratio`], [`Shell`],
  [Lemma 7.2 and its consequence, on the tag-zero slice], [`core_shell_tag`, `core_shell_none`, `shell_tags`, `shell_functional`, `shell_lower`, `shell_taper`, `window_lower_core`], [`Shell`],
)

*How the statements match.* `Smat δ g i j` is `wc ((g - δ)/(1 - δ)) (i + j)`; `resolvent_identity` states $delta v_i + (1 - delta) sum_j S_(i j) v_j = [i = 0]$ for $g$ without zeros; `Smat_psd` assumes $delta < 1$ and $g >= delta$; `Smat_colsum` assumes $0 <= delta <= hat(g)(0)$, $delta < 1$ and gives $sum_i |S_(i j)| = (A(g) - delta)\/(1 - delta)$. `dual_abstract` assumes, over a finite type `ι` with index $i_0$: $S$ symmetric positive semidefinite, $sum_i |S_(i j)| <= 1$, $delta v + (1 - delta) S v = e_(i_0)$, $delta < 1$, $0 < lambda < 1\/2$ and $(1 - delta) phi < delta$ (`phiL lam` is $phi$), and concludes $norm(v)_1 <= |iota|^lambda \/ (delta - (1 - delta) phi)$; `wnorm_inv_dual` is @dual. `dual_abstract` is proved as `dual_of_sigma` applied to `sigma_lower_phi`: `charge_budget` states $sum T_(i j) sqrt(P_i) sqrt(P_j) >= 0$ and $b + a <= 1$ for $T$ symmetric positive semidefinite with absolute column sums at most one and $P$ a probability vector; `sigma_lower_phi` and `sigma_lower_psi` are Lemma 4.3 with $phi$ and with $Psi$; `dual_of_sigma` takes any constant $c$ with $sum_(i, j) T_(i j) P_i^lambda P_j^(1 - lambda) >= -c$ for all such $T, P$ and $(1 - delta) c < delta$ and returns $norm(v)_1 <= |iota|^lambda\/(delta - (1 - delta) c)$. `psi_pointwise`, `sigma_lower_psi`, `dual_abstract_psi` and `wnorm_inv_dual_psi` take a number $Psi >= 0$ with $(t^(1 - lambda) - t^lambda)^2 <= Psi (1 + t)^2$ for all $t >= 1$; the supremum $Psi(lambda)$ is the least such number, so these are Lemma 4.2, Lemma 4.3 and Theorem 1′ (the supremum itself is not defined in Lean). `psi_sixth` and `psi_quarter` verify this hypothesis for $(lambda, Psi) = (1\/6, 1\/4)$ and $(1\/4, 1\/8)$, `psi_sixth_attained` is the equality at $t = 9 + 4 sqrt(5)$, and `wnorm_inv_sixth`, `wnorm_inv_quarter_psi` are the resulting bounds for $delta > 1\/5$ and $delta > 1\/9$. `dual_half_arith n` (for $n >= 16$, $delta >= 1\/2$) gives $(1 - delta) phi(1\/n) < delta$ and $(2^n)^(1\/n) \/ (delta - (1 - delta) phi(1\/n)) <= 8n\/(3 ln(n\/2))$; `wnorm_inv_le_half_floor` combines them, and `wnorm_inv_quarter` is Corollary 2(c). `endpoint_quadratic` assumes symmetric positive semidefinite $S$, symmetric $B >= |S|$ with unit column sums, $delta v + (1 - delta) S v = e_(i_0)$ with $v_(i_0) > 0$ and $0 < delta < 1$, and concludes $C >= 0$, $u^T B u <= u^T C u <= 1 - delta\/(1 - delta) + 1\/((1 - delta) L)$ and $delta P <= (1 - delta) B P + e_(i_0)\/L$, with $C = B + "diag"(s) S "diag"(s)$; `endpoint_half` is the case $delta = 1\/2$ with $u^T B u <= 2\/L$ and $sum_i (P_i - (B P)_i)_+ <= 2\/L$. `level_recursion` assumes $U_0 <= 0$, $r >= 0$ and $U_(k + 1) <= c + r(U_k + b_(k + 1))$. `crossing_count` bounds the number of integers $1 <= k <= K$ with $z_i <= k w$ and $(k - 1) w < z_j$ by $3 dot 2^((w + z_j - z_i)\/2)$ for $w >= 2$, and `crossing_sum` sums it against weights $mu_(i j) >= 0$; `crossing_count_one` and `crossing_sum_one` are the same with constant $1$ (Section 8.3), and `half_level_final` assumes $L > 0$, $U_0 <= 0$, $U_(k + 1) <= 2\/L + U_k + b_(k + 1)$, $sum_(k < K) b_(k + 1) <= 2^(1 + w\/2)\/L$ and $U_K >= 1 - epsilon$ with $epsilon < 1$, and concludes $L <= (2K + 2^(1 + w\/2))\/(1 - epsilon)$. `series_lower` assumes $0 <= r < 1$, $m > 0$, $|f_j| <= 1$ and $f_j >= 1 - j(j - 1)\/m$ for $j <= t$, and bounds $sum' r^j f_j$ from below; `above_algebra` converts the bound to @above. In `Dual.lean` and `Shell.lean` the tags form a finite type `ι`, the maps are `A i : Cube d → Cube b` with transposes `At i : Cube b →+ Cube d`; `StackRank At (2*t+2)` is the stack condition; `dualF` is the functional of descriptions; `prodW (cmean ν)` are the product weights of Section 9 and `lenW φ` weights depending only on the length. `shell_functional` assumes the stack condition, $phi_l = 0$ for $l >= t$, $hat(h)(0) = 0$ and $hat(h)(v) = kappa$ for $v != 0$, and a bound $K_0$ on the one-step expressions, and concludes $|cal(F)(P (alpha_0 + beta_0 sum_i h(A_i dot)))| <= K_0 A(P)$; `shell_taper` proves that bound for the tapered weights from @shell, and `window_lower_core` combines them into $1 <= (1 - a)(2\/t)(1 - eta)^(floor(t\/2) - 1) A(1\/g)$ with $m = |iota|$ and $hat(h)(v) = 1\/(2^b - 1)$; besides the stack condition, @shell and $u_0 = 1$, it assumes $3 <= t <= m$ and $0 <= u_(j - 1)$, $0 <= u_j <= (1 - eta)^j$ for $j <= t$. These bounds follow from the conclusion of `shell_ratio` (Lemma 7.1), but the two theorems are not chained in Lean. `shell_ratio` is Lemma 7.1 for a sequence stored with a shift ($U(j + 1) = u_j$). `signed_weights` assumes $sum_j W_j = 1$ and $W_j = W_j dot H(A_(tau(j)) dot)$ and concludes $1 <= rho^t A(H) sum_j A(W_j)$.

*Not formalized.* The limits: @riemann, the asymptotic estimates in Sections 6–8 and the choice of parameters there; Corollary 2(a) as a limit (Lemma 3.4 is formalized) and Corollary 2(d); Steps 3–5 of Proposition 4.1; the probabilistic existence of maps (Lemma 5.2(b),(c), the union bounds, Hoeffding's inequality, @mgf, Markov's inequality, the sampled-word count and the moment bound for the remainder); the collision estimate $(-1)^j F(H^j) >= 1 - j(j - 1)\/m$ and the law of $hat(H^j)$ (Lemma 5.1(a)); the geometry of tagged masks (Lemma 5.1(b)–(d)) and the identification of $A(1\/g_X)$ with a function on $G_p times G_d$; the facts about $E_0$ (Lemma 5.3) and about the Hamming ball, which `Check.py` verifies for small $b$; the reduction of Theorem 6 to the tag-zero slice; Remark 9.2; Proposition 7; and the results of \[1, 2\]. Of the new results, the following are not formalized: the definition of $Psi$ as a supremum and Lemma 4.4(a)–(d), (f) (of (e), only $Psi(1\/6) = 1\/4$ and the inequality $Psi(1\/4) <= 1\/8$ are; equality at $t = 7 + 4 sqrt(3)$ is not); Remarks 4.5 and 4.6; in Proposition 10(a) the level and edge setup at $delta = 1\/2$ (it repeats Section 8.1, whose abstract form is formalized), and Proposition 10(b) and Remark 8.1, which are exact computations in `Check.py`; Proposition 11; all of Section 11 (Lemmas 11.1–11.4, Theorems 8 and 9, Remark 11.5); Proposition 12 and Remarks 10.1, 10.2; and \[4\]. These proofs are given in full in the text.

_Finite checks._ The script `Check.py` uses only the Python standard library, exact rational arithmetic where no roots or logarithms occur, and runs in about five seconds. It checks @acf; Lemma 3.4 and the elementary bound; Proposition 4.1 step by step on random admissible tables of two to five bits; all masks on three bits with $g_X >= 1\/2$; every step of the proof of Theorem 1 (exact @res and positivity, then @budget, the Hölder step, the two-point maximum, the pairing and @dual) on random admissible tables for six floors and five values of $lambda$; the parameter arithmetic of Corollary 2(b) for $16 <= n < 3000$ and $n = 10^4, dots, 10^(12)$, and of Corollary 2(d) on a grid of $epsilon$ (evaluated in floating point, as a check of the exact proofs); @pointwise and the identity in @edges exactly, and the recursion and @crossings in floating point, on random tables near $1\/2$; the sums in @riemann against the integral up to the actual cutoffs for $n = 2^(20), dots, 2^(200)$, together with the cutoffs $J\/D$; Lemma 5.3 for $b = 2, 4, 6$ and Lemmas 7.1–7.2 numerically for $b = 14, dots, 20$; the algebra of Lemma 6.1 exactly; Lemma 9.1 on two small instances; the ball facts for $b <= 10$; Proposition 7; Lemma 4.4 (the two expressions, $Psi < phi$, monotonicity, (c), the identities in (e) exactly, (f)) and $lambda^*$; every step of the proof of Theorem 1′ on random tables for six floors down to $1\/10$ and six values of $lambda$; the tree identity of Remark 4.6 node by node; Lemma 11.1 exactly on random small instances; @intformula exactly against brute force, and the product-family exponents after it; Lemma 11.2 along the recurrences; Table 1; the explicit bound in the proof of Theorem 9(a); @allhalf on a grid, the values in Proposition 10(b) by exhaustion and the witnesses of Remark 8.1; the certificates of Remark 11.5 exactly, with the stack condition for $(b, h) = (2, 4), (4, 4)$; and Proposition 12(b), Remark 10.1 and Proposition 12(c) for all sets on three bits. The exhaustive computation of $I_n (1\/2)$, $n <= 4$, is the proof of Proposition 10(b), and the exact certificate values are those stated in Remark 11.5; nothing else in the script is part of a proof.

= References

\[1\] N. Nikolski. _In search of the invisible spectrum._ Annales de l'Institut Fourier 49(6), 1999, pp. 1925–1998. \
\[2\] P. Ohrysko. #link("https://arxiv.org/abs/2609.27714")[_Norm-controlled inversion in measure algebras._] arXiv:2609.27714, 2026. \
\[3\] P. Ohrysko and M. Wasilewski. #link("https://arxiv.org/abs/1808.06225")[_Inversion problem in measure and Fourier–Stieltjes algebras._] Journal of Functional Analysis, doi:10.1016/j.jfa.2019.108399; arXiv:1808.06225, 2018. \
\[4\] N. Linial, S. Mendelson, G. Schechtman and A. Shraibman. _Complexity measures of sign matrices._ Combinatorica 27(4), 2007, pp. 439–463.
