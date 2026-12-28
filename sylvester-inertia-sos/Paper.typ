#let author = "Daniel Berlin"
#let title = "Exact Sum-of-Squares Degree of Sylvester's Law of Inertia and Quantitative Archimedean Phase Transitions"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.88in, y: 0.72in), numbering: "1")
#set text(size: 10pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.51em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.2pt)
#show heading.where(level: 2): set text(size: 10.6pt)
#show heading.where(level: 3): set text(size: 10pt)

#let RR = $bb(R)$
#let CC = $bb(C)$
#let EE = $bb(E)$
#let tEE = $tilde(bb(E))$
#let calS = $cal(S)$
#let calI = $cal(I)$
#let calH = $cal(H)$
#let calP = $cal(P)$
#let bbS = $bb(S)$
#let Tr = $op("Tr")$
#let rank = $op("rank")$
#let diag = $op("diag")$
#let im = $op("im")$
#let GL = $op("GL")$
#let Sym = $op("Sym")$
#let End = $op("End")$
#let Unif = $op("Unif")$
#let Haar = $op("Haar")$
#let Wg = $op("Wg")$
#let loops = $op("loops")$
#let spn = $op("span")$
#let arcsinh = $op("arcsinh")$
#let degSoS = $deg_(upright("SoS"))$
#let WRank = $upright("WRank")$
#let TFrame = $upright("TFrame")$
#let NormWRank = $upright("NormWRank")$
#let ind = $bold(1)$

#align(center)[
  #text(size: 14.2pt, weight: "bold", hyphenate: false)[
    Exact Sum-of-Squares Degree of Sylvester's Law of Inertia \
    and Quantitative Archimedean Phase Transitions
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/sylvester-inertia-sos")[github.com/dberlin/random-agent-research/sylvester-inertia-sos]]
]

#v(0.42em)

*Abstract.* We completely determine the Sum-of-Squares (SoS) proof complexity of *Sylvester's Law of Inertia*—the purely real semi-algebraic principle stating that a symmetric matrix $A in RR^(n times n)$ with positive inertia $n_+ (A) > p$ admits no indefinite symmetric factorization $calS(A, p, q) : X_+ X_+^T - X_- X_-^T = A$ ($X_+ in RR^(n times p)$, $X_- in RR^(n times q)$)—and establish exact, zero-gap quantitative Archimedean phase transitions for both norm-constrained Sylvester $calS_R (n, p, q)$ and Kunisky–Yu's Norm-Constrained Weak Rank Principle $NormWRank_r^(n, B) (I_n)$ (`arXiv:2611.05250v1`). Whenever $p + q >= rank(A)$, $calS(A, p, q)$ is satisfiable over $CC$ (Nullstellensatz and Polynomial Calculus degree $infinity$), interpolating between the Tight Frame Principle ($q = 0$, degree $4$) and Weak Rank ($q >= p$, degree $2p + 2$). We prove five main results:
(1) *Dual upper bounds (Theorem 1):* For every symmetric $A$ with $n_+ (A) > p$ and all $n > p >= 0$, $q >= 0$, $degSoS(calS(A, p, q)) <= min(2p + 2, 4q + 4)$.
(2) *Complete exact SoS degree for all $q >= 0$ (Theorem 2 & Proposition 3):* For every symmetric positive semidefinite (PSD) $A$ with $rank(A) > p$ and all $n > p >= 0$, $q >= 0$ ($p + q >= 1$), $degSoS(calS(A, p, q)) = min(2p + 2, 4q + 4)$—producing a sharp $+4$ staircase $4 -> 8 -> 12 -> dots.c -> 4q + 4$ for $p >= 2q + 1$, strictly doubling the Weak Rank pullback lower bound $2q + 2$ across all $1 <= q < p$—proved via a uniform $O(p)$-Weingarten pseudo-expectation with bounded-spectrum random $X_- = R Y$ and a modification-free Fischer + Weyl FFT/SFT Stiefel non-vanishing theorem. We also prove an exact degree-$8$ barrier (Proposition 3) whenever $X_-^T X_- = B succ 0$ is fixed, explaining structurally why a full-dimensional random $X_-$ is essential to surpass degree $8$.
(3) *Exact degree-$4$ phase transition of $NormWRank_r^(n, B) (I_n)$ and general-$q$ $calS_R (n, p, q)$ (Theorem 4 & Corollary 4b):* We close Kunisky–Yu's degree-$4$ gap with zero slack at $B_* (n, r) := 2n + 4 R_( *, 4 )^2 (n, r)$ (including the exact equality endpoint $B = B_* (n, r)$, improving their degree-$4$ threshold from $Theta(sqrt(n))$ to $Theta(n)$ for fixed $r$), and show that the degree-$4$ threshold $R_( *, 4 )^2 (n, p)$ of $calS_R (n, p, q)$ is completely independent of $q >= 1$.
(4) *Shifted-Chebyshev degree-$4 D$ refutation (Theorem 5):* A 5-line shifted-Chebyshev + Lagrange matrix-SoS identity yields $degSoS(NormWRank_r^(n, B) (I_n)) <= degSoS(calS_R (n, r, r)) <= 4 ceil(1/2 sqrt(R^2 + 1) arcsinh(sqrt(r \/ (n - r))))$, strictly improving Kunisky–Yu Theorem 2.6 for all $R^2 >= r$ and collapsing the $B = C n$, fixed-$r$ degree from $O(sqrt(C n) log C)$ to $O(sqrt(C r)) = O(1)$.
(5) *Exact degree-$6$ phase transition & complete ${4, 6, 8}$ phase diagram of $calS_R (n, p, 1)$ (Theorem 6 & Corollary 6b):* For all $n > p >= 3$, we determine the exact degree-$6$ threshold $R_( *, 6 )^2 (n, p) = max(R_(upright("B3"))^2 (n, p), R_(upright("B4"))^2 (n, p))$ across all $R^2 >= 0$ (including both equality endpoints), revealing a sharp mechanism crossover between $p in {3, 4, 5}$ and $p >= 6$ (exact tie $2$ at $(6, 5)$) and implying $R^2 >= R_( *, 6 )^2 (n, p) => degSoS(calS_R (n, p, q)) >= 8$ for all $q >= 1$.

= Introduction, notation, and main results

Given a real symmetric matrix $A in RR^(n times n)$, let $(n_+ (A), n_- (A), n_0 (A))$ denote its *inertia*—the numbers of positive, negative, and zero eigenvalues of $A$, respectively, so $n_+ (A) + n_- (A) + n_0 (A) = n$ and $rank(A) = n_+ (A) + n_- (A)$. *Sylvester's Law of Inertia* asserts that whenever $n_+ (A) > p$, the quadratic polynomial system
$ calS(A, p, q) : quad X_+ X_+^T - X_- X_-^T = A, quad X_+ in RR^(n times p), quad X_- in RR^(n times q), $
has no real solution. We also study its norm-constrained (Archimedean) version
$ calS_R (n, p, q) : quad X_+ X_+^T - X_- X_-^T = I_n, quad norm(X_-)_F^2 <= R^2, $
together with Kunisky and Yu's \[1\] *Norm-Constrained Weak Rank Principle*
$ NormWRank_r^(n, B) (I_n) : quad X Y^T = I_n, quad norm(X)_F^2 + norm(Y)_F^2 <= B, quad X, Y in RR^(n times r). $

For a system $calS$ of real polynomial equalities ${h_r (z) = 0}$ and inequalities ${g_s (z) >= 0}$ in variables $z$, a *degree-$2d$ SoS refutation* is an algebraic identity
$ -1 = sigma_0 (z) + sum_s sigma_s (z) g_s (z) + sum_r tau_r (z) h_r (z), $
where $sigma_0, sigma_s$ are sums of squares of real polynomials, $tau_r$ are real polynomials, and every summand on the right-hand side has total degree at most $2d$. We denote by $degSoS(calS)$ the minimum even integer $2d >= 0$ for which a degree-$2d$ SoS refutation exists. By standard duality (Lasserre \[4\], Parrilo \[5\]), $degSoS(calS) > 2d$ if and only if there exists a *degree-$2d$ pseudo-expectation*—a linear functional $tEE : RR[z]_(<= 2d) -> RR$ with $tEE[1] = 1$ that vanishes on the truncated ideal $calI_(<= 2d) = chevron.l h_r chevron.r_(<= 2d)$ and satisfies $tEE[f^2] >= 0$ for all $deg(f) <= d$ and $tEE[f^2 g_s] >= 0$ for all $deg(f^2 g_s) <= 2d$.

*Boundary convention ($p = q = 0$).* When $p = q = 0$, the system $calS(A, 0, 0)$ has zero variables and constant constraints $-A_(i j) = 0$ of degree $0$. Since $n_+ (A) > 0$, at least one entry $A_(i j)$ is nonzero, so $-1$ is a constant multiple of $-A_(i j)$ and $degSoS(calS(A, 0, 0)) = 0$.

== Prior work and motivation

Kunisky and Yu \[1\] initiated a systematic study of the SoS proof complexity of fundamental linear-algebraic principles:
- *Weak Rank Principle* ($WRank_r^n (A)$: $X Y^T = A$ with $X, Y in RR^(n times r)$ and $rank(A) > r$): exact SoS degree $2r + 2$ (\[1, Theorem 2.1\]).
- *Tight Frame Principle* ($TFrame_r^n$: $X X^T = I_n$ with $X in RR^(n times r)$ and $n > r >= 1$): degree $4$ (\[1, Theorem 2.2\]).
- *Norm-Constrained Weak Rank* ($NormWRank_r^(n, B) (I_n)$): Kunisky and Yu proved non-matching quantitative trade-offs (\[1, Theorems 2.6 and 2.9\]): a degree-$4 D$ upper bound whenever $(n - r) sinh^2 ((2 D - 1) arcsinh(2 \/ sqrt(B - 2n))) > (B - 2n)\/4$ (giving $O_C (sqrt(n) log C)$ for $2n < B = C n$ and degree $4$ only for $B < 2n + 4 sqrt(n - r)$), and an existential lower bound preserving degree $2r + 2$ for sufficiently large $B$.

Sylvester's Law of Inertia $calS(A, p, q)$ interpolates directly between Tight Frame ($q = 0$, degree $4$) and Weak Rank ($q >= p$, degree $2p + 2$), and exhibits three striking phenomena absent from unbounded Weak Rank:
1. *Purely real (semi-algebraic) character:* Whenever $p + q >= rank(A)$ (e.g., $A = I_(p+1)$, $q = 1$), $calS(A, p, q)$ is satisfiable over $CC$ (e.g., $X_+ = binom(I_p, 0)$ and $y = (0, dots, 0, upright(i))^T$), so its Nullstellensatz and Polynomial Calculus degrees are $infinity$.
2. *Sharp $+4$ staircase in $q$:* Every increment $q -> q + 1$ raises the asymptotic SoS degree discontinuously by $+4$ ($4 -> 8 -> 12 -> 16 -> dots.c -> 4q + 4$ for $p >= 2q + 1$), strictly doubling the Weak Rank pullback lower bound $2q + 2$ across all $1 <= q < p$.
3. *Zero-gap quantitative Archimedean phase diagrams:* Under the quadratic norm bound $norm(X_-)_F^2 <= R^2$ (or $norm(X)_F^2 + norm(Y)_F^2 <= B$), we obtain exact zero-gap degree-$4$ thresholds for both $NormWRank_r^(n, B) (I_n)$ and $calS_R (n, p, q)$, a $q$-independent shifted-Chebyshev degree-$4 D$ upper bound collapsing the $B = C n$, fixed-$r$ degree to $O(sqrt(C r)) = O(1)$, and for $calS_R (n, p, 1)$ the *first complete, exact, zero-gap SoS phase diagram across all degrees* (${4, 6, 8}$) with a sharp representation-theoretic crossover between $p <= 5$ and $p >= 6$.

== Main results

Table 1 summarizes our theorems and exact hypotheses.

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (0.95in, 1.45in, 1.45in, 2.75in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.3pt,
  [*Result*], [*System / $A$*], [*Parameters*], [*Exact SoS degree / bound*],
  [Theorem 1], [$calS(A, p, q)$, sym. $n_+ (A) > p$], [$n > p >= 0$, $q >= 0$], [$degSoS <= min(2p + 2, 4q + 4)$],
  [Theorem 2], [$calS(A, p, q)$, PSD $rank(A) > p$], [$n > p >= 0$, $q >= 0$, $p + q >= 1$], [$degSoS = min(2p + 2, 4q + 4)$ (exact for *all* $q$)],
  [Theorem 2 (sym.)], [$calS(A, p, q)$, sym. $n_+ (A) > p$], [$q >= n_- (A)$, $q' := q - n_- (A)$], [$in [min(2p + 2, 4q' + 4), min(2p + 2, 4q + 4)]$; $= 2p + 2$ if $2q' + 1 >= p$],
  [Proposition 3], [$calS(I_n, p, q)$ + $X_-^T X_- = B succ 0$], [$1 <= q < p < n$], [$degSoS <= 8$ (structural fixed-$B$ barrier)],
  [Theorem 4], [$NormWRank_r^(n, B) (I_n)$], [$n > r >= 2$, $B in RR$], [$= 2$ ($B < 2n$); $= 4$ ($2n <= B < B_*$); $>= 6$ ($B >= B_*$, incl. $B = B_*$)],
  [Corollary 4b], [$calS_R (n, p, q)$], [$n > p >= 2$, $q >= 1$, $R >= 0$], [$= 4$ iff $R^2 < R_( *, 4 )^2 (n, p)$; $>= 6$ iff $R^2 >= R_( *, 4 )^2 (n, p)$ (indep. of $q$)],
  [Theorem 5], [$NormWRank_r^(n, B)$ & $calS_R (n, r, q)$], [$n > r >= 1$, $q >= 1$, $R > 0$], [$degSoS <= 4 ceil(1/2 sqrt(R^2 + 1) arcsinh(sqrt(r \/ (n - r))))$],
  [Theorem 6], [$calS_R (n, p, 1)$], [$n > p >= 3$, $R >= 0$], [$= 4$ ($R^2 < R_( *, 4 )^2$); $= 6$ ($R_( *, 4 )^2 <= R^2 < R_( *, 6 )^2$); $= 8$ ($R^2 >= R_( *, 6 )^2$)],
  [Corollary 6b], [$calS_R (n, p, q)$], [$n > p >= 3$, $q >= 1$], [$R^2 >= R_( *, 6 )^2 (n, p) => degSoS(calS_R (n, p, q)) >= 8$],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Summary of exact SoS degree theorems and quantitative Archimedean phase transitions.]
]
]

*Theorem 1 (Dual Upper Bounds for Arbitrary Symmetric $A$).* _For all integers $n > p >= 0$, $q >= 0$, and every symmetric matrix $A in RR^(n times n)$ with positive inertia $n_+ (A) > p$,_
$ degSoS(X_+ X_+^T - X_- X_-^T = A) <= min(2p + 2, 4q + 4). $
_In particular, $q = 0$ recovers the degree-$4$ Tight Frame refutation \[1, Theorem 2.2\], and for every fixed $q >= 0$ the SoS degree is bounded by the constant $4q + 4$, independent of $p$ and $n$._

*Theorem 2 (Complete Exact SoS Degree of Sylvester's Law of Inertia for All $q >= 0$).* _Let $n > p >= 0$ and $q >= 0$ be integers with $p + q >= 1$. For every symmetric positive semidefinite matrix $A in RR^(n times n)$ with $rank(A) > p$,_
$ degSoS(calS(A, p, q)) = degSoS(X_+ X_+^T - X_- X_-^T = A) = min(2p + 2, 4q + 4). $
_More generally, for every arbitrary symmetric matrix $A in RR^(n times n)$ with positive inertia $n_+ (A) > p$ and negative inertia $n_- (A) <= q$, setting $q' := q - n_- (A)$ (with $p + q' >= 1$),_
$ min(2p + 2, 4q' + 4) <= degSoS(calS(A, p, q)) <= min(2p + 2, 4q + 4), $
_with exact equality $degSoS(calS(A, p, q)) = 2p + 2$ whenever $2q' + 1 >= p$._

*Proposition 3 (Degree-$8$ Barrier for Fixed $X_-^T X_- = B$).* _Let $1 <= q < p < n$, and let $B in RR^(q times q)$ be any fixed symmetric positive definite matrix. Then the augmented system $calS(I_n, p, q) union {X_-^T X_- = B}$ admits an explicit degree-$8$ SoS refutation (independent of $q$, $p$, $n$, and $B$)._

*Theorem 4 (Exact Degree-$4$ Phase Transition of $NormWRank_r^(n, B) (I_n)$).* _Let $n > r >= 1$ be integers and $B in RR$. For $r >= 2$, define_
$ R_( *, 4 )^2 (n, r) := (n - r + sqrt((n - r)(n r - r))) / (r - 1), quad B_* (n, r) := 2n + 4 R_( *, 4 )^2 (n, r). $
_Then:_
1. _If $B < 2n$, then $degSoS(NormWRank_r^(n, B) (I_n)) = 2$._
2. _If $r = 1$ and $B >= 2n$, then $degSoS(NormWRank_1^(n, B) (I_n)) = 4$._
3. _If $r >= 2$ and $2n <= B < B_* (n, r)$, then $degSoS(NormWRank_r^(n, B) (I_n)) = 4$._
4. _If $r >= 2$ and $B >= B_* (n, r)$—including the exact equality endpoint $B = B_* (n, r)$, even under the equality constraint $norm(X)_F^2 + norm(Y)_F^2 = B$—then $degSoS(NormWRank_r^(n, B) (I_n)) >= 6$._

*Corollary 4b (Exact Degree-$4$ Threshold of General-$q$ $calS_R (n, p, q)$).* _For all integers $n > p >= 2$, all $q >= 1$, and all $R >= 0$, $calS_R (n, p, q)$ admits a degree-$4$ SoS refutation if and only if $R^2 < R_( *, 4 )^2 (n, p)$ (completely independent of $q$); for all $R^2 >= R_( *, 4 )^2 (n, p)$ (including $R^2 = R_( *, 4 )^2 (n, p)$, even under $norm(X_-)_F^2 = R^2$), $degSoS(calS_R (n, p, q)) >= 6$._

*Theorem 5 (Shifted-Chebyshev Degree-$4 D$ Upper Bound for $NormWRank$ and $calS_R$).* _Let $n > r >= 1$, $q >= 1$, $D >= 1$ be integers and $R > 0$ (with $B := 2n + 4 R^2 > 2n$). Whenever_
$ (n - r) sinh^2 (2 D arcsinh(1 / R)) > r, $
_both $calS_R (n, r, q)$ and $NormWRank_r^(n, B) (I_n)$ admit an explicit degree-$4 D$ SoS refutation. In particular,_
$ degSoS(NormWRank_r^(n, B) (I_n)) <= degSoS(calS_R (n, r, r)) <= 4 ceil(1/2 sqrt(R^2 + 1) arcsinh(sqrt(r / (n - r)))). $

Compared to Kunisky–Yu \[1, Theorem 2.6\]—which requires $(n - r) sinh^2 ((2 D - 1) arcsinh(1 \/ R)) > R^2$—Theorem 5 simultaneously upgrades $(2 D - 1) -> 2 D$ and replaces $R^2$ by $r$, strictly dominating \[1, Theorem 2.6\] whenever $R^2 >= r$. In the linear-norm regime $B = C n$ ($R^2 = ((C - 2)\/4) n$) with $r <= n \/ 2$, Theorem 5 collapses the SoS degree from $O(sqrt(C n) log C)$ to $O(sqrt(C r))$—*constant degree independent of $n$ for fixed $r$*.

*Theorem 6 (Exact Degree-$6$ Phase Transition & Complete ${4, 6, 8}$ Phase Diagram of $calS_R (n, p, 1)$).* _For all integers $n > p >= 3$, define the two degree-$6$ quadratic polynomials_
$ Q_(upright("B3")) (t) := (p - 2) t^2 - 3(n - p) t - n(n - p), quad Q_(upright("B4")) (t) := (p - 1) t^2 - 4(n - p) t - (n + 2)(n - p), $
_with unique positive roots_
$ R_(upright("B3"))^2 (n, p) &:= (3(n - p) + sqrt((n - p)(9(n - p) + 4n(p - 2)))) / (2(p - 2)), \
  R_(upright("B4"))^2 (n, p) &:= (2(n - p) + sqrt((n - p)(4(n - p) + (n + 2)(p - 1)))) / (p - 1). $
_Set_
$ R_( *, 6 )^2 (n, p) := max(R_(upright("B3"))^2 (n, p), R_(upright("B4"))^2 (n, p)) = cases(
  R_(upright("B3"))^2 (n, p) & "if" p in {3, 4, 5},
  R_(upright("B4"))^2 (n, p) & "if" p >= 6,
) $
_where the inequality between $R_(upright("B3"))^2$ and $R_(upright("B4"))^2$ is strict for every $(n, p) != (6, 5)$, with an exact tie $R_(upright("B3"))^2 (6, 5) = R_(upright("B4"))^2 (6, 5) = 2$, and $R_( *, 4 )^2 (n, p) < R_( *, 6 )^2 (n, p)$ strictly for all $n > p >= 3$. Then for every real $R >= 0$,_
$ degSoS(calS_R (n, p, 1)) = cases(
  4 & "if" 0 <= R^2 < R_( *, 4 )^2 (n, p),
  6 & "if" R_( *, 4 )^2 (n, p) <= R^2 < R_( *, 6 )^2 (n, p),
  8 & "if" R^2 >= R_( *, 6 )^2 (n, p),
) $
_including both exact equality endpoints $R^2 = R_( *, 4 )^2 (n, p)$ and $R^2 = R_( *, 6 )^2 (n, p)$ (even under $norm(y)_2^2 = R^2$)._

*Corollary 6b (General-$q$ Quantitative Degree-$6$ Lower Bound).* _For all $q >= 1$ and $n > p >= 3$, $R^2 >= R_( *, 6 )^2 (n, p) => degSoS(calS_R (n, p, q)) >= 8$._

= Preliminaries: Reduction to $A = I_m$

Let $A in RR^(n times n)$ be symmetric with inertia $(m, n_-, n_0)$, where $m := n_+ (A) > p$, $n_- := n_- (A)$, and $n_0 := n_0 (A) = n - m - n_-$. Write an orthogonal diagonalization $A = Q diag(D_+, -D_-, 0_(n_0)) Q^T$, where $Q in O(n)$, $D_+ = diag(mu_1, dots, mu_m) succ 0$, $D_- = diag(lambda_1, dots, lambda_(n_-)) succ 0$, and $0_(n_0)$ is omitted when $n_0 = 0$.

- *Upper-bound reduction (arbitrary symmetric $A$):* The degree-$1$ linear map $tilde(X)_plus.minus := D_+^(-1\/2) (Q^T X_plus.minus)_([m], :)$ maps $Q^T (X_+ X_+^T - X_- X_-^T - A) Q = 0$ on the top-left $m times m$ block to $tilde(X)_+ tilde(X)_+^T - tilde(X)_- tilde(X)_-^T = I_m$, so $degSoS(calS(A, p, q)) <= degSoS(calS(I_m, p, q))$.
- *Exact equivalence for PSD $A$ ($n_- = 0$, $rank(A) = m > p$):* The degree-$1$ linear substitution $X_+ = Q binom(D_+^(1\/2) tilde(X)_+, 0_(n_0 times p))$, $X_- = Q binom(D_+^(1\/2) tilde(X)_-, 0_(n_0 times q))$ pulls back $calS(A, p, q)$ to $calS(I_m, p, q)$, so $degSoS(calS(A, p, q)) = degSoS(calS(I_m, p, q))$.
- *Lower-bound reduction for general symmetric $A$ with $q >= n_- (A)$:* Let $q' := q - n_- (A) >= 0$. Under the degree-$1$ affine substitution (in the three-block decomposition $RR^m plus.o RR^(n_-) plus.o RR^(n_0)$)
  $ Q^T X_+ = mat(D_+^(1\/2) tilde(X)_+; 0_(n_- times p); 0_(n_0 times p)), quad Q^T X_- = mat(D_+^(1\/2) tilde(X)_-, 0_(m times n_-); 0_(n_- times q'), D_-^(1\/2); 0_(n_0 times q'), 0_(n_0 times n_-)), $
  the negative block $-D_-$ cancels identically, yielding $degSoS(calS(A, p, q)) >= degSoS(calS(I_m, p, q'))$.

= Dual upper bounds: Proof of Theorem 1

By Section 2, it suffices to prove $degSoS(calS(I_m, p, q)) <= min(2p + 2, 4q + 4)$ for $m > p >= 0$ and $q >= 0$. Let $calI := chevron.l X_+ X_+^T - X_- X_-^T - I_m chevron.r$.

== Part A: Degree-$2p + 2$ upper bound

If $p = q = 0$, $degSoS = 0 <= 2$. If $p = 0, q >= 1$, tracing $-X_- X_-^T - I_m = 0$ gives $m + norm(X_-)_F^2 in calI_(<= 2)$.

Assume $p >= 1$. Restricting to the top-left $(p + 1) times (p + 1)$ principal block, assume $m = p + 1$, $X_+ in RR^((p+1) times p)$, $X_- in RR^((p+1) times q)$. Define the degree-$p$ vector of signed $p times p$ minors $v_i (X_+) := (-1)^i det(X_+^((-i)))$ ($i in [p + 1]$), where $X_+^((-i))$ deletes row $i$ of $X_+$.
1. *Kernel identity:* By Laplace expansion with two identical columns, $v^T X_+ = 0$ identically, so $-norm(v)_2^2 - norm(X_-^T v)_2^2 = v^T (X_+ X_+^T - X_- X_-^T - I_(p+1)) v in calI_(<= 2p + 2)$.
2. *Cauchy–Binet identity:* $norm(v)_2^2 = det(X_+^T X_+) = sum_(|S| = p) det((X_+ X_+^T)_(S, S)) =: e_p (X_+ X_+^T)$.
3. *Ideal telescoping at degree $2p$:* Set $M_1 := X_+ X_+^T$ and $M_2 := I_(p+1) + X_- X_-^T$. Telescoping each $p times p$ minor column by column replaces one column at a time by $M_1 - M_2 in calI_(<= 2)$ times $(p - 1) times (p - 1)$ minors of degree $2p - 2$, so $e_p (M_1) - e_p (M_2) in calI_(<= 2p)$.
4. *Cauchy–Binet positivity:* $e_p (I_(p+1) + X_- X_-^T) = (p + 1) + Sigma_1 (X_-)$, where $Sigma_1 (X_-) := sum_(|S| = p) sum_(k=1)^(min(p, q)) sum_(I subset.eq S, J subset.eq [q], |I| = |J| = k) det((X_-)_(I, J))^2$ is a sum of squares of degree at most $2p$.

Combining (1)–(4) gives $(p + 1) + Sigma_1 (X_-) + norm(X_-^T v(X_+))_2^2 in calI_(<= 2p + 2)$.

== Part B: Constant-degree $4q + 4$ upper bound

Let $G := X_+^T X_+ in RR^(p times p)$ and $B := X_-^T X_- in RR^(q times q)$ (for $q = 0$, $det(t I_0 - I_0) := 1$). Define the monic polynomial of degree $q + 1$:
$ P(t) := (t - 1) det(t I_q - (I_q + B)) = sum_(r=0)^(q+1) c_r (B) t^r, $
where $deg_(X_-) (c_r (B)) <= 2(q + 1 - r)$ and $c_0 (B) = (-1)^(q+1) det(I_q + B)$. Thus $P(G)$ has total degree at most $2q + 2$, and $Tr(P(G)^2) = norm(P(G))_F^2$ is a sum of squares of degree at most $4q + 4$. Writing $P(t)^2 = sum_(k=0)^(2q+2) d_k (B) t^k$ (with $d_0 (B) = det(I_q + B)^2$ and $deg_(X_-) (d_k (B)) <= 4q + 4 - 2k$), telescoping $Tr(G^k) = Tr(M_1^k) equiv Tr(M_2^k) = (m - q) + Tr((I_q + B)^k) space (mod calI_(<= 2k))$ for $k >= 1$ yields, modulo $calI_(<= 4q + 4)$:
$ Tr(P(G)^2) equiv d_0 (B) (p - m) + (m - q) P(1)^2 + Tr(P(I_q + B)^2) = -(m - p) det(I_q + B)^2, $
since $P(1) = 0$ and $P(I_q + B) = 0$ identically by Cayley–Hamilton. By Cauchy–Binet, $det(I_q + B) = 1 + Sigma_2 (X_-)$ where $Sigma_2 (X_-)$ is a sum of squares of degree at most $2q$, so
$ (m - p) + (m - p)(2 Sigma_2 (X_-) + Sigma_2 (X_-)^2) + Tr(P(G)^2) in calI_(<= 4q + 4), $
an explicit degree-$(4q + 4)$ SoS refutation since $m - p >= 1$. #h(1fr) $square$

= Complete exact SoS degree for all $q >= 0$: Proof of Theorem 2 and Proposition 3

== Step 0: Reduction to $p in {2q, 2q + 1}$ at $d = p$

By Section 2 and Theorem 1, it suffices to prove $degSoS(calS(I_n, p, q)) >= min(2p + 2, 4q + 4)$ for all integers $n > p >= 0$ and $q >= 0$ with $p + q >= 1$.
- For $p = 0, q >= 1$: every constraint $(-X_- X_-^T - I_n)_(i j) = 0$ has degree $2 > 0$, so $degSoS >= 2$.
- For $q = 0, p >= 1$: $calS(I_n, p, 0) = TFrame_p^n$ has $degSoS = 4$ (\[1, Theorem 2.2\]; the degree-$2$ pseudo-expectation $tEE[(X_+)_(i a) (X_+)_(j b)] = (1\/p) delta_(i j) delta_(a b)$ gives $degSoS >= 4$).
- For $q >= p >= 1$: setting $X_+ := 1/2 (X + Y)$ and $X_- := (1/2 (X - Y), 0_(n times (q - p)))$ pulls back $calS(I_n, p, q)$ to $WRank_p^n (I_n)$, giving $degSoS >= 2p + 2$ by \[1, Theorem 2.1\].
- *Monotonicity in $p$ and $q$:* Setting columns of $X_+$ or $X_-$ to $0$ pulls back any degree-$2d$ SoS refutation without increasing degree, so $degSoS(calS(I_n, p, q))$ is non-decreasing in both $p$ and $q$.
  - If $p >= 2q + 1$ ($q >= 1$), monotonicity in $p$ gives $degSoS(calS(I_n, p, q)) >= degSoS(calS(I_n, 2q + 1, q))$, so it suffices to show $degSoS(calS(I_n, 2q + 1, q)) >= 4q + 4$.
  - If $q < p <= 2q$ ($q >= 1$), let $q^* := floor(p \/ 2) in [1, q]$. Monotonicity in $q$ reduces to $(2q^* + 1, q^*)$ when $p$ is odd and to $(2q^*, q^*)$ when $p$ is even, where we need $degSoS(calS(I_n, p, q^*)) >= 2p + 2$.

Thus *every* case reduces to proving: for all integers $q >= 1$, $p in {2q, 2q + 1}$, $d := p$, and $n > p$, the system $calS(I_n, p, q)$ admits a degree-$2d$ pseudo-expectation (hence $degSoS(calS(I_n, p, q)) >= 2p + 2$). Fix $q >= 1$, $p in {2q, 2q + 1}$, $d := p$, and $n > p$.

== Step 1: The general-$q$ $O(p)$-Weingarten pseudo-expectation $tEE_R$

Let $calP_2 (2k)$ be the set of $(2k - 1)!!$ perfect matchings of $[2k]$, and let $G_p^((k)) in RR^(calP_2 (2k) times calP_2 (2k))$ have entries $(G_p^((k)))_(m_1, m_2) = p^(loops(m_1, m_2))$, where $loops(m_1, m_2)$ is the number of connected components of $m_1 union m_2$.

*Lemma 1 (Strict Positivity of $G_p^((k))$ for $p >= k$).* _For every integer $p >= k >= 1$, $G_p^((k)) succ 0$ is invertible._

_Proof._ For each $m in calP_2 (2k)$, define $v_m in (RR^p)^(times.o 2k)$ by $(v_m)_(a_1, dots, a_(2k)) := delta_m (a) = product_((alpha, beta) in m) delta_(a_alpha a_beta)$. Then $(G_p^((k)))_(m_1, m_2) = chevron.l v_(m_1), v_(m_2) chevron.r$ is the Gram matrix of ${v_m}$. If $sum_m c_m v_m = 0$, fix any $m^* in calP_2 (2k)$ and assign $k$ distinct colors $1, dots, k in [p]$ to the $k$ pairs of $m^*$ (possible since $p >= k$). At this tuple $a^*$, $delta_(m^*) (a^*) = 1$ while $delta_m (a^*) = 0$ for all $m != m^*$, forcing $c_(m^*) = 0$. Hence ${v_m}$ is linearly independent and $G_p^((k)) succ 0$. #h(1fr) $square$

Set $Wg_p^((k)) := (G_p^((k)))^(-1)$ for $1 <= k <= d = p$. Let $Y in RR^(n times q)$ be the random matrix $Y = U_- Sigma V_-^T$ with independent $U_- ~ Haar(O(n, q))$, $V_- ~ Haar(O(q))$, and $Sigma = diag(sigma_1, dots, sigma_q)$ with $sigma_1, dots, sigma_q ~ Unif([1, 2])$ i.i.d. Note that the support of $Y$ has nonempty interior in $RR^(n times q)$ and every singular value of $Y$ lies in $[1, 2]$. For $R > 1$, define $tEE_R : RR[X_+, X_-]_(<= 2d) -> RR$ linearly by setting odd-$X_+$ moments to $0$ and, for $0 <= k <= d$ and any polynomial $g(X_-)$ with $2k + deg(g) <= 2d$,
$ tEE_R [product_(r=1)^(2k) (X_+)_(i_r a_r) dot g(X_-)] := sum_(m_1, m_2 in calP_2 (2k)) Wg_p^((k)) (m_1, m_2) EE_Y [product_((alpha, beta) in m_1) (delta_(i_alpha i_beta) + R^2 (Y Y^T)_(i_alpha i_beta)) dot g(R Y)] delta_(m_2) (a_1, dots, a_(2k)). $

*Lemma 2 (Exact Ideal Consistency).* _For all $p >= d$ and $R > 1$, $tEE_R [1] = 1$, $tEE_R$ is $O(p)$-invariant, and $tEE_R [g(X_+, X_-)(X_+ X_+^T - X_- X_-^T - I_n)_(i j)] = 0$ for all $deg(g) <= 2d - 2$._

_Proof._ For every integer $p' >= n$, the same formula at parameter $p'$ is the exact expectation of $X_- = R Y$ and $X_+ = (I_n + R^2 Y Y^T)^(1\/2) U$ with $U ~ Haar(O(n, p'))$, which satisfies $X_+ X_+^T = I_n + X_- X_-^T$ identically. For fixed $a_1, dots, a_(2k-2) in [p]$, the Weingarten column-contraction identity
$ &sum_(c=1)^(p') sum_(m_2 in calP_2 (2k)) Wg_(p')^((k)) (m_1, m_2) delta_(m_2) (a_1, dots, a_(2k-2), c, c) \
  &quad = ind[(2k - 1, 2k) in m_1] sum_(m'_2 in calP_2 (2k - 2)) Wg_(p')^((k-1)) (m_1 without {(2k - 1, 2k)}, m'_2) delta_(m'_2) (a_1, dots, a_(2k-2)) $
holds for all integers $p' >= n$. Since summing $delta_(m_2) (a_1, dots, a_(2k-2), c, c)$ over $c in [p']$ gives $p' delta_(m'_2) (a)$ if $(2k - 1, 2k) in m_2$ and $delta_(m'_2) (a)$ otherwise, both sides are rational functions of $p'$ whose denominators divide $det(G_(p')^((k))) det(G_(p')^((k-1)))$, which is nonzero at $p' = p >= k$ by Lemma 1. Hence the contraction identity holds at $p' = p >= d$. #h(1fr) $square$

== Step 2: Reduction to distinct-column multilinear $O(p)$-harmonic weight spaces

By Fischer's decomposition for $O(p)$ acting on $X_+ in RR^(n times p)$ (Goodman–Wallach \[3\]), $RR[X_+]_r = calH_r (X_+) plus.o chevron.l X_+ X_+^T chevron.r_r$, where $calH_r (X_+)$ is the space of $O(p)$-harmonic polynomials of degree $r$. Modulo $calI_(<= d) = chevron.l X_+ X_+^T - X_- X_-^T - I_n chevron.r_(<= d)$, replacing $(X_+ X_+^T)_(i j)$ by $(X_- X_-^T)_(i j) + delta_(i j)$ reduces every polynomial in $RR[X_+, X_-]_(<= d)$ to $plus.o.big_(k=0)^d (calH_k (X_+) times.o RR[X_-]_(<= d - k))$.

For each $0 <= k <= d = p$, $calH_k (X_+)$ decomposes into $O(p)$-isotypic components $calH_mu (X_+)$ indexed by partitions $mu tack.r k$ (all valid, pairwise non-isomorphic, real-type $O(p)$-irreps $H_mu (p)$ since $|mu| = k <= p => mu'_1 + mu'_2 <= p$). By Schur's Lemma for real-type orthogonal irreps, $tEE_R$ is PSD on $RR[X_+, X_-]_(<= d)$ if and only if, for each $mu tack.r k$ ($0 <= k <= d$), $tEE_R$ is PSD on a single $O(p)$-weight space $V_mu$ of $calH_mu (X_+) times.o RR[X_-]_(<= d - k)$.

Since $k <= p$, applying the Young symmetrizer $c_mu$ to $e_1 times.o dots.c times.o e_k in (RR^p)^(times.o k)$ yields a nonzero vector (the coefficient of $op("id")$ in $c_mu$ is $1$, and the tensors $e_(pi(1)) times.o dots.c times.o e_(pi(k))$ are linearly independent) that is identically traceless because all $k$ column indices $1, dots, k$ are distinct. Thus every $f in V_mu$ is a polynomial $f(x_1, dots, x_k; Y) = sum_(j=0)^(d-k) f_j (x_1, dots, x_k; Y)$ that is *multilinear* in the first $k$ columns $x_1, dots, x_k$ of $X_+$, has degree at most $d - k$ in $Y$, and involves *zero* $p$-dependent column sums $sum_(c=1)^p$. Consequently, for every $f, g in V_mu$, $tEE_R^((p')) [f dot g]$ is a polynomial in $R$ whose coefficients are rational functions of $p'$ with denominators dividing $det(G_(p')^((k)))$, agreeing with the exact probability expectation at all integers $p' >= n$ and continued rationally to $p' = p$.

== Step 3: Three core algebraic lemmas

*Lemma 3 (Pigeonhole + 3-Tensor Antisymmetry).* _Let $q >= 1$, $t >= 2$, and let $T(Y)(z_1, dots, z_t)$ be a $t$-linear form on $RR^n$ whose coefficients are homogeneous polynomials of degree $r < 2q$ in $Y = [y_1, dots, y_q] in RR^(n times q)$. If $T(Y)(z_1, dots, z_t) = 0$ whenever at least one $z_alpha in im(Y)$, then:_
1. _$T(Y)(z_1, dots, z_t)$ is totally antisymmetric in $(z_1, dots, z_t)$._
2. _If $T(Y) cancel(equiv) 0$, then $r >= q$._

_Proof._ (1) Fix any pair of slots, say $(1, 2)$, and arbitrary $z_3, dots, z_t in RR^n$. Let $S(Y) in RR[Y]^(n times n)$ be the symmetric part of $(z_1, z_2) |-> T(Y)(z_1, dots, z_t)$, so $S(Y) = S(Y)^T$, $deg(S) = r < 2q$, and $S(Y) y_c equiv 0$ for all $c in [q]$. Decompose $S(Y)$ into multihomogeneous components in $(y_1, dots, y_q)$ of multidegree $(D_1, dots, D_q)$ with $sum_(c=1)^q D_c = r < 2q$. By pigeonhole, some $D_c <= 1$. If $D_c = 0$, $S$ is independent of $y_c$, so $S(Y) y_c equiv 0$ forces $S equiv 0$. If $D_c = 1$, $S$ is linear in $y_c$ and satisfies $S(y_c) y_c equiv 0$; polarizing gives $S(u) v + S(v) u = 0$, so the 3-tensor $B(u, v, w) := chevron.l w, S(u) v chevron.r$ is symmetric in $(v, w)$ and antisymmetric in $(u, v)$, whence
$ B(u, v, w) = B(u, w, v) = -B(w, u, v) = -B(w, v, u) = B(v, w, u) = B(v, u, w) = -B(u, v, w), $
forcing $S equiv 0$. Hence $T(Y)$ is totally antisymmetric. (2) If $r < q$, every multihomogeneous component has some $D_c = 0$, so setting $z_1 = y_c$ forces $T equiv 0$. #h(1fr) $square$

*Lemma 4 (Multilinear Non-Vanishing on $O(s, p')$).* _Let $0 <= s <= p'$ and $1 <= m' <= p'$. Every nonzero multilinear polynomial $P(q_1, dots, q_(m'))$ in the first $m'$ columns of $Q in O(s, p')$ is nonzero on $O(s, p')$ whenever $m' <= 2(p' - s) + 1$._

_Proof (Modification-free Fischer + Weyl FFT/SFT proof)._ Let $r := p' - s >= 0$ and $d' := m' <= min(p', 2r + 1)$. Consider $M = binom(A, B) in CC^(p' times s)$ ($A in CC^(s times s)$, $B in CC^(r times s)$) with $O(s) times O(r) subset O(p')$ acting on the left and $GL_s$ on the right.
1. Taking $O(r)$-invariants (exact by reductivity) of Fischer's decomposition $CC[A, B]_(d') = calH_(d') (A, B) plus.o chevron.l A^T A + B^T B chevron.r_(d')$ gives $CC[A, B]_(d')^(O(r)) = calH_(d') (A, B)^(O(r)) plus.o chevron.l A^T A + B^T B chevron.r_(d')^(O(r))$.
2. By Weyl's First and Second Fundamental Theorems for $O(r)$ acting on $B in CC^(r times s)$ (\[3\]), $CC[B]^(O(r))$ is generated by the entries of the symmetric $s times s$ matrix $S = B^T B$ (degree $2$), and the lowest-degree relations among $S$ are the $(r + 1) times (r + 1)$ minors of $S$, which have degree $2(r + 1) = 2r + 2 > d'$. Hence in degrees $<= 2r + 1$, $CC[A, B]^(O(r))$ is canonically isomorphic to the free polynomial ring $CC[A, S]$ (with $S = S^T$ degree-$2$ indeterminates).
3. Eliminating $S = -A^T A$ in $CC[A, S]$ gives a graded $O(s) times GL_s$-isomorphism $calH_(d') (A, B)^(O(r)) tilde.equiv (CC[A, S] \/ chevron.l A^T A + S chevron.r)_(d') tilde.equiv CC[A]_(d')$.
4. Comparing $S^mu (CC^s)$-isotypic components under the right $GL_s$-action—using $calH_(d') (A, B) = plus.o.big_(mu tack.r d', ell(mu) <= s) H_mu (p') times.o S^mu (CC^s)$ and the Cauchy identity $CC[A]_(d') = plus.o.big_(mu tack.r d', ell(mu) <= s) S^mu (CC^s) times.o S^mu (CC^s)$—yields $H_mu (p')^(O(r)) tilde.equiv S^mu (CC^s)|_(O(s))$ as $O(s)$-modules for *every* $mu tack.r d'$ with $ell(mu) <= s$ (with zero stability or modification conditions!). Thus $dim H_mu (p')^(O(p' - s)) = dim S^mu (CC^s)$, so the surjective $O(s) times O(p')$-equivariant restriction map $calH_mu (CC^(s times p')) = S^mu (CC^s) times.o H_mu (p') arrow.twohead H_mu (p')^(O(p' - s)) times.o H_mu (p') subset CC[O(s, p')]$ is an isomorphism, hence injective on $V_(upright("mult")) subset calH_(d') (CC^(s times p'))$. (Moreover, at $d' = 2r + 2$, the $(r + 1) times (r + 1)$ minors of $S$ generate $S^((2^(r+1))) (CC^s)$, explaining exact sharpness at $m' = 2(p' - s) + 2$.) #h(1fr) $square$

*Lemma 5 (Stiefel–Multilinear Zero-Forcing).* _Let $q >= 1$, $p in {2q, 2q + 1}$, $k + j <= p$, $0 <= t <= min(k, p - q)$, $m := k - t$, $p' := p - t >= q$, and $r := j + m$. Let $F(v_1, dots, v_m; Y)$ be multilinear in $v_1, dots, v_m in RR^n$ and homogeneous of degree $j$ in $Y in RR^(n times q)$. If $F(Y tilde(q)_1, dots, Y tilde(q)_m; Y) = 0$ for all $Y in RR^(n times q)$ and all $tilde(Q) = [tilde(q)_1, dots, tilde(q)_(p')] in O(q, p')$, then $F(v_1, dots, v_m; Y) = 0$ for all $Y in RR^(n times q)$ and all $v_1, dots, v_m in im(Y)$._

_Proof._ Rescaling $y_c |-> lambda_c y_c$ ($lambda_c > 0$) decomposes $F(Y tilde(q)_1, dots, Y tilde(q)_m; Y) equiv 0$ into column-multihomogeneous components $G_D (Y; tilde(Q)) equiv 0$ of multidegree $D = (D_1, dots, D_q)$ with $sum_(c=1)^q D_c = r$. Partition $[q] = S_0 union.sq S_1 union.sq S_2$ according to $D_c = 0$, $D_c = 1$, $D_c >= 2$ (sizes $s_0, s_1, s_2$). Flipping signs of individual rows in $S_1$ of $tilde(Q) in O(q, p')$ isolates, for each subset $U = {c_1, dots, c_u} subset.eq S_1$ ($|U| = u <= s_1$), the component of degree $1$ in each row $c in U$ and degree $0$ in each row $c in S_1 without U$:
$ sum_((a_1, dots, a_u) "distinct in" [m]) (product_(ell=1)^u (tilde(q)_(a_ell))_(c_ell)) H_(a_1, dots, a_u) (Y; tilde(Q)_(S_2, [m] without {a_1, dots, a_u})) = 0. $
Since $u + s_2 <= q <= p'$, for any fixed distinct $(a_1^*, dots, a_u^*)$ in $[m]$ and any $hat(Q)_2 in O(s_2, p' - u)$, we can form $tilde(Q) in O(q, p')$ by placing $I_u$ on rows $U$ and columns ${a_1^*, dots, a_u^*}$, placing $hat(Q)_2$ on rows $S_2$ and columns $[p'] without {a_1^*, dots, a_u^*}$, and extending the remaining $q - u - s_2$ rows (which do not appear) to an orthonormal set in the remaining $(p' - u) - s_2 >= q - u - s_2$ dimensions. Evaluating on this $tilde(Q)$ kills every term except $(a_1^*, dots, a_u^*)$, giving $H_(a_1^*, dots, a_u^*) (Y; hat(Q)_2) = 0$ for all $hat(Q)_2 in O(s_2, p' - u)$. Set $m' := m - u$. If $m' = 0$, $H_(a_1^*, dots, a_u^*)$ is independent of $hat(Q)_2$ and vanishes trivially. If $m' >= 1$, since $u + 2 s_2 <= sum_(c in U) D_c + sum_(c in S_2) D_c <= r$, we have
$ (m - u) + 2 u + 2 s_2 = m + u + 2 s_2 <= m + r = (k - t) + (j + k - t) <= 2p - 2t = 2 p' < 2 p' + 1, $
i.e., $m' <= 2((p' - u) - s_2) + 1$ (and $m' <= p' - u$). By Lemma 4 applied to $O(s_2, p' - u)$, $H_(a_1^*, dots, a_u^*) (Y; dot) equiv 0$. Hence every component vanishes, proving $F(v_1, dots, v_m; Y) equiv 0$ for all $v_1, dots, v_m in im(Y)$. #h(1fr) $square$

== Step 4: Exact $R$-expansion, filtration positivity, and rational continuation

Fix any $mu tack.r k$ ($0 <= k <= d = p$). For any integer $p' >= n$ and $R > 1$, under $X_- = R Y$ and $X_+ = (I_n + R^2 Y Y^T)^(1\/2) U$, set $W := U^T U_- in O(p', q)$, $hat(Q) := V_- W^T in O(q, p')$ (with columns $q_1, dots, q_(p')$), and $hat(Z) := P_(U_-)^perp U in O(Y^perp, hat(Q)^perp)$ (with columns $z_1, dots, z_(p')$). Since all singular values of $Sigma$ lie in $[1, 2]$, the series
$ x_a = R Y q_a + z_a + sum_(m=1)^infinity binom(1\/2, m) R^(1 - 2m) U_- Sigma^(1 - 2m) w_a quad (a = 1, dots, k) $
converges uniformly and absolutely for $R > 1$, where crucially $U_- Sigma^(1 - 2m) w_a = Y (Y^T Y)^(-m) q_a in im(Y)$ for every $m >= 1$. For any $f = sum_(j=0)^(d-k) f_j in V_mu$, expand $f(x_1, dots, x_k; R Y) = sum_(r=-infinity)^d R^r A_r (f)(Y, hat(Q); hat(Z))$. Because the scaling $(Y, R) |-> (lambda Y, lambda^(-1) R)$ leaves $(x_1, dots, x_k, R Y)$ identically invariant, *$A_r (f)$ is homogeneous of degree $r$ in $Y$*.

Define the descending filtration $V_mu = F_d supset.eq F_(d-1) supset.eq dots.c supset.eq F_0 supset.eq F_(-1) = {0}$ by
$ F_r := { f in V_mu : "for every" 0 <= j <= d - k, quad f_j (u_1, dots, u_k; Y) = 0 "whenever" <= j + k - r - 1 "of" u_1, dots, u_k "lie in" Y^perp }. $
We establish four properties for every $r in {0, dots, d}$ and every $f in F_r$:

1. *Leading $R$-degree and cancellation of $R^(1 - 2m)$ terms:* For every $s > r$, $A_s (f) equiv 0$, and no $R^(1 - 2m)$ ($m >= 1$) perturbation term contributes to $A_r (f)$, so
   $ A_r (f)(Y, hat(Q); hat(Z)) = sum_(0 <= j <= d - k \ t := j + k - r >= 0) sum_(S subset.eq [k] \ |S| = t) f_j (z_S, (Y q)_([k] without S); Y). $
   Indeed, any term of $f_j (x_1, dots, x_k; R Y)$ with $t'$ arguments in $Y^perp$ and $s_m$ arguments from $R^(1 - 2m) U_- Sigma^(1 - 2m) w_a in im(Y)$ has $R$-degree $j + (k - t') - sum_(m >= 1) 2 m s_m$. To reach $R$-degree $>= r$ with some $s_m > 0$ requires $t' <= j + k - r - 2 < j + k - r$, which vanishes identically by definition of $F_r$.
2. *Total antisymmetry and $t <= p - q$:* For each summand $t = j + k - r >= 2$ in $A_r (f)$, the $t$-tensor $T(Y)(z_S) := f_j (z_S, (Y q)_([k] without S); Y)$ annihilates $im(Y)$ in all $t$ slots (by $f in F_r$) and has $Y$-degree $j + (k - t) = r <= d - t <= (2q + 1) - 2 = 2q - 1 < 2q$. By *Lemma 3*, $T(Y)$ is totally antisymmetric in $z_S$—hence lies purely in $Lambda^t (Y^perp) times.o Lambda^t (hat(Q)^perp)$—and vanishes unless $r >= q$, which implies $t = j + k - r <= d - q = p - q$.
3. *Pole-free rational continuation of both $hat(Z)$ and $hat(Q)$ expectations:* For any $w_r in F_r$ and $w_(r') in F_(r')$, property (1) implies that for all integers $p' >= n$, the polynomial $tEE_R^((p')) [w_r w_(r')]$ in $R$ satisfies $[R^M] tEE_R^((p')) [w_r w_(r')] = 0$ for all $M > r + r'$. Since each coefficient $[R^M] tEE_R^((p')) [w_r w_(r')]$ is a rational function of $p'$ with denominator dividing $det(G_(p')^((k)))$ (nonzero at $p' = p$ by Lemma 1), it vanishes identically as a rational function of $p'$, hence also at $p' = p$. At $M = r + r'$, on the pairwise non-isomorphic irreps $Lambda^t (Y^perp) times.o Lambda^t (hat(Q)^perp)$ ($0 <= t <= p - q$), Schur's Lemma and Cauchy–Binet evaluate $EE_(hat(Z) | Y, hat(Q))$ to the exact rational scalar $1 \/ binom(p' - q, t)$ times the Frobenius inner product on $Lambda^t (Y^perp) times.o Lambda^t (hat(Q)^perp)$, which is pole-free and strictly positive at $p' = p$ (since $p - q >= t$ and $n - q > p - q >= t$). The resulting integrand in $hat(Q) ~ O(q, p')$ depends only on the first $k$ columns $q_1, dots, q_k$ (via $q_a$ and $det((I - hat(Q)^T hat(Q))_(S, S'))$) of total degree at most $2k$, so its $O(p')$-Weingarten rational continuation has no poles at $p' = p >= max(q, k)$ and equals the literal probability expectation over $hat(Q) ~ Haar(O(q, p))$.
4. *Exact kernel characterization ($A_r (f) equiv 0 => f in F_(r-1)$):* By (3), $EE_(Y, hat(Q)) [tEE_(hat(Z) | Y, hat(Q)) [A_r (f)^2]] >= 0$, with equality if and only if for each $j$ (with $t = j + k - r >= 0$), $sum_(|S| = t) f_j (z_S, (Y q)_([k] without S); Y) equiv 0$ for all $hat(Z) in Y^perp times.o hat(Q)^perp$. Writing $hat(Z) = U V$ ($V in O(p - q, p)$ orthonormal basis of $hat(Q)^perp$) and evaluating on the block-diagonal orthogonal matrix placing $I_t$ on columns $S^*$ of $V_([t], :)$ and an arbitrary $tilde(Q) in O(q, p - t)$ on columns $[p] without S^*$ of $hat(Q)$ (which satisfies $hat(Q) V_([t], :)^T = 0$ identically and is nonempty since $p - t >= q$) isolates
   $ f_j (u_(S^*), (Y tilde(q))_([k] without S^*); Y) equiv 0 quad forall tilde(Q) in O(q, p - t), quad u_(S^*) in (Y^perp)^t. $
   To remove the $Y$-dependence of $u_(S^*) in (Y^perp)^t$ before invoking Lemma 5, take any $Y$-independent tuple $w_(S^*) in (RR^n)^t$ and any full-rank $Y$, decompose each $w_a = w_a^perp + w_a^parallel in Y^perp plus.o im(Y)$, and expand by multilinearity: the all-$perp$ term vanishes by the display above, while every term with at least one $parallel$-slot has at most $t - 1$ arguments in $Y^perp$ (and the rest in $im(Y)$), so it vanishes by $f in F_r$. Thus $F(v_1, dots, v_m; Y) := f_j (w_(S^*), v_1, dots, v_m; Y)$ vanishes on $(Y tilde(q)_1, dots, Y tilde(q)_m; Y)$ for all $Y in RR^(n times q)$ and $tilde(Q) in O(q, p - t)$. By *Lemma 5*, $f_j (w_(S^*), v_([k] without S^*); Y) equiv 0$ for all $v_([k] without S^*) in im(Y)^(k - t)$ (in particular for $w_(S^*) in (Y^perp)^t$), which is precisely $f in F_(r - 1)$.

Finally, $F_(-1) = {0}$ (if $f in F_(-1)$, every $f_j$ vanishes whenever $<= j + k$ arguments lie in $Y^perp$, i.e., for all arguments in $Y^perp$ and $im(Y)$, forcing $f_j equiv 0$). Choose complements $W_r$ with $F_r = W_r plus.o F_(r - 1)$ so $V_mu = plus.o.big_(r=0)^d W_r$, and let $T_R$ scale $W_r$ by $R^(-r)$. For any $v = sum_(r=0)^d w_r in V_mu$ ($w_r in W_r$), property (3) yields
$ lim_(R -> infinity) tEE_R [(T_R v)^2] = EE_(Y, hat(Q)) [tEE_(hat(Z) | Y, hat(Q)) [(sum_(r=0)^d A_r (w_r))^2]] >= 0. $
Because every $A_r (w_r)$ is homogeneous of degree $r$ in $Y$ and the support of $Y$ has nonempty interior (containing rays $lambda Y$ for $lambda$ in an open interval), equality holds if and only if every $A_r (w_r) equiv 0$ individually, which by (4) forces $w_r in W_r inter F_(r - 1) = {0}$ for all $r$. Thus the limiting Gram matrix on $V_mu$ is *strictly positive definite*, so $tEE_R$ is strictly positive definite on $V_mu$ (and hence on all of $RR[X_+, X_-]_(<= d) \/ calI_(<= d)$) for all sufficiently large $R$. Therefore $degSoS(calS(I_n, p, q)) >= 2d + 2 = 2p + 2$, completing the proof of Theorem 2. #h(1fr) $square$

== Proof of Proposition 3 (Degree-$8$ barrier for fixed $X_-^T X_- = B$)

Let $1 <= q < p < n$, $B in RR^(q times q)$ be fixed with $B succ 0$, and let $calI_B := chevron.l X_+ X_+^T - X_- X_-^T - I_n, quad X_-^T X_- - B chevron.r$. Define the degree-$2$ matrix $Pi_perp := I_n - X_- B^(-1) X_-^T$ and the two degree-$4$ symmetric $p times p$ matrices
$ H := X_+^T Pi_perp X_+, quad P_W := X_+^T X_- (B(I_q + B))^(-1) X_-^T X_+, quad P_W^perp := I_p - P_W. $
Modulo $calI_B$, we have $Pi_perp X_- equiv 0$, $Pi_perp^2 equiv Pi_perp$, $Tr(Pi_perp) equiv n - q$, and $X_-^T (X_+ X_+^T) X_- equiv B(I_q + B)$. Direct telescoping (all ideal remainders of degree at most $8$) gives:
- $Tr(H) equiv Tr(Pi_perp (I_n + X_- X_-^T)) equiv n - q$ and $Tr(H^2) equiv Tr((Pi_perp (I_n + X_- X_-^T))^2) equiv Tr(Pi_perp^2) equiv n - q$;
- $Tr(P_W) equiv q$, $Tr(P_W^2) equiv q$, so $Tr(P_W^perp) equiv p - q$ and $Tr((P_W^perp)^2) equiv p - q$;
- $Tr(H P_W) = Tr((B(I_q + B))^(-1) X_-^T (X_+ X_+^T) Pi_perp (X_+ X_+^T) X_-) equiv 0$, so $Tr(H P_W^perp) equiv Tr(H) equiv n - q$.

Therefore, setting $alpha := (n - q)\/(p - q)$, the degree-$8$ sum of squares $norm(H - alpha P_W^perp)_F^2$ satisfies
$ Tr((H - (n - q) / (p - q) P_W^perp)^2) equiv (n - q) - 2 (n - q)^2 / (p - q) + (n - q)^2 / (p - q) = - ((n - q)(n - p)) / (p - q) < 0 quad (mod (calI_B)_(<= 8)), $
giving an explicit degree-$8$ SoS refutation. Thus fixing $X_-^T X_- = B$ collapses the SoS degree to at most $8$ for *all* $q < p < n$, explaining structurally why a random $X_- = R Y$ with full-dimensional support in $RR^(n times q)$ was essential in Theorem 2. #h(1fr) $square$

= Exact degree-$4$ phase transition of $NormWRank$ and general-$q$ $calS_R$: Proof of Theorem 4 and Corollary 4b

== Equivalence of $NormWRank_r^(n, B) (I_n)$ and skew-coupled Sylvester

Under the invertible degree-$1$ linear change of variables $X_+ := 1/2 (X + Y)$ and $X_- := 1/2 (X - Y)$:
1. $X Y^T - I_n = H^(upright("sym")) + H^(upright("skew"))$, where $H^(upright("sym")) := X_+ X_+^T - X_- X_-^T - I_n$ and $H^(upright("skew")) := X_+ X_-^T - X_- X_+^T$, so $chevron.l X Y^T - I_n chevron.r_(<= 2d) = chevron.l H^(upright("sym")), H^(upright("skew")) chevron.r_(<= 2d)$ for all $d >= 1$.
2. $norm(X)_F^2 + norm(Y)_F^2 = 2 norm(X_+)_F^2 + 2 norm(X_-)_F^2 = 2n + 4 norm(X_-)_F^2 + 2 Tr(H^(upright("sym")))$, so modulo $chevron.l X Y^T - I_n chevron.r_(<= 2)$, the norm constraint $norm(X)_F^2 + norm(Y)_F^2 <= B$ is identically equivalent to $norm(X_-)_F^2 <= R^2 := (B - 2n)\/4$.

== Upper bounds for Theorem 4(1)–(3) and Corollary 4b

*Part (1) ($B < 2n$):* Modulo $chevron.l X Y^T - I_n chevron.r_(<= 2)$, $(2n - B) + norm(X - Y)_F^2 + (B - norm(X)_F^2 - norm(Y)_F^2) = 2(n - Tr(X Y^T)) equiv 0$, giving $degSoS = 2$ (degree $0$ is impossible since all constraints have degree $2$).

*Degree-$2$ lower bound for $B >= 2n$:* The degree-$2$ pseudo-expectation $tEE[1] = 1$, $tEE[X_(i a)] = tEE[Y_(i a)] = 0$, $tEE[X_(i a) X_(j b)] = tEE[Y_(i a) Y_(j b)] = tEE[X_(i a) Y_(j b)] = (1\/r) delta_(i j) delta_(a b)$ has PSD moment matrix $(1\/r) binom(1, 1) (1, 1) times.o I_(n r) succ.eq 0$ and satisfies $tEE[X Y^T - I_n] = 0$ and $tEE[B - norm(X)_F^2 - norm(Y)_F^2] = B - 2n >= 0$, so $degSoS >= 4$.

*Degree-$4$ upper bound for $r = 1$ (Part (2)), $2n <= B < B_* (n, r)$ (Part (3)), and Corollary 4b:* Work in $calS_R (n, p, q)$ (for $NormWRank$, set $p = q = r$ and $R^2 = (B - 2n)\/4$). Let $G_+ := X_+^T X_+$, $G_- := X_-^T X_-$, $t := norm(X_-)_F^2 = Tr(G_-)$, and $calI := chevron.l H^(upright("sym")) chevron.r$. Modulo $calI_(<= 4)$, $Tr(G_+) equiv n + t$ and $Tr(G_+^2) equiv Tr((I_n + X_- X_-^T)^2) = n + 2t + Tr(G_-^2)$. By Cauchy–Binet,
$ t^2 - Tr(G_-^2) = 2 e_2 (G_-) = 2 sum_(1 <= i < j <= n) sum_(1 <= a < b <= q) det((X_-)_({i, j}, {a, b}))^2 $
is an explicit degree-$4$ sum of squares for all $q >= 1$ (empty sum $= 0$ for $q = 1$). Therefore,
$ norm(G_+ - (n + t) / p I_p)_F^2 + 2 e_2 (G_-) equiv Q_4 (t) := (1 - 1/p) t^2 - (2(n - p)) / p t - (n(n - p)) / p quad (mod calI_(<= 4)). $
If $p = 1$, $Q_4 (t) = -2(n - 1) t - n(n - 1)$, giving a degree-$4$ refutation for all $R >= 0$ ($B >= 2n$). If $p >= 2$, $Q_4 (t)$ has roots $t_- < 0 < t_+ = R_( *, 4 )^2 (n, p)$, so $-Q_4 (t) = (1 - 1\/p)(t_+ - t)(t + |t_-|)$. For any $R^2 < t_+$, writing $t_+ - t = (R^2 - t) + (t_+ - R^2)$ yields
$ norm(G_+ - (n + t) / p I_p)_F^2 + 2 e_2 (G_-) + (1 - 1/p)(R^2 - t)(t + |t_-|) + (1 - 1/p)(t_+ - R^2)(t + |t_-|) in calI_(<= 4), $
whose constant term $(1 - 1\/p)(t_+ - R^2)|t_-| > 0$, giving an explicit degree-$4$ SoS refutation of both $calS_R (n, p, q)$ and $NormWRank_r^(n, B) (I_n)$.

== Exact degree-$4$ pseudo-expectation for Theorem 4(4) and Corollary 4b

Fix integers $n > r >= 2$ and $t := R^2 >= R_( *, 4 )^2 (n, r)$. We construct an explicit closed-form $O(n) times O(r) times {plus.minus 1}^2$-invariant degree-$4$ pseudo-expectation $tEE_t : RR[X_+, X_-]_(<= 4) -> RR$ vanishing on $chevron.l H^(upright("sym")), H^(upright("skew")), norm(X_-)_F^2 - t chevron.r_(<= 4)$ (equivalently $chevron.l X Y^T - I_n, norm(X)_F^2 + norm(Y)_F^2 - B chevron.r_(<= 4)$).

Set odd-parity moments (odd degree in $X_+$ or $X_-$) to $0$, $tEE_t [1] = 1$, and degree-$2$ moments to
$ tEE_t [(X_+)_(i a) (X_+)_(j b)] = (1 + t\/n) / r delta_(i j) delta_(a b), quad tEE_t [(X_-)_(i a) (X_-)_(j b)] = (t\/n) / r delta_(i j) delta_(a b). $
For the three even-parity degree-$4$ sectors:
- *Pure $X_+$ and pure $X_-$ 4-tensors:* Every $O(n) times O(r)$-invariant totally symmetric 4-tensor on $RR^n times.o RR^r$ has the form $c_1 sum_(m in calP_2 (4)) delta_m (i) delta_m (a) + c_2 sum_(m_1 != m_2) delta_(m_1) (i) delta_(m_2) (a)$. Its two contractions $(Tr G)^2$ and $Tr(G^2)$ depend on $(c_1, c_2)$ via a $2 times 2$ matrix with determinant $n^2 r^2 (n - 1)(r - 1)(n + 2)(r + 2) > 0$. We fix $(c_1^+, c_2^+)$ and $(c_1^-, c_2^-)$ uniquely by prescribing
  $ tEE_t [(Tr G_+)^2] = (n + t)^2, quad tEE_t [Tr(G_+^2)] = n + 2t + t^2, quad tEE_t [(Tr G_-)^2] = t^2, quad tEE_t [Tr(G_-^2)] = t^2. $
- *Mixed $(2, 2)$ 4-tensor:* Define $T_(i, j, k, l; a, b, c, d) := tEE_t [(X_+)_(i a) (X_-)_(j b) (X_+)_(k c) (X_-)_(l d)]$ by
  $ T := x_0 (M_0^((n)) times.o M_0^((r))) + x_1 (S^((n)) times.o M_0^((r))) + x_2 (M_0^((n)) times.o S^((r))) + x_3 (S^((n)) times.o S^((r))), $
  where on $RR^m times.o RR^m$, $(M_0^((m)))_(i, j, k, l) = delta_(i k) delta_(j l)$ and $S^((m))_(i, j, k, l) = delta_(i j) delta_(k l) + delta_(i l) delta_(j k)$. Because $M_0^((m))$ and $S^((m))$ are individually invariant under $1 <-> 3$ and $2 <-> 4$, $T$ is symmetric under $(i, a) <-> (k, c)$ and $(j, b) <-> (l, d)$—hence defines a valid commutative polynomial functional. On the three $O(m)$-irreps $H_emptyset (m), H_((2)) (m), H_((1,1)) (m)$ of $RR^m times.o RR^m$, $M_0^((m))$ has eigenvalues $(1, 1, 1)$ and $S^((m))$ has eigenvalues $(m + 1, 1, -1)$. Thus the 9 eigenvalues of $T$ on $H_p (n) times.o H_q (r)$ are given by the bilinear function $lambda(alpha_n, alpha_r) = x_0 + x_1 alpha_n + x_2 alpha_r + x_3 alpha_n alpha_r$ for $(alpha_n, alpha_r) in {n + 1, 1, -1} times {r + 1, 1, -1}$. We fix $(x_0, x_1, x_2, x_3)$ uniquely by setting the four corner eigenvalues to
  $ lambda_(emptyset, emptyset) := ((n + t) t) / (n r^2), quad lambda_((1,1), emptyset) := 0, quad lambda_(emptyset, (1,1)) := (t((r - 1) t - (n - r))) / (n r^2 (r - 1)), quad lambda_((1,1), (1,1)) := t / (n r (r - 1)). $

We verify PSDness and exact ideal consistency across all 4 parity blocks of $RR[X_+, X_-]_(<= 2)$:
1. *Odd-$X_+$ Even-$X_-$ and Even-$X_+$ Odd-$X_-$:* Diagonal positive definite: $((1 + t\/n)\/r) I_(n r) succ 0$ and $((t\/n)\/r) I_(n r) succ 0$.
2. *Odd-$X_+$ Odd-$X_-$ ($spn{(X_+)_(i a) (X_-)_(j b)}$):* Since $1 = (2\/(m + 2))(m + 1) + (m\/(m + 2))(-1)$, all 9 eigenvalues $lambda(alpha_n, alpha_r)$ are convex combinations of the 4 corners. Since $t >= R_( *, 4 )^2 (n, r) > (n - r)\/(r - 1) > 0$, we have $lambda_(emptyset, emptyset) > 0$, $lambda_(emptyset, (1,1)) > 0$, $lambda_((1,1), (1,1)) > 0$, and $lambda_((1,1), emptyset) = 0$. Hence the Odd-Odd block is PSD, and $H^(upright("skew")) = X_+ X_-^T - X_- X_+^T in H_((1,1)) (n) times.o H_emptyset (r)$ lies in its kernel ($tEE_t [f dot H^(upright("skew"))_(i j)] = 0$ for all $deg(f) <= 2$).
3. *Exact 5 mixed invariants:* Using $dim H_((2)) (m) = (m + 2)(m - 1)\/2$ and $dim H_((1,1)) (m) = m(m - 1)\/2$, direct summation gives:
   $ I_1 = tEE_t [Tr(G_+) Tr(G_-)] = (n + t) t, quad I_2 = tEE_t [Tr(A_+ A_-)] = t + t^2, \
     I_3 = tEE_t [Tr(G_+ G_-)] = I_4 = tEE_t [(Tr(X_+^T X_-))^2] = I_5 = tEE_t [Tr((X_+^T X_-)^2)] = ((n + t) t) / r. $
4. *Even-$X_+$ Even-$X_-$:* Decomposes under $O(n) times O(r)$ into 5 pairwise non-isomorphic isotypic components:
   - *$H_emptyset (n) times.o H_emptyset (r)$* ($1, Tr G_+, Tr G_-$): Gram matrix is $(1, n + t, t)^T (1, n + t, t) succ.eq 0$, killing $Tr G_+ - Tr G_- - n$ and $Tr G_- - t$.
   - *$H_((2)) (n) times.o H_emptyset (r)$* (traceless $A_+^compose, A_-^compose$): Gram matrix is $(t^2 - t^2 \/ n) binom(1, 1) (1, 1) succ.eq 0$, killing $A_+^compose - A_-^compose$. Together with $(emptyset, emptyset)$, this gives $tEE_t [f dot H^(upright("sym"))_(i j)] = 0$ and $tEE_t [f dot (norm(X_-)_F^2 - t)] = 0$ for all $deg(f) <= 2$.
   - *$H_emptyset (n) times.o H_((2)) (r)$* (traceless $G_+^compose, G_-^compose$): Since $I_3 = (n + t) t \/ r$, the off-diagonal entry vanishes, giving $diag(Q_4 (t), t^2 (1 - 1\/r)) succ.eq 0 <==> Q_4 (t) >= 0 <==> t >= R_( *, 4 )^2 (n, r)$ (eigenvalue $0$ at $t = R_( *, 4 )^2 (n, r)$).
   - *$H_((1,1)) (n) times.o H_((1,1)) (r)$* ($2 times 2$ minors): Since $I_4 - I_5 = 0$ and $Tr(G_-^2) = t^2$, the $2 times 2$ Gram matrix is $diag((n - 1)(n + 2t)\/2, 0) succ.eq 0$.
   - *$H_((2)) (n) times.o H_((2)) (r)$:* Subtracting the other four orthogonal projections from the total inner products gives the $2 times 2$ Gram matrix $mat(S_(+ +), S_(+ -); S_(+ -), S_(- -))$ with
     $ S_(- -) = ((n - 1)(r - 1)) / (n r) t^2 > 0, quad S_(+ -) = (n - 1) / r t, quad S_(+ +) = ((n - 1)(r - 1)) / (n r) t^2 + ((n - 1)(n + 2)) / n t + ((n - 1)(n + 2)) / 2. $
     Its Schur complement is
     $ S_(+ +) - S_(+ -)^2 / S_(- -) = (n - 1)(((r - 1) / (n r)) t^2 + ((n + 2) / n) t + (n + 2) / 2 - n / (r(r - 1))) > n - 1 > 0 $
     for all $n > r >= 2$ and $t > 0$ (since $r(r - 1) >= 2 => (n + 2)\/2 - n\/(r(r - 1)) >= 1$).

By Schur's Lemma, the entire degree-$4$ moment matrix of $tEE_t$ is PSD for all $t >= R_( *, 4 )^2 (n, r)$, proving Theorem 4(4).

*Self-contained lower bound for Corollary 4b (all $q >= 1$):* While $tEE_t$ directly covers $calS_R (n, p, q)$ for $q >= p$ (dropping $H^(upright("skew"))$ and padding $X_-$ with $q - p$ zero columns), to cover *all* $q >= 1$ (including $1 <= q < p$) in one stroke, define the $q = 1$ degree-$4$ pseudo-expectation on $(X_+ in RR^(n times p), y in RR^n)$ by taking $y ~ sqrt(t) Unif(S^(n-1))$ (exact degree-$4$ moments), the same pure $X_+^4$ moments $(c_1^+, c_2^+)$, and mixed $(2, 2)$ tensor $T^((1)) = (d_1 M_0^((n)) + d_2 S^((n))) times.o I_p$ with $d_2 = t^2 \/ (n p (n + 2))$ and $d_1 = d_2 + t \/ (n p)$ (which coincides with the $O(p)$-Weingarten pseudo-expectation of Section 7 at $d = 2$). Its Odd-Odd eigenvalues are $t(t + 1)\/(n p) > 0$ (on $H_emptyset (n)$), $t\/(n p) > 0$ (on $H_((1,1)) (n)$), and their convex combination on $H_((2)) (n)$; its Even-Even blocks decouple completely outside $H_emptyset (n) times.o H_emptyset (p)$ and $H_((2)) (n) times.o H_emptyset (p)$ (both rank-$1$ PSD), leaving $Q_4 (t) >= 0$ on $H_emptyset (n) times.o H_((2)) (p)$. Padding $y in RR^(n times 1)$ with $q - 1$ zero columns then yields a valid degree-$4$ pseudo-expectation for $calS_R (n, p, q)$ for all $q >= 1$ and $R^2 >= R_( *, 4 )^2 (n, p)$. #h(1fr) $square$

= Shifted-Chebyshev degree-$4 D$ refutation: Proof of Theorem 5

Fix integers $n > r >= 1$, $q >= 1$, $D >= 1$, and real $R > 0$. Define the degree-$D$ polynomial
$ P_D (t) := T_D ((2(t - 1)) / R^2 - 1), $
where $T_D$ is the $D$-th Chebyshev polynomial of the first kind. Let $G_+ := X_+^T X_+ in RR^(r times r)$, $A_- := X_- X_-^T in RR^(n times n)$, and $calI := chevron.l X_+ X_+^T - X_- X_-^T - I_n chevron.r$.

1. *Trace telescoping at degree $4 D$:* Writing $P_D (t)^2 = c_0 + sum_(k=1)^(2 D) c_k t^k$ with $c_0 = P_D (0)^2$, cyclicity of trace and telescoping $Tr(G_+^k) equiv Tr((I_n + A_-)^k) space (mod calI_(<= 2k))$ for $1 <= k <= 2 D$ give
   $ Tr(P_D (G_+)^2) + (n - r) P_D (0)^2 equiv Tr(P_D (I_n + A_-)^2) quad (mod calI_(<= 4 D)). $
2. *Chebyshev–Lagrange matrix-SoS identity:* Evaluating Pell's identity $1 - T_D (u)^2 = (1 - u^2) U_(D - 1) (u)^2$ at $u = 2 lambda \/ R^2 - 1$ gives $1 - P_D (1 + lambda)^2 = (4 lambda (R^2 - lambda) \/ R^4) U_(D - 1) (2 lambda \/ R^2 - 1)^2$. Substituting $lambda |-> A_-$ and setting $W := U_(D - 1) ((2\/R^2) A_- - I_n)$ (symmetric, degree $2 D - 2$ in $X_-$) and $B := W X_- in RR^(n times q)$ (degree $2 D - 1$ in $X_-$), taking the trace and splitting $R^2 I_n - A_- = (R^2 - norm(X_-)_F^2) I_n + ((Tr A_-) I_n - A_-)$ yields
   $ n - Tr(P_D (I_n + A_-)^2) = 4 / R^4 (R^2 - norm(X_-)_F^2) norm(B)_F^2 + 4 / R^4 ((Tr A_-) Tr(B B^T) - Tr(A_- B B^T)). $
   By Lagrange's identity applied to the columns $x_1, dots, x_q$ of $X_-$ and $b_1, dots, b_q$ of $B$,
   $ (Tr A_-) Tr(B B^T) - Tr(A_- B B^T) = sum_(a, b = 1)^q sum_(1 <= i < j <= n) (x_(a, i) b_(b, j) - x_(a, j) b_(b, i))^2, $
   an explicit sum of squares of degree $2(1 + (2 D - 1)) = 4 D$ (and $(R^2 - norm(X_-)_F^2) norm(B)_F^2$ has degree $2 + (4 D - 2) = 4 D$).
3. *Hyperbolic evaluation:* Let $theta := arcsinh(1 \/ R) > 0$. Then $cosh(2 theta) = 1 + 2 sinh^2 theta = 1 + 2 \/ R^2$, so $P_D (0) = T_D (-cosh(2 theta)) = (-1)^D cosh(2 D theta)$, and hence $(n - r) P_D (0)^2 - n = (n - r) sinh^2 (2 D theta) - r$.

Combining (1)–(3) yields
$ Tr(P_D (G_+)^2) + 4 / R^4 (R^2 - norm(X_-)_F^2) norm(B)_F^2 + 4 / R^4 sum_(a, b = 1)^q sum_(i < j) (x_(a, i) b_(b, j) - x_(a, j) b_(b, i))^2 + ((n - r) sinh^2 (2 D theta) - r) in calI_(<= 4 D), $
an explicit degree-$4 D$ SoS refutation of both $calS_R (n, r, q)$ and $NormWRank_r^(n, B) (I_n)$ (for $q = r$, $B = 2n + 4 R^2$) whenever $(n - r) sinh^2 (2 D theta) > r$. Finally, since $f(x) := arcsinh(x) - x \/ sqrt(1 + x^2)$ satisfies $f(0) = 0$ and $f'(x) = x^2 \/ (1 + x^2)^(3\/2) > 0$ for all $x > 0$, we have the *strict* inequality $1 \/ arcsinh(1 \/ R) < sqrt(R^2 + 1)$ for all $R > 0$. Hence $D_0 := ceil(1/2 sqrt(R^2 + 1) arcsinh(sqrt(r \/ (n - r)))) >= 1$ already strictly satisfies $2 D_0 theta > arcsinh(sqrt(r \/ (n - r)))$, i.e., $(n - r) sinh^2 (2 D_0 theta) > r$, proving $degSoS <= 4 D_0$. #h(1fr) $square$

= Exact degree-$6$ phase transition and complete ${4, 6, 8}$ phase diagram: Proof of Theorem 6 and Corollary 6b

Fix integers $n > p >= 3$. By Theorem 1, $degSoS(calS_R (n, p, 1)) <= 8$ for all $R >= 0$, and by Corollary 4b, $degSoS(calS_R (n, p, 1)) = 4$ iff $R^2 < R_( *, 4 )^2 (n, p)$. It remains to prove the crossover lemma, the degree-$6$ upper bounds for $R^2 < R_( *, 6 )^2 (n, p)$, and the degree-$6$ lower bound for $R^2 >= R_( *, 6 )^2 (n, p)$.

== Lemma 6 (Crossover between $p in {3, 4, 5}$ and $p >= 6$)

Direct elimination of $t^2$ yields the exact linear identity
$ (p - 1) Q_(upright("B3")) (t) - (p - 2) Q_(upright("B4")) (t) = (n - p) [(p - 5) t + (2p - n - 4)]. $
Evaluating at $t_* := R_(upright("B4"))^2 (n, p) > 0$ (where $Q_(upright("B4")) (t_*) = 0$):
- *$p in {3, 4}$:* $p - 5 < 0$ and $2p - n - 4 <= p - 5 < 0$, so $Q_(upright("B3")) (t_*) < 0 => R_(upright("B3"))^2 > R_(upright("B4"))^2$.
- *$p = 5$:* $4 Q_(upright("B3")) (t_*) = (n - 5)(6 - n)$, giving an exact tie at $n = 6$ ($R_(upright("B3"))^2 (6, 5) = R_(upright("B4"))^2 (6, 5) = 2$) and $R_(upright("B3"))^2 > R_(upright("B4"))^2$ for all $n >= 7$.
- *$p >= 6$:* If $n <= 2p - 4$, then $(p - 5) t_* + (2p - n - 4) > 0$ immediately. If $n > 2p - 4$, write $n = 2p - 4 + k$ ($k >= 1$) and $s_0 := k \/ (p - 5) > 0$; then
  $ (p - 5)^2 Q_(upright("B4")) (s_0) = -(p - 1)(p - 6) k^2 - [4(p - 5)(p - 4) + (p - 5)^2 (3p - 6)] k - (p - 5)^2 (p - 4)(2p - 2) < 0, $
  so $t_* > s_0$, hence $Q_(upright("B3")) (t_*) > 0 => R_(upright("B4"))^2 > R_(upright("B3"))^2$.

Moreover, $Q_4 (t) - Q_(upright("B4")) (t) = 2(n - p)(t + 1) > 0$ for all $t >= 0$, so $R_( *, 4 )^2 (n, p) < R_(upright("B4"))^2 (n, p) <= R_( *, 6 )^2 (n, p)$ strictly for all $n > p >= 3$. #h(1fr) $square$

== Explicit degree-$6$ SoS refutations for $R^2 < R_( *, 6 )^2 (n, p)$

Let $G := X_+^T X_+$, $t := norm(y)_2^2$, and $calI := chevron.l X_+ X_+^T - y y^T - I_n chevron.r$. Modulo $calI_(<= 6)$, $Tr(G^k) equiv (n - 1) + (1 + t)^k$ for $k = 1, 2, 3$.

*Mechanism 1 (Block 3, $H_((1)) (n) times.o H_((2,1)) (p)$ — optimal for $p in {3, 4, 5}$):* Set $u := Tr(G) X_+ - X_+ G$ and define the trace-free degree-$3$ tensor
$ tilde(T)_(i; a, b, c) := (G_(a b) (X_+)_(i c) - G_(a c) (X_+)_(i b)) - 1 / (p - 1) (delta_(a b) u_(i c) - delta_(a c) u_(i b)). $
Orthogonality of the trace-free projection yields the exact polynomial identity
$ 1/2 norm(tilde(T))_F^2 = 1 / (p - 1) ((p + 1) Tr(G) Tr(G^2) - p Tr(G^3) - Tr(G)^3). $
Modulo $calI_(<= 6)$, the $t^3$ terms cancel identically and $(n - 1)$ factors out:
$ 1/2 norm(tilde(T))_F^2 equiv (n - 1) / (p - 1) [(p - 2) t^2 - 3(n - p) t - n(n - p)] = (n - 1) / (p - 1) Q_(upright("B3")) (t) quad (mod calI_(<= 6)). $
Let $t_- < 0 < t_+ = R_(upright("B3"))^2 (n, p)$ be the roots of $Q_(upright("B3"))$. For any $R^2 < R_(upright("B3"))^2 (n, p)$,
$ (p - 1) / (2(n - 1)) norm(tilde(T))_F^2 + (p - 2)(R^2 - t)(t + |t_-|) + (p - 2)(t_+ - R^2) t + (p - 2)(t_+ - R^2)|t_-| in calI_(<= 6), $
an explicit degree-$6$ SoS refutation.

*Mechanism 2 (Block 4, $H_((1)) (n) times.o H_((2)) (p)$ mult. 2 — optimal for $p >= 6$):* If $R^2 < R_( *, 4 )^2 (n, p)$, Corollary 4b already gives a degree-$4$ refutation. Assume $R_( *, 4 )^2 (n, p) <= R^2 < R_(upright("B4"))^2 (n, p)$. Define the two trace-free degree-$3$ tensors in $H_((1)) (n) times.o H_((2)) (p)$:
$ A_(i; a, b) := (G_(a b) - (Tr G) / p delta_(a b)) y_i, quad B_(i; a, b) := (X_+)_(i a) (X_+^T y)_b + (X_+)_(i b) (X_+^T y)_a - 2 / p delta_(a b) (X_+ X_+^T y)_i. $
Direct expansion modulo $calI_(<= 6)$ (using $y^T (X_+ X_+^T)^k y equiv t(1 + t)^k$) yields the $2 times 2$ Gram matrix $M_2 (t)$:
$ norm(A)_F^2 equiv t / p [(p - 1) t^2 - 2(n - p) t - n(n - p)] =: a_(1 1) (t), quad chevron.l A, B chevron.r equiv (2 t (1 + t)) / p [(p - 1) t - (n - p)] =: a_(1 2) (t), $
$ norm(B)_F^2 equiv (2 t (1 + t)) / p [(2p - 2) t + (n p + p - 2)] =: a_(2 2) (t). $
The $t^3$-coefficient in $a_(1 1) a_(2 2) - a_(1 2)^2$ cancels identically, yielding
$ det M_2 (t) = (2(n - 1)) / p t^2 (1 + t) Q_(upright("B4")) (t). $
Fix constants $tilde(alpha) := 2(p - 1) R^2 + (n p + p - 2) > 0$ and $tilde(beta) := -((p - 1) R^2 - (n - p)) < 0$ (since $R^2 >= R_( *, 4 )^2 > (n - p)\/(p - 1)$), so that $tilde(alpha) = lambda a_(2 2) (R^2)$ and $tilde(beta) = -lambda a_(1 2) (R^2)$ with $lambda := p \/ (2 R^2 (1 + R^2))$. Define the quadratic $q(t) := (p \/ t)(tilde(alpha)^2 a_(1 1) (t) + 2 tilde(alpha) tilde(beta) a_(1 2) (t) + tilde(beta)^2 a_(2 2) (t)) = c_2 t^2 + c_1 t + c_0$. Then:
1. $c_2 = (p - 1)(tilde(alpha) + 2 tilde(beta))^2 = (p - 1) C^2 > 0$, where $C := (n - 1)(p + 2)$.
2. At $t = R^2$, since $norm(tilde(alpha) A + tilde(beta) B)_F^2|_(t = R^2) = (tilde(alpha)^2 \/ a_(2 2) (R^2)) det M_2 (R^2) = lambda tilde(alpha) det M_2 (R^2)$, we have
   $ q(R^2) = p / R^2 dot tilde(alpha) / (2 R^2 (1 + R^2) \/ p) det M_2 (R^2) = p (n - 1) tilde(alpha) Q_(upright("B4")) (R^2) < 0. $
3. *Exact proof that $c_0 = q(0) < 0$:* Set $u := -tilde(beta) > 0$, so $tilde(alpha) = C + 2 u$. Completing the square gives $(p - 1) Q_(upright("B4")) (R^2) = u^2 - 2(n - p) u - (n - p) C < 0$, hence $u^2 < 2(n - p) u + (n - p) C$. Exact expansion of $q(0)$ gives
   $ q(0) = -n(n - p) C^2 - 4(n - 1)(n - p) C u + K u^2, quad K := 2(n p + p - 2) - 4(n - 2)(n - p) < 2 n (p + 2). $
   If $K <= 0$, then $q(0) < 0$ immediately. If $K > 0$, substituting the upper bound on $u^2$ yields
   $ q(0) < (n - p) C (K - n C) + 2(n - p) u (K - 2(n - 1) C) < 0, $
   since for all $n >= 4$ we have $n C = n(n - 1)(p + 2) > 2 n (p + 2) > K$ and $2(n - 1) C > 2 n (p + 2) > K$.

Thus $q(t)$ has roots $r_- < 0 < R^2 < r_+$, so $-t q(t) = c_2 (R^2 - t) t(t + |r_-|) + c_2 (r_+ - R^2) t(t + |r_-|)$. Choosing $epsilon := c_2 (r_+ - R^2) \/ (p - 1) > 0$ and adding $epsilon S(X_+, y) equiv (epsilon \/ p) Q_4 (t)$ (where $S(X_+, y) = norm(G - ((n + t)\/p) I_p)_F^2$ has degree $4$) cancels the $t^2$ term identically:
$ norm(tilde(alpha) A + tilde(beta) B)_F^2 + epsilon S(X_+, y) + c_2 / p (R^2 - t)(t^2 + |r_-| t) + (c_2 (r_+ - R^2)|r_-| + 2 epsilon (n - p)) / p t + (epsilon n (n - p)) / p in calI_(<= 6), $
an explicit degree-$6$ SoS refutation (noting $t^2 + |r_-| t = norm(y)_2^4 + |r_-| norm(y)_2^2$ is a degree-$4$ SoS, so $(R^2 - t)(t^2 + |r_-| t)$ has degree $6$).

== Exact degree-$6$ lower bound for all $R^2 >= R_( *, 6 )^2 (n, p)$

We show that the degree-$6$ $O(p)$-Weingarten pseudo-expectation $tEE_R$ (Section 4, specialized to $q = 1$, $d = 3$, and $y = R u$ with $u ~ Unif(S^(n-1))$) is PSD for *every* $R^2 >= R_( *, 6 )^2 (n, p)$, including the exact equality endpoint $R^2 = R_( *, 6 )^2 (n, p)$. By Lemma 2, $tEE_R$ vanishes identically on $chevron.l X_+ X_+^T - y y^T - I_n, norm(y)_2^2 - R^2 chevron.r_(<= 6)$. For $k in {1, 2, 3}$ and $p >= 3$, the explicit Weingarten inverses $Wg_p^((k)) = (G_p^((k)))^(-1)$ are:
- $k = 1$: $Wg_p^((1)) = (1\/p)$;
- $k = 2$: $w_1 = (p + 1)\/(p(p - 1)(p + 2))$ on $m_1 = m_2$, $w_2 = -1\/(p(p - 1)(p + 2))$ on $m_1 != m_2$;
- $k = 3$: $w_((1,1,1)) = (p^2 + 3p - 2)\/D_3 (p)$, $w_((2,1)) = -(p + 2)\/D_3 (p)$, $w_((3)) = 2\/D_3 (p)$, where $D_3 (p) := p(p - 1)(p - 2)(p + 2)(p + 4)$.

By sign-flip invariance $(X_+, y) |-> (-X_+, y)$ and $(X_+, y) |-> (X_+, -y)$, $RR[X_+, y]_(<= 3)$ splits into 4 mutually orthogonal parity blocks.

*Blocks 1 and 2 (Even $X_+$, Even $y$; Odd $X_+$, Odd $y$).* Both have total degree at most $2$, so they are already PSD for all $R^2 >= R_( *, 4 )^2 (n, p)$ by Corollary 4b (and strictly positive on $H_emptyset (n) times.o H_((2)) (p)$ since $R_( *, 6 )^2 > R_( *, 4 )^2$).

*Isotypic reduction ($17 -> 14$ components modulo $calI$).* Modulo $y_i y_j = (X_+ X_+^T - I_n)_(i j)$, all $X_+ y^2$ terms in Block 3 reduce to $RR[X_+]_1 plus.o RR[X_+]_3$, and all $y^3$ terms in Block 4 reduce to $RR^n times.o (RR[X_+]_0 plus.o RR[X_+]_2)$. Before quotienting by $calI$, $RR[X_+]_1 plus.o RR[X_+]_3$ (Block 3) has *8* $O(n) times O(p)$-isotypic components and $RR^n times.o (RR[X_+]_0 plus.o RR[X_+]_2)$ (Block 4) has *9* components (17 total). In Block 4, the 3 components with $O(p)$-irrep $H_emptyset (p)$ ($H_((1)) (n)^(plus.o 3)$, $H_((3)) (n)$, and $H_((2,1)) (n)$ tensored with $H_emptyset (p)$) reduce modulo $X_+ X_+^T equiv I_n + y y^T$ to pure $y$-polynomials (in particular $H_((2,1)) (n) times.o H_emptyset (p)$ vanishes identically mod $calI$), leaving *14* non-trivial isotypic components (8 in Block 3 + 6 in Block 4). By Schur's Lemma for real-type orthogonal irreps, it suffices to verify PSDness on each:

*Block 3 (Odd $X_+$, Even $y$ — 8 components, writing $t := R^2$):*
1. *$H_((1)) (n) times.o H_((1)) (p)$ (mult. 3, spanned by $X_+, Tr(G) X_+, X_+ G$):* Modulo $calI$, every combination reduces to $(alpha I_n + gamma y y^T) X_+$, giving $tEE_R [norm((alpha I_n + gamma y y^T) X_+)_F^2] = EE_y [Tr((alpha I_n + gamma y y^T)^2 (I_n + y y^T))] >= 0$ for all $t >= 0$.
2. *$H_((1,1,1)) (n) times.o H_((1,1,1)) (p)$ (mult. 1, $3 times 3$ minors):* By Cauchy–Binet, $sum_(|S| = |T| = 3) tEE_R [det((X_+)_(S, T))^2] = EE_y [e_3 (I_n + y y^T)] = binom(n, 3) + binom(n - 1, 2) t > 0$ for all $t >= 0$.
3. *$H_((3)) (n) times.o H_((1)) (p)$ and $H_((2,1)) (n) times.o H_((1)) (p)$ (mult. 1 each):* Modulo $calI$, $sum_a (X_+)_(i a) (X_+)_(j a) equiv y_i y_j$ ($i != j$), so both test polynomials reduce to linear-in-$X_+$ forms $sum_i g_i (y) (X_+)_(i 0)$, whose expectation is $(1\/p) EE_y [g(y)^T (I_n + y y^T) g(y)] >= 0$ for all $t >= 0$.
4. *$H_((3)) (n) times.o H_((3)) (p)$ (mult. 1):* For $f_1 = sum_(pi in S_3) (X_+)_(0, pi(0)) (X_+)_(1, pi(1)) (X_+)_(2, pi(2))$, exact evaluation via $Wg_p^((3))$ gives
   $ tEE_R [f_1^2] = 6 / (p(p - 1)(p + 4)) (1 + (3 t) / n + (6(p + 1) t^2) / ((p + 2) n(n + 2)) + (6(p - 1) t^3) / ((p + 2) n(n + 2)(n + 4))) > 0 quad forall t >= 0. $
5. *$H_((2,1)) (n) times.o H_((2,1)) (p)$ (mult. 1):* For $f_2 = 2 (X_+)_(0 0) (X_+)_(1 1) (X_+)_(2 2) - (X_+)_(0 1) (X_+)_(1 2) (X_+)_(2 0) - (X_+)_(0 2) (X_+)_(1 0) (X_+)_(2 1)$, exact evaluation via $Wg_p^((3))$ gives
   $ tEE_R [f_2^2] = 6 / (p(p - 2)(p + 2)) (1 + (3 t) / n + (3(p - 2) t^2) / ((p - 1) n(n + 2))) > 0 quad forall t >= 0. $
6. *$H_((1)) (n) times.o H_((3)) (p)$ (mult. 1):* Projecting $S_(i; a, b, c) := G_(a b) (X_+)_(i c) + G_(a c) (X_+)_(i b) + G_(b c) (X_+)_(i a)$ onto its trace-free part $tilde(S)$ gives $((p + 2)\/3) norm(tilde(S))_F^2 equiv F_(1 3) (t) := (p - 2) Tr(G) Tr(G^2) + 2p Tr(G^3) - Tr(G)^3$ (mod $calI_(<= 6)$), which satisfies the exact algebraic identity
   $ F_(1 3) (t) = (3 t + n + 2) Q_4 (t) + 2(n - 1) t (t + n - p) > 0 quad forall t >= R_( *, 4 )^2 (n, p). $
7. *$H_((1)) (n) times.o H_((2,1)) (p)$ (mult. 1):* By Mechanism 1 above, $1/2 tEE_R [norm(tilde(T))_F^2] = ((n - 1)\/(p - 1)) Q_(upright("B3")) (t) >= 0$ for all $t >= R_(upright("B3"))^2 (n, p)$ (vanishing at $t = R_(upright("B3"))^2$ when $p <= 5$).

*Block 4 (Even $X_+$, Odd $y$ — $O(p)$-trivial sector + 6 non-trivial components):* Let $M_(i j) := (X_+)_(i 0) (X_+)_(j 1) - (X_+)_(i 1) (X_+)_(j 0) in H_((1,1)) (p)$ and $S_(i j) := (X_+)_(i 0) (X_+)_(j 1) + (X_+)_(i 1) (X_+)_(j 0) in H_((2)) (p)$.
1. *$O(p)$-trivial sector:* Reduces modulo $calI$ to polynomials in $y$ alone; PSD for all $t >= 0$ since $y ~ sqrt(t) Unif(S^(n-1))$ is a real distribution.
2. *Entire $H_((1,1)) (p)$-sector (all 3 irreps: $H_((1,1,1)) (n)$, $H_((2,1)) (n)$, $H_((1)) (n)$ tensored with $H_((1,1)) (p)$):* Since $tEE_U [M_(i j) M_(k l) | y] = (2\/(p(p - 1))) (B_(i k) B_(j l) - B_(i l) B_(j k)) = (2\/(p(p - 1))) (B and B)_((i j), (k l)) succ.eq 0$ for $B := I_n + y y^T succ 0$, the entire $H_((1,1)) (p)$-sector is PSD for all $t >= 0$.
3. *$H_((3)) (n) times.o H_((2)) (p)$ and $H_((2,1)) (n) times.o H_((2)) (p)$ (mult. 1 each):* Pick test polynomials $f = sum_(i, j) C_(i j) (y) S_(i j)$ with symmetric $C(y)$ supported on ${0, 1, 2}$ (namely $S_(0 1) y_2 + S_(1 2) y_0 + S_(2 0) y_1$ for $H_((3)) (n)$, and $S_(0 1) y_2 - S_(0 2) y_1$ for $H_((2,1)) (n)$). Exact evaluation via $Wg_p^((2))$ gives
   $ tEE_R [(sum_(i, j) C_(i j) (y) S_(i j))^2] = 4 / ((p - 1)(p + 2)) EE_y [Tr(M(y)^2) - 1/p (Tr M(y))^2], $
   where $M(y) := B^(1\/2) C(y) B^(1\/2)$ is real symmetric with $rank(M(y)) = rank(C(y)) <= 3 <= p$ pointwise for *every* $y in RR^n$ (in fact $rank <= 2$ for $H_((2,1)) (n)$). By Cauchy–Schwarz on the at most $3$ nonzero eigenvalues of $M(y)$, $(Tr M(y))^2 <= 3 Tr(M(y)^2) <= p Tr(M(y)^2)$ pointwise in $y$, hence $tEE_R [f^2] >= 0$ for all $t >= 0$, and Schur's Lemma extends positivity to the full irreps.
4. *$H_((1)) (n) times.o H_((2)) (p)$ (mult. 2):* Represented by the $2 times 2$ Gram matrix $M_2 (t)$ of Mechanism 2, which satisfies $a_(2 2) (t) > 0$ for all $t > 0$ and $det M_2 (t) = (2(n - 1)\/p) t^2 (1 + t) Q_(upright("B4")) (t) >= 0$ for all $t >= R_(upright("B4"))^2 (n, p)$ (vanishing at $t = R_(upright("B4"))^2$ when $p >= 6$ or $(n, p) = (6, 5)$).

Thus $tEE_R$ is PSD at degree $6$ for every $R^2 >= R_( *, 6 )^2 (n, p)$, proving $degSoS(calS_R (n, p, 1)) = 8$ for all $R^2 >= R_( *, 6 )^2 (n, p)$ and completing Theorem 6. Finally, specializing $X_- = (y, 0, dots, 0) in RR^(n times q)$ pulls back any degree-$6$ refutation of $calS_R (n, p, q)$ to one of $calS_R (n, p, 1)$, proving Corollary 6b. #h(1fr) $square$

= Independent computational verification

All algebraic identities, exact rational Weingarten formulas, isotypic decompositions, and full moment matrices are independently verified by the standalone script `verify_sylvester_sos.py` (using exact `fractions.Fraction` and `numpy`, exiting with code `0`):
- *Theorem 1 (Parts A & B):* Verified all kernel, Cauchy–Binet, trace, and Cayley–Hamilton identities across $(p, q)$ and exact complex solutions.
- *Theorem 2 & Proposition 3 (All-$q$ resolution & fixed-$B$ barrier):* Verified $G_p^((k)) succ 0$ and contraction identities up to $k = 4$, Lemma 4 boundary stress tests (including $ell(mu) > s\/2$) and exact sharpness at $m' = 2(p' - s) + 2$, end-to-end exact $O(4)$-Weingarten PSDness at $(n, p, q) = (5, 4, 2)$, $d = 4$ (full $625 times 625$ multilinear $X_+$ space, all 5 Young shapes), diagonal matrix-polynomial phase transitions at degrees $8, 12, 16$ ($q = 1, 2, 3$), and the exact degree-$8$ ideal identity of Proposition 3 across $(n, p, q) in {(4,3,1), (5,4,2), (6,4,2), (7,5,3)}$.
- *Theorem 4 & Corollary 4b (`NormWRank` exact degree-$4$ & general-$q$ $calS_R$):* Verified all 4 corner eigenvalues, all 5 mixed invariants $I_1, dots, I_5$, $S_(+ +)$, and the Schur complement in exact `Fraction` arithmetic, plus the *full un-reduced degree-$4$ moment matrix* in original $(X, Y)$ variables at the exact equality endpoints $B = B_* (n, r)$ for $(3, 2)$ ($B_* = 18$, dim $91$), $(4, 2)$, and $(4, 3)$ ($B_* = 16$, dim $325$) with $lambda_min >= -10^(-15)$ and ideal/norm errors $<= 10^(-14)$.
- *Theorem 5 (Shifted-Chebyshev degree-$4 D$):* Verified the Chebyshev–Lagrange matrix-SoS identity to $10^(-14)$ across $D in {1, 2, 3, 4}$ and verified the tightened ceiling $4 D_0$ across a wide grid of $(n, r, R)$.
- *Theorem 6 & Corollary 6b (Exact degree-$6$ phase diagram):* Verified the Crossover Lemma (including exact tie $R_(upright("B3"))^2 (6, 5) = R_(upright("B4"))^2 (6, 5) = 2$), Mechanism 1 & Mechanism 2 polynomial identities, $q(R^2) = p(n - 1) tilde(alpha) Q_(upright("B4")) (R^2)$ and $q(0) < 0$, exact `Fraction` Weingarten formulas for $H_((3)) times.o H_((3))$ and $H_((2,1)) times.o H_((2,1))$, and the *full degree-$6$ Block 3 ($376 times 376$) and Block 4 ($316 times 316$) moment matrices* at $(n, p) = (4, 3)$ at exact endpoints $R_(upright("B4"))^2 = 3$ and $R_(upright("B3"))^2 = 4$ (PSD to $10^(-15)$ at the endpoints, strictly indefinite below).

= References

#set text(size: 8.8pt)
#set par(leading: 0.41em)

\[1\] D. Kunisky and X. Yu. _The sum-of-squares complexity of linear-algebraic principles._ Preprint, November 2026 (`arXiv:2611.05250v1`). \
\[2\] B. Collins and P. Śniady. _Integration with respect to the Haar measure on unitary, orthogonal and symplectic group._ Communications in Mathematical Physics 264(3), 2006, pp. 773–795. \
\[3\] R. Goodman and N. R. Wallach. _Symmetry, Representations, and Invariants._ Graduate Texts in Mathematics 255, Springer, 2009. \
\[4\] J. B. Lasserre. _Global optimization with polynomials and the problem of moments._ SIAM Journal on Optimization 11(3), 2001, pp. 796–817. \
\[5\] P. A. Parrilo. _Structured semidefinite programs and semialgebraic geometry methods in robustness and optimization._ Ph.D. thesis, California Institute of Technology, 2000. \
\[6\] D. Grigoriev. _Linear lower bound on degrees of Positivstellensatz calculus proofs for the parity._ Theoretical Computer Science 259(1–2), 2001, pp. 613–622. \
\[7\] N. Fleming, P. Kothari, and T. Pitassi. _Semialgebraic proofs and efficient algorithm design._ Foundations and Trends in Theoretical Computer Science 14(1–2), 2019, pp. 1–221.
