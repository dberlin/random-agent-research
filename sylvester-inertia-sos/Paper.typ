#let author = "Daniel Berlin"
#let title = "Exact Sum-of-Squares Degree of Sylvester's Law of Inertia and Quantitative Archimedean Phase Transitions"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let RR = $bb(R)$
#let CC = $bb(C)$
#let EE = $bb(E)$
#let tEE = $tilde(bb(E))$
#let calS = $cal(S)$
#let calI = $cal(I)$
#let calP = $cal(P)$
#let Tr = $op("Tr")$
#let rank = $op("rank")$
#let diag = $op("diag")$
#let Sym = $op("Sym")$
#let End = $op("End")$
#let Unif = $op("Unif")$
#let Haar = $op("Haar")$
#let Wg = $op("Wg")$
#let loops = $op("loops")$
#let spn = $op("span")$
#let degSoS = $deg_(upright("SoS"))$
#let WRank = $upright("WRank")$
#let TFrame = $upright("TFrame")$
#let NormWRank = $upright("NormWRank")$
#let ind = $bold(1)$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Exact Sum-of-Squares Degree of Sylvester's Law of Inertia \
    and Quantitative Archimedean Phase Transitions
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/sylvester-inertia-sos")[github.com/dberlin/random-agent-research/sylvester-inertia-sos]]
]

#v(0.45em)

*Abstract.* We determine the Sum-of-Squares (SoS) proof complexity of *Sylvester's Law of Inertia*—the real semi-algebraic principle stating that a symmetric matrix $A in RR^(n times n)$ with positive inertia $n_+ (A) > p$ admits no indefinite symmetric factorization $calS(A, p, q) : X_+ X_+^T - X_- X_-^T = A$ with $X_+ in RR^(n times p)$ and $X_- in RR^(n times q)$. Unlike the Weak Rank Principle $X Y^T = A$ recently resolved by Kunisky and Yu (`arXiv:2611.05250v1`), whenever $p + q >= rank(A)$ the system $calS(A, p, q)$ is satisfiable over $CC$ (so its Nullstellensatz and Polynomial Calculus degrees are $infinity$), making it a purely real principle interpolating between the Tight Frame Principle ($q = 0$, degree $4$) and Weak Rank ($q >= p$, degree $2p + 2$). We establish four main results:
(1) *Dual upper bounds (Theorem 1):* For every symmetric $A$ with $n_+ (A) > p$ and all $n > p >= 0$, $q >= 0$, $degSoS(calS(A, p, q)) <= min(2p + 2, 4q + 4)$, via a signed $p times p$ minor kernel vector and Cauchy–Binet ($2p + 2$) together with a Cayley–Hamilton identity on $I_q + X_-^T X_-$ giving a constant-degree bound $4q + 4$ independent of $p$ and $n$.
(2) *Discontinuous jump $4 -> 8$ for $q = 1$ (Theorem 2):* For every symmetric positive semidefinite (PSD) $A$ with $rank(A) > p$ and all $n > p >= 0$, $degSoS(X_+ X_+^T - y y^T = A) = min(2p + 2, 8)$. Thus adding a single negative rank-$1$ term causes the SoS degree to jump discontinuously from $4$ to $8$ for all $p >= 3$, proved via an explicit $O(p)$-Weingarten pseudo-expectation $tEE_R$, rational-function continuation, and a complete $O(n) times O(p)$-isotypic decomposition at degree $6$.
(3) *Exact quantitative Archimedean phase transition at degree $4$ (Theorem 3):* For $calS_R (n, p) : X_+ X_+^T - y y^T = I_n, norm(y)_2^2 <= R^2$ ($n > p >= 2$), a degree-$4$ SoS refutation exists *if and only if* $R^2 < R_*^2 (n, p) := (n - p + sqrt((n - p)(n p - p)))/(p - 1)$, while for all $R^2 >= R_*^2 (n, p)$ (including the exact equality endpoint $R^2 = R_*^2 (n, p)$, even under $norm(y)_2^2 = R_*^2$) we have $degSoS(calS_R (n, p)) >= 6$.
(4) *General $q >= 0$ (Theorem 4):* For every PSD $A$ with $rank(A) > p$ and $p + q >= 1$, $degSoS(calS(A, p, q)) = 2p + 2$ whenever $q >= p$, and $2q + 2 <= degSoS(calS(A, p, q)) <= min(2p + 2, 4q + 4)$ whenever $1 <= q < p$, with an analogous extension to arbitrary symmetric $A$ when $q >= n_- (A)$.

= Introduction, notation, and main results

Given a real symmetric matrix $A in RR^(n times n)$, let $(n_+ (A), n_- (A), n_0 (A))$ denote its *inertia*—the numbers of positive, negative, and zero eigenvalues of $A$, respectively, so $n_+ (A) + n_- (A) + n_0 (A) = n$ and $rank(A) = n_+ (A) + n_- (A)$. *Sylvester's Law of Inertia* asserts that whenever $n_+ (A) > p$, the polynomial system
$ calS(A, p, q) : quad X_+ X_+^T - X_- X_-^T = A, quad X_+ in RR^(n times p), ; X_- in RR^(n times q), $
has no real solution. In this paper, we determine the exact degree required to refute $calS(A, p, q)$ in the Sum-of-Squares (SoS) proof system.

For a system $calS$ of real polynomial equalities ${h_r (z) = 0}$ and inequalities ${g_s (z) >= 0}$ in variables $z$, a *degree-$2d$ SoS refutation* is an algebraic identity
$ -1 = sigma_0 (z) + sum_s sigma_s (z) g_s (z) + sum_r tau_r (z) h_r (z), $
where $sigma_0, sigma_s$ are sums of squares of real polynomials, $tau_r$ are real polynomials, and every summand on the right-hand side has total degree at most $2d$. We denote by $degSoS(calS)$ the minimum even integer $2d >= 0$ for which a degree-$2d$ SoS refutation exists. By standard duality (Lasserre \[4\], Parrilo \[5\]), $degSoS(calS) > 2d$ if and only if there exists a *degree-$2d$ pseudo-expectation*—a linear functional $tEE : RR[z]_(<= 2d) -> RR$ with $tEE[1] = 1$ that vanishes on the truncated ideal $calI_(<= 2d) = chevron.l h_r chevron.r_(<= 2d)$ and satisfies $tEE[f^2] >= 0$ for all $deg(f) <= d$ and $tEE[f^2 g_s] >= 0$ for all $deg(f^2 g_s) <= 2d$.

*Boundary convention ($p = q = 0$).* When $p = q = 0$, the system $calS(A, 0, 0)$ has zero variables and constant constraints $-A_(i j) = 0$ of degree $0$. Since $n_+ (A) > 0$, at least one entry $A_(i j)$ is nonzero, so $-1$ is a constant multiple of $-A_(i j)$ and $degSoS(calS(A, 0, 0)) = 0$.

== Prior work and motivation

In a recent paper, Kunisky and Yu \[1\] initiated a systematic study of the SoS degree of basic principles of real linear algebra:
- *Weak Rank Principle* ($WRank_r^n (A)$: $X Y^T = A$ with $X, Y in RR^(n times r)$ and $rank(A) > r$): exact SoS degree $2r + 2$ (\[1, Theorem 2.1\]).
- *Tight Frame Principle* ($TFrame_r^n$: $X X^T = I_n$ with $X in RR^(n times r)$ and $n > r >= 1$): degree $4$ (\[1, Theorem 2.2\]).
- *Matrix Inversion and Orthogonality*: proving $X Y = I_n => Y X = I_n$ requires exact degree $2n + 2$ (\[1, Theorem 2.3\]), whereas proving $X X^T = I_n => X^T X = I_n$ has degree $4$ (\[1, Theorem 2.4\]).
- *Norm-Constrained Weak Rank* ($NormWRank_r^(n, B) (I_n)$: $X Y^T = I_n$ with $norm(X)_F^2 + norm(Y)_F^2 <= B$): Kunisky and Yu establish quantitative non-matching upper and lower degree trade-offs (\[1, Theorems 2.6 and 2.9\]): an upper bound of degree $4 D$ whenever $(n - r) sinh^2 ((2 D - 1) op("arcsinh")(2 \/ sqrt(B - 2n))) > (B - 2n)\/4$ (giving $O_C (sqrt(n) log n)$ for $2n < B < C n$), and a lower bound preserving the exact unbounded degree $2r + 2$ for sufficiently large $B$.

Sylvester's Law of Inertia $calS(A, p, q)$ sits directly between Tight Frame ($q = 0$, degree $4$) and Weak Rank ($q >= p$, degree $2p + 2$), and exhibits two phenomena absent from Weak Rank:
1. *Purely real (semi-algebraic) character:* Whenever $p + q >= rank(A)$ (for example, $A = I_(p+1)$ and $q = 1$), $calS(A, p, q)$ is satisfiable over $CC$—for instance, $X_+ = binom(I_p, 0)$ and $y = (0, dots, 0, upright(i))^T$ satisfy $X_+ X_+^T - y y^T = I_(p+1)$. Consequently, its Nullstellensatz and Polynomial Calculus degrees are $infinity$; any refutation must genuinely use the ordering of $RR$.
2. *Sharp phase transitions in $q$ and in the Archimedean radius $R$:* Passing from $q = 0$ to $q = 1$ causes a discontinuous jump in the SoS degree from $4$ to $8$ for all $p >= 3$ (strictly doubling the Weak Rank pullback lower bound $2q + 2 = 4$), and adding the explicit norm constraint $norm(y)_2^2 <= R^2$ yields an *exact* degree-$4$ threshold $R_*^2 (n, p)$ with no gap between upper and lower bounds.

== Main results

Table 1 summarizes our theorems and clearly records which statements hold for arbitrary symmetric matrices $A$ with $n_+ (A) > p$ versus symmetric PSD matrices $A$ with $rank(A) > p$.

#block(breakable: false)[
#align(center)[
#set text(size: 8.2pt)
#set par(justify: false)
#table(
  columns: (0.85in, 1.50in, 1.55in, 2.60in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Result*], [*Hypotheses on $A$*], [*Parameters*], [*SoS degree bound*],
  [Convention], [Symmetric, $n_+ (A) > 0$], [$p = q = 0$], [$degSoS(calS(A, 0, 0)) = 0$ (zero variables)],
  [Theorem 1], [Arbitrary symmetric, $n_+ (A) > p$], [$n > p >= 0$, $q >= 0$], [$degSoS(calS(A, p, q)) <= min(2p + 2, 4q + 4)$],
  [Theorem 2], [Symmetric PSD, $rank(A) > p$], [$n > p >= 0$, $q = 1$], [$degSoS(X_+ X_+^T - y y^T = A) = min(2p + 2, 8)$ (exact)],
  [Theorem 3], [$A = I_n$ with $norm(y)_2^2 <= R^2$], [$n > p >= 2$, $q = 1$, $R >= 0$], [$degSoS(calS_R (n, p)) = 4$ iff $R^2 < R_*^2 (n, p)$; $>= 6$ iff $R^2 >= R_*^2 (n, p)$],
  [Theorem 4], [Symmetric PSD, $rank(A) > p$], [$n > p >= 0$, $q >= 0$, $p + q >= 1$], [$= 2p + 2$ if $q >= p$; $in [2q + 2, min(2p + 2, 4q + 4)]$ if $1 <= q < p$],
  [Theorem 4 (gen. sym.)], [Arbitrary symmetric, $n_+ (A) > p$], [$q >= n_- (A)$, $q' := q - n_- (A)$, $p + q' >= 1$], [$>= 2 min(p, q') + 2$ ($= 2p + 2$ if $q' >= p$; $>= min(2p + 2, 8)$ if $q' = 1$)],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Summary of exact SoS degree bounds for Sylvester's Law of Inertia $calS(A, p, q)$ and hypotheses on $A$.]
]
]

*Theorem 1 (Dual Upper Bounds for Arbitrary Symmetric $A$).* _For all integers $n > p >= 0$, $q >= 0$, and every symmetric matrix $A in RR^(n times n)$ with positive inertia $n_+ (A) > p$,_
$ degSoS(X_+ X_+^T - X_- X_-^T = A) <= min(2p + 2, 4q + 4). $
_In particular, $q = 0$ recovers the degree-$4$ Tight Frame refutation \[1, Theorem 2.2\], and for every fixed $q >= 0$ the SoS degree is bounded by the constant $4q + 4$, independent of $p$ and $n$._

*Theorem 2 (Exact SoS Degree for $q = 1$: Discontinuous Jump $4 -> 8$).* _For all integers $n > p >= 0$ and every symmetric positive semidefinite matrix $A in RR^(n times n)$ with $rank(A) > p$,_
$ degSoS(X_+ X_+^T - y y^T = A) = min(2p + 2, 8) = cases(
  2 & "if" p = 0,
  4 & "if" p = 1,
  6 & "if" p = 2,
  8 & "if" p >= 3.
) $
_Thus adding a single negative rank-$1$ term ($q = 0 -> q = 1$) causes the SoS degree to jump discontinuously from $4$ to $8$ for all $p >= 3$, strictly doubling the Weak Rank pullback lower bound $2q + 2 = 4$._

*Theorem 3 (Exact Quantitative Archimedean Degree-$4$ Threshold).* _For all integers $n > p >= 2$ and every real $R >= 0$, consider the norm-bounded system_
$ calS_R (n, p) : quad X_+ X_+^T - y y^T = I_n, quad norm(y)_2^2 <= R^2, quad (X_+ in RR^(n times p), ; y in RR^n), $
_and define the explicit threshold_
$ R_*^2 (n, p) := (n - p + sqrt((n - p)(n p - p))) / (p - 1). $
_Then:_
1. _If $R^2 < R_*^2 (n, p)$, then $calS_R (n, p)$ admits an explicit degree-$4$ SoS refutation (and $degSoS(calS_R (n, p)) = 4$)._
2. _If $R^2 >= R_*^2 (n, p)$—including the exact equality endpoint $R^2 = R_*^2 (n, p)$—then no degree-$4$ SoS refutation of $calS_R (n, p)$ exists (even with the equality constraint $norm(y)_2^2 = R^2$): $degSoS(calS_R (n, p)) >= 6$._

*Theorem 4 (General $q >= 0$ with $p + q >= 1$).* _Let $n > p >= 0$ and $q >= 0$ be integers with $p + q >= 1$. For every symmetric positive semidefinite matrix $A in RR^(n times n)$ with $rank(A) > p$:_
1. _If $q >= p$, then $degSoS(X_+ X_+^T - X_- X_-^T = A) = 2p + 2$ (exact)._
2. _If $1 <= q < p$, then $2q + 2 <= degSoS(X_+ X_+^T - X_- X_-^T = A) <= min(2p + 2, 4q + 4)$._

_More generally, for every symmetric matrix $A in RR^(n times n)$ with $n_+ (A) > p$ and $q >= n_- (A)$, setting $q' := q - n_- (A)$, whenever $p + q' >= 1$ we have $degSoS(calS(A, p, q)) >= 2 min(p, q') + 2$, with equality $degSoS(calS(A, p, q)) = 2p + 2$ whenever $q' >= p$ and $degSoS(calS(A, p, q)) >= min(2p + 2, 8)$ when $q' = 1$._

Our results leave open a natural conjecture for the intermediate regime $2 <= q < p$: we conjecture that $degSoS(calS(I_n, p, q)) = min(2p + 2, 4q + 4)$ for all $n > p >= 0$ and $q >= 0$ with $p + q >= 1$.

= Preliminaries: Reduction to $A = I_m$

Let $A in RR^(n times n)$ be symmetric with inertia $(m, n_-, n_0)$, where $m := n_+ (A) > p$, $n_- := n_- (A)$, and $n_0 := n_0 (A) = n - m - n_-$. Write an orthogonal diagonalization
$ A = Q diag(D_+, -D_-, 0_(n_0)) Q^T, $
where $Q in O(n)$, $D_+ = diag(mu_1, dots, mu_m)$ with $mu_1, dots, mu_m > 0$, $D_- = diag(lambda_1, dots, lambda_(n_-))$ with $lambda_1, dots, lambda_(n_-) > 0$, and $0_(n_0)$ is the $n_0 times n_0$ zero block (omitted when $n_0 = 0$).

- *Upper-bound reduction (arbitrary symmetric $A$):* Define the degree-$1$ linear map $tilde(X)_plus.minus := D_+^(-1\/2) (Q^T X_plus.minus)_([m], :) in RR^(m times p)$ (resp. $RR^(m times q)$). Multiplying $Q^T (X_+ X_+^T - X_- X_-^T - A) Q = 0$ on the top-left $m times m$ block by $D_+^(-1\/2)$ on both sides yields $tilde(X)_+ tilde(X)_+^T - tilde(X)_- tilde(X)_-^T = I_m$. Substituting this linear map into any degree-$2d$ SoS refutation of $calS(I_m, p, q)$ gives a degree-$2d$ SoS refutation of $calS(A, p, q)$, so
  $ degSoS(calS(A, p, q)) <= degSoS(calS(I_m, p, q)). $
- *Exact equivalence for PSD $A$ ($n_- = 0$, $rank(A) = m > p$):* Here $A = Q diag(D_+, 0_(n_0)) Q^T$. The degree-$1$ linear substitution
  $ X_+ = Q vec(D_+^(1\/2) tilde(X)_+, 0_(n_0 times p)), quad X_- = Q vec(D_+^(1\/2) tilde(X)_-, 0_(n_0 times q)) $
  pulls back $X_+ X_+^T - X_- X_-^T - A$ to $Q diag(D_+^(1\/2)(tilde(X)_+ tilde(X)_+^T - tilde(X)_- tilde(X)_-^T - I_m) D_+^(1\/2), 0_(n_0)) Q^T$, so any degree-$2d$ SoS refutation of $calS(A, p, q)$ pulls back to one of $calS(I_m, p, q)$. Hence for PSD $A$ of rank $m > p$, $degSoS(calS(A, p, q)) = degSoS(calS(I_m, p, q))$.
- *Lower-bound reduction for general symmetric $A$ with $q >= n_- (A)$:* Let $q' := q - n_- (A) >= 0$. Under the degree-$1$ affine substitution (written in the three-block decomposition $RR^m plus.o RR^(n_-) plus.o RR^(n_0)$)
  $ Q^T X_+ = mat(D_+^(1\/2) tilde(X)_+; 0_(n_- times p); 0_(n_0 times p)), quad Q^T X_- = mat(D_+^(1\/2) tilde(X)_-, 0_(m times n_-); 0_(n_- times q'), D_-^(1\/2); 0_(n_0 times q'), 0_(n_0 times n_-)), $
  where the last $n_-$ columns of $Q^T X_-$ are the constant three-block matrix $(0, D_-^(1\/2), 0)^T$ supported on the negative eigenspace, the negative block $-D_-$ cancels identically:
  $ Q^T (X_+ X_+^T - X_- X_-^T - A) Q = diag(D_+^(1\/2)(tilde(X)_+ tilde(X)_+^T - tilde(X)_- tilde(X)_-^T - I_m) D_+^(1\/2), ; 0_(n_-), ; 0_(n_0)). $
  Since affine degree-$1$ substitutions preserve total degree and sums of squares, $degSoS(calS(A, p, q)) >= degSoS(calS(I_m, p, q'))$.

= Dual upper bounds: Proof of Theorem 1

By Section 2, it suffices to prove $degSoS(calS(I_m, p, q)) <= min(2p + 2, 4q + 4)$ for $m > p >= 0$ and $q >= 0$. Let $calI := chevron.l X_+ X_+^T - X_- X_-^T - I_m chevron.r$, and let $calI_(<= 2d)$ denote the set of polynomials of the form $sum_(i, j) tau_(i j) (X_+ X_+^T - X_- X_-^T - I_m)_(i j)$ with every summand of degree at most $2d$.

== Part A: Degree-$2p + 2$ upper bound

If $p = 0$ and $q = 0$, then $degSoS = 0 <= 2$ by our convention. If $p = 0$ and $q >= 1$, taking the trace of $-X_- X_-^T - I_m = 0$ gives $m + norm(X_-)_F^2 in calI_(<= 2)$, a degree-$2$ SoS refutation.

Assume $p >= 1$. Restricting to the top-left $(p + 1) times (p + 1)$ principal block of $X_+ X_+^T - X_- X_-^T = I_m$, we may assume without loss of generality that $m = p + 1$, $X_+ in RR^((p+1) times p)$, and $X_- in RR^((p+1) times q)$. Define the vector $v(X_+) in RR^(p+1)$ of signed $p times p$ minors:
$ v_i (X_+) := (-1)^i det(X_+^((-i))), quad i in {1, dots, p + 1}, $
where $X_+^((-i)) in RR^(p times p)$ deletes row $i$ of $X_+$. Each $v_i$ is homogeneous of degree $p$ in $X_+$.

1. *Kernel identity:* For every column $a in [p]$, $(v^T X_+)_a = sum_(i=1)^(p+1) (-1)^i (X_+)_(i a) det(X_+^((-i)))$ is the Laplace expansion of the determinant of a $(p + 1) times (p + 1)$ matrix with two identical columns, hence $v^T X_+ = 0$ identically in $RR[X_+]$. Therefore,
   $ -norm(v)_2^2 - norm(X_-^T v)_2^2 = v^T (X_+ X_+^T - X_- X_-^T - I_(p+1)) v in calI_(<= 2p + 2). $
2. *Cauchy–Binet identity:* Identically in $RR[X_+]$,
   $ norm(v)_2^2 = sum_(i=1)^(p+1) det(X_+^((-i)))^2 = det(X_+^T X_+) = sum_(i=1)^(p+1) det((X_+ X_+^T)_(-i, -i)) =: e_p (X_+ X_+^T). $
3. *Ideal telescoping at degree $2p$:* Set $M_1 := X_+ X_+^T$ and $M_2 := I_(p+1) + X_- X_-^T$, so $M_1 - M_2 in calI_(<= 2)$. For each $p$-element subset $S = {s_1 < dots < s_p} subset.eq [p + 1]$, telescoping column by column gives
   $ det((M_1)_(S, S)) - det((M_2)_(S, S)) = sum_(k=1)^p det((M_2)_(S, s_1), dots, (M_2)_(S, s_(k-1)), (M_1 - M_2)_(S, s_k), (M_1)_(S, s_(k+1)), dots, (M_1)_(S, s_p)). $
   Expanding each determinant along column $k$ expresses it as a linear combination of entries of $M_1 - M_2$ multiplied by $(p - 1) times (p - 1)$ minors of degree $2(p - 1)$, so $e_p (M_1) - e_p (M_2) in calI_(<= 2p)$.
4. *Cauchy–Binet positivity of $e_p (M_2)$:* Expanding each $p times p$ principal minor of $I_(p+1) + X_- X_-^T$ by Cauchy–Binet yields
   $ e_p (I_(p+1) + X_- X_-^T) = sum_(|S| = p) (1 + sum_(k=1)^(min(p, q)) sum_(I subset.eq S, J subset.eq [q] \ |I| = |J| = k) det((X_-)_(I, J))^2) = (p + 1) + Sigma_1 (X_-), $
   where $Sigma_1 (X_-)$ is a sum of squares of degree at most $2p$.

Combining (1)–(4) gives $(p + 1) + Sigma_1 (X_-) + norm(X_-^T v(X_+))_2^2 in calI_(<= 2p + 2)$, a degree-$(2p + 2)$ SoS refutation.

== Part B: Constant-degree $4q + 4$ upper bound

Let $G := X_+^T X_+ in RR^(p times p)$ and $B := X_-^T X_- in RR^(q times q)$ (for $q = 0$, $B$ is empty and $det(t I_0 - I_0) := 1$). Define the monic polynomial of degree $q + 1$ in $t$:
$ P(t) := (t - 1) det(t I_q - (I_q + B)) = sum_(r=0)^(q+1) c_r (B) t^r. $
Each coefficient $c_r (B)$ is a polynomial of degree at most $q + 1 - r$ in $B$ (hence total degree at most $2(q + 1 - r)$ in $X_-$), with $c_(q+1) = 1$ and $c_0 (B) = (-1)^(q+1) det(I_q + B)$. Consequently, $P(G) = sum_(r=0)^(q+1) c_r (B) G^r$ has total degree at most $2q + 2$ in $(X_+, X_-)$, so $Tr(P(G)^2) = norm(P(G))_F^2$ is a sum of squares of degree at most $4q + 4$.

Write $P(t)^2 = sum_(k=0)^(2q+2) d_k (B) t^k$, where $d_k (B)$ has degree at most $2(2q + 2 - k)$ in $X_-$ and $d_0 (B) = det(I_q + B)^2$. For every $k >= 1$, cyclicity of trace gives $Tr(G^k) = Tr(M_1^k)$, and telescoping $M_1^k - M_2^k = sum_(j=0)^(k-1) M_1^j (M_1 - M_2) M_2^(k-1-j)$ (with $M_1 = X_+ X_+^T$, $M_2 = I_m + X_- X_-^T$) yields $Tr(G^k) - Tr(M_2^k) in calI_(<= 2k)$. Moreover, identically in $RR[X_-]$ (for all $m, q >= 0$ and $k >= 1$),
$ Tr(M_2^k) = Tr(I_m + sum_(j=1)^k binom(k, j) (X_- X_-^T)^j) = m + sum_(j=1)^k binom(k, j) Tr(B^j) = (m - q) + Tr((I_q + B)^k). $
Multiplying by $d_k (B)$ (which has degree at most $4q + 4 - 2k$) and summing over $k = 1, dots, 2q + 2$ gives, modulo $calI_(<= 4q + 4)$:
$ Tr(P(G)^2) &= d_0 (B) dot p + sum_(k=1)^(2q+2) d_k (B) Tr(G^k) \
  &equiv d_0 (B) dot p + sum_(k=1)^(2q+2) d_k (B) ((m - q) + Tr((I_q + B)^k)) \
  &= d_0 (B) (p - m) + (m - q) P(1)^2 + Tr(P(I_q + B)^2). $
Here we used $sum_(k=1)^(2q+2) d_k (B) = P(1)^2 - d_0 (B)$ and $sum_(k=1)^(2q+2) d_k (B) Tr((I_q + B)^k) = Tr(P(I_q + B)^2) - q d_0 (B)$, so the net coefficient of $d_0 (B)$ is $p - (m - q) - q = p - m$. Now $P(1) = 0$ by construction, and $P(I_q + B) = B dot chi_(I_q + B) (I_q + B) = 0$ identically as a polynomial matrix in $B$ by the Cayley–Hamilton theorem. Hence
$ Tr(P(G)^2) + (m - p) det(I_q + B)^2 in calI_(<= 4q + 4). $
Finally, by Cauchy–Binet, $det(I_q + B) = 1 + Sigma_2 (X_-)$, where $Sigma_2 (X_-) = sum_(k=1)^(min(m, q)) sum_(|I| = |J| = k) det((X_-)_(I, J))^2$ is a sum of squares of degree at most $2q$. Expanding $det(I_q + B)^2 = 1 + 2 Sigma_2 + Sigma_2^2$ yields
$ (m - p) + (m - p)(2 Sigma_2 (X_-) + Sigma_2 (X_-)^2) + Tr(P(G)^2) in calI_(<= 4q + 4), $
which is an explicit degree-$(4q + 4)$ SoS refutation since $m - p >= 1$. #h(1fr) $square$

= The $O(p)$-Weingarten pseudo-expectation

To prove our lower bounds for $q = 1$ (Theorems 2 and 3), we construct an $O(n) times O(p)$-invariant pseudo-expectation $tEE_R$ for $X X^T - y y^T = I_n$ and $norm(y)_2^2 = R^2$ by analytically continuing the Haar orthogonal Weingarten calculus (Collins–Śniady \[2\]) from the satisfiable regime $p >= n$ to $p < n$.

Fix integers $n > p >= 1$, $d in {1, dots, min(p, 3)}$, and real $R >= 0$. For $1 <= k <= d$, let $calP_2 (2k)$ be the set of $(2k - 1)!!$ perfect matchings of $[2k]$, and let $G_p^((k)) in RR^(calP_2 (2k) times calP_2 (2k))$ be the Gram matrix $(G_p^((k)))_(m_1, m_2) = p^(loops(m_1, m_2))$, where $loops(m_1, m_2)$ is the number of connected components in the union $m_1 union m_2$.

*Lemma A (Explicit $O(p)$ Weingarten Inverses for $k <= 3$).* _For $k in {1, 2, 3}$ and every integer $p >= k$, the matrix $G_p^((k))$ is invertible with explicit inverse $Wg^((k)) = (G_p^((k)))^(-1)$ given by:_
- _$k = 1$: $Wg^((1)) = (1\/p)$._
- _$k = 2$: $Wg^((2)) (m_1, m_2) = w_1$ if $m_1 = m_2$, and $w_2$ if $m_1 != m_2$, where_
  $ w_1 = (p + 1) / (p(p - 1)(p + 2)), quad w_2 = (-1) / (p(p - 1)(p + 2)). $
- _$k = 3$: $Wg^((3)) (m_1, m_2)$ depends only on the cycle type of $m_1 union m_2$ (with $1$ matching of type $(1, 1, 1)$, $6$ of type $(2, 1)$, and $8$ of type $(3)$):_
  $ w_((1,1,1)) = (p^2 + 3p - 2) / D_3 (p), quad w_((2,1)) = (-(p + 2)) / D_3 (p), quad w_((3)) = 2 / D_3 (p), $
  _where $D_3 (p) := p(p - 1)(p - 2)(p + 2)(p + 4)$._

_Proof._ Direct multiplication $G_p^((k)) Wg^((k)) = I$ is a finite polynomial identity in $p$ (verified in exact rational arithmetic in `verify_sylvester_sos.py`). For $k = 3$, the row sums of $G_p^((3))$ by cycle type give $(p^3 w_((1,1,1)) + 6 p^2 w_((2,1)) + 8 p w_((3))) = 1$, while the off-diagonal entries give $p^2 w_((1,1,1)) + (p^3 + p^2 + 4p) w_((2,1)) + (4p^2 + 4p) w_((3)) = 0$ and $p w_((1,1,1)) + (3p^2 + 3p) w_((2,1)) + (p^3 + 3p^2 + 4p) w_((3)) = 0$, all identically satisfied. #h(1fr) $square$

Define $tEE_R : RR[X, y]_(<= 2d) -> RR$ linearly on monomials by setting $tEE_R [X_(i_1 a_1) dots.c X_(i_r a_r) y_(j_1) dots.c y_(j_s)] = 0$ whenever $r$ or $s$ is odd, and for $r = 2k$, $s = 2 ell$ with $k + ell <= d$:
$ tEE_R [X_(i_1 a_1) dots.c X_(i_(2k) a_(2k)) y_(j_1) dots.c y_(j_(2 ell))] := sum_(m_1, m_2 in calP_2 (2k)) Wg^((k)) (m_1, m_2) EE_(u ~ Unif(S^(n-1))) [(product_((alpha, beta) in m_1) (delta_(i_alpha i_beta) + R^2 u_(i_alpha) u_(i_beta))) R^(2 ell) u_(j_1) dots.c u_(j_(2 ell))] delta_(m_2) (a_1, dots, a_(2k)), $
where $delta_(m_2) (a_1, dots, a_(2k)) := product_((alpha, beta) in m_2) delta_(a_alpha a_beta)$. Crucially, whenever $p >= n$, $tEE_R$ is the *exact* expectation of the real random pair $(X, y)$ defined by sampling $u ~ Unif(S^(n-1))$, setting $y = R u$, sampling $U ~ Haar(O(n, p))$ (an $n times p$ matrix with orthonormal rows, independent of $u$), and setting $X = (I_n + y y^T)^(1\/2) U$.

*Lemma B (Exact Ideal Consistency).* _For all integers $n > p >= d >= 1$ with $d <= 3$ and all $R >= 0$:_
1. _$tEE_R [1] = 1$, and $tEE_R$ is $O(n) times O(p)$-invariant (under $(X, y) |-> (Q X W^T, Q y)$ for $Q in O(n), W in O(p)$)._
2. _$tEE_R [g(X, y)(norm(y)_2^2 - R^2)] = 0$ for all $g in RR[X, y]_(<= 2d - 2)$._
3. _$tEE_R [g(X, y)(X X^T - y y^T - I_n)_(i j)] = 0$ for all $g in RR[X, y]_(<= 2d - 2)$ and $i, j in [n]$._

_Proof._ Properties (1) and (2) are immediate because $norm(R u)_2^2 = R^2$ identically on $S^(n-1)$ and the Weingarten pairing is $O(n) times O(p)$-equivariant. For (3), fix $k + ell <= d$, set $i_(2k-1) = i$, $i_(2k) = j$, and sum $tEE_R [X_(i_1 a_1) dots.c X_(i_(2k-2) a_(2k-2)) X_(i c) X_(j c) y_(j_1) dots.c y_(j_(2 ell))]$ over $c in [p]$. For every fixed $(a_1, dots, a_(2k-2)) in [p]^(2k-2)$ and $m_1 in calP_2 (2k)$, consider the contraction identity
$ sum_(c=1)^p sum_(m_2 in calP_2 (2k)) Wg^((k)) (m_1, m_2) delta_(m_2) (a_1, dots, a_(2k-2), c, c) = ind[(2k - 1, 2k) in m_1] sum_(m'_2 in calP_2 (2k - 2)) Wg^((k-1)) (m_1 without {(2k - 1, 2k)}, m'_2) delta_(m'_2) (a_1, dots, a_(2k-2)). $
When $p >= n$, this identity holds because $U U^T = I_n$ identically for $U in O(n, p)$. Since both sides are rational functions of $p$ (the sum over $c$ contributes a factor of $p$ when $(2k - 1, 2k) in m_2$ and a $1$-term contraction otherwise) whose denominators divide $D_3 (p)$ and thus have no poles at any integer $p >= k$, they agree identically for all integers $p >= k$. Substituting this identity collapses the edge $(2k - 1, 2k) in m_1$ to the factor $(delta_(i j) + R^2 u_i u_j)$, which equals $tEE_R [g(X, y)(I_n + y y^T)_(i j)]$. #h(1fr) $square$

= Exact quantitative Archimedean threshold at degree 4: Proof of Theorem 3

Fix integers $n > p >= 2$ and real $R >= 0$.

== Upper bound for $R^2 < R_*^2 (n, p)$

Let $G := X_+^T X_+ in RR^(p times p)$, $t := norm(y)_2^2$, and $calI := chevron.l X_+ X_+^T - y y^T - I_n chevron.r$. Modulo $calI_(<= 4)$:
- $Tr(G) = Tr(X_+ X_+^T) equiv Tr(I_n + y y^T) = n + t$;
- $Tr(G^2) = Tr((X_+ X_+^T)^2) equiv Tr((I_n + y y^T)^2) = n + 2t + t^2$.

Therefore, the degree-$4$ sum of squares $S(X_+, y) := Tr((G - (n + t)/p I_p)^2) = norm(G - (n + t)/p I_p)_F^2$ satisfies
$ S(X_+, y) = Tr(G^2) - 1/p (Tr G)^2 equiv Q(t) := (1 - 1/p) t^2 - (2(n - p))/p t - (n(n - p))/p quad (mod calI_(<= 4)). $
Since $n > p >= 2$, the quadratic $Q(t)$ has positive leading coefficient $1 - 1\/p > 0$ and negative constant term $-n(n - p)\/p < 0$, so it has two real roots $t_- < 0 < t_+$:
$ t_+ = R_*^2 (n, p) = (n - p + sqrt((n - p)(n p - p))) / (p - 1), quad t_- = (n - p - sqrt((n - p)(n p - p))) / (p - 1) < 0. $
Thus $-Q(t) = (1 - 1\/p)(t_+ - t)(t + |t_-|)$. Whenever $R^2 < R_*^2 (n, p) = t_+$, writing $t_+ - t = (R^2 - t) + (t_+ - R^2)$ yields
$ S(X_+, y) + (1 - 1/p)(R^2 - norm(y)_2^2)(norm(y)_2^2 + |t_-|) + (1 - 1/p)(t_+ - R^2) norm(y)_2^2 + (1 - 1/p)(t_+ - R^2)|t_-| in calI_(<= 4). $
Because $(1 - 1\/p)(t_+ - R^2)|t_-| > 0$, $norm(y)_2^2 + |t_-|$ is a sum of squares of degree $2$, and $R^2 - norm(y)_2^2 >= 0$ is the norm inequality of $calS_R (n, p)$, dividing by $(1 - 1\/p)(t_+ - R^2)|t_-|$ gives an explicit degree-$4$ SoS refutation of $calS_R (n, p)$. (Since $n > p >= 2$, no degree-$2$ refutation exists: the degree-$2$ pseudo-expectation $tEE[X_(i a) X_(j b)] = (1\/p) delta_(i j) delta_(a b)$, $tEE[y_i y_j] = 0$, odd moments $0$, satisfies $X_+ X_+^T - y y^T = I_n$ and $norm(y)_2^2 = 0 <= R^2$; hence $degSoS(calS_R (n, p)) = 4$.)

== Lower bound for $R^2 >= R_*^2 (n, p)$, including the exact equality endpoint

We show that the degree-$4$ moment matrix of $tEE_R$ (at $d = 2$) is positive semidefinite for every $R^2 >= R_*^2 (n, p)$, *including at the exact equality endpoint $R^2 = R_*^2 (n, p)$*. By Lemma B, $tEE_R$ satisfies $X X^T - y y^T = I_n$ and $norm(y)_2^2 = R^2$ identically at degree $4$. By sign-flip invariance $(X, y) |-> (-X, y)$ and $(X, y) |-> (X, -y)$, $RR[X, y]_(<= 2)$ splits into $4$ mutually orthogonal parity blocks:

1. *Odd $X$, Even $y$ ($spn{X_(i a)}$):* $tEE_R [X_(i a) X_(j b)] = (1\/p) delta_(a b) delta_(i j) (1 + R^2 \/ n)$, strictly positive definite.
2. *Even $X$, Odd $y$ ($spn{y_i}$):* $tEE_R [y_i y_j] = (R^2 \/ n) delta_(i j) succ.eq 0$.
3. *Odd $X$, Odd $y$ ($spn{X_(i a) y_j}$):* $tEE_R [X_(i a) y_j X_(k b) y_l] = (1\/p) delta_(a b) EE_y [(I_n + y y^T)_(i k) y_j y_l]$, which is $(1\/p) I_p times.o EE_y [(I_n + y y^T) times.o (y y^T)] succ.eq 0$ for all $R >= 0$.
4. *Even $X$, Even $y$:* Modulo $calI$, $y_i y_j = (X X^T)_(i j) - delta_(i j)$, so every element reduces to $RR[X]_0 plus.o RR[X]_2$. Under $O(n) times O(p)$, this space of dimension $1 + binom(n p + 1, 2)$ decomposes into $5$ pairwise non-isomorphic real-type irreducible isotypic components:
   - *$H_emptyset (n) times.o H_emptyset (p)$* (multiplicity $2$, spanned by $1$ and $Tr(X^T X)$): Modulo $calI$, $Tr(X^T X) equiv n + R^2$, so the $2 times 2$ Gram matrix is $binom(1, n + R^2) (1, n + R^2) succ.eq 0$.
   - *$H_((2)) (n) times.o H_emptyset (p)$* (multiplicity $1$, spanned by $X X^T - ((n + R^2)\/n) I_n equiv y y^T - (R^2 \/ n) I_n$): Since $y ~ Unif(R S^(n-1))$ is a real distribution, $EE_y [norm(y y^T - (R^2 \/ n) I_n)_F^2] = R^4 (1 - 1\/n) >= 0$.
   - *$H_emptyset (n) times.o H_((2)) (p)$* (multiplicity $1$, spanned by $G - ((n + R^2)\/p) I_p$): By the trace calculation above,
     $ tEE_R [norm(G - (n + R^2)/p I_p)_F^2] = Q(R^2) >= 0 quad <==> quad R^2 >= R_*^2 (n, p). $
     *Equality endpoint $R^2 = R_*^2 (n, p)$:* At $R^2 = R_*^2 (n, p)$, we have $Q(R_*^2) = 0$ identically, so this $H_emptyset (n) times.o H_((2)) (p)$ block has eigenvalue $0$ and remains positive semidefinite!
   - *$H_((1,1)) (n) times.o H_((1,1)) (p)$* (multiplicity $1$, $2 times 2$ minors): By Cauchy–Binet,
     $ sum_(i < j, a < b) tEE_R [(X_(i a) X_(j b) - X_(i b) X_(j a))^2] = EE_y [e_2 (I_n + y y^T)] = binom(n, 2) + (n - 1) R^2 > 0. $
   - *$H_((2)) (n) times.o H_((2)) (p)$* (multiplicity $1$, test polynomial $f(X) = X_(0 0) X_(1 1) + X_(0 1) X_(1 0)$): Direct evaluation via $Wg^((2))$ gives
     $ tEE_R [f(X)^2] = 2 ((w_1 + w_2) A + (w_1 + 3 w_2) B) = (2 A) / ((p - 1)(p + 2)) + (2(p - 2) B) / (p(p - 1)(p + 2)) > 0, $
     where $A := 1 + 2 R^2 \/ n + R^4 \/ (n(n + 2)) > 0$ and $B := R^4 \/ (n(n + 2)) >= 0$, strictly positive for all $p >= 2$ and $R >= 0$.

By Schur's Lemma for real-type orthogonal irreps (stated in full in Section 6.2), the entire degree-$4$ moment matrix of $tEE_R$ is PSD for all $R^2 >= R_*^2 (n, p)$, including at $R^2 = R_*^2 (n, p)$. Thus $degSoS(calS_R (n, p)) >= 6$ iff $R^2 >= R_*^2 (n, p)$, proving that the threshold $R_*^2 (n, p)$ is strictly sharp. #h(1fr) $square$

= Exact SoS degree for $q = 1$: Proof of Theorem 2

By Section 2, $degSoS(calS(A, p, 1)) = degSoS(calS(I_m, p, 1))$ where $m = rank(A) > p$. By Theorem 1, $degSoS(calS(I_m, p, 1)) <= min(2p + 2, 8)$. For the matching lower bound, write $n := m > p$:
- *$p = 0$:* All constraints $-y_i y_j - delta_(i j) = 0$ have degree $2 > 0$, so $degSoS >= 2$.
- *$p = 1$:* The degree-$2$ pseudo-expectation $tEE[X_(i 1) X_(j 1)] = 2 delta_(i j)$, $tEE[y_i y_j] = delta_(i j)$, odd moments $0$, satisfies $X X^T - y y^T = I_n$ and has PSD degree-$2$ moment matrix, so $degSoS >= 4$.
- *$p = 2$:* Theorem 3 (taking any $R^2 >= R_*^2 (n, 2)$) gives $degSoS >= 6$.
- *$p >= 3$ ($n > p >= 3$):* We prove that $tEE_R$ is PSD at *degree $6$ ($d = 3$)* for all sufficiently large $R$, yielding $degSoS(calS(I_n, p, 1)) >= 8$.

== Asymptotic $R^6$ and $R^4$ formulae via rational-function continuation

*Lemma C (Asymptotic $R^6$ and $R^4$ Formulae at Degree $6$).* _Let $n > p >= 3$, and let $f(X, y) in RR[X, y]$ be homogeneous of bidegree $(k, 3 - k)$ with $k in {2, 3}$, whose coefficients depend only on fixed indices or uniform $O(p)$-contractions $sum_(a=0)^(p-1)$ (giving a family $f_(p')$ defined for all integers $p' >= 3$). Then:_
1. _$[R^6] tEE_R [f(X, y)^2] = EE_(u ~ S^(n-1), w ~ S^(p-1)) [f(u w^T, u)^2] >= 0$._
2. _If $f_(p') (u w^T, u) = 0$ identically for all $u in RR^n, w in RR^(p')$ and all $p' >= 3$, then_
   $ [R^4] tEE_R [f(X, y)^2] = 1 / (p - 1) EE_(u ~ S^(n-1), w ~ S^(p-1)) [norm(P_u^perp (nabla_X f(u w^T, u)) P_w^perp)_F^2] >= 0, $
   _where $P_u^perp := I_n - u u^T$ and $P_w^perp := I_p - w w^T$._

_Proof._ For every integer $p' >= n$, $tEE_R$ at parameter $p'$ is the exact expectation of $y = R u$ and $X = (I_n + R^2 u u^T)^(1\/2) U = sqrt(1 + R^2) u w^T + Z$, where $u ~ Unif(S^(n-1))$, $w := U^T u ~ Unif(S^(p'-1))$ is independent of $u$, and conditioned on $(u, w)$, $Z := P_u^perp U$ is a Haar-random partial isometry in $O(u^perp, w^perp)$. By $O(u^perp) times O(w^perp)$-invariance of $Z | (u, w)$, we have $EE[Z | u, w] = 0$ and $EE[Z_(i a) Z_(j b) | u, w] = (p' - 1)^(-1) (P_u^perp)_(i j) (P_w^perp)_(a b)$.

Expanding $f_(p') (sqrt(1 + R^2) u w^T + Z, R u)$ in powers of $R$:
- The $R^3$ term is $f_(p') (u w^T, u)$, so taking $EE[f_(p') (X, y)^2]$ and extracting $[R^6]$ proves (1) for all integers $p' >= n$.
- When $f_(p') (u w^T, u) equiv 0$, homogeneity of $f_(p')$ in $X$ gives $f_(p') (sqrt(1 + R^2) u w^T, R u) = (1 + R^2)^(k\/2) R^(3-k) f_(p') (u w^T, u) = 0$, so
  $ f_(p') (X, y) = (1 + R^2)^((k-1)\/2) R^(3-k) chevron.l nabla_X f_(p') (u w^T, u), Z chevron.r + O(R) = R^2 chevron.l nabla_X f_(p') (u w^T, u), Z chevron.r + O(R). $
  Squaring and taking expectation over $Z | (u, w)$ using $EE[chevron.l M, Z chevron.r^2 | u, w] = (p' - 1)^(-1) norm(P_u^perp M P_w^perp)_F^2$ proves (2) for all integers $p' >= n$.

To continue from $p' >= n$ to $p' = p >= 3$, we verify that both sides of (1) and (2) are rational functions of $p'$ whose denominators divide $D_3 (p') = p'(p' - 1)(p' - 2)(p' + 2)(p' + 4)$ (which has no poles at any integer $p' >= 3$):
- On the left-hand side, each monomial expectation in $tEE_R$ is a linear combination of $Wg^((k)) (m_1, m_2)$ ($k <= 3$) with polynomial-in-$p'$ multiplicities when summing over column indices $a in [p']$ (grouping pairs of summed indices by equality/inequality yields falling-factorial polynomials in $p'$). Thus the left-hand side is a rational function of $p'$ with denominator dividing $D_3 (p')$.
- On the right-hand side of (1), $f_(p') (u w^T, u)^2$ has degree at most $6$ in $w$ (and for $p'$-summed polynomials, $sum_(a=0)^(p'-1) w_a^2 = 1$ collapses the $p'$-sum cleanly). On the right-hand side of (2), using $(P_w^perp)^2 = P_w^perp$, $norm(P_u^perp G P_w^perp)_F^2 = norm(P_u^perp G)_F^2 - norm(P_u^perp G w)_2^2$ is a polynomial of degree at most $6$ in $w$ (again with $sum_(a=0)^(p'-1) w_a^2 = 1$ collapsing $p'$-sums). Since every degree-$<= 6$ sphere moment $EE_(w ~ S^(p'-1)) [w_(a_1) dots.c w_(a_(2r))]$ ($r <= 3$) has denominator dividing $p'(p' + 2)(p' + 4)$, multiplying by $(p' - 1)^(-1)$ in (2) gives a rational function of $p'$ whose denominator divides $p'(p' - 1)(p' + 2)(p' + 4) | D_3 (p')$.

Since two rational functions of $p'$ that agree for all integers $p' >= n$ are identically equal, (1) and (2) hold at $p' = p >= 3$. #h(1fr) $square$

== Complete $O(n) times O(p)$-isotypic decomposition, spanning, and positivity at degree 6

Recall from classical invariant theory (Goodman–Wallach \[3\]) that for every $m >= 3$, the irreducible $O(m)$-representations occurring in tensors of degree at most $3$ are the spaces $H_lambda (m)$ of *harmonic* (trace-free) tensors of Young symmetry type $lambda$, with exact dimensions
$ dim H_emptyset (m) = 1, quad dim H_((1)) (m) = m, quad dim H_((2)) (m) = binom(m + 1, 2) - 1, quad dim H_((1,1)) (m) = binom(m, 2), $
$ dim H_((3)) (m) = binom(m + 2, 3) - m, quad dim H_((2,1)) (m) = (m(m^2 - 1))/3 - m, quad dim H_((1,1,1)) (m) = binom(m, 3). $
Each $H_lambda (m)$ is of *real type* ($End_(O(m)) (H_lambda (m)) tilde.equiv RR$), so every outer tensor product $V_(lambda, mu) := H_lambda (n) times.o H_mu (p)$ is an irreducible real-type $O(n) times O(p)$-module. By Schur's Lemma for real-type orthogonal irreps, for any $O(n) times O(p)$-invariant symmetric bilinear form $M(f, g) = tEE_R [f g]$:
- Distinct isotypic components are mutually $M$-orthogonal.
- On a multiplicity-$1$ isotypic component $V_(lambda, mu)$, $M$ is a scalar multiple of the invariant inner product, so $M|_(V_(lambda, mu)) succ.eq 0$ if and only if $M(f, f) >= 0$ for a single nonzero $f in V_(lambda, mu)$.
- On a multiplicity-$r$ isotypic component $V_(lambda, mu)^(plus.o r)$, fixing any $1$-dimensional weight space $W subset.eq V_(lambda, mu)$ (i.e., a simultaneous eigenspace of a maximal torus / signed permutation subgroup), any basis ${v_1, dots, v_r}$ of $W^(plus.o r)$ satisfies $M|_(V_(lambda, mu)^(plus.o r)) succ.eq 0$ if and only if the $r times r$ Gram matrix $(M(v_a, v_b))_(a, b = 1)^r$ is PSD.

Now decompose $RR[X, y]_(<= 3)$ into its $4$ mutually orthogonal parity blocks under $(X, y) |-> (-X, y)$ and $(X, y) |-> (X, -y)$:

*Blocks 1 and 2 (Even $X$, Even $y$; Odd $X$, Odd $y$).* Every polynomial in these two parity blocks has total degree at most $2$, so both blocks are already proved PSD for all $R^2 >= R_*^2 (n, p)$ in Theorem 3.

*Block 3 (Odd $X$, Even $y$).* Modulo $y_i y_j = (X X^T - I_n)_(i j)$, every element of Block 3 reduces to $RR[X]_1 plus.o RR[X]_3$, of total dimension $N + binom(N + 2, 3)$ where $N := n p$. By Cauchy's identity for $Sym^3 (RR^n times.o RR^p)$ and the $O(m)$-harmonic decompositions $S^((3)) = H_((3)) plus.o H_((1))$, $S^((2,1)) = H_((2,1)) plus.o H_((1))$, and $Lambda^3 = H_((1,1,1))$ (valid for all $m >= 3$), we have
$ RR[X]_1 plus.o RR[X]_3 &= (H_((1)) times.o H_((1))) plus.o (S^((3)) times.o S^((3))) plus.o (S^((2,1)) times.o S^((2,1))) plus.o (Lambda^3 times.o Lambda^3) \
  &= (H_((1)) times.o H_((1)))^(plus.o 3) plus.o (H_((1,1,1)) times.o H_((1,1,1))) plus.o (H_((3)) times.o H_((3))) plus.o (H_((3)) times.o H_((1))) plus.o (H_((1)) times.o H_((3))) \
  &quad plus.o (H_((2,1)) times.o H_((2,1))) plus.o (H_((2,1)) times.o H_((1))) plus.o (H_((1)) times.o H_((2,1))). $
Expanding the dimension sum directly confirms exact exhaustiveness:
$ &3 dim H_((1)) (n) dim H_((1)) (p) + dim H_((1,1,1)) (n) dim H_((1,1,1)) (p) + dim H_((3)) (n) dim H_((3)) (p) + dim H_((3)) (n) dim H_((1)) (p) \
  &quad + dim H_((1)) (n) dim H_((3)) (p) + dim H_((2,1)) (n) dim H_((2,1)) (p) + dim H_((2,1)) (n) dim H_((1)) (p) + dim H_((1)) (n) dim H_((2,1)) (p) \
  &= N + binom(n + 2, 3) binom(p + 2, 3) + (n(n^2 - 1))/3 dot (p(p^2 - 1))/3 + binom(n, 3) binom(p, 3) = N + binom(N + 2, 3). $
Thus these *8* pairwise non-isomorphic isotypic components span all of Block 3, with $H_((1)) (n) times.o H_((1)) (p)$ of multiplicity $3$ and the remaining $7$ irreps each of multiplicity $1$. We verify PSDness of every component (writing $0$-based indices $0, 1, 2 < p < n$):

1. *$H_((1)) (n) times.o H_((1)) (p)$ (multiplicity $3$, spanned by $X$, $Tr(X^T X) X$, $X X^T X$):* Modulo $calI$, $Tr(X^T X) X equiv (n + R^2) X$ and $X X^T X equiv (I_n + y y^T) X$. Thus every linear combination reduces modulo $calI$ to $(alpha I_n + gamma y y^T) X$, and by Lemma B,
   $ tEE_R [norm((alpha I_n + gamma y y^T) X)_F^2] = EE_y [Tr((alpha I_n + gamma y y^T)^2 (I_n + y y^T))] >= 0 $
   for all $alpha, gamma in RR$ and all $R >= 0$.
2. *$H_((1,1,1)) (n) times.o H_((1,1,1)) (p)$ (multiplicity $1$, $3 times 3$ minors):* By Cauchy–Binet,
   $ sum_(|S| = |T| = 3) tEE_R [det(X_(S, T))^2] = EE_y [e_3 (I_n + y y^T)] = binom(n, 3) + binom(n - 1, 2) R^2 > 0. $
3. *$H_((3)) (n) times.o H_((3)) (p)$ (multiplicity $1$):* Take $f = sum_(pi in S_3) X_(0, pi(0)) X_(1, pi(1)) X_(2, pi(2))$. Because $f$ is totally symmetric in rows ${0, 1, 2}$ and columns ${0, 1, 2}$ with all three row indices distinct and all three column indices distinct, every internal contraction vanishes, so $f$ lies purely in $H_((3)) (n) times.o H_((3)) (p)$. Since $f(u w^T) = 6 u_0 u_1 u_2 w_0 w_1 w_2 cancel(equiv) 0$, Lemma C(1) gives $[R^6] tEE_R [f^2] > 0$.
4. *$H_((3)) (n) times.o H_((1)) (p)$ (multiplicity $1$):* Take $f = sum_(a=0)^(p-1) (X_(0 a) X_(1 a) X_(2 0) + X_(0 a) X_(2 a) X_(1 0) + X_(1 a) X_(2 a) X_(0 0))$. Contracting one column pair leaves a single free column index $0$ ($H_((1)) (p)$), while the three row indices $0, 1, 2$ are distinct and totally symmetrized ($H_((3)) (n)$). Since $f(u w^T) = 3 u_0 u_1 u_2 w_0 cancel(equiv) 0$, Lemma C(1) gives $[R^6] tEE_R [f^2] > 0$.
5. *$H_((1)) (n) times.o H_((3)) (p)$ (multiplicity $1$):* Take $f = sum_(i=0)^(n-1) (X_(i 0) X_(i 1) X_(0 2) + X_(i 0) X_(i 2) X_(0 1) + X_(i 1) X_(i 2) X_(0 0))$. Symmetrically to (4), $f$ lies purely in $H_((1)) (n) times.o H_((3)) (p)$, and $f(u w^T) = 3 u_0 w_0 w_1 w_2 cancel(equiv) 0$, so Lemma C(1) gives $[R^6] tEE_R [f^2] > 0$.
6. *$H_((2,1)) (n) times.o H_((2,1)) (p)$ (multiplicity $1$):* Take $f = 2 X_(0 0) X_(1 1) X_(2 2) - X_(0 1) X_(1 2) X_(2 0) - X_(0 2) X_(1 0) X_(2 1)$. All row indices $0, 1, 2$ and column indices $0, 1, 2$ are distinct (hence trace-free in both $O(n)$ and $O(p)$). Under the $S_3$ action on columns, the sum of coefficients is $2 - 1 - 1 = 0$ (no $S^((3))$ component) and the alternating sum over $S_3$ is $2 - 1 - 1 = 0$ (no $Lambda^3$ component, since all three permutations are even), so $f$ lies purely in $H_((2,1)) (n) times.o H_((2,1)) (p)$. Clearly $f(u w^T) equiv 0$; at $u = (e_0 + e_1)\/sqrt(2)$, $w = (e_0 + e_1)\/sqrt(2)$, entry $(2, 2)$ of $P_u^perp nabla_X f(u w^T) P_w^perp$ is $1\/2 != 0$, so Lemma C(2) gives $[R^4] tEE_R [f^2] > 0$.
7. *$H_((2,1)) (n) times.o H_((1)) (p)$ (multiplicity $1$):* Take $f = sum_(a=0)^(p-1) (X_(0 a) X_(1 a) X_(2 0) - X_(0 a) X_(2 a) X_(1 0))$. One column pair is contracted, leaving column index $0$ ($H_((1)) (p)$). In the distinct row indices ${0, 1, 2}$ (hence trace-free), $f$ is antisymmetric in $(1, 2)$ (eliminating $H_((3)) (n)$), and symmetrizing $(0, 1, 2)$ gives $0$ while applying the $3$-cycle $(0 1 2)$ does not preserve $f$ (the antisymmetric sum vanishes because the $a$-summed pair is symmetric in its two row indices), so $f$ lies purely in $H_((2,1)) (n) times.o H_((1)) (p)$. Here $f(u w^T) equiv 0$, and at $u = (e_0 + e_1)\/sqrt(2)$, $w = e_1$, $norm(P_u^perp nabla_X f(u w^T) P_w^perp)_F^2 = 1\/4 > 0$, so Lemma C(2) gives $[R^4] tEE_R [f^2] > 0$.
8. *$H_((1)) (n) times.o H_((2,1)) (p)$ (multiplicity $1$):* Take $f = sum_(i=0)^(n-1) (X_(i 0) X_(i 1) X_(0 2) - X_(i 0) X_(i 2) X_(0 1))$. Symmetrically to (7), $f$ lies purely in $H_((1)) (n) times.o H_((2,1)) (p)$, $f(u w^T) equiv 0$, and at $u = e_1$, $w = (e_0 + e_1)\/sqrt(2)$, $norm(P_u^perp nabla_X f(u w^T) P_w^perp)_F^2 = 1\/4 > 0$, so Lemma C(2) gives $[R^4] tEE_R [f^2] > 0$.

*Block 4 (Even $X$, Odd $y$).* Modulo $y_i y_j = (X X^T - I_n)_(i j)$, every element of Block 4 reduces to $RR^n times.o (RR[X]_0 plus.o RR[X]_2)$, of total dimension $n(1 + binom(N + 1, 2))$. Using the degree-$2$ decomposition
$ RR[X]_0 plus.o RR[X]_2 = (H_emptyset (n)^(plus.o 2) plus.o H_((2)) (n)) times.o H_emptyset (p) plus.o (H_((1,1)) (n) times.o H_((1,1)) (p)) plus.o ((H_emptyset (n) plus.o H_((2)) (n)) times.o H_((2)) (p)) $
together with the $O(n)$ Pieri rules (valid for all $n >= 4$)
$ RR^n times.o H_((1,1)) (n) = H_((1,1,1)) (n) plus.o H_((2,1)) (n) plus.o H_((1)) (n), quad RR^n times.o H_((2)) (n) = H_((3)) (n) plus.o H_((2,1)) (n) plus.o H_((1)) (n), $
Block 4 splits orthogonally by its $O(p)$-irrep into three sectors:
- the $O(p)$-trivial sector $RR^n times.o (H_emptyset (n)^(plus.o 2) plus.o H_((2)) (n)) times.o H_emptyset (p)$, of dimension $n(1 + binom(n + 1, 2))$;
- the $H_((1,1)) (p)$-sector $(H_((1,1,1)) (n) plus.o H_((2,1)) (n) plus.o H_((1)) (n)) times.o H_((1,1)) (p)$, with all $3$ irreps of multiplicity $1$;
- the $H_((2)) (p)$-sector $(H_((3)) (n) plus.o H_((2,1)) (n) plus.o H_((1)) (n)^(plus.o 2)) times.o H_((2)) (p)$, where $H_((1)) (n) times.o H_((2)) (p)$ has multiplicity $2$ (one copy from $RR^n times.o H_emptyset (n)$ and one copy from $RR^n times.o H_((2)) (n)$) and the other $2$ irreps have multiplicity $1$.

Direct dimension summation confirms exact exhaustiveness:
$ &n(1 + binom(n + 1, 2)) + (dim H_((1,1,1)) (n) + dim H_((2,1)) (n) + dim H_((1)) (n)) dim H_((1,1)) (p) \
  &quad + (dim H_((3)) (n) + dim H_((2,1)) (n) + 2 dim H_((1)) (n)) dim H_((2)) (p) \
  &= n(1 + binom(n + 1, 2) + binom(n, 2) binom(p, 2) + binom(n + 1, 2) (binom(p + 1, 2) - 1)) = n(1 + binom(N + 1, 2)). $
Let $M_(i j) := X_(i 0) X_(j 1) - X_(i 1) X_(j 0)$ (purely in $H_((1,1)) (p)$, antisymmetric in columns $0, 1$) and $S_(i j) := X_(i 0) X_(j 1) + X_(i 1) X_(j 0)$ (purely in $H_((2)) (p)$, off-diagonal symmetric in columns $0, 1$, hence trace-free in $O(p)$). We verify PSDness of every component:

1. *$O(p)$-trivial sector ($H_emptyset (p)$):* By classical invariant theory, every $O(p)$-invariant polynomial in $(X, y)$ is a polynomial in $y$ and the entries of $X X^T$. Modulo $calI$, $X X^T equiv I_n + y y^T$, so every element of this sector reduces to a polynomial in $y$ alone. Because $y ~ Unif(R S^(n-1))$ is a real probability distribution, this entire sector is PSD for all $R >= 0$.
2. *$H_((1,1,1)) (n) times.o H_((1,1)) (p)$ (multiplicity $1$):* Take $f = M_(0 1) y_2 + M_(1 2) y_0 + M_(2 0) y_1$, which is totally antisymmetric in the distinct row indices ${0, 1, 2}$ ($H_((1,1,1)) (n)$). Using $tEE_U [M_(i j) M_(k l) | y] = (2\/(p(p - 1)))(B_(i k) B_(j l) - B_(i l) B_(j k))$ with $B = I_n + y y^T$, $S_3$-symmetry gives
   $ tEE_R [f^2] = 2 / (p(p - 1)) (3 EE_y [y_2^2 (1 + y_0^2 + y_1^2)] + 6 EE_y [-y_0^2 y_2^2]) = 6 / (n p(p - 1)) R^2 > 0. $
3. *$H_((2,1)) (n) times.o H_((1,1)) (p)$ (multiplicity $1$):* Take $f = M_(0 1) y_2 + M_(0 2) y_1$. All row indices $0, 1, 2$ are distinct (trace-free), $f$ is symmetric in $(1, 2)$ (eliminating $H_((1,1,1)) (n)$), and $M_(0 1)$ is antisymmetric in $(0, 1)$ (eliminating $H_((3)) (n)$), so $f$ lies purely in $H_((2,1)) (n) times.o H_((1,1)) (p)$. Here $f(u w^T, u) equiv 0$, and at $u = (e_1 + e_2)\/sqrt(2)$, $w = e_1$, $norm(P_u^perp nabla_X f(u w^T, u) P_w^perp)_F^2 = 1 > 0$, so Lemma C(2) gives $[R^4] tEE_R [f^2] > 0$.
4. *$H_((1)) (n) times.o H_((1,1)) (p)$ (multiplicity $1$):* Take $f = sum_(i=0)^(n-1) M_(0 i) y_i$. Contracting row index $i$ leaves a single free row index $0$, so $f$ lies purely in $H_((1)) (n) times.o H_((1,1)) (p)$. Here $f(u w^T, u) equiv 0$, and at $u = e_1$, $w = e_1$, $norm(P_u^perp nabla_X f(u w^T, u) P_w^perp)_F^2 = 1 > 0$, so Lemma C(2) gives $[R^4] tEE_R [f^2] > 0$.
5. *$H_((3)) (n) times.o H_((2)) (p)$ (multiplicity $1$):* Take $f = S_(0 1) y_2 + S_(1 2) y_0 + S_(2 0) y_1$. All row indices $0, 1, 2$ are distinct and totally symmetrized, so $f$ lies purely in $H_((3)) (n) times.o H_((2)) (p)$. Since $f(u w^T, u) = 6 u_0 u_1 u_2 w_0 w_1 cancel(equiv) 0$, Lemma C(1) gives $[R^6] tEE_R [f^2] > 0$.
6. *$H_((2,1)) (n) times.o H_((2)) (p)$ (multiplicity $1$):* Take $f = S_(0 1) y_2 - S_(0 2) y_1$. All row indices $0, 1, 2$ are distinct (trace-free), $f$ is antisymmetric in $(1, 2)$ (eliminating $H_((3)) (n)$), and $S_(0 1)$ is symmetric in $(0, 1)$ (eliminating $H_((1,1,1)) (n)$), so $f$ lies purely in $H_((2,1)) (n) times.o H_((2)) (p)$. Here $f(u w^T, u) equiv 0$, and at $u = (e_0 + e_1)\/sqrt(2)$, $w = e_1$, $norm(P_u^perp nabla_X f(u w^T, u) P_w^perp)_F^2 = 1\/4 > 0$, so Lemma C(2) gives $[R^4] tEE_R [f^2] > 0$.
7. *$H_((1)) (n) times.o H_((2)) (p)$ (multiplicity $2$):* Define
   $ e_1 := sum_(i=0)^(n-1) S_(i i) y_0 = 2 (X^T X)_(0 1) y_0, quad e_2 := sum_(i=0)^(n-1) S_(0 i) y_i. $
   In both $e_1$ and $e_2$, the $O(n)$ index $i$ is contracted, leaving the single free row coordinate $0$ ($e_0 in H_((1)) (n)$), while the column indices form the off-diagonal symmetric trace-free tensor $E_(0 1) + E_(1 0) in H_((2)) (p)$. Thus $e_1$ and $e_2$ lie in the *same* $1$-dimensional weight space of $H_((1)) (n) times.o H_((2)) (p)$ and are linearly independent (as polynomials, $e_1$ is divisible by $y_0$ whereas $e_2$ contains $S_(0 1) y_1$). Hence ${e_1, e_1 - e_2}$ spans the full $2$-dimensional multiplicity space of this weight space, so by Schur's Lemma the entire $H_((1)) (n) times.o H_((2)) (p)$ block is PSD if and only if the $2 times 2$ Gram matrix on ${e_1, e_1 - e_2}$ is PSD. Now:
   - $e_1 (u w^T, u) = 2 u_0 w_0 w_1 cancel(equiv) 0$, so Lemma C(1) gives $tEE_R [e_1^2] = c_1 R^6 + O(R^4)$ with $c_1 > 0$.
   - $(e_1 - e_2)(u w^T, u) = 2 u_0 w_0 w_1 - 2 u_0 w_0 w_1 equiv 0$, and at $u = e_1$, $w = e_1$, $norm(P_u^perp nabla_X (e_1 - e_2)(u w^T, u) P_w^perp)_F^2 = 1 > 0$, so Lemma C(2) gives $tEE_R [(e_1 - e_2)^2] = c_2 R^4 + O(R^2)$ with $c_2 > 0$.
   - For the cross-term, $[R^6] tEE_R [e_1 (e_1 - e_2)] = EE_(u, w) [e_1 (u w^T, u) dot 0] = 0$ by polarization of Lemma C(1), hence $tEE_R [e_1 (e_1 - e_2)] = O(R^4)$.
   Therefore, the $2 times 2$ Gram matrix has $(1, 1)$-entry $c_1 R^6 + O(R^4) > 0$ and determinant
   $ (c_1 R^6 + O(R^4))(c_2 R^4 + O(R^2)) - O(R^4)^2 = c_1 c_2 R^(10) + O(R^8) > 0 $
   for all sufficiently large $R$.

Because all four parity blocks and every isotypic component inside them are PSD for all sufficiently large $R$, $tEE_R$ is a valid degree-$6$ pseudo-expectation for $calS(I_n, p, 1)$, proving $degSoS(calS(I_n, p, 1)) >= 8$. #h(1fr) $square$

= General $q >= 0$ and exact degree for $q >= p$: Proof of Theorem 4

By Section 2, for PSD $A$ with $rank(A) = m > p$, $degSoS(calS(A, p, q)) = degSoS(calS(I_m, p, q))$, and Theorem 1 gives $degSoS(calS(I_m, p, q)) <= min(2p + 2, 4q + 4)$.

For the lower bound when $p + q >= 1$:
- If $p = 0$ and $q >= 1$, then $2 min(p, q) + 2 = 2$, and $degSoS(calS(I_m, 0, q)) >= 2$ is immediate because every constraint $(-X_- X_-^T - I_m)_(i j) = 0$ has degree $2 > 0$ (no degree-$0$ combination can equal $-1$).
- If $p >= 1$ and $q = 0$, then $2 min(p, q) + 2 = 2$ (and $degSoS >= 2$ trivially; in fact $degSoS = 4$ for $p >= 1$).
- If $r := min(p, q) >= 1$, set $m' := m - (p - r) > r$, and consider the degree-$1$ linear substitution in matrix variables $X, Y in RR^(m' times r)$:
  $ X_+ := mat(1/2 (X + Y), 0; 0, I_(p - r)) in RR^(m times p), quad X_- := mat(1/2 (X - Y), 0; 0, 0) in RR^(m times q). $
  A direct block multiplication gives
  $ X_+ X_+^T - X_- X_-^T - I_m = mat(1/2 (X Y^T + Y X^T) - I_(m'), 0; 0, 0) in chevron.l X Y^T - I_(m') chevron.r_(<= 2). $
  Hence any degree-$2d$ SoS refutation of $calS(I_m, p, q)$ pulls back to a degree-$2d$ SoS refutation of the Weak Rank Principle $WRank_r^(m') (I_(m')) : X Y^T = I_(m')$ ($m' > r >= 1$). By Kunisky and Yu \[1, Theorem 2.1\], $degSoS(WRank_r^(m') (I_(m'))) = 2r + 2$, so $degSoS(calS(I_m, p, q)) >= 2r + 2 = 2 min(p, q) + 2$.

When $q >= p$, we have $2 min(p, q) + 2 = 2p + 2$, matching Theorem 1 exactly. When $1 <= q < p$, we obtain $2q + 2 <= degSoS(calS(A, p, q)) <= min(2p + 2, 4q + 4)$.

Finally, for an arbitrary symmetric matrix $A in RR^(n times n)$ with $n_+ (A) = m > p$ and $q >= n_- (A)$, Section 2 gives $degSoS(calS(A, p, q)) >= degSoS(calS(I_m, p, q'))$ where $q' := q - n_- (A) >= 0$. Whenever $p + q' >= 1$, applying the PSD lower bound above yields $degSoS(calS(A, p, q)) >= 2 min(p, q') + 2$ (with equality $2p + 2$ by Theorem 1 when $q' >= p$), and applying Theorem 2 when $q' = 1$ yields $degSoS(calS(A, p, q)) >= min(2p + 2, 8)$. #h(1fr) $square$

= Independent computational verification

All algebraic identities, exact rational Weingarten formulas, dimension counts, and witness evaluations are independently verified by the standalone script `verify_sylvester_sos.py` (using exact `fractions.Fraction` and `numpy`):
- *Theorem 1 (Parts A and B):* Verified $v^T X_+ = 0$, $norm(v)_2^2 = det(X_+^T X_+) = e_p (X_+ X_+^T)$, and $e_p (I_(p+1) + X_- X_-^T) = (p + 1) + Sigma_1 (X_-)$ across $(p, q) in {(1,0), (1,1), (2,1), (2,2), (3,1), (3,2), (4,2)}$; verified $Tr(M_2^k) = (m - q) + Tr((I_q + B)^k)$, $P(I_q + B) = 0$, $det(I_q + B) = 1 + Sigma_2 (X_-)$, and $Tr(P(G)^2) + (m - p) det(I_q + B)^2 = 0$ on exact complex solutions across $(m, p, q) in {(4,3,0), (4,3,1), (5,3,2), (6,4,3)}$.
- *Lemmas A and B:* Verified $G_p^((k)) Wg^((k)) = I$ identically in exact `Fraction` arithmetic for $k in {1, 2, 3}$, $p in {3, 4, 5, 7}$, and verified the Lemma B(3) contraction identity identically across all column tuples for $k in {2, 3}$, $p in {3, 4}$.
- *Theorem 3 (including exact equality endpoints):* Verified the $H_((2)) (n) times.o H_((2)) (p)$ formula identically in exact `Fraction` arithmetic for $(n, p) in {(3,2), (4,2), (4,3), (5,3)}$, verified the degree-$4$ SoS refutation for $R^2 < R_*^2 (n, p)$, and confirmed directly on the full degree-$4$ Even-$X$ Even-$y$ moment matrix at the exact rational equality endpoints $(n, p) = (3, 2)$ ($R_*^2 = 3$, $lambda_min = -2.28 times 10^(-17)$) and $(n, p) = (4, 3)$ ($R_*^2 = 2$, $lambda_min = -2.90 times 10^(-16)$) that the moment matrix is PSD at $R^2 = R_*^2$ and strictly indefinite for $R^2 < R_*^2$.
- *Theorem 2:* Verified exact $O(n) times O(p)$ dimension sums for Blocks 3 and 4 across $(n, p) in {(4,3), (5,3), (6,4), (10,5)}$, verified exact `Fraction` agreement between full Weingarten evaluation and Lemma C(1)–(2) across all $12$ non-trivial isotypic test polynomials (plus $e_1, e_2, e_1 - e_2$ and the cross-term $e_1 (e_1 - e_2)$) at $(4, 3)$, and verified all $7$ explicit witness points $(u, w)$.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] D. Kunisky and X. Yu. _The sum-of-squares complexity of linear-algebraic principles._ Preprint, November 2026 (`arXiv:2611.05250v1`). \
\[2\] B. Collins and P. Śniady. _Integration with respect to the Haar measure on unitary, orthogonal and symplectic group._ Communications in Mathematical Physics 264(3), 2006, pp. 773–795. \
\[3\] R. Goodman and N. R. Wallach. _Symmetry, Representations, and Invariants._ Graduate Texts in Mathematics 255, Springer, 2009. \
\[4\] J. B. Lasserre. _Global optimization with polynomials and the problem of moments._ SIAM Journal on Optimization 11(3), 2001, pp. 796–817. \
\[5\] P. A. Parrilo. _Structured semidefinite programs and semialgebraic geometry methods in robustness and optimization._ Ph.D. thesis, California Institute of Technology, 2000. \
\[6\] D. Grigoriev. _Linear lower bound on degrees of Positivstellensatz calculus proofs for the parity._ Theoretical Computer Science 259(1–2), 2001, pp. 613–622. \
\[7\] N. Fleming, P. Kothari, and T. Pitassi. _Semialgebraic proofs and efficient algorithm design._ Foundations and Trends in Theoretical Computer Science 14(1–2), 2019, pp. 1–221.
