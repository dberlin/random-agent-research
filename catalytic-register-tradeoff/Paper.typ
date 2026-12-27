#let author = "Daniel Berlin"
#let title = "Register–Access Trade-Offs and Exact Two-Register Tightness for Catalytic Register Programs"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let KK = $K$
#let QQ = $bb(Q)$
#let ZZ = $bb(Z)$
#let FF = $bb(F)$
#let char = $op("char")$
#let wt = $op("wt")$
#let calD = $cal(D)$
#let ind = $bold(1)$
#let sfSAC = $sans("SAC")$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Register–Access Trade-Offs and Exact Two-Register Tightness \
    for Catalytic Register Programs
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/catalytic-register-tradeoff")[github.com/dberlin/random-agent-research/catalytic-register-tradeoff]]
]

#v(0.45em)

*Abstract.* We establish new register–access trade-offs and exact two-register tightness for *passive-output catalytic register programs* computing univariate polynomials $p(x) in KK[x]$ over a field $KK$, in the operator framework of Vinciguerra (`arXiv:2609.18692`). Prior work showed that $L = 4$ input accesses is optimal for computing any polynomial of degree $> 3$ (independent of the register count $t$) and constructed $4$-access programs for the monomial $x^(2t - 1)$ with $t$ registers, leaving open the general $(t, L)$ trade-off for arbitrary dense polynomials, the non-compositional low-access regime $4 < L < 16$ for monomials, and exact lower bounds for $t = 2$ registers across all $L >= 2$. We prove three main results:
(1) *Simultaneous $O(sqrt(d))$ registers and accesses for arbitrary dense polynomials (Theorem 1):* For every $t >= 2$, $k >= 1$, and field $KK$ with $char(KK) = 0$ or $char(KK) > d := k(t - 1) + 1$, every univariate polynomial $p(x) in KK[x]$ of degree at most $d$ is computed by an explicit, uniform passive-output catalytic register program using $t$ registers and $L = 2k + 2$ input accesses. Equivalently, every degree-$d$ polynomial is computed with $t$ registers and $L <= 2 ceil((d - 1) \/ (t - 1)) + 2$ accesses; choosing $t = ceil(sqrt(d)) + 1$ achieves $O(sqrt(d))$ registers and $O(sqrt(d))$ accesses simultaneously. (By contrast, for pure monomials $x^d$ with $t >= 4$ and $L >= 16$, $r$-level catalytic nesting of Vinciguerra's $L = 4$ program already achieves degree $(2t - 1)(2t - 3)^(r - 1)$ in $4^r$ accesses.)
(2) *Sharpened $L = 2k$ monomial families (Theorem 2):* Over $char(KK) = 0$, explicit rational parameterizations compute $x^(3t - 2)$ in $L = 6$ accesses and $x^(4t - 3)$ in $L = 8$ accesses for all $t >= 2$ (sitting strictly inside the non-compositional window $4 < L < 16$ and composing to $(3t - 2)(3t - 5)^(r - 1)$ in $6^r$ accesses and $(4t - 3)(4t - 7)^(r - 1)$ in $8^r$ accesses); affine rescaling $s_j |-> B + C s_j$ extends both to *every* field with $char(KK) = 0$ or $char(KK) > k(t - 1) + 1$ ($t >= 3$) with no sporadic-prime exceptions. Moreover, over any field $KK$ containing a primitive $k$-th root of unity $zeta$ with $char(KK) = 0$ or $char(KK) > k(t - 1) + 1$ and $|KK| > 2k$ (automatic for $t >= 3$), a general root-of-unity family computes $x^(k(t - 1) + 1)$ in $L = 2k$ accesses for *every* $k >= 2$ — recovering Vinciguerra's $L = 4$ at $k = 2, zeta = -1$ and saving $2$ accesses over Theorem 1 for all $k >= 2$.
(3) *Exact tightness for $t = 2$ registers (Theorem 3):* Over every field $KK$ with $char(KK) = 0$ or $2 <= d < char(KK)$ (including finite fields $FF_q$ in function semantics), the minimal number of input accesses required by a $2$-register passive-output catalytic program to compute a polynomial $p(x) in KK[x]$ of degree $d >= 2$ is *exactly* $L = d + 1$, proved via commuting differential operators $product_(a in S) (partial_x - a partial_R)$ and a matching Vandermonde walk valid whenever $|KK| >= L$. Both boundary conditions ($d >= 2$ and $d < char(KK)$) are sharp.

= Introduction, model, and main results

== Passive-output catalytic register programs

Catalytic computing, introduced by Buhrman, Cleve, Koucký, Loff, and Speelman \[1\], studies computation equipped with extra memory initialized to an arbitrary unknown state that must be restored exactly at termination. In the algebraic setting, polynomial evaluation by *register programs* has served as the central model for understanding how catalytic space compresses algebraic degree \[1, 2, 3\]. Following Vinciguerra \[3, Definition 2.2, Lemma 2.2, Theorem 2.3\], we work with *passive-output catalytic register programs* over a field $KK$.

*Definition 1.1 (Passive-Output Catalytic Register Program).* Let $KK$ be a field and $t >= 2$. A register program operates on $t$ registers $(R_1, dots, R_(t - 1), R_0)$ initialized to arbitrary catalytic values $(tau_1, dots, tau_(t - 1), tau_0) in KK^t$, with univariate input $x$. The program is a finite sequence of instructions of two types:
- *Elementary register-only instruction ($0$ input accesses):* $R_i <- R_i + f(R_(-i))$, where $f in KK[R_(-i)]$ is a polynomial in the registers other than $R_i$ (independent of $x$).
- *Input access ($1$ input access):* $R_i <- R_i + alpha x$ with $alpha in KK$ (or, more generally in formal semantics, $R_i <- R_i + x dot g(R_(-i))$ with $g in KK[R_(-i)]$; all of our upper bounds use only additive linear accesses $R_1 <- R_1 + alpha x$, and our lower bound in Theorem 3 holds even with multiplicative output probes $R_0 <- R_0 + x dot g(R_1)$ in formal semantics).

The program is *passive-output* if $R_0$ never appears on the right-hand side of any instruction. It *computes* a polynomial $p(x) in KK[x]$ with $L$ input accesses if it executes $L$ input-access instructions and maps
$ (tau_1, dots, tau_(t - 1), tau_0) |-> (tau_1, dots, tau_(t - 1), tau_0 + p(x)) $
identically as polynomials in $KK[tau_1, dots, tau_(t - 1), tau_0, x]$ (formal polynomial semantics), or identically for all $(tau_1, dots, tau_(t - 1), tau_0, x) in KK^(t + 1)$ (function semantics over finite fields $KK = FF_q$).

== Positioning relative to prior art and catalytic nesting

In \[1\], Buhrman et al. constructed uniform catalytic register programs computing $x^d$ with $t = d$ registers and $L = 4$ input accesses; Alekseev, Filmus, Mertz, Smal, and Vinciguerra \[2\] subsequently extended register programs to $sfSAC^2$ and matrix powering. Recently, Vinciguerra \[3\] introduced an operator-theoretic framework using exponential locally nilpotent derivations and proved two sharp results for passive-output register programs:
1. $L = 4$ input accesses is *optimal* for computing any univariate polynomial of degree $> 3$, regardless of the number of registers $t$ \[3, Theorem 2.3\]; and
2. for every $t >= 2$ and $char(KK) = 0$ or $char(KK) > 2t - 1$, there is an explicit passive-output register program computing $x^(2t - 1)$ with $t$ registers and $L = 4$ accesses \[3\], halving the register count from $d$ to $ceil((d + 1) \/ 2)$ at $L = 4$.

Two phenomena are essential for calibrating the $(t, L)$ trade-off beyond $L = 4$:
- *Catalytic nesting for pure monomials ($t >= 4, L >= 16$):* Because Vinciguerra's $L = 4$ program is passive on its output register, one can catalytically nest a $(t - 1)$-register $L = 4$ program (using $R_1$ as its passive output and borrowing $R_2, dots, R_(t - 1)$ as catalytic tape, leaving $R_0$ untouched) inside each of the $4$ input accesses $R_1 <- R_1 + a_m y$ of an outer $t$-register $L = 4$ program. Iterating to $r$ levels computes the pure monomial $x^d$ of degree
  $ d = (2t - 1)(2t - 3)^(r - 1) quad "with" quad t "registers and" L = 4^r "accesses." $
  For $t = 3$, $2t - 3 = 3 < 4$, so nesting incurs a superlinear access cost $L = Theta(d^(log_3 4))$. For every $t >= 4$, however, $2t - 3 >= 5 > 4$, so $d = Omega(L^(log_4 (2t - 3))) = omega(t dot L)$ (for example, $t = 4, L = 16$ computes $x^35$, which we verify literally in Section 6).
- *Arbitrary dense polynomials and the non-compositional window $4 < L < 16$:* Monomial nesting does *not* apply to an arbitrary dense degree-$d$ polynomial $p(x) = sum_(m = 0)^d alpha_m x^m in KK[x]$, nor does it apply to monomials when $4 < L < 16$. These two regimes — together with the exact minimal access complexity at $t = 2$ registers — are the focus of this paper.

== Summary of main results

Table 1 summarizes our results alongside prior art and catalytic nesting.

#block(breakable: false)[
#align(center)[
#set text(size: 8.2pt)
#set par(justify: false)
#table(
  columns: (1.50in, 1.35in, 1.65in, 2.00in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Target & regime*], [*Registers $t$*], [*Accesses $L$*], [*Source / Notes*],
  [Monomial $x^(2t - 1)$], [$t >= 2$], [$L = 4$ (optimal for $deg > 3$)], [Vinciguerra \[3\] ($char = 0$ or $> 2t - 1$)],
  [Nested monomial $x^((2t - 1)(2t - 3)^(r - 1))$], [$t >= 4$], [$L = 4^r$ ($L >= 16$)], [$r$-level catalytic nesting of \[3\] (e.g., $t = 4, L = 16 => x^35$)],
  [Arbitrary dense $p(x)$, $deg(p) <= d$], [$t >= 2$ (e.g., $ceil(sqrt(d)) + 1$)], [$L = 2 ceil((d - 1) \/ (t - 1)) + 2$], [*Theorem 1*: $O(sqrt(d))$ registers & accesses simultaneously; $t dot L = 2d + O(t + L)$ upper bound],
  [Monomial $x^(3t - 2)$], [$t >= 2$], [$L = 6$], [*Theorem 2(1) & Cor. 4.2*: non-compositional ($4 < L < 16$); all $char = 0$ or $> 3t - 2$ ($t >= 3$)],
  [Monomial $x^(4t - 3)$], [$t >= 2$], [$L = 8$], [*Theorem 2(2) & Cor. 4.2*: non-compositional ($4 < L < 16$); all $char = 0$ or $> 4t - 3$ ($t >= 3$)],
  [Monomial $x^(k(t - 1) + 1)$ ($k >= 2$)], [$t >= 2$], [$L = 2k$], [*Theorem 2(3)*: primitive $k$-th root of unity $zeta in KK$, $|KK| > 2k$, $char = 0$ or $> k(t - 1) + 1$],
  [Any $p(x)$ of degree $d >= 2$], [$t = 2$], [$L = d + 1$ (*exact*)], [*Theorem 3*: $char = 0$ or $d < char(KK)$ (incl. $FF_q$ function semantics); tight for $|KK| >= L$],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Register–access trade-offs for passive-output catalytic register programs over a field $KK$.]
]
]

We state our four main technical results formally below; proofs are given in Sections 2–5.

*Lemma 1 (Unitriangular Derivation Conjugation).* _Let $t >= 2$, $d >= 1$, $a in KK^times$, $b in KK$, and let $P in KK[R_1, dots, R_(t - 1)]$ have weighted degree $wt(P) <= d - 1$ under $wt(R_ell) := ell$. Consider the locally nilpotent derivation_
$ D = a partial_(R_1) + b sum_(ell = 1)^(t - 2) R_ell partial_(R_(ell + 1)) + P(R_1, dots, R_(t - 1)) partial_(R_0). $
_If $char(KK) = 0$ or $char(KK) > max(d, t - 1)$, then the coordinate polynomial flow $Phi_x (R_j) := sum_(m = 0)^(max(d, t - 1)) (x^m \/ m!) D^m (R_j)$ is well-defined over $KK[R_1, dots, R_(t - 1), R_0, x]$, and there exists an explicit passive-output register-only automorphism $Psi$ (a composition of $t - 1$ elementary register-only instructions, $0$ accesses to $x$) such that $Phi_x$ factors on states as $Phi_x = Psi^(-1) compose (R_1 <- R_1 + a x) compose Psi$ (equivalently, defining $exp(x D) := Phi_x^*$ as the algebra automorphism induced by pullback along $Phi_x$, $exp(x D) = Psi^* compose (R_1 <- R_1 + a x)^* compose (Psi^*)^(-1)$). Hence $Phi_x$ is realized by $2(t - 1)$ elementary register-only instructions and exactly $1$ input access._

*Theorem 1 (General Register–Access Trade-Off for Arbitrary Polynomials).* _Let $t >= 2$ and $k >= 1$, set $d := k(t - 1) + 1$, and let $KK$ be a field with $char(KK) = 0$ or $char(KK) > d$._
1. _*Monomials:* There is an explicit, uniform, passive-output catalytic register program computing $x^d = x^(k(t - 1) + 1)$ using $t$ registers and $L = 2k + 2$ input accesses (each of the form $R_1 <- R_1 + a_m x$)._
2. _*Arbitrary dense polynomials:* Every univariate polynomial $p(x) = sum_(m = 0)^d alpha_m x^m in KK[x]$ of degree at most $d$ is computed by an explicit passive-output catalytic register program using $t$ registers and $L = 2k + 2$ input accesses._

_Consequently, for every $d >= 2$ and every register budget $2 <= t <= d$ (with $char(KK) = 0$ or $char(KK) > max(d, t - 1)$), every polynomial $p(x) in KK[x]$ of degree at most $d$ is computed with $t$ registers and $L <= 2 ceil((d - 1) \/ (t - 1)) + 2$ input accesses. Setting $t = min(d, ceil(sqrt(d)) + 1)$ achieves $O(sqrt(d))$ registers and $O(sqrt(d))$ accesses simultaneously. Note that $t dot L = 2d + O(t + L)$ is an upper bound (not tight by a factor of $tilde 2$ at $t = 2$, where Theorem 3 achieves $L = d + 1$), and at $k = 2$ Theorem 1(1) uses $L = 6$ accesses for $x^(2t - 1)$ rather than Vinciguerra's $L = 4$._

*Theorem 2 (Sharpened $L = 2k$ Monomial Families).* _Let $t >= 2$ and let $KK$ be a field._
1. _*$L = 6$ accesses over $QQ$ and prime fields:* If $char(KK) = 0$, the monomial $x^(3t - 2)$ is computed by an explicit, uniform, passive-output catalytic register program using $t$ registers and $L = 6$ input accesses (the unscaled integer tuple also works for $char(KK) = p > max(7, 3t - 2)$, and affine rescaling eliminates all sporadic primes, covering every field with $char(KK) > 3t - 2$ when $t >= 3$; Corollary 4.2)._
2. _*$L = 8$ accesses over $QQ$ and prime fields:* If $char(KK) = 0$, the monomial $x^(4t - 3)$ is computed by an explicit, uniform, passive-output catalytic register program using $t$ registers and $L = 8$ input accesses. While the unscaled integer tuple can degenerate at sporadic primes (such as $p = 47$ at $t = 3$ and $p = 1033$ at $t = 5$), affine rescaling eliminates all sporadic primes and works over every field with $char(KK) > 4t - 3$ when $t >= 3$ (Corollary 4.2)._
3. _*General $L = 2k$ root-of-unity family for all $k >= 2$:* If $KK$ contains a primitive $k$-th root of unity $zeta$, $char(KK) = 0$ or $char(KK) > k(t - 1) + 1$, and $|KK| > 2k$ (automatically satisfied whenever $t >= 3$; for $t = 2$, Theorem 3 already computes $x^(k + 1)$ in $L = k + 2$ accesses), then $x^(k(t - 1) + 1)$ is computed by an explicit passive-output catalytic register program using $t$ registers and $L = 2k$ input accesses — recovering Vinciguerra's $L = 4$ construction at $k = 2, zeta = -1$ and saving $2$ accesses over Theorem 1 for every $k >= 2$._

*Theorem 3 (Exact Minimal Access Complexity for Two Registers).* _Let $KK$ be a field._
1. _*Lower bound:* Every $2$-register passive-output catalytic register program over $KK$ making $L >= 2$ input accesses that computes a polynomial $p(x) in KK[x]$ of degree $d >= 2$ with $char(KK) = 0$ or $d < char(KK)$ satisfies $d <= L - 1$ (equivalently, $L >= d + 1$). This holds in formal polynomial semantics (even allowing multiplicative output probes $R_0 <- R_0 + x dot g(R_1)$) and in function semantics over any finite field $KK = FF_q$ with $d < char(FF_q)$ (for additive input accesses)._
2. _*Matching upper bound:* Conversely, over any field $KK$ with $|KK| >= L$ ($L >= 2$), every polynomial $p(x) in KK[x]$ of degree at most $L - 1$ is computed by a $2$-register passive-output catalytic register program using $L$ input accesses (all of the form $R_1 <- R_1 + alpha x$)._
3. _*Sharpness of hypotheses:* Both $d >= 2$ and $d < char(KK)$ are necessary: $p(x) = x$ ($d = 1$) is computed in $L = 1$ access via $R_0 <- R_0 + x$, and over any field of characteristic $p > 0$, the monomial $x^p = (R_1 + x)^p - R_1^p$ is computed in only $L = 2$ accesses._

= Unitriangular derivation conjugation (Proof of Lemma 1)

*Proof of Lemma 1.* Assign weights $wt(R_ell) = ell$ for $1 <= ell <= t - 1$, $wt(R_0) = d$, and $wt(s) = 1$ for a formal flow parameter $s$. Let $M := max(d, t - 1)$. The derivation $D$ decreases weight by $1$ on every monomial in $R_1, dots, R_(t - 1)$ (since $D(R_1) = a$ has weight $0$, $D(R_(ell + 1)) = b R_ell$ has weight $ell = wt(R_(ell + 1)) - 1$), and $D(R_0) = P(R_1, dots, R_(t - 1))$ has weight at most $d - 1$. Consequently, $D^m (R_j) = 0$ for all $m > M$ and every coordinate $R_j$. Because $char(KK) = 0$ or $char(KK) > M$, the factorials $m!$ for $0 <= m <= M$ are invertible in $KK$, so the coordinate polynomial flow
$ Phi_s (R) = (Phi_s (R_1), dots, Phi_s (R_(t - 1)), Phi_s (R_0)), quad Phi_s (R_j) := sum_(m = 0)^M (s^m) / (m!) D^m (R_j), $
is well-defined over $KK[R_1, dots, R_(t - 1), R_0, s]$ (we define $exp(s D) := Phi_s^*$ on the full polynomial algebra as the algebra automorphism induced by pullback along $Phi_s$, rather than via the infinite factorial series $sum s^m D^m \/ m!$, which is undefined on polynomials of degree $>= char(KK)$ in positive characteristic; the two agree on every polynomial of weighted degree $< char(KK)$). In particular, each coordinate $Phi_(s_2)(R_j)$ has weighted degree at most $M < char(KK)$ (with $wt(s_2) = 1$), so $D^n (Phi_(s_2)(R_j)) = 0$ for $n > M$ and the truncated Taylor identity gives the group law
$ (Phi_(s_1) compose Phi_(s_2))(R_j) = Phi_(s_1)^* (Phi_(s_2)(R_j)) = sum_(n = 0)^M (s_1^n) / (n!) D^n (Phi_(s_2)(R_j)) = sum_(m = 0)^M ((s_1 + s_2)^m) / (m!) D^m (R_j) = Phi_(s_1 + s_2)(R_j), $
with $Phi_0 = op("id")$. Explicitly, $Phi_s (R_1) = R_1 + a s$, while for every $j in {2, dots, t - 1, 0}$, the increment $Phi_s (R_j) - R_j$ depends only on $s$ and registers strictly preceding $R_j$ in the ordering $(R_1, R_2, dots, R_(t - 1), R_0)$.

Define the state map $Psi : KK^t -> KK^t$ by keeping $R_1$ fixed and flowing the remaining coordinates by $s = -R_1 \/ a$:
$ Psi(R)_1 := R_1, quad Psi(R)_j := Phi_(-R_1 \/ a) (R)_j quad (j in {2, dots, t - 1, 0}). $
Because $Psi(R)_j - R_j$ depends only on $(R_1, dots, R_(j - 1))$ (and on $(R_1, dots, R_(t - 1))$ for $j = 0$), $Psi$ is strictly unitriangular and passive on $R_0$. Executing the updates in reverse order — first $R_0$, then $R_(t - 1)$, down to $R_2$ — realizes $Psi$ as a sequence of $t - 1$ elementary register-only instructions with $0$ accesses to $x$.

To compute $Psi^(-1)$, observe that if $R' = Psi(R)$, then $R'_1 = R_1$ and $(0, R'_2, dots, R'_(t - 1), R'_0) = Phi_(-R_1 \/ a) (R)$ (since $Phi_(-R_1 \/ a)(R)_1 = R_1 + a(-R_1 \/ a) = 0$). Flowing forward by $+R'_1 \/ a$ from $(0, R'_2, dots, R'_0)$ recovers $R = Phi_(+R'_1 \/ a)(0, R'_2, dots, R'_0)$. Thus
$ Psi^(-1)(R')_1 = R'_1, quad Psi^(-1)(R')_j = Phi_(+R'_1 \/ a) (0, R'_2, dots, R'_0)_j quad (j in {2, dots, t - 1, 0}), $
which is again strictly unitriangular and passive on $R_0$, hence realized by $t - 1$ elementary register-only instructions.

Now compose $Psi$, the single input access $S_(a x) : R_1 <- R_1 + a x$, and $Psi^(-1)$ in forward execution order on an arbitrary state $R$:
1. $Psi$ maps $R$ to $(R_1, tilde(R)_2, dots, tilde(R)_0)$, where $(0, tilde(R)_2, dots, tilde(R)_0) = Phi_(-R_1 \/ a)(R)$.
2. $S_(a x)$ maps $(R_1, tilde(R)_2, dots, tilde(R)_0)$ to $(R_1 + a x, tilde(R)_2, dots, tilde(R)_0)$.
3. $Psi^(-1)$ flows $(0, tilde(R)_2, dots, tilde(R)_0)$ forward by $+(R_1 + a x) \/ a = R_1 \/ a + x$, yielding
   $ Phi_(R_1 \/ a + x) (Phi_(-R_1 \/ a) (R)) = Phi_x (R). $
Thus $Phi_x = Psi^(-1) compose S_(a x) compose Psi$ on states (and on pullbacks, $exp(x D) := Phi_x^* = Psi^* compose S_(a x)^* compose (Psi^*)^(-1)$), using $2(t - 1)$ elementary register-only instructions and exactly $1$ input access. #h(1fr) $qed$

= General register–access trade-off for arbitrary polynomials (Proof of Theorem 1)

*Proof of Theorem 1.* Set $r := k + 1$, so $L = 2r = 2k + 2$. Define $u_j := j - 1 in KK$ for $j = 1, dots, r$, $u_(r + 1) := 0$, and $S := r in KK$. Since $char(KK) = 0$ or $char(KK) > d = k(t - 1) + 1 >= k + 1 = r$ (and $d >= t > t - 1$), the elements $u_1, dots, u_r, S$ are pairwise distinct in $KK$, and every $a_m$ defined below is nonzero in $KK$:
$ a_(2j - 1) := S - u_j in {1, dots, r} subset.eq KK^times, quad a_(2j) := u_(j + 1) - S in {-r, dots, -1} subset.eq KK^times, $
$ b_(2j - 1) := +1, quad b_(2j) := -1 quad (j = 1, dots, r). $
For each step $m in {1, dots, 2r}$, define the locally nilpotent derivation
$ D_m := a_m partial_(R_1) + b_m sum_(ell = 1)^(t - 2) R_ell partial_(R_(ell + 1)) + P_m (R_1, dots, R_(t - 1)) partial_(R_0), $
with $P_(2j) equiv 0$ and $P_(2j - 1)$ chosen below of weighted degree at most $d - 1$. Since $max(d, t - 1) = d$, Lemma 1 applies to every $D_m$, so executing $Phi_(x, 1), Phi_(x, 2), dots, Phi_(x, 2r)$ in sequence (where $Phi_(x, m) = exp(x D_m)$) is a passive-output register program on $t$ registers using exactly $2r = 2k + 2$ input accesses.

*Step 1: Exact catalytic trajectory and restoration.* Let $R_ell^((m))$ denote the value of register $R_ell$ ($1 <= ell <= t - 1$) after step $m$, starting from $R_ell^((0)) = tau_ell$. We prove by induction on $j = 0, 1, dots, r$ that
$ R_ell^((2j)) = tau_ell + u_(j + 1) ((-1)^(ell - 1)) / (ell !) x^ell quad (1 <= ell <= t - 1). $
For $j = 0$, $u_1 = 0$, so $R_ell^((0)) = tau_ell$. Assume the claim holds for $j < r$. Note that in characteristic $p > max(d, t - 1)$ (as well as characteristic $0$), a polynomial ODE $(d R) / (d s) = F(R, s)$ with given boundary value has a *unique* solution among coordinate polynomials of $s$-degree $< p$ (since $(d \/ d s) h(s) = 0$ for $deg_s (h) < p$ forces $h$ to be constant), and every coordinate trajectory $R_ell^((m))(s)$ constructed by $Phi_s$ has $s$-degree at most $ell <= t - 1 < p$. During step $2j + 1$ ($b = +1$, $a = S - u_(j + 1)$, flow parameter $s$ from $0$ to $x$), the polynomial ODE $(d R_1) / (d s) = S - u_(j + 1)$, $(d R_ell) / (d s) = R_(ell - 1)$ ($ell >= 2$) with initial condition $R_ell^((2j))$ therefore has the unique solution of $s$-degree $< p$ given by
$ R_ell^((2j + 1))(s) = sum_(i = 1)^ell tau_i (s^(ell - i)) / ((ell - i)!) + u_(j + 1) sum_(i = 1)^ell ((-1)^(i - 1)) / (i! (ell - i)!) x^i s^(ell - i) + (S - u_(j + 1)) (s^ell) / (ell !). $
By the binomial identity,
$ sum_(i = 1)^ell ((-1)^(i - 1)) / (i! (ell - i)!) x^i s^(ell - i) = - (1) / (ell !) sum_(i = 1)^ell binom(ell, i) (-x)^i s^(ell - i) = (s^ell - (s - x)^ell) / (ell !). $
The terms $plus.minus u_(j + 1) s^ell \/ ell !$ cancel identically, leaving
$ R_ell^((2j + 1))(s) = Q_ell (s) - u_(j + 1) ((s - x)^ell) / (ell !), quad Q_ell (s) := sum_(i = 1)^ell tau_i (s^(ell - i)) / ((ell - i)!) + S (s^ell) / (ell !). $
Crucially, $Q_ell (s)$ is independent of $j$, and at $s = x$ we have $R_ell^((2j + 1))(x) = Q_ell (x)$.

During step $2j + 2$ ($b = -1$, $a = u_(j + 2) - S$, flow parameter $s'$ from $0$ to $x$), substituting $s = x - s'$ transforms the ODE into $(d R_1) / (d s) = S - u_(j + 2)$ and $(d R_ell) / (d s) = R_(ell - 1)$ ($ell >= 2$) with boundary condition $R_ell (x) = Q_ell (x)$. Its unique solution of $s$-degree $< p$ is $R_ell^((2j + 2))(x - s') = Q_ell (s) - u_(j + 2) (s - x)^ell \/ ell !$. Evaluating at $s' = x$ ($s = 0$) gives
$ R_ell^((2j + 2)) = Q_ell (0) - u_(j + 2) ((-x)^ell) / (ell !) = tau_ell + u_(j + 2) ((-1)^(ell - 1)) / (ell !) x^ell, $
completing the induction. At $j = r$, $u_(r + 1) = 0$, so $R_ell^((2r)) = tau_ell$ for all $1 <= ell <= t - 1$: every catalytic register is restored identically.

*Step 2: Monomial $x^d$ (Part 1).* Set $P_(2j - 1)(R) := gamma_j R_(t - 1)^k$ with $gamma_j := (-1)^(k - (j - 1)) binom(k, j - 1)$ for $j = 1, dots, r = k + 1$ (note $wt(R_(t - 1)^k) = k(t - 1) = d - 1$). Since $P_(2j) equiv 0$, the net increment of the passive output register $R_0$ is the formal polynomial integral
$ Delta R_0 = sum_(j = 1)^(k + 1) gamma_j integral_0^x (Q_(t - 1)(s) - (j - 1) ((s - x)^(t - 1)) / ((t - 1)!))^k d s. $
Expanding the $k$-th power and exchanging sums gives
$ Delta R_0 = sum_(p = 0)^k binom(k, p) (-1)^p (sum_(i = 0)^k (-1)^(k - i) binom(k, i) i^p) integral_0^x Q_(t - 1)(s)^(k - p) ((s - x)^(p(t - 1))) / (((t - 1)!)^p) d s. $
By the $k$-th finite-difference identity, $sum_(i = 0)^k (-1)^(k - i) binom(k, i) i^p = k! dot ind[p = k]$ for all $0 <= p <= k$. Hence every term with $p < k$ — and therefore all dependence on $(tau_1, dots, tau_(t - 1))$ — vanishes identically, leaving
$ Delta R_0 = (-1)^k k! integral_0^x ((s - x)^(k(t - 1))) / (((t - 1)!)^k) d s = (-1)^(k t) (k!) / (((t - 1)!)^k d) x^d, $
since $integral_0^x (s - x)^(d - 1) d s = (-1)^(d - 1) x^d \/ d$ and $k + d - 1 = k t$. Because $char(KK) = 0$ or $char(KK) > d$, the scalar $c_(t, k) := (-1)^(k t) k! \/ (((t - 1)!)^k d)$ is nonzero and invertible in $KK$. Rescaling each $P_(2j - 1)$ by $c_(t, k)^(-1)$ yields $Delta R_0 = x^d$ in $L = 2k + 2$ accesses. (In particular, at $k = 2$, $d = 2t - 1$ uses $L = 6$ accesses rather than Vinciguerra's $L = 4$.)

*Step 3: Arbitrary dense polynomial $p(x) = sum_(m = 0)^d alpha_m x^m$ (Part 2).* The constant term $alpha_0$ is added directly via $R_0 <- R_0 + alpha_0$ ($0$ accesses). For each degree $m in {1, dots, d}$, write $m - 1 = q(t - 1) + rho$ with $0 <= q <= k$ and $0 <= rho <= t - 2$ (noting $rho = 0$ when $q = k$). Define the monomial
$ M_m (R) := cases(R_(t - 1)^q & "if" rho = 0, R_(t - 1)^q R_rho & "if" rho > 0,) $
(with $M_1 (R) = 1$). Then $M_m$ has ordinary degree $k_m := q + ind[rho > 0] <= k$ in $(R_1, dots, R_(t - 1))$ and weighted degree $wt(M_m) = q(t - 1) + rho = m - 1 <= d - 1$. Using the $k_m$-th finite-difference weights $gamma_j^((k_m)) := (-1)^(k_m - (j - 1)) binom(k_m, j - 1)$ for $1 <= j <= k_m + 1 <= r$ (and $0$ for $j > k_m + 1$), the same binomial expansion and finite-difference cancellation yield
$ sum_(j = 1)^(k_m + 1) gamma_j^((k_m)) integral_0^x M_m (R^((2j - 1))(s)) d s = (-1)^(k_m + m - 1) (k_m !) / (((t - 1)!)^q rho !) dot (x^m) / (m). $
Every integer factor in the numerator and denominator is at most $max(k_m, t - 1, m) <= d$, so the scalar $c_m := (-1)^(k_m + m - 1) k_m ! \/ (((t - 1)!)^q rho ! m)$ is invertible in $KK$. Because $R_0$ is passive, the map $(P_1, P_3, dots, P_(2r - 1)) |-> Delta R_0$ is #box[$KK$-linear], and setting
$ P_(2j - 1)(R) := sum_(m = 1)^d alpha_m c_m^(-1) gamma_j^((k_m)) M_m (R) $
computes $Delta R_0 = sum_(m = 1)^d alpha_m x^m$ on the exact same $L = 2k + 2$ walk.

Finally, for any $d >= 2$ and $2 <= t <= d$, choosing $k := ceil((d - 1) \/ (t - 1))$ gives $k(t - 1) + 1 >= d$ and $L = 2 ceil((d - 1) \/ (t - 1)) + 2$ accesses; note that we only need $m <= d$ in Step 3, so $char(KK) = 0$ or $char(KK) > max(d, t - 1)$ suffices for Lemma 1 and for inverting $c_m$ ($1 <= m <= d$). Setting $t = min(d, ceil(sqrt(d)) + 1)$ keeps $2 <= t <= d$ valid for all $d >= 2$ and gives $t = O(sqrt(d))$ and $L <= 2 ceil(sqrt(d)) + 2 = O(sqrt(d))$. #h(1fr) $qed$

= Sharpened $L = 2k$ monomial families (Proof of Theorem 2)

To save $2$ accesses over Theorem 1 — both in the non-compositional window $4 < L < 16$ over $QQ$ and prime fields, and for every $k >= 2$ over fields with a primitive $k$-th root of unity — we generalize the alternating-$b$ trajectory of Section 3 by allowing distinct midpoint parameters $s_1, dots, s_r in KK$ and using *both* odd and even steps to update $R_0$.

*Lemma 4.1 (Alternating-$b$ 2D Moment Reduction).* _Let $t >= 2$, $m := t - 1$, $r >= 2$, $k >= 2$, and $char(KK) = 0$ or $char(KK) > k m + 1$. Let $u = (u_1, dots, u_(r + 1)) in KK^(r + 1)$ with $u_1 = u_(r + 1) = 0$ and $s = (s_1, dots, s_r) in KK^r$ satisfy $a_(2j - 1) := s_j - u_j != 0$ and $a_(2j) := u_(j + 1) - s_j != 0$ for all $1 <= j <= r$. Execute the $L = 2r$ steps $Phi_(x, 1), dots, Phi_(x, 2r)$ with $b_(2j - 1) = +1$, $b_(2j) = -1$, $P_(2j - 1)(R) = +R_m^k$, and $P_(2j)(R) = -R_m^k$. Then all catalytic registers $R_1, dots, R_m$ are restored identically, and_
$ Delta R_0 = integral_0^x sum_(p = 2)^k binom(k, p) T_m (t')^(k - p) E_p (A_m (t'), B_m (t')) d t', $
_where $T_m (t') := sum_(i = 1)^m tau_i (t')^(m - i) \/ (m - i)!$, $A_m (t') := (t')^m \/ m!$, $B_m (t') := (-1)^(m + 1) (x - t')^m \/ m!$, and_
$ E_p (U, V) := sum_(j = 1)^r ((s_j U + u_j V)^p - (s_j U + u_(j + 1) V)^p) = sum_(q = 1)^(p - 1) binom(p, q) U^(p - q) V^q sum_(j = 2)^r u_j^q (s_j^(p - q) - s_(j - 1)^(p - q)). $
_In particular, if $E_p (U, V) equiv 0$ for all $2 <= p <= k - 1$, then $Delta R_0$ is independent of $(tau_1, dots, tau_m)$ and equals_
$ Delta R_0 = (integral_0^1 E_k (alpha(v), beta(v)) d v) dot x^(k m + 1), quad alpha(v) := (v^m) / (m!), quad beta(v) := ((-1)^(m + 1) (1 - v)^m) / (m!). $

*Proof.* The exact same induction as in Step 1 of Theorem 1 shows that after $2j$ steps, $R_ell^((2j)) = tau_ell + u_(j + 1) ((-1)^(ell - 1) \/ ell !) x^ell$, and during steps $2j - 1$ and $2j$ (parametrizing step $2j$ backward via $t' = x - s'$):
$ R_ell^((2j - 1))(t') = T_ell (t') + s_j A_ell (t') + u_j B_ell (t'), quad R_ell^((2j))(x - s') = T_ell (t') + s_j A_ell (t') + u_(j + 1) B_ell (t'). $
At $j = r$, $u_(r + 1) = 0$ restores all catalytic registers. Since $P_(2j - 1) = +R_m^k$ and $P_(2j) = -R_m^k$,
$ Delta R_0 = integral_0^x sum_(j = 1)^r ((T + s_j U + u_j V)^k - (T + s_j U + u_(j + 1) V)^k) d t', $
where $T = T_m (t')$, $U = A_m (t')$, $V = B_m (t')$. Expanding in powers of $T$ produces $sum_(p = 0)^k binom(k, p) T^(k - p) E_p (U, V)$, where
$ E_p (U, V) = sum_(j = 1)^r ((s_j U + u_j V)^p - (s_j U + u_(j + 1) V)^p) = sum_(q = 0)^p binom(p, q) U^(p - q) V^q sum_(j = 1)^r s_j^(p - q) (u_j^q - u_(j + 1)^q). $
The $q = 0$ term vanishes since $u_j^0 - u_(j + 1)^0 = 0$, and the $q = p$ term telescopes to $u_1^p - u_(r + 1)^p = 0$. In particular, $E_0 equiv E_1 equiv 0$. For $1 <= q <= p - 1$, summation by parts using $u_1 = u_(r + 1) = 0$ gives $sum_(j = 1)^r s_j^(p - q)(u_j^q - u_(j + 1)^q) = sum_(j = 2)^r u_j^q (s_j^(p - q) - s_(j - 1)^(p - q))$, yielding the claimed formula for $E_p (U, V)$. When $E_p equiv 0$ for $2 <= p <= k - 1$, only $p = k$ survives, and substituting $t' = x v$ ($v in [0, 1]$) gives $A_m (x v) = x^m alpha(v)$, $B_m (x v) = x^m beta(v)$, and $Delta R_0 = (integral_0^1 E_k (alpha(v), beta(v)) d v) x^(k m + 1)$. #h(1fr) $qed$

*Proof of Theorem 2.* Let $m := t - 1 >= 1$. Recall the Euler Beta integral: for any integers $a, b >= 0$,
$ integral_0^1 v^a (1 - v)^b d v = (a! b!) / ((a + b + 1)!). $
*(1) $L = 6$ accesses for $x^(3t - 2)$ ($r = k = 3$):* Choose $u = (0, 2, -2, 0)$ and $s = (3, 4, 5)$. Then the six access slopes are
$ a = (s_1 - u_1, u_2 - s_1, s_2 - u_2, u_3 - s_2, s_3 - u_3, u_4 - s_3) = (3, -1, 2, -6, 7, -5) in (ZZ without {0})^6. $
We have $s_2 - s_1 = 1$, $s_3 - s_2 = 1$, $s_2^2 - s_1^2 = 7$, and $s_3^2 - s_2^2 = 9$. Checking $E_2$ and $E_3$:
- $p = 2, q = 1$: $sum_(j = 2)^3 u_j (s_j - s_(j - 1)) = 2(1) + (-2)(1) = 0$, so $E_2 equiv 0$.
- $p = 3, q = 1$: $binom(3, 1) (2 dot 7 + (-2) dot 9) = 3(-4) = -12$.
- $p = 3, q = 2$: $binom(3, 2) (4 dot 1 + 4 dot 1) = 3(8) = 24$.

Hence $E_3 (alpha, beta) = -12 alpha^2 beta + 24 alpha beta^2$. By the Beta integral,
$ integral_0^1 alpha^2 beta d v = ((-1)^(m + 1) (2m)! m!) / ((m!)^3 (3m + 1)!), quad integral_0^1 alpha beta^2 d v = (m! (2m)!) / ((m!)^3 (3m + 1)!), $
so Lemma 4.1 yields
$ Delta R_0 = ((2m)!) / ((m!)^2 (3m + 1)!) (24 - 12 (-1)^(m + 1)) x^(3t - 2). $
Since $24 - 12(-1)^(m + 1) in {12, 36}$, the coefficient is strictly positive in $QQ$ (hence nonzero in every field of characteristic $0$), and rescaling $P_m$ computes $x^(3t - 2)$ in $L = 6$ accesses. Moreover, over any field of characteristic $p > max(7, 3t - 2)$, every $a_i in {3, -1, 2, -6, 7, -5}$, every factorial up to $(3m + 1)! = (3t - 2)!$, and the factor $12$ or $36$ are all nonzero modulo $p$, so the exact same program works over $char(KK) = p > max(7, 3t - 2)$.

*(2) $L = 8$ accesses for $x^(4t - 3)$ ($r = k = 4$):* Choose $u = (0, -4, -3, 1, 0)$ and $s = (2, -10, 10, 22)$. Then the eight access slopes are
$ a = (2, -6, -6, 7, 13, -9, 21, -22) in (ZZ without {0})^8. $
The differences of powers of $s$ are $(s_j - s_(j - 1))_(j = 2)^4 = (-12, 20, 12)$, $(s_j^2 - s_(j - 1)^2)_(j = 2)^4 = (96, 0, 384)$, and $(s_j^3 - s_(j - 1)^3)_(j = 2)^4 = (-1008, 2000, 9648)$. Direct evaluation gives:
- $p = 2, q = 1$: $(-4)(-12) + (-3)(20) + (1)(12) = 48 - 60 + 12 = 0$, so $E_2 equiv 0$.
- $p = 3, q = 1$: $(-4)(96) + (-3)(0) + (1)(384) = 0$; $p = 3, q = 2$: $16(-12) + 9(20) + 1(12) = 0$, so $E_3 equiv 0$.
- $p = 4$: $binom(4, 1)((-4)(-1008) + (-3)(2000) + 9648) = 30720$, $binom(4, 2)(16 dot 96 + 384) = 11520$, and $binom(4, 3)((-64)(-12) + (-27)(20) + 12) = 960$.

Thus $E_4 (alpha, beta) = 30720 alpha^3 beta + 11520 alpha^2 beta^2 + 960 alpha beta^3$. Applying the Beta integral and noting $(-1)^(3(m + 1)) = (-1)^(m + 1)$ combines the first and third terms ($30720 + 960 = 31680$), yielding
$ Delta R_0 = (1) / ((m!)^4 (4m + 1)!) ((-1)^(m + 1) dot 31680 (3m)! m! + 11520 ((2m)!)^2) x^(4t - 3). $
For every $m >= 1$,
$ ((3m)! m!) / (((2m)!)^2) = product_(j = 1)^m (2m + j) / (m + j) >= (2m + 1) / (m + 1) >= (3) / (2) > (4) / (11) = (11520) / (31680), $
since every factor $(2m + j) \/ (m + j) > 1$ and $(2m + 1) \/ (m + 1) >= 3 \/ 2$. Hence $31680 (3m)! m! > 11520 ((2m)!)^2$ strictly for every $m >= 1$, so the integer numerator is nonzero for all $t >= 2$. Over $char(KK) = 0$, rescaling $P_m$ by the inverse coefficient computes $x^(4t - 3)$ in $L = 8$ accesses. (In positive characteristic, the unscaled rational coefficient is $-47 \/ 7$ at $t = 3$ and $-1033 \/ 352864512$ at $t = 5$, degenerating at sporadic primes such as $p = 47$ and $p = 1033$.)

*(3) General $L = 2k$ root-of-unity family for all $k >= 2$ ($r = k$):* Suppose $KK$ contains a primitive $k$-th root of unity $zeta$, $char(KK) = 0$ or $char(KK) > k m + 1$, and $|KK| > 2k$. For parameters $B in KK$ and $C in KK^times$ to be chosen below, set
$ u_j := zeta^(j - 1) - 1, quad s_j := B + C zeta^(j - 1) quad (j = 1, dots, k), quad u_(k + 1) := 0. $
Note that $u_1 = zeta^0 - 1 = 0$ and $u_(k + 1) = 0 = zeta^k - 1$, so $u_(j + 1) = zeta^j - 1$ for every $1 <= j <= k$. Writing $W := B U - V$, we have $s_j U + u_j V = W + (C U + V) zeta^(j - 1)$ and $s_j U + u_(j + 1) V = W + (C U + zeta V) zeta^(j - 1)$. Expanding by the binomial theorem in Lemma 4.1 gives, for every $0 <= p <= k$:
$ E_p (U, V) = sum_(i = 0)^p binom(p, i) W^(p - i) ((C U + V)^i - (C U + zeta V)^i) sum_(j = 1)^k zeta^((j - 1) i). $
The $i = 0$ term vanishes since $1 - 1 = 0$. For every $1 <= i <= k - 1$, since $zeta$ is a primitive $k$-th root of unity, $zeta^i != 1$ and the geometric sum $sum_(j = 1)^k zeta^((j - 1) i) = (zeta^(k i) - 1) \/ (zeta^i - 1) = 0$. Consequently, $E_p (U, V) equiv 0$ for all $2 <= p <= k - 1$, and at $p = k$ only $i = k$ survives (where $sum_(j = 1)^k zeta^((j - 1) k) = k$ and $W^0 = 1$, independent of $B$):
$ E_k (U, V) = k ((C U + V)^k - (C U + zeta V)^k) = k sum_(q = 1)^(k - 1) binom(k, q) C^(k - q) (1 - zeta^q) U^(k - q) V^q. $
Applying the Beta integral to $E_k (alpha(v), beta(v))$ yields $Delta R_0 = I(C) x^(k m + 1)$, where
$ I(C) := (k) / ((m!)^k (k m + 1)!) sum_(q = 1)^(k - 1) binom(k, q) (1 - zeta^q) (-1)^(q(m + 1)) (m(k - q))! (m q)! C^(k - q). $
Viewed as a polynomial in $C$, $I(C) in KK[C]$ has degree $k - 1$ with leading ($q = 1$) coefficient
$ (-1)^(m + 1) (k^2 (1 - zeta) (m(k - 1))!) / ((m!)^(k - 1) (k m + 1)!). $
Because $1 - zeta != 0$ and $char(KK) = 0$ or $char(KK) > k m + 1$ (so $k$ and all factorials up to $(k m + 1)!$ are units in $KK$), this leading coefficient is nonzero in $KK$. Since $|KK| > 2k > k - 1$, we may pick $C in KK^times$ avoiding the at most $k - 1$ roots of $I(C)$, ensuring $I(C) != 0$. Fixing this $C$, the $2k$ slope conditions $a_(2j - 1) = B + 1 + (C - 1) zeta^(j - 1) != 0$ and $a_(2j) = -B - 1 + (zeta - C) zeta^(j - 1) != 0$ ($1 <= j <= k$) exclude at most $2k$ values of $B in KK$; since $|KK| > 2k$, there exists $B in KK$ making all $2k$ slopes nonzero. By Lemma 4.1 and Lemma 1, rescaling $P_m$ by $I(C)^(-1)$ computes $x^(k(t - 1) + 1)$ in $L = 2k$ accesses. (At $k = 2$, $zeta = -1$ lies in every field of characteristic $!= 2$, recovering Vinciguerra's $L = 4$ construction for $x^(2t - 1)$.) #h(1fr) $qed$

*Corollary 4.2 (Eliminating Sporadic Primes for $k = 3, 4$ via Affine Rescaling).* _For every $t >= 3$, the monomial $x^(3t - 2)$ is computed in $L = 6$ accesses over *every* field $KK$ with $char(KK) = 0$ or $char(KK) > 3t - 2$, and $x^(4t - 3)$ is computed in $L = 8$ accesses over *every* field $KK$ with $char(KK) = 0$ or $char(KK) > 4t - 3$ — with no sporadic-prime exceptions and without requiring roots of unity._

*Proof.* Given any tuple $(u, s)$ with $E_p (U, V) equiv 0$ for $2 <= p <= k - 1$, replace $s_j$ by $tilde(s)_j := B + C s_j$ ($B in KK, C in KK^times$). Expanding around $B U$ gives $E_p^("new")(U, V) = sum_(i = 0)^p binom(p, i) (B U)^(p - i) E_i^("old")(C U, V)$. Because $E_i^("old") equiv 0$ for $0 <= i <= k - 1$, we retain $E_p^("new") equiv 0$ for $2 <= p <= k - 1$ and obtain $E_k^("new")(U, V) = E_k^("old")(C U, V)$ (independent of $B$).
- For $k = 3$ with $u = (0, 2, -2, 0), s = (3, 4, 5)$, Beta integration gives $I_3 (C) = ((2m)! \/ ((m!)^2 (3m + 1)!)) (-12(-1)^(m + 1) C^2 + 24 C)$, a degree-$2$ polynomial in $C$ whose leading coefficient has integer factor $12 = 2^2 dot 3$. For $t >= 3$ ($m >= 2$) and any prime $p > 3m + 1 >= 7$, we have $p >= 11 > max(3, 2 dot 3)$, so the leading coefficient is a unit mod $p$, there exists $C in FF_p^times$ with $I_3 (C) != 0$, and there exists $B in FF_p$ avoiding the at most $6$ forbidden slopes.
- For $k = 4$ with $u = (0, -4, -3, 1, 0), s = (2, -10, 10, 22)$, Beta integration gives $I_4 (C) = (1 \/ ((m!)^4 (4m + 1)!)) ((-1)^(m + 1) (30720 C^3 + 960 C)(3m)! m! + 11520 C^2 ((2m)!)^2)$, a degree-$3$ polynomial in $C$ whose leading coefficient has integer factor $30720 = 2^11 dot 3 dot 5$. For $t >= 3$ ($m >= 2$) and any prime $p > 4m + 1 >= 9$, we have $p >= 11 > max(5, 2 dot 4)$, so the leading coefficient is a unit mod $p$, there exists $C in FF_p^times$ avoiding the at most $3$ roots of $I_4 (C)$, and there exists $B in FF_p$ avoiding the at most $8$ forbidden slopes. (Thus sporadic primes such as $p = 47$ at $t = 3$ occur only for the unscaled tuple $B = 0, C = 1$.) #h(1fr) $qed$

*Remark 4.3 (Catalytic composition of Theorem 2).* Both $L = 6$ and $L = 8$ sit strictly inside the non-compositional window $4 < L < 16$ (where $2$-level nesting of $L = 4$ requires $L = 16$). Moreover, nesting Theorem 2(1) or Theorem 2(2) catalytically to $r$ levels (using $R_1$ as passive output and $R_2, dots, R_(t - 1)$ as catalytic tape) computes $x^((3t - 2)(3t - 5)^(r - 1))$ in $6^r$ accesses and $x^((4t - 3)(4t - 7)^(r - 1))$ in $8^r$ accesses for all $t >= 3$ (and similarly Theorem 2(3) nests to $(k(t - 1) + 1)(k(t - 2) + 1)^(r - 1)$ in $(2k)^r$ accesses).

= Exact minimal access complexity for two registers (Proof of Theorem 3)

*Proof of Theorem 3.* Let the two registers be the catalytic work register $R$ (initialized to $tau$) and the passive output register $R_0$ (initialized to $tau_0$).

*Part 1 (Lower bound: $deg(p) <= L - 1$ for $L >= 2$).* Because $R_0$ is passive and an instruction updating $R$ cannot read $R$, every register-only instruction on $R$ is a constant translation $R <- R + c$ ($c in KK$), and every input access on $R$ is an additive shift $R <- R + alpha x$ ($alpha in KK$). (If non-zero scalar rescalings $R <- lambda R$ were also permitted, restoration forces the product of scalings to be $1$ and absorbing cumulative scalings into subsequent polynomials and slopes reduces immediately to the same representation.) Let $L_1$ be the number of input accesses to $R$ and $L_0$ the number of input accesses to $R_0$, with $L_1 + L_0 = L$.

Across the $L_1 + 1$ intervals between input accesses to $R$, the work register holds $R + a_i x + c_i$ for cumulative slopes $a_0, a_1, dots, a_(L_1) in KK$ with $a_0 = 0$. Exact catalytic restoration of $R$ forces $a_(L_1) = 0 = a_0$. Let $S := {a_0, a_1, dots, a_(L_1)} subset.eq KK$ be the set of distinct cumulative work slopes (so $0 in S$). If $L_1 = 0$, then $S = {0}$ and every instruction on $R_0$ sees $R + c$; thus $Delta R_0 (R, x) = P_0 (R) + x G_0 (R)$ equals $p(x)$ independent of $R$, forcing $P_0$ and $G_0$ to be constants and $deg(p) <= 1 <= L - 1$.

Assume now $L_1 >= 1$. Since $a_0 = a_(L_1) = 0$, the $L_1 + 1$ intervals contain at most $|S| <= L_1$ distinct slopes. Absorbing constant translations $c_i$ into the univariate polynomials and merging all updates to $R_0$ occurring at the same slope $a in S$, the net output increment takes the form:
- *Additive input accesses* (where each input access to $R_0$ is $R_0 <- R_0 + beta x$):
  $ Delta R_0 (R, x) = b x + sum_(a in S) P_a (R + a x), quad P_a in KK[z], quad b in KK, $
  where $|S| <= L_1 <= L$. (If $|S| = 1$, then $S = {0}$, so $P_0 (R)$ is constant and $p(x) = b x + c$ has $deg(p) <= 1 <= L - 1$.)
- *General multiplicative output probes* (formal semantics, where each input access to $R_0$ is $R_0 <- R_0 + x dot g(R)$):
  $ Delta R_0 (R, x) = sum_(a in S) P_a (R + a x) + sum_(a in S_0) x dot G_a (R + a x), $
  where $S_0 subset.eq S$ is the set of slopes at which at least one output probe occurs, so $|S_0| <= L_0$ and $N := |S| + |S_0| <= L_1 + L_0 = L$.

*Case A: Formal polynomial semantics.* Consider the commuting constant-coefficient formal differential operators $D_a := partial_x - a partial_R$ on $KK[R, x]$. In *any* characteristic, the formal chain rule gives $D_a (P(R + a x)) = a P'(R + a x) - a P'(R + a x) = 0$ for every $P in KK[z]$, and $D_a (x dot G(R + a x)) = G(R + a x) + x dot D_a (G(R + a x)) = G(R + a x)$, whence $D_a^2 (x dot G(R + a x)) = 0$.
- For additive accesses with $|S| >= 2$, apply $calD := product_(a in S) D_a$ (order $|S| <= L$) to the formal identity $p(x) = b x + sum_(a in S) P_a (R + a x)$. Every summand $P_a (R + a x)$ is annihilated by its factor $D_a$, and $b x$ is annihilated because $|S| >= 2$ and $partial_x^2 (b x) = 0$. On the left-hand side, since $partial_R p(x) = 0$, each $D_a$ acts as $partial_x$, giving $p^((|S|))(x) = 0$.
- For general multiplicative output probes, set $e_a := 1 + ind[a in S_0] in {1, 2}$ and apply $calD := product_(a in S) D_a^(e_a)$ (order $N = |S| + |S_0| <= L$) to $p(x) = sum_(a in S) P_a (R + a x) + sum_(a in S_0) x dot G_a (R + a x)$. Every summand is annihilated, leaving $p^((N))(x) = 0$.

Let $d := deg(p)$ and write $p(x) = c_d x^d + dots$ with $c_d != 0$. If $d >= N$ (respectively $d >= |S|$), then the $N$-th formal derivative has leading term $d(d - 1) dots (d - N + 1) c_d x^(d - N)$. Because $char(KK) = 0$ or $d < char(KK)$, every factor $d, d - 1, dots, d - N + 1$ is nonzero in $KK$, contradicting $p^((N))(x) = 0$. Therefore $deg(p) <= N - 1 <= L - 1$ (and for $d >= 2$, $L >= d + 1$).

*Case B: Function semantics over a finite field $KK = FF_q$ ($d < char(FF_q)$).* Suppose an additive-access $2$-register program computes $p(x)$ as a function on $FF_q times FF_q$, so $b x + sum_(a in S) P_a (R + a x) = p(x)$ for all $(R, x) in FF_q^2$. For each $a in S$, reduce the univariate polynomial $P_a (z)$ modulo $z^q - z$ to a polynomial $tilde(P)_a (z)$ of degree at most $q - 1$ defining the exact same function on $FF_q$. Then $F(R, x) := b x + sum_(a in S) tilde(P)_a (R + a x)$ has degree at most $q - 1$ in $R$ and at most $q - 1$ in $x$, and $deg(p) = d < char(FF_q) <= q$ likewise has degree at most $q - 1$ in $x$ and $0$ in $R$. Since every function $FF_q^2 -> FF_q$ has a *unique* representative in $FF_q[R, x]$ of individual degree at most $q - 1$ in each variable, $F(R, x) = p(x)$ holds as a *formal polynomial identity* in $FF_q[R, x]$. Case A immediately yields $deg(p) <= |S| - 1 <= L - 1$.

*Part 2 (Matching upper bound for $|KK| >= L$).* Choose $L$ distinct elements $a_0, a_1, dots, a_(L - 1) in KK$ with $a_0 = 0$. Because the $L times L$ Vandermonde matrix $(a_j^i)_(0 <= i, j <= L - 1)$ is invertible over $KK$ (requiring only distinctness of $a_0, dots, a_(L - 1)$, with no characteristic restriction), for each $m in {0, 1, dots, L - 1}$ there exist weights $(w_(j, m))_(j = 0)^(L - 1) in KK^L$ satisfying $sum_(j = 0)^(L - 1) w_(j, m) a_j^i = delta_(i, m)$ for all $0 <= i <= L - 1$. By the binomial theorem,
$ sum_(j = 0)^(L - 1) w_(j, m) (R + a_j x)^m = sum_(i = 0)^m binom(m, i) R^(m - i) x^i (sum_(j = 0)^(L - 1) w_(j, m) a_j^i) = x^m $
identically in $KK[R, x]$. Given any polynomial $p(x) = sum_(m = 0)^(L - 1) c_m x^m in KK[x]$, define $P_j (z) := sum_(m = 0)^(L - 1) c_m w_(j, m) z^m$ for $0 <= j <= L - 1$ and execute the single $L$-access walk:
- At $j = 0$: $R_0 <- R_0 + P_0 (R)$.
- For $j = 1, dots, L - 1$: execute the input access $R <- R + (a_j - a_(j - 1)) x$, then $R_0 <- R_0 + P_j (R)$.
- Finally, execute the $L$-th input access $R <- R - a_(L - 1) x$ to restore $R$ to $tau$.

At termination, $R$ is restored to $tau$ and $Delta R_0 = sum_(j = 0)^(L - 1) P_j (R + a_j x) = sum_(m = 0)^(L - 1) c_m x^m = p(x)$ in $L$ accesses.

*Part 3 (Sharpness of hypotheses).* For $d = 1$, $R_0 <- R_0 + x$ computes $x$ in $L = 1 < d + 1$ access. Over any field of characteristic $p > 0$, the $2$-access program $R_0 <- R_0 - R^p$; $R <- R + x$; $R_0 <- R_0 + R^p$; $R <- R - x$ restores $R$ and computes $(R + x)^p - R^p = x^p$ in $L = 2$ accesses. #h(1fr) $qed$

= Computational verification and open problems

*Literal elementary-instruction verification.* The accompanying script `verify_catalytic_rp.py` executes every construction literally at the elementary-instruction level (explicitly applying the unitriangular maps $Psi$, the single input access $R_1 <- R_1 + a_m x$, and $Psi^(-1)$ over exact `fractions.Fraction` and $ZZ \/ p ZZ$ arithmetic):
- *Theorem 1:* Exact catalytic restoration and exact output for monomials $x^(k(t - 1) + 1)$ across $(t, k) in {(2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (5, 3)}$, and for the dense degree-$10$ polynomial $-13 + 3x + 5x^2 - 7x^3 + 2x^4 + 11x^5 - x^6 + 4x^7 + 9x^8 - 2x^9 + 6x^10$ on $t = 4$ registers with $L = 8$ accesses.
- *Theorem 2:* Exact catalytic restoration and exact Beta-integral output coefficients for $L = 6$ ($x^(3t - 2)$) and $L = 8$ ($x^(4t - 3)$) across $t = 2, 3, 4, 5, 6$ (including $x^16$ at $t = 6, L = 6$ and $x^21$ at $t = 6, L = 8$), confirming the sporadic prime factor $47$ for the unscaled tuple at $t = 3, L = 8$; exact finite-field execution of Theorem 2(3)'s root-of-unity $L = 2k$ family for $k = 3$ over $FF_19$ ($zeta = 7, t = 3 => x^7$) and $k = 4$ over $FF_17$ ($zeta = 4, t = 3 => x^9$); and exact execution of Corollary 4.2's affine-rescaled $k = 4$ tuple over $FF_47$ ($t = 3, B = 0, C = 2 => x^9$), eliminating the sporadic prime $p = 47$.
- *Theorem 3:* Exact Vandermonde walk for $t = 2$, $L = 2, dots, 6$ over $QQ$ and exhaustively over all $49$ pairs $(tau, x) in FF_7^2$, plus the sharp $2$-access $x^p$ program over $FF_3, FF_5, FF_7$.
- *Catalytic nesting:* Literal $2$-level nesting of Vinciguerra's $L = 4$ program for $t = 4$ registers and $L = 16$ accesses, verifying exact restoration of $(R_1, R_2, R_3)$ and exact output $x^35$.

*Open problems.* Two sharp questions remain open beyond our work:
1. *Lower bounds for arbitrary dense polynomials at $t >= 3$:* While catalytic nesting achieves $d = omega(t dot L)$ for pure monomials when $t >= 4$ and $L >= 16$, does computing a *generic* dense degree-$d$ polynomial $p(x) in KK[x]$ with $t >= 3$ registers require $t dot L = Omega(d)$ (or at least $L = Omega(d \/ t)$)?
2. *Rational $L = 2k$ monomial families without roots of unity:* While Theorem 2(3) solves $E_p (U, V) equiv 0$ ($2 <= p <= k - 1$) for every $k >= 2$ over any field containing a primitive $k$-th root of unity, does the 2D moment system admit *rational* solutions over $QQ$ yielding $x^(k(t - 1) + 1)$ in $L = 2k$ accesses for every $k >= 5$ (extending Vinciguerra's $k = 2$ and Theorem 2(1)–(2)'s $k = 3, 4$ over $QQ$ uniformly to all $t >= 2$)?

#heading(numbering: none)[References]

#set par(hanging-indent: 1.8em, first-line-indent: 0em)
#set text(size: 9.3pt)

\[1\] H. Buhrman, R. Cleve, M. Koucký, B. Loff, and F. Speelman. Computing with a full memory: catalytic space. In _Proceedings of the 46th Annual ACM Symposium on Theory of Computing (STOC 2014)_, pages 857–866, 2014.

\[2\] Y. Alekseev, Y. Filmus, I. Mertz, A. Smal, and M. Vinciguerra. Catalytic register programs beyond log-depth. In _Proceedings of the 50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)_, `arXiv:2504.17412`, 2025.

\[3\] M. Vinciguerra. An operator approach to register programs for catalytic computing. `arXiv:2609.18692`, September 2026.
