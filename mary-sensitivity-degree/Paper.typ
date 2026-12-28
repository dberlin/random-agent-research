#let author = "Daniel Berlin"
#let title = "Closing the m-ary Sensitivity-vs-Degree Gap via Hamming-Code Covering Lifts and Imbalanced m-ary Tribes"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.85in, y: 0.68in), numbering: "1")
#set text(size: 9.6pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.50em)
#show math.equation.where(block: true): set block(above: 0.62em, below: 0.62em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.2pt)
#show heading.where(level: 2): set text(size: 10.6pt)
#show heading.where(level: 3): set text(size: 10.0pt)

#let RR = $bb(R)$
#let FF = $bb(F)$
#let ZZ = $bb(Z)$
#let deg = $op("deg")$
#let degvar = $op("deg")_"var"$
#let Tr = $op("Tr")$
#let wt = $op("wt")$
#let qed = [~#h(1fr)$square.filled$]

#align(center)[
  #text(size: 13.4pt, weight: "bold", hyphenate: false)[
    Closing the $m$-ary Sensitivity-vs-Degree Gap via \
    Hamming-Code Covering Lifts and Imbalanced $m$-ary Tribes
  ]

  #v(0.35em)
  #author \
  28 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/mary-sensitivity-degree")[github.com/dberlin/random-agent-research/mary-sensitivity-degree]]
]

#v(0.45em)

*Abstract.* For finite sets $A, B subset RR$ with $|A| = m >= 2$, the sensitivity $s(f)$ of an $m$-ary function $f : A^n -> B$ is the maximum number of Hamming-graph neighbors of $x in A^n$ at which $f$ differs from $f(x)$, and $deg(f)$ is the minimum total degree of a real polynomial representing $f$ on $A^n$. Recently, Asensio, Filmus, García-Marco, and Knauer (_Journal of Graph Theory_, Vol. 112, no. 3, 2026, pp. 296–305; `arXiv:2505.08951v2`) proved the $m$-ary sensitivity lower bound $s(f) >= sqrt(deg(f)\/(m - 1))$ and constructed functions satisfying $s(F) <= sqrt((m - 1) deg(F))$, explicitly leaving open the multiplicative factor-$(m - 1)$ gap between these two bounds.

We close this gap from *both* sides, eliminating the dependence on the alphabet size $m$ completely and establishing $s(f) = Theta(sqrt(deg(f)))$ with universal absolute constants independent of $m$ and $n$. On the lower-bound side (Theorem 1), for *every* heterogeneous product domain $Omega = A_1 times dots.c times A_n$ ($A_i subset RR$, $m_i := |A_i| >= 2$) and every finite $B subset RR$, we prove
$ s(f) >= 1/2 sqrt(deg(f)) $
for all $f : Omega -> B$, with strict inequality $s(f) > 1/2 sqrt(deg(f))$ whenever $f$ is non-constant ($deg(f) >= 1$). More sharply, setting $m'_i := 2^(floor(log_2 m_i))$, every Boolean-valued $f : Omega -> {0, 1}$ satisfies the asymmetric product bound $s_0 (f) s_1 (f) >= sum_(i in S) m'_i\/2$ for every nonzero monomial of $f$ with variable support $S subset.eq [n]$; on uniform domains $A^n$, this strengthens $deg(f)\/(m - 1)$ to the variable-support degree $degvar(f_b)$, yields $s(f) > (1\/sqrt(2)) sqrt(deg(f))$ for every non-constant function when $m = 2^k$, and recovers Huang's exact inequality $s(f) >= sqrt(deg(f))$ when $m = 2$. Our proof combines a support-preserving power-of-two subgrid reduction, a *Hamming-code covering lift* from $K_(m'_1) space square space dots.c space square space K_(m'_D)$ to a Boolean hypercube whose dual Simplex code guarantees zero Fourier cancellation and exact weight $m'_i\/2$ per block, and the known asymmetric refinement $s_0 (G) s_1 (G) >= deg(G)$ of Huang's theorem (for which we include a short self-contained spectral proof). On the upper-bound side (Theorem 2), for every $m >= 2$, every finite $A, B subset RR$ with $|A| = m$ and $|B| >= 2$, every $ell >= 1$, and every $n >= ell^2 (m - 1)$, we construct an *Imbalanced $m$-ary Tribes* function $F_(m, ell) : A^n -> B$ achieving exact equality $deg(F_(m, ell)) = ell^2 (m - 1)^2$ and $s(F_(m, ell)) = ell(m - 1) = sqrt(deg(F_(m, ell)))$, shrinking the multiplicative gap from $m - 1$ to a universal constant strictly less than $2$ ($< sqrt(2)$ for $m = 2^k$, and $1$ for $m = 2$).

= Introduction and main results

The Sensitivity Conjecture of Nisan and Szegedy \[6\]—resolved in a celebrated two-page spectral proof by Huang \[3\]—asserts that every Boolean function $f : {0, 1}^n -> {0, 1}$ satisfies $s(f) >= sqrt(deg(f))$, where $s(f)$ is the sensitivity of $f$ and $deg(f)$ is the degree of its unique multilinear real polynomial representation. Together with the classical Boolean Tribes example showing $s(F) = sqrt(deg(F))$ for infinitely many degrees, this pinned down the worst-case Boolean sensitivity-vs-degree relationship with exact constant $1$.

Following Huang's breakthrough, Asensio, García-Marco, and Knauer \[2\] (`arXiv:2409.16141`) initiated the systematic study of sensitivity and polynomial degree for *$m$-ary functions* $f : A^n -> B$, where $A, B subset RR$ are finite sets with $|A| = m >= 2$. In this setting, the natural underlying graph is the Hamming graph $H(n, m) = K_m^(square n)$ on $A^n$, where two inputs are adjacent if they differ in exactly one coordinate, and $deg(f)$ is the minimum total degree of a real polynomial agreeing with $f$ on $A^n$. In a recent follow-up paper, Asensio, Filmus, García-Marco, and Knauer \[1\] (_Journal of Graph Theory_, Vol. 112, no. 3, 2026, pp. 296–305; `arXiv:2505.08951v2`) disproved the *Strong $m$-ary Sensitivity Conjecture* via imbalanced low-degree partitions of $H(n, m)$ and proved the weaker $m$-ary Sensitivity Conjecture:
- *Lower bound* (\[1, Theorem 1.2\]): For every $n >= 1$, finite $A, B subset RR$ with $|A| = m >= 2$, and $f : A^n -> B$,
  $ s(f) >= sqrt((deg(f)) / (m - 1)). $
- *Upper bound* (\[1, Proposition 4.3\]): For every $m >= 2$ and $s >= 1$ (with $n >= s^2$), there exists $F : A^n -> B$ with
  $ s(F) <= sqrt((m - 1) deg(F)). $

In Section 5 (_Questions and conjectures_) of \[1\], the authors explicitly highlighted the remaining gap between these two bounds:
#quote(block: true)[
  _"Concerning sensitivity of $m$-ary functions there remains a small gap between the lower bound of $sqrt(deg(f)\/(m - 1))$ from Theorem 1.2 and the upper bound of $sqrt((m - 1) deg(f))$ from Proposition 4.3."_
]
As the alphabet size $m$ grows, this multiplicative gap is $m - 1 -> infinity$: the lower bound decays as $1\/sqrt(m - 1) -> 0$ relative to $sqrt(deg(f))$, while the upper bound grows as $sqrt(m - 1) -> infinity$.

In this paper, we completely eliminate the $m$-dependence from *both* sides of the inequality. We show that the true worst-case relationship between sensitivity and polynomial degree on arbitrary finite product grids is $s(f) = Theta(sqrt(deg(f)))$ with universal absolute constants independent of $m$, $n$, and the geometry of $A_1, dots, A_n subset RR$.

== Main theorems

Throughout the paper, for an integer $m >= 2$ we denote by $m' := 2^(floor(log_2 m))$ the largest power of $2$ not exceeding $m$. For a Boolean-valued function $h : Omega -> {0, 1}$, we adopt the standard convention $s_b (h) := max_(x in h^(-1)(b)) s_x (h)$ with $max emptyset = 0$ (so $s_b (h) = 0$ whenever $h^(-1)(b) = emptyset$), and we write $degvar(h)$ for the *variable-support degree* of $h$—the maximum number of distinct variables appearing in a single nonzero monomial of the unique polynomial representation of $h$ (Section 2).

*Theorem 1 (Alphabet-Independent Sensitivity Lower Bound on Product Domains).*
_Let $n >= 1$, let $A_1, dots, A_n, B subset RR$ be finite sets with $m_i := |A_i| >= 2$ for each $i in [n]$, set $Omega := A_1 times dots.c times A_n$, and let $m'_i := 2^(floor(log_2 m_i))$._
1. _(Asymmetric sensitivity product for Boolean-valued functions)_ _If $f : Omega -> {0, 1}$, then for every monomial $product_(i=1)^n x_i^(mu_i)$ with nonzero coefficient in the unique polynomial representation of $f$ and variable support $S := {i in [n] : mu_i >= 1}$,_
   $ s_0 (f) dot s_1 (f) >= sum_(i in S) (m'_i) / 2. $
   _In particular, $s_0 (f) dot s_1 (f) >= 1/4 deg(f)$ for all $f : Omega -> {0, 1}$, with strict inequality $s_0 (f) dot s_1 (f) > 1/4 deg(f)$ whenever $f$ is non-constant ($deg(f) >= 1$)._
2. _(General finite codomain)_ _For every $f : Omega -> B$, there exists $b in B$ whose indicator $f_b (x) := [f(x) = b]$ satisfies $deg(f_b) >= deg(f)$, and for every nonzero monomial of $f_b$ with support $S subset.eq [n]$,_
   $ s(f) >= sqrt(sum_(i in S) (m'_i) / 2). $
   _In particular, for every $f : Omega -> B$,_
   $ s(f) >= 1/2 sqrt(deg(f)), $
   _with strict inequality $s(f) > 1/2 sqrt(deg(f))$ whenever $f$ is non-constant ($deg(f) >= 1$)._

Specializing Theorem 1 to uniform domains $Omega = A^n$ ($|A| = m >= 2$, $m' = 2^(floor(log_2 m))$) immediately yields a hierarchy of sharper bounds—strengthening $deg(f)\/(m - 1)$ to $degvar(f_b)$, improving the constant to $> 1\/sqrt(2)$ whenever $m$ is a power of $2$, and recovering Huang's exact theorem at $m = 2$.

*Corollary 1 (Uniform Alphabets, Powers of Two, and Exact Huang Recovery).*
_Let $n >= 1$, let $A, B subset RR$ be finite sets with $|A| = m >= 2$, and set $m' := 2^(floor(log_2 m))$. For every $f : A^n -> B$, there exists $b in B$ with $deg(f_b) >= deg(f)$ such that_
$ s(f) >= sqrt((m') / 2 dot degvar(f_b)) >= sqrt((m') / 2 ceil((deg(f)) / (m - 1))) >= sqrt((m') / (2(m - 1)) deg(f)) >= 1/2 sqrt(deg(f)), $
_with strict inequality $s(f) > 1/2 sqrt(deg(f))$ whenever $deg(f) >= 1$. If $B = {0, 1}$, then moreover_
$ s_0 (f) dot s_1 (f) >= (m') / 2 degvar(f) >= (m') / 2 ceil((deg(f)) / (m - 1)). $
_In particular:_
- _Whenever $m = 2^k$ is a power of $2$, every non-constant $f : A^n -> B$ satisfies $s(f) >= sqrt((m \/ (2(m - 1))) deg(f)) > (1\/sqrt(2)) sqrt(deg(f))$._
- _When $m = 2$, the bound simplifies to $s(f) >= sqrt(deg(f))$ (and $s_0 (f) s_1 (f) >= deg(f)$ for $B = {0, 1}$), recovering Huang's exact theorem \[3\] and its asymmetric refinement \[4, 5\]._

On the upper-bound side, we show that the $sqrt(m - 1)$ factor in \[1, Proposition 4.3\] can be removed entirely for *every* alphabet size $m >= 2$ and *every* choice of real sets $A, B subset RR$ ($|A| = m$, $|B| >= 2$).

*Theorem 2 (Exact Tight Upper Bound via Imbalanced $m$-ary Tribes).*
_Let $m >= 2$, let $A subset RR$ be any finite set of size $|A| = m$, and let $B subset RR$ be any finite set of size $|B| >= 2$. For every integer $ell >= 1$ and every $n >= ell^2 (m - 1)$, there exists a function $F_(m, ell) : A^n -> B$ such that_
$ deg(F_(m, ell)) = ell^2 (m - 1)^2 quad "and" quad s(F_(m, ell)) = ell(m - 1) = sqrt(deg(F_(m, ell))). $
_Moreover, when $B = {0, 1}$, both directional sensitivities attain this exact value: $s_0 (F_(m, ell)) = s_1 (F_(m, ell)) = ell(m - 1) = sqrt(deg(F_(m, ell)))$._

== Comparison with prior work

Table 1 summarizes how Theorems 1–2 and Corollary 1 compare against the prior state of the art from Asensio, Filmus, García-Marco, and Knauer \[1\]. Table 2 tabulates the explicit constant $c(m) := sqrt(2^(floor(log_2 m))\/(2(m - 1)))$ from Corollary 1 against the prior $1\/sqrt(m - 1)$ across representative alphabet sizes $m$.

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto),
  inset: 4.5pt,
  align: (left, left, left),
  stroke: 0.45pt + luma(160),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Quantity*], [*Asensio–Filmus–García-Marco–Knauer \[1\]*], [*This Work*],
  [Lower bound on $s(f)\/sqrt(deg(f))$ (all $m >= 2$)], [$1\/sqrt(m - 1) -> 0$ as $m -> infinity$], [$c(m) = sqrt(m'\/(2(m-1))) > 1\/2$ (universal)],
  [Lower bound when $m = 2^k$ (non-constant $f$)], [$1\/sqrt(m - 1)$], [$sqrt(m\/(2(m-1))) > 1\/sqrt(2)$ (exact $1$ at $m = 2$)],
  [Upper bound construction $s(F)\/sqrt(deg(F))$], [$sqrt(m - 1) -> infinity$ as $m -> infinity$], [*$1$* (exact $s(F) = sqrt(deg(F))$ for all $m >= 2$)],
  [Multiplicative gap between LB and UB], [$m - 1$ (unbounded in $m$)], [*$< 2$* for all $m >= 2$ ($< sqrt(2)$ for $m = 2^k$, $1$ at $m = 2$)],
  [Heterogeneous domains $A_1 times dots.c times A_n$], [Not covered], [$s(f) >= 1/2 sqrt(deg(f))$, $s_0 s_1 >= sum_(i in S) m'_i\/2$],
  [Variable-support refinement ($A^n$)], [Not covered], [$s(f) >= sqrt((m'\/2) degvar(f_b))$ (beats $sqrt(deg)$ on multilinear $f$)],
)
]
#v(0.2em)
#align(center)[#text(size: 8.4pt)[*Table 1.* Comparison of sensitivity-vs-degree bounds on $m$-ary Hamming graphs and general product domains.]]
]

#v(0.4em)

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto, auto, auto, auto, auto, auto, auto),
  inset: 4.2pt,
  align: (left, right, right, right, right, right, right, right, right, right),
  stroke: 0.45pt + luma(160),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Alphabet size $m$*], [*2*], [*3*], [*4*], [*5*], [*6*], [*7*], [*8*], [*15*], [*16*],
  [$m' = 2^(floor(log_2 m))$], [2], [2], [4], [4], [4], [4], [8], [8], [16],
  [Prior LB $1\/sqrt(m - 1)$], [1.0000], [0.7071], [0.5774], [0.5000], [0.4472], [0.4082], [0.3780], [0.2673], [0.2582],
  [*Our LB $c(m)$*], [*1.0000*], [*0.7071*], [*0.8165*], [*0.7071*], [*0.6325*], [*0.5774*], [*0.7559*], [*0.5345*], [*0.7303*],
  [Improvement factor], [$1.00 times$], [$1.00 times$], [$1.41 times$], [$1.41 times$], [$1.41 times$], [$1.41 times$], [$2.00 times$], [$2.00 times$], [$2.83 times$],
)
]
#v(0.2em)
#align(center)[#text(size: 8.4pt)[*Table 2.* Lower-bound constant $c(m) = sqrt(m'\/(2(m - 1)))$ versus prior $1\/sqrt(m - 1)$; for all $m >= 2$, $c(m) > 1\/2$ and $lim inf_(m -> infinity) c(m) = 1\/2$.]]
]

Notice also that Corollary 1 can beat $sqrt(deg(f))$ itself on low-individual-degree functions! For example, if $f : A^n -> {0, 1}$ is multilinear ($mu_i in {0, 1}$ for all $i$), then $degvar(f) = deg(f)$, and Corollary 1 gives $s(f) >= sqrt((m'\/2) deg(f))$, exceeding $sqrt(deg(f))$ by a factor of $sqrt(m'\/2) = Omega(sqrt(m))$.

== Proof overview

Why did the previous lower bound \[1, Theorem 1.2\] lose a factor of $sqrt(m - 1)$? Reducing an $m$-ary function to a Boolean subcube by restricting each active coordinate to a $2$-element subset preserves sensitivity ($s(g) <= s(f)$), but collapses each coordinate's degree contribution from $m - 1$ down to $1$, discarding all $m - 2$ remaining neighbors along every coordinate fiber.

Our proof of Theorem 1 retains $Omega(m)$ neighbors per active coordinate via a three-step pipeline:
1. *Support-preserving power-of-two subgrid reduction (Lemma 2):* Starting from any nonzero monomial $product_(i=1)^n x_i^(mu_i)$ of a Boolean-valued function $f : Omega -> {0, 1}$ with support $S = {i : mu_i >= 1}$ ($|S| = D$), we fix the variables outside $S$ to a point $c_(overline(S))$ where the coefficient polynomial $Q_(alpha^*)$ is nonzero (which exists because $c_mu != 0$ is literally its constant term), and inductively shrink each $A_r$ ($r in S$) to a subset $A'_r subset.eq A_r$ of power-of-two size $m'_r = 2^(floor(log_2 m_r)) >= 2$ containing two witnesses on which the univariate fiber polynomial is non-constant. This produces $g : product_(i in S) A'_i -> {0, 1}$ with $s_b (g) <= s_b (f)$ and a nonzero monomial involving *all* $D$ variables in $S$.
2. *Hamming-code covering lift (Lemma 3):* Identifying each $A'_i$ bijectively with $FF_2^(k_i)$ ($m'_i = 2^(k_i)$), we lift $g$ to a Boolean function $G : {0, 1}^(sum_(i=1)^D (m'_i - 1)) -> {0, 1}$ via the parity-check matrices $H_i in FF_2^(k_i times (m'_i - 1))$ of binary Hamming codes: $G(z^((1)), dots, z^((D))) := tilde(g)(H_1 z^((1)), dots, H_D z^((D)))$. Because the columns of $H_i$ are all $m'_i - 1$ nonzero vectors of $FF_2^(k_i)$, flipping a single bit of $z^((i))$ moves $H_i z^((i))$ bijectively over all $m'_i - 1$ neighbors in $K_(m'_i)$, giving *exact* sensitivity preservation $s_0 (G) = s_0 (g)$ and $s_1 (G) = s_1 (g)$. Simultaneously, because $H_i$ has full row rank, $H_i^T$ is injective, so lifting the Fourier expansion of $tilde(g)$ over $product_i FF_2^(k_i)$ produces *zero cancellation* between distinct characters; any full-support nonzero Fourier character $u^* = (u_1^*, dots, u_D^*)$ (guaranteed to exist by the full-support monomial of $g$) lifts to a Boolean character $(H_1^T u_1^*, dots, H_D^T u_D^*)$ whose $i$-th block is a nonzero codeword of the dual *Simplex code*, which has exact Hamming weight $2^(k_i - 1) = m'_i\/2$. Hence $deg(G) >= sum_(i=1)^D m'_i\/2$.
3. *Asymmetric Huang sensitivity theorem (Lemma 1):* Applying the known asymmetric refinement $s_0 (G) s_1 (G) >= deg(G)$ of Huang's theorem \[3, 4, 5\] yields $s_0 (f) s_1 (f) >= s_0 (G) s_1 (G) >= sum_(i in S) m'_i\/2$.

For the upper bound (Theorem 2), the standard Boolean Tribes function with $k = ell$ blocks of size $ell$ becomes severely unbalanced over an $m$-ary alphabet: a $0$-input has sensitivity at most $k = ell$ (only one value $a_0$ can complete a block), whereas a $1$-input with a unique all-$a_0$ block has sensitivity $ell(m - 1)$ (every coordinate in that block can be changed to any of $m - 1$ alternatives). Taking $k := ell(m - 1)$ disjoint blocks of size $ell$ equalizes the two sensitivities at $s_0 = s_1 = ell(m - 1)$ while achieving full individual degree $m - 1$ in all $k ell = ell^2(m - 1)$ variables, giving $deg(F_(m, ell)) = ell^2(m - 1)^2$ and $s(F_(m, ell)) = sqrt(deg(F_(m, ell)))$ with exact equality.

= Preliminaries and notation

Let $n >= 1$ be an integer, and let $[n] := {1, dots, n}$. Let $A_1, dots, A_n subset RR$ and $B subset RR$ be finite subsets with $m_i := |A_i| >= 2$ for every $i in [n]$, and set the product grid $Omega := A_1 times dots.c times A_n$.

== Unique polynomial representation and variable-support degree

By multivariate Lagrange interpolation on the finite grid $Omega$, every function $f : Omega -> RR$ admits a *unique* real polynomial representation
$ f(x_1, dots, x_n) = sum_(mu in product_(i=1)^n {0, dots, m_i - 1}) c_mu (f) product_(i=1)^n x_i^(mu_i) $
whose individual degree in each variable $x_i$ is at most $m_i - 1$. Moreover, because reducing any polynomial modulo the vanishing ideal $chevron.l product_(a in A_i) (x_i - a) : i in [n] chevron.r$ never increases total degree, this unique canonical polynomial achieves the minimum total degree among all real polynomials agreeing with $f$ on $Omega$.

*Definition 1 (Degree and variable-support degree).*
For any function $h : Omega -> RR$ with canonical coefficients $c_mu (h)$:
1. The *(real polynomial) degree* of $h$ is
   $ deg(h) := max{ sum_(i=1)^n mu_i : c_mu (h) != 0 }, $
   with the convention $deg(0) = 0$ (so $deg(h) = 0$ if and only if $h$ is constant on $Omega$).
2. The *variable-support degree* of $h$ is
   $ degvar(h) := max{ |{ i in [n] : mu_i >= 1 }| : c_mu (h) != 0 }, $
   with the convention $degvar(0) = 0$.

When $Omega = A^n$ is uniform ($|A| = m >= 2$), every nonzero monomial $product_(i=1)^n x_i^(mu_i)$ has $mu_i <= m - 1$ for all $i$, so $sum_(i=1)^n mu_i <= (m - 1) |{i in [n] : mu_i >= 1}|$; taking the maximum over nonzero monomials yields
$ degvar(h) >= ceil((deg(h)) / (m - 1)). $
For Boolean domains $Omega = {0, 1}^n$, every nonzero exponent is $mu_i = 1$, so $degvar(h) = deg(h)$ identically.

*Remark 1 (Distinction between $degvar(h)$ and the number of influential variables).*
It is crucial that $degvar(h)$ measures the maximum support size of a *single* nonzero monomial of $h$, and *not* the total number of influential variables (variables on which $h$ depends). Indeed, replacing $degvar(h)$ by the number of influential variables would make Corollary 1 false even for Boolean functions ($m = 2$): the Boolean address function $"ADDR"_6 : {0, 1}^(6 + 2^6) -> {0, 1}$ on $6$ address bits and $64$ data bits depends on all $70$ input variables, yet has $deg("ADDR"_6) = degvar("ADDR"_6) = 7$ and $s_0 ("ADDR"_6) = s_1 ("ADDR"_6) = s("ADDR"_6) = 7$, so $s_0 dot s_1 = 49 < 70$ while $s_0 dot s_1 = 49 >= 7 = degvar("ADDR"_6)$.

== Sensitivity on Hamming product graphs

Equip $Omega = A_1 times dots.c times A_n$ with the Hamming distance $d_H (x, y) := |{i in [n] : x_i != y_i}|$, turning $Omega$ into the Cartesian product of complete graphs $K_(m_1) space square space dots.c space square space K_(m_n)$ (the Hamming graph $H(n, m)$ when $m_1 = dots.c = m_n = m$).

*Definition 2 (Hamming-graph sensitivity).*
For any function $f : Omega -> B$:
1. The *local sensitivity* of $f$ at $x in Omega$ is
   $ s_x (f) := |{ y in Omega : d_H (x, y) = 1 " and " f(y) != f(x) }|. $
2. The *(global) sensitivity* of $f$ is $s(f) := max_(x in Omega) s_x (f)$.
3. When $B = {0, 1}$, the *$0$-sensitivity* and *$1$-sensitivity* of $f$ are
   $ s_0 (f) := max_(x in f^(-1)(0)) s_x (f), wide s_1 (f) := max_(x in f^(-1)(1)) s_x (f), $
   with the explicit convention $s_b (f) := 0$ whenever $f^(-1)(b) = emptyset$ (i.e., $max emptyset = 0$). In particular, $s(f) = max{ s_0 (f), s_1 (f) }$ for all $f : Omega -> {0, 1}$, and if $f$ is constant then $s_0 (f) = s_1 (f) = s(f) = 0$.

Observe that restricting $f : Omega -> B$ to any subgrid $Omega' = A'_1 times dots.c times A'_n subset.eq Omega$ (fixing some coordinates and shrinking others) can only remove Hamming neighbors of each $x in Omega'$, so $s_x (f|_(Omega')) <= s_x (f)$ for all $x in Omega'$. Consequently, $s(f|_(Omega')) <= s(f)$, and for Boolean-valued $f$, $s_b (f|_(Omega')) <= s_b (f)$ for each $b in {0, 1}$.

== Power-of-two rounding and binary Hamming/Simplex codes

For every integer $m >= 2$, let $m' := 2^(floor(log_2 m))$. Because $2^(floor(log_2 m) + 1) >= m + 1$, we have $m' >= (m + 1)\/2 > (m - 1)\/2$, and therefore
$ (m') / (2(m - 1)) >= (m + 1) / (4(m - 1)) > 1/4. $
When $m = 2^k$ is a power of $2$, $m' = m$, so $m'\/(2(m - 1)) = m\/(2(m - 1)) > 1\/2$ (and equals $1$ at $m = 2$).

For any integer $k >= 1$, let $N := 2^k - 1$. The *binary Hamming code* of length $N$ and dimension $N - k$ has parity-check matrix $H in FF_2^(k times N)$ whose columns $h_1, dots, h_N$ are all $2^k - 1$ distinct nonzero vectors of $FF_2^k$ \[8\]. Since $H$ contains the $k$ standard basis vectors among its columns, $H$ has full row rank $k$, so the linear map $z |-> H z$ from $FF_2^N$ to $FF_2^k$ is surjective and its transpose $u |-> H^T u$ from $FF_2^k$ to $FF_2^N$ is injective. The image ${ H^T u : u in FF_2^k }$ is the binary *Simplex code* of length $2^k - 1$ and dimension $k$; every nonzero codeword $H^T u$ ($u in FF_2^k without {0}$) has constant Hamming weight exactly $2^(k - 1)$ \[8\].

= Asymmetric Huang sensitivity theorem

Our lower bound ultimately reduces to the following asymmetric refinement of Huang's Sensitivity Theorem \[3\] for Boolean functions. This inequality is a *known* result due to Laplante, Naserasr, and Sunny \[4\] (MFCS 2020; see also the journal version by Laplante, Naserasr, Sunny, and Wang \[5\]). For completeness and to make the manuscript entirely self-contained, we include a short spectral proof obtained by combining Huang's signed adjacency matrix \[3\] with a two-sided $ell_infinity$ eigenvector estimate on the induced bipartite graph.

*Lemma 1 (Asymmetric Huang Sensitivity Theorem \[3, 4, 5\]).*
_For every Boolean function $G : {0, 1}^N -> {0, 1}$,_
$ s_0 (G) dot s_1 (G) >= deg(G). $

*Proof.*
If $deg(G) = 0$, the inequality $0 >= 0$ holds trivially. Assume $d := deg(G) >= 1$, and choose a monomial $product_(i in T) x_i$ of size $|T| = d$ with nonzero coefficient in the unique multilinear polynomial representation of $G$. Writing
$ G(x_T, x_(overline(T))) = sum_(alpha subset.eq T) Q_alpha (x_(overline(T))) product_(i in alpha) x_i, $
the polynomial $Q_T (x_(overline(T)))$ is not identically zero on ${0, 1}^(N - d)$ (if $T = [N]$, $Q_T$ is simply the nonzero scalar coefficient of $product_(i=1)^N x_i$). Pick $c in {0, 1}^(N - d)$ with $Q_T (c) != 0$, and define $G' : {0, 1}^d -> {0, 1}$ by $G'(x_T) := G(x_T, c)$. Then $deg(G') = d$, $s_0 (G') <= s_0 (G)$, and $s_1 (G') <= s_1 (G)$.

Since $G'$ has full multilinear degree $d$, its top Fourier coefficient is nonzero: $sum_(x in {0, 1}^d) (-1)^(|x|) G'(x) != 0$, where $|x| := sum_(i=1)^d x_i$. Define the subset
$ U := { x in {0, 1}^d : (-1)^(G'(x) + |x|) = +1 }. $
Then
$ 2|U| - 2^d = sum_(x in {0, 1}^d) (-1)^(G'(x) + |x|) = sum_(x in {0, 1}^d) (-1)^(|x|) (1 - 2 G'(x)) = -2 sum_(x in {0, 1}^d) (-1)^(|x|) G'(x) != 0, $
using $sum_(x in {0, 1}^d) (-1)^(|x|) = 0$ (as $d >= 1$). Hence $|U| != 2^(d - 1)$. Replacing $G'$ by $1 - G'$ if necessary—which swaps $s_0 (G')$ and $s_1 (G')$, leaves $s_0 (G') s_1 (G')$ unchanged, and replaces $U$ by ${0, 1}^d without U$—we may assume $|U| > 2^(d - 1)$.

Let $A_d in {-1, 0, 1}^(2^d times 2^d)$ be Huang's symmetric signing of the adjacency matrix of the $d$-dimensional hypercube $Q_d$ \[3\], defined recursively by
$ A_1 = mat(0, 1; 1, 0), wide A_r = mat(A_(r-1), I; I, -A_(r-1)) quad (r >= 2). $
Then $A_d$ is real symmetric, $A_d^2 = d I_(2^d)$, and $Tr(A_d) = 0$, so the eigenvalues of $A_d$ are $+sqrt(d)$ and $-sqrt(d)$, each with multiplicity $2^(d - 1)$. Because $|U| >= 2^(d - 1) + 1$, Cauchy's Interlacing Theorem implies that the principal submatrix $A_U$ of $A_d$ indexed by $U$ has maximum eigenvalue $lambda := lambda_max (A_U) >= sqrt(d) > 0$.

Now consider any two vertices $x, y in U$ that are adjacent in $Q_d$ (so $d_H (x, y) = 1$ and $|x| equiv.not |y| space (mod 2)$). Since $(-1)^(G'(x) + |x|) = +1 = (-1)^(G'(y) + |y|)$, we must have $G'(x) != G'(y)$. Partition $U = U_0 union.sq U_1$ where $U_b := U inter (G')^(-1)(b)$. Then every nonzero entry $(A_U)_(x y)$ connects a vertex in $U_0$ to a vertex in $U_1$, and every such edge is a sensitive edge of $G'$.

Let $v = (v_0, v_1) in RR^(U_0) plus.o RR^(U_1)$ be a nonzero eigenvector of $A_U$ with eigenvalue $lambda$. For every $x in U_0$,
$ lambda |v_x| = abs(sum_(y in U_1 : y tilde x) (A_U)_(x y) v_y) <= sum_(y in U_1 : y tilde x) |v_y| <= s_x (G') ||v_1||_infinity <= s_0 (G') ||v_1||_infinity. $
Taking the maximum over $x in U_0$ gives $lambda ||v_0||_infinity <= s_0 (G') ||v_1||_infinity$. Symmetrically, taking the maximum over $y in U_1$ gives $lambda ||v_1||_infinity <= s_1 (G') ||v_0||_infinity$. Since $v != 0$ and $lambda >= sqrt(d) > 0$, we must have $||v_0||_infinity > 0$ and $||v_1||_infinity > 0$: indeed, if $||v_1||_infinity = 0$, then $lambda ||v_0||_infinity <= s_0 (G') ||v_1||_infinity = 0$ implies $v_0 = 0$, contradicting $v != 0$ (and symmetrically if $||v_0||_infinity = 0$). Multiplying the two inequalities and dividing by $||v_0||_infinity ||v_1||_infinity > 0$ yields
$ d <= lambda^2 <= s_0 (G') dot s_1 (G') <= s_0 (G) dot s_1 (G). #qed $

= Power-of-two subgrid reduction and Hamming-code covering lift

We now prove the two main structural lemmas and deduce Theorem 1 and Corollary 1.

== Support-preserving power-of-two subgrid reduction

*Lemma 2 (Power-of-Two Subgrid Reduction Preserving Full Variable Support).*
_Let $f : A_1 times dots.c times A_n -> {0, 1}$ with $|A_i| = m_i >= 2$ for all $i in [n]$, and let $product_(i=1)^n x_i^(mu_i)$ be any monomial with nonzero coefficient $c_mu != 0$ in the unique polynomial representation of $f$. Let $S := {i in [n] : mu_i >= 1}$ and $D := |S|$. Then there exist constants $c_j in A_j$ ($j in.not S$) and subsets $A'_i subset.eq A_i$ of size $|A'_i| = m'_i := 2^(floor(log_2 m_i))$ ($i in S$) such that the restricted function $g : product_(i in S) A'_i -> {0, 1}$ defined by $g(x_S) := f(x_S, c_(overline(S)))$ satisfies $s_0 (g) <= s_0 (f)$, $s_1 (g) <= s_1 (f)$, and has a nonzero monomial $product_(i in S) x_i^(gamma_i)$ with $gamma_i >= 1$ for all $i in S$._

*Proof.*
If $D = 0$, then $S = emptyset$ and the claim is vacuous. Assume $D >= 1$, and relabel coordinates so that $S = {1, dots, D}$ and $overline(S) = {D + 1, dots, n}$.

First, we fix the coordinates outside $S$. If $S = [n]$ (so $D = n$ and $overline(S) = emptyset$), no coordinates need to be fixed and we simply set $g_0 := f$, which already has the nonzero monomial $product_(i=1)^D x_i^(mu_i)$ with $mu_i >= 1$ for all $i in [D]$. Otherwise ($D < n$), group the unique polynomial representation of $f$ as
$ f(x_1, dots, x_n) = sum_(alpha in product_(i=1)^D {0, dots, m_i - 1}) Q_alpha (x_(D+1), dots, x_n) product_(i=1)^D x_i^(alpha_i), $
where each $Q_alpha$ is a polynomial of individual degree at most $m_j - 1$ in each $x_j$ ($j > D$). Let $alpha^* := (mu_1, dots, mu_D)$, so $alpha_i^* >= 1$ for every $i in [D]$. Because $mu_j = 0$ for all $j in.not S$, the nonzero coefficient $c_mu != 0$ is literally the constant term of $Q_(alpha^*) (x_(overline(S)))$. By uniqueness of polynomial representations on $product_(j=D+1)^n A_j$, $Q_(alpha^*)$ is not identically zero on $product_(j=D+1)^n A_j$; hence there exists $c_(overline(S)) = (c_(D+1), dots, c_n) in product_(j=D+1)^n A_j$ such that $Q_(alpha^*) (c_(overline(S))) != 0$. Setting $g_0 (x_1, dots, x_D) := f(x_1, dots, x_D, c_(overline(S)))$, the unique polynomial representation of $g_0$ on $A_1 times dots.c times A_D$ has nonzero coefficient $Q_(alpha^*) (c_(overline(S))) != 0$ on $product_(i=1)^D x_i^(alpha_i^*)$.

Next, we inductively shrink each $A_r$ ($r = 1, dots, D$) to a subset $A'_r subset.eq A_r$ of size $m'_r$. Suppose for some $r in [D]$ we have already chosen subsets $A'_1 subset.eq A_1, dots, A'_(r-1) subset.eq A_(r-1)$ of sizes $m'_1, dots, m'_(r-1)$ such that the restricted function
$ g_(r-1) : A'_1 times dots.c times A'_(r-1) times A_r times dots.c times A_D -> {0, 1} $
has a nonzero monomial $product_(i=1)^D x_i^(gamma_i)$ with $gamma_i >= 1$ for all $i in [D]$. Write the unique polynomial representation of $g_(r-1)$ by factoring out the $r$-th variable:
$ g_(r-1) (x_1, dots, x_D) = sum_beta x_(-r)^beta space P_beta (x_r), $
where $beta$ ranges over $product_(i < r) {0, dots, m'_i - 1} times product_(i > r) {0, dots, m_i - 1}$, $x_(-r)^beta := product_(i != r) x_i^(beta_i)$, and each $P_beta (x_r)$ has degree at most $m_r - 1$. Let $beta^* := (gamma_i)_(i != r)$, so every entry of $beta^*$ is at least $1$. Since the coefficient of $x_r^(gamma_r)$ ($gamma_r >= 1$) in $P_(beta^*) (x_r)$ is nonzero, the polynomial $P_(beta^*)$ is not constant on $A_r$. Therefore there exist two distinct elements $a_r, b_r in A_r$ such that $P_(beta^*) (a_r) != P_(beta^*) (b_r)$.

Because $m_r >= 2$, we have $2 <= m'_r <= m_r$, so we may choose any subset $A'_r subset.eq A_r$ of size $|A'_r| = m'_r$ containing ${a_r, b_r}$. Let $g_r$ be the restriction of $g_(r-1)$ to $x_r in A'_r$. Since the monomials $x_(-r)^beta$ form a linear basis for all real-valued functions on $product_(i < r) A'_i times product_(i > r) A_i$, the unique polynomial representation of $g_r$ is obtained by replacing each univariate polynomial $P_beta (x_r)$ with its unique interpolating polynomial $tilde(P)_beta (x_r)$ of degree at most $m'_r - 1$ on $A'_r$. Because $a_r, b_r in A'_r$, we have
$ tilde(P)_(beta^*) (a_r) = P_(beta^*) (a_r) != P_(beta^*) (b_r) = tilde(P)_(beta^*) (b_r), $
so $tilde(P)_(beta^*) (x_r)$ is non-constant on $A'_r$. Consequently, $tilde(P)_(beta^*) (x_r)$ has a nonzero coefficient on $x_r^(gamma'_r)$ for some $gamma'_r in {1, dots, m'_r - 1}$, which means $g_r$ has the nonzero monomial $x_(-r)^(beta^*) x_r^(gamma'_r)$ involving all $D$ variables.

Setting $g := g_D$ completes the induction. Since $g$ is obtained from $f$ by restricting to a subgrid, $s_0 (g) <= s_0 (f)$ and $s_1 (g) <= s_1 (f)$. #qed

== Hamming-code covering lift

*Lemma 3 (Hamming-Code Covering Lift).*
_Let $D >= 1$ and $k_1, dots, k_D >= 1$ be integers, and set $m'_i := 2^(k_i)$ and $N_i := m'_i - 1$ for each $i in [D]$. Let $g : product_(i=1)^D A'_i -> {0, 1}$ where $|A'_i| = m'_i$, and assume the unique polynomial representation of $g$ contains a nonzero monomial $product_(i=1)^D x_i^(gamma_i)$ with $gamma_i >= 1$ for all $i in [D]$. Then there exists a Boolean function $G : {0, 1}^(sum_(i=1)^D N_i) -> {0, 1}$ such that:_
1. $s_0 (G) = s_0 (g)$ _and_ $s_1 (G) = s_1 (g)$ _(hence $s(G) = s(g)$); and_
2. $deg(G) >= sum_(i=1)^D (m'_i) / 2.$

*Proof.*
For each $i in [D]$, fix an arbitrary bijection $tau_i : FF_2^(k_i) -> A'_i$, and transport $g$ to the elementary abelian $2$-group $Gamma := product_(i=1)^D FF_2^(k_i)$ via
$ tilde(g)(y_1, dots, y_D) := g(tau_1 (y_1), dots, tau_D (y_D)). $
Because $tau_1 times dots.c times tau_D$ is a coordinatewise bijection, it is a graph isomorphism from $K_(m'_1) space square space dots.c space square space K_(m'_D)$ on $Gamma$ to $K_(m'_1) space square space dots.c space square space K_(m'_D)$ on $product_(i=1)^D A'_i$, so $s_0 (tilde(g)) = s_0 (g)$ and $s_1 (tilde(g)) = s_1 (g)$.

Expand $tilde(g)$ in the Fourier basis of $Gamma = product_(i=1)^D FF_2^(k_i)$:
$ tilde(g)(y_1, dots, y_D) = sum_(u = (u_1, dots, u_D) in Gamma) hat(tilde(g))(u) product_(i=1)^D (-1)^(chevron.l u_i, y_i chevron.r), $
where $chevron.l u_i, y_i chevron.r = sum_(t=1)^(k_i) (u_i)_t (y_i)_t in FF_2$ is the standard inner product on $FF_2^(k_i)$.

*Claim.* _There exists $u^* = (u_1^*, dots, u_D^*) in Gamma$ with $u_i^* != 0$ for all $i in [D]$ such that $hat(tilde(g))(u^*) != 0$._

_Proof of Claim._ Suppose for contradiction that every $u in Gamma$ with $hat(tilde(g))(u) != 0$ satisfies $u_j = 0$ for at least one index $j in [D]$. For any such $u$, the transported character
$ h_u (x_1, dots, x_D) := product_(i=1)^D (-1)^(chevron.l u_i, tau_i^(-1)(x_i) chevron.r) $
does not depend on the coordinate $x_j$; therefore, its unique polynomial representation on $product_(i=1)^D A'_i$ has degree $0$ in $x_j$ (every monomial of $h_u$ has exponent $0$ on $x_j$). Summing over all $u in Gamma$, the unique polynomial representation of $g = sum_u hat(tilde(g))(u) h_u$ would have coefficient $0$ on every monomial $product_(i=1)^D x_i^(gamma_i)$ with all $gamma_i >= 1$, contradicting the hypothesis on $g$. This proves the Claim.

Now, for each $i in [D]$, let $H_i in FF_2^(k_i times N_i)$ be the parity-check matrix of the binary Hamming code of length $N_i = 2^(k_i) - 1 = m'_i - 1$, whose columns $h_(i, 1), dots, h_(i, N_i)$ are all $2^(k_i) - 1$ distinct nonzero vectors of $FF_2^(k_i)$. Define the $FF_2$-linear covering map $phi_i : FF_2^(N_i) -> FF_2^(k_i)$ by $phi_i (z^((i))) := H_i z^((i))$, and define the lifted Boolean function $G : product_(i=1)^D {0, 1}^(N_i) -> {0, 1}$ by
$ G(z^((1)), dots, z^((D))) := tilde(g)(phi_1 (z^((1))), dots, phi_D (z^((D)))). $
We verify both properties:

1. *Exact sensitivity preservation:* Fix any $z = (z^((1)), dots, z^((D))) in product_(i=1)^D {0, 1}^(N_i)$ and set $y := (phi_1 (z^((1))), dots, phi_D (z^((D)))) in Gamma$. For each block $i in [D]$ and each bit position $r in [N_i]$, flipping bit $r$ of $z^((i))$ replaces $y_i = H_i z^((i))$ by $y_i plus.o h_(i, r)$ while leaving all other blocks $y_(i')$ ($i' != i$) unchanged. As $r$ ranges over $[N_i]$, the column $h_(i, r)$ ranges bijectively over $FF_2^(k_i) without {0}$, so $y_i plus.o h_(i, r)$ ranges bijectively over $FF_2^(k_i) without {y_i}$. Therefore, the map $phi_1 times dots.c times phi_D$ restricts to a bijection between the hypercube neighborhood of $z$ in $Q_(sum N_i)$ and the Hamming-graph neighborhood of $y$ in $K_(m'_1) space square space dots.c space square space K_(m'_D)$, preserving function values on every neighbor. Hence $s_z (G) = s_y (tilde(g))$. Because each $H_i$ has full row rank $k_i$, each $phi_i$ is surjective, so $phi_1 times dots.c times phi_D$ is surjective onto $Gamma$. It follows that $s_0 (G) = s_0 (tilde(g)) = s_0 (g)$ and $s_1 (G) = s_1 (tilde(g)) = s_1 (g)$.

2. *Degree lower bound via the Simplex code:* Substituting $y_i = H_i z^((i))$ into the Fourier expansion of $tilde(g)$ and using $chevron.l u_i, H_i z^((i)) chevron.r = chevron.l H_i^T u_i, z^((i)) chevron.r$ yields
   $ G(z^((1)), dots, z^((D))) = sum_(u = (u_1, dots, u_D) in Gamma) hat(tilde(g))(u) product_(i=1)^D (-1)^(chevron.l H_i^T u_i, z^((i)) chevron.r). $
   Because each $H_i$ has full row rank $k_i$, the dual encoding map $u_i |-> H_i^T u_i$ is injective from $FF_2^(k_i)$ into $FF_2^(N_i)$. Consequently, the Boolean Fourier characters $product_(i=1)^D (-1)^(chevron.l H_i^T u_i, z^((i)) chevron.r)$ are *pairwise distinct* as $u$ ranges over $Gamma$. Hence the expression above is the *unique* Boolean Fourier expansion of $G$, with zero cancellation between distinct terms $u in Gamma$. In particular, the Fourier coefficient of $G$ at the character $w^* := (H_1^T u_1^*, dots, H_D^T u_D^*)$ is $hat(tilde(g))(u^*) != 0$.

   For each $i in [D]$, since $u_i^* in FF_2^(k_i) without {0}$, the hyperplane ${v in FF_2^(k_i) : chevron.l u_i^*, v chevron.r = 0}$ has size $2^(k_i - 1)$ and contains $0$, so its complement ${v in FF_2^(k_i) : chevron.l u_i^*, v chevron.r = 1}$ consists of exactly $2^(k_i - 1) = m'_i\/2$ nonzero vectors of $FF_2^(k_i)$. Equivalently, the nonzero Simplex codeword $H_i^T u_i^* in FF_2^(N_i)$ has Hamming weight
   $ wt(H_i^T u_i^*) = 2^(k_i - 1) = (m'_i) / 2. $
   Summing over $i = 1, dots, D$, the character $w^*$ has total Hamming weight $wt(w^*) = sum_(i=1)^D m'_i\/2$. Since the real multilinear degree of a Boolean function equals the maximum Hamming weight of a nonzero Fourier coefficient (via the invertible affine substitution $z_r |-> (1 - (-1)^(z_r))\/2$), we conclude that
   $ deg(G) >= wt(w^*) = sum_(i=1)^D (m'_i) / 2. #qed $

== Proof of Theorem 1 and Corollary 1

*Proof of Theorem 1.*
We prove Part 1 first. Let $f : Omega -> {0, 1}$, and let $product_(i=1)^n x_i^(mu_i)$ be any nonzero monomial of $f$ with support $S = {i in [n] : mu_i >= 1}$. If $S = emptyset$, the right-hand side is $0$ and $s_0 (f) s_1 (f) >= 0$ holds trivially. Assume $S != emptyset$ (so $D = |S| >= 1$). By Lemma 2, restricting $f$ to $c_(overline(S))$ on $overline(S)$ and power-of-two subsets $A'_i subset.eq A_i$ ($|A'_i| = m'_i$) on $S$ yields $g : product_(i in S) A'_i -> {0, 1}$ with $s_0 (g) <= s_0 (f)$, $s_1 (g) <= s_1 (f)$, and a nonzero monomial involving all variables in $S$. By Lemma 3, the Hamming-code covering lift $G$ of $g$ satisfies $s_0 (G) = s_0 (g) <= s_0 (f)$, $s_1 (G) = s_1 (g) <= s_1 (f)$, and $deg(G) >= sum_(i in S) m'_i\/2$. Applying Lemma 1 to $G$ gives
$ s_0 (f) dot s_1 (f) >= s_0 (G) dot s_1 (G) >= deg(G) >= sum_(i in S) (m'_i) / 2. $
Now choose $mu$ to be a maximum-degree nonzero monomial of $f$, so $sum_(i in S) mu_i = deg(f)$ and $1 <= mu_i <= m_i - 1$ for every $i in S$. Since $m'_i >= (m_i + 1)\/2 > (m_i - 1)\/2$ for every integer $m_i >= 2$, each index $i in S$ satisfies
$ (m'_i) / 2 > (m_i - 1) / 4 >= (mu_i) / 4. $
Summing over $i in S$ yields $s_0 (f) s_1 (f) >= sum_(i in S) m'_i\/2 >= (1\/4) deg(f)$, with strict inequality $s_0 (f) s_1 (f) > (1\/4) deg(f)$ whenever $S != emptyset$ (i.e., $deg(f) >= 1$). This establishes Part 1.

For Part 2, let $f : Omega -> B$ be arbitrary. Decompose $f$ into its Boolean value indicators $f_b (x) := [f(x) = b] in {0, 1}$ ($b in B$):
$ f(x) = sum_(b in B) b dot f_b (x). $
Since total polynomial degree satisfies $deg(f) <= max_(b in B) deg(f_b)$, there exists $b in B$ with $deg(f_b) >= deg(f)$. Moreover, for every $x, y in Omega$, $f_b (x) != f_b (y)$ implies $f(x) != f(y)$, so $s_x (f_b) <= s_x (f)$ for all $x in Omega$, and thus
$ s(f) >= s(f_b) = max{ s_0 (f_b), s_1 (f_b) } >= sqrt(s_0 (f_b) dot s_1 (f_b)). $
Applying Part 1 to $f_b$ gives $s(f) >= sqrt(sum_(i in S) m'_i\/2)$ for every nonzero monomial of $f_b$ with support $S$. Choosing a maximum-degree monomial of $f_b$ gives $s(f) >= 1/2 sqrt(deg(f_b)) >= 1/2 sqrt(deg(f))$, with strict inequality $s(f) > 1/2 sqrt(deg(f))$ whenever $deg(f) >= 1$ (since then $deg(f_b) >= deg(f) >= 1$). #qed

*Proof of Corollary 1.*
When $A_1 = dots.c = A_n = A$ ($|A| = m >= 2$, $m' = 2^(floor(log_2 m))$), choosing a nonzero monomial of $f_b$ (or of $f$ when $B = {0, 1}$) whose support $S$ attains $|S| = degvar(f_b)$ gives $sum_(i in S) m'_i\/2 = (m'\/2) degvar(f_b)$. Combining Theorem 1 with $degvar(f_b) >= ceil(deg(f_b)\/(m - 1)) >= ceil(deg(f)\/(m - 1)) >= deg(f)\/(m - 1)$ and $m'\/(2(m - 1)) > 1\/4$ yields the chain of inequalities in Corollary 1. When $m = 2^k$, $m' = m$, so $m'\/(2(m - 1)) = m\/(2(m - 1)) > 1\/2$ (giving $s(f) > (1\/sqrt(2)) sqrt(deg(f))$ for $deg(f) >= 1$), and at $m = 2$, $m'\/(2(m - 1)) = 1$, recovering $s(f) >= sqrt(deg(f))$ and $s_0 (f) s_1 (f) >= deg(f)$. #qed

*Remark 2 (Optimality of Hamming-code lifts among binary linear coverings).*
One may ask whether a different binary linear covering map $phi : {0, 1}^N -> FF_2^k$ could improve the constant $1\/sqrt(2)$ for $m = 2^k$. By the same argument as in Lemma 3, any $FF_2$-linear map $z |-> H z$ ($H in FF_2^(k times N)$) preserving $s(G) <= s(g)$ must be *locally injective* on the hypercube $Q_N$: no two columns of $H$ may be equal, and no column may be $0$ (otherwise two distinct bit-flips map to the same neighbor in $K_(2^k)$, or a bit-flip maps to the same vertex). Hence $N <= 2^k - 1$. By the classical Plotkin bound \[8\], the minimum nonzero weight of any $k$-dimensional linear code of length $N <= 2^k - 1$ is at most $floor(N dot 2^(k-1) \/ (2^k - 1)) <= 2^(k-1)$, with equality attained uniquely (up to column permutation) at $N = 2^k - 1$ by the Simplex code—the dual of the binary Hamming code. Thus Lemma 3 is *strictly optimal* among all binary linear covering lifts.

= Tight upper bound: Imbalanced $m$-ary Tribes

We now prove Theorem 2 by constructing, for every $m >= 2$ and every $ell >= 1$, an explicit function $F_(m, ell) : A^n -> B$ achieving exact equality $s(F_(m, ell)) = sqrt(deg(F_(m, ell)))$.

*Proof of Theorem 2.*
Fix $m >= 2$, $ell >= 1$, $n >= ell^2(m - 1)$, an arbitrary distinguished element $a_0 in A$, and two distinct elements $b_0, b_1 in B$. Set
$ k := ell(m - 1), $
so that $k ell = ell^2(m - 1) <= n$. Partition the first $k ell$ coordinates ${1, dots, k ell}$ into $k$ pairwise disjoint blocks $P_1, dots, P_k$, each of size $|P_j| = ell$:
$ P_j := { (j - 1) ell + 1, dots, j ell } quad (j in [k]). $
Define the *Imbalanced $m$-ary Tribes* function $F_(m, ell) : A^n -> B$ by
$ F_(m, ell)(x_1, dots, x_n) := cases(b_1 & "if" exists j in [k] "such that" x_i = a_0 "for all" i in P_j\,, b_0 & "otherwise." ) $
(Any remaining coordinates $i > k ell$ are dummy variables.)

1. *Exact polynomial degree:* For each coordinate $i in [k ell]$, the univariate indicator of $a_0$ on $A$ is the Lagrange basis polynomial
   $ [x_i = a_0] = product_(a in A without {a_0}) (x_i - a) / (a_0 - a), $
   which has degree $m - 1$ and nonzero leading coefficient $alpha := product_(a in A without {a_0}) (a_0 - a)^(-1) != 0$. For each block $j in [k]$, the block indicator
   $ B_j (x) := product_(i in P_j) [x_i = a_0] $
   has individual degree $m - 1$ in every $x_i$ ($i in P_j$), total degree $ell(m - 1)$, and unique maximum-degree term $alpha^ell product_(i in P_j) x_i^(m - 1)$. Because the blocks $P_1, dots, P_k$ are pairwise disjoint, the real polynomial
   $ P(x) := b_0 + (b_1 - b_0) (1 - product_(j=1)^k (1 - B_j (x))) $
   has individual degree at most $m - 1$ in every variable $x_1, dots, x_(k ell)$ (and degree $0$ in $x_i$ for $i > k ell$) and agrees with $F_(m, ell)$ at every point $x in A^n$. By uniqueness of canonical polynomial representations, $P$ is the unique polynomial representation of $F_(m, ell)$. Expanding the product $product_(j=1)^k (1 - B_j (x))$, the unique maximum-degree term of $P(x)$ comes from selecting $-B_j (x)$ in every factor $j in [k]$:
   $ (-1)^(k - 1) (b_1 - b_0) product_(j=1)^k B_j (x) = (-1)^(k - 1) (b_1 - b_0) alpha^(k ell) product_(i=1)^(k ell) x_i^(m - 1) + ("lower-degree terms"). $
   Since $b_1 != b_0$ and $alpha != 0$, this leading coefficient is nonzero. Therefore
   $ deg(F_(m, ell)) = k ell (m - 1) = ell^2 (m - 1)^2. $

2. *Exact sensitivity:* Fix any input $x in A^n$. Changing any dummy coordinate $i > k ell$ never changes $F_(m, ell)(x)$. We consider the two possible output values:
   - *Case 1: $F_(m, ell)(x) = b_0$.* Every block $P_j$ ($j in [k]$) contains at least one index $i in P_j$ with $x_i != a_0$. Changing a single coordinate $x_i$ ($i in P_j$) changes the output from $b_0$ to $b_1$ if and only if $i$ is the *unique* index in $P_j$ with $x_i != a_0$, *and* $x_i$ is changed to the *unique* value $a_0$. Hence each block $P_j$ contributes at most $1$ sensitive neighbor of $x$, giving
     $ s_x (F_(m, ell)) <= k = ell(m - 1). $
     Moreover, equality $s_x (F_(m, ell)) = ell(m - 1)$ is attained at every input $x in A^n$ having exactly one non-$a_0$ entry in each block $P_1, dots, P_k$ (which exists since $|A| = m >= 2$).
   - *Case 2: $F_(m, ell)(x) = b_1$.* At least one block $P_j$ satisfies $x_i = a_0$ for all $i in P_j$. If two or more blocks are all-$a_0$, then modifying any single coordinate leaves at least one block all-$a_0$, so $s_x (F_(m, ell)) = 0$. If a *unique* block $P_(j^*)$ is all-$a_0$, then changing any coordinate outside $P_(j^*)$ preserves $P_(j^*)$ as all-$a_0$ (so the output stays $b_1$), while changing any coordinate $i in P_(j^*)$ from $a_0$ to any of the $m - 1$ distinct elements of $A without {a_0}$ breaks the unique all-$a_0$ block and flips the output to $b_0$. Hence
     $ s_x (F_(m, ell)) = |P_(j^*)| (m - 1) = ell(m - 1), $
     attained whenever $P_1$ is all-$a_0$ and each of $P_2, dots, P_k$ contains at least one entry from $A without {a_0}$ (possible since $m >= 2$).

Combining both cases yields $s(F_(m, ell)) = ell(m - 1) = sqrt(deg(F_(m, ell)))$, and when $B = {0, 1}$ (with $b_0 = 0, b_1 = 1$), $s_0 (F_(m, ell)) = s_1 (F_(m, ell)) = ell(m - 1)$. #qed

*Remark 3 (Why balancing $s_0$ and $s_1$ closes the upper-bound gap).*
In a balanced $m$-ary Tribes construction with $k = ell$ blocks of size $ell$ (as in \[1, Proposition 4.3\]), the $0$-sensitivity is $ell$ while the $1$-sensitivity is $ell(m - 1)$, and the total degree is $ell^2(m - 1)$, giving $s = ell(m - 1) = sqrt((m - 1) deg)$. Increasing the number of blocks by a factor of $m - 1$ to $k = ell(m - 1)$ raises the $0$-sensitivity from $ell$ to $ell(m - 1)$ *without* increasing the $1$-sensitivity (still $ell(m - 1)$), while multiplying the total degree by $m - 1$ to $ell^2(m - 1)^2$. Thus the ratio $s\/sqrt(deg)$ drops from $sqrt(m - 1)$ down to exactly $1$ for every $m >= 2$.

= Computational verification and open problems

== Computational verification

The accompanying self-contained Python script `verify_mary_sensitivity.py` independently verifies every lemma, theorem, edge case, and constant in this paper using exact rational (`fractions.Fraction`) Vandermonde interpolation, exact integer Walsh–Hadamard transforms, and exact brute-force Hamming-graph sensitivity computation (running cleanly with zero warnings under `python -W error -B`):

1. *Hamming-code covering maps (Lemma 3):* Verifies for $k in {1, 2, 3, 4}$ ($m' in {2, 4, 8, 16}$, $N in {1, 3, 7, 15}$) that $H^T$ is injective, every nonzero Simplex codeword $H^T u$ has exact Hamming weight $2^(k-1) = m'\/2$, and $z |-> H z$ is locally bijective on $Q_N$ (exhaustively over all $2^N$ vertices for $k <= 3$ and on $500$ sampled vertices for $k = 4$).
2. *Sensitivity preservation and lifted degree (Lemmas 1 and 3):* Tests $50$ random functions for each of $(k, D) in {(2, 1), (2, 2)}$, verifying $s_0 (G) = s_0 (g)$, $s_1 (G) = s_1 (g)$, and $s_0 (G) s_1 (G) >= deg(G)$ via exact integer Walsh–Hadamard transforms.
3. *Exhaustive verification on small Hamming graphs:* Verifies *every* non-constant Boolean function on $H(2, 3)$ ($510$ functions) and $H(2, 4)$ (65,534 functions), confirming not only Theorem 1 but even the stronger inequality $s_0 (f) s_1 (f) >= deg(f)$ with minimum ratio exactly $1.000000$ in both cases.
4. *Heterogeneous non-equally-spaced product domains (Theorem 1):* Uses exact rational (`Fraction`) tensor-product Vandermonde inversion on three heterogeneous, non-equally-spaced grids of sizes $[3, 5]$, $[3, 3, 3]$, and $[6, 6]$, testing both constant edge cases ($deg = 0, s_0 = s_1 = s = 0$) and $60$ random functions per grid ($|B| = 2$ and $|B| = 4$), verifying all inequalities of Theorem 1 with $0$ failures.
5. *Imbalanced $m$-ary Tribes (Theorem 2):* Uses exact rational interpolation on non-equally-spaced rational alphabets $A = {(i^2 + i)\/m^2 : 0 <= i < m}$ for $(m, ell) in {(2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1)}$, verifying exact equality $deg(F_(m, ell)) = ell^2(m - 1)^2$ and $s_0 = s_1 = s = ell(m - 1) = sqrt(deg)$ in every case.
6. *Universal constant and $"ADDR"_6$ check:* Verifies $c(m) = sqrt(m'\/(2(m - 1))) > 1\/2$ for all $m in [2, 1000]$ (minimum $0.500979$ at $m = 511$), $c(m) > 1\/sqrt(2)$ for all powers of $2$, and the $"ADDR"_6$ parameters ($70$ influential variables, $degvar = 7$, $s_0 = s_1 = s = 7$, $49 < 70$).

== Open problems

1. *Closing the remaining constant factor from $1\/2$ to $1$:* Theorem 2 attains $s(F) = sqrt(deg(F))$ and $s_0 (F) s_1 (F) = deg(F)$ for all $m >= 2$, and our exhaustive checks on $H(2, 3)$ and $H(2, 4)$ found no Boolean function with $s_0 (f) s_1 (f) < deg(f)$. Does the exact Huang inequality $s(f) >= sqrt(deg(f))$—or even the asymmetric inequality $s_0 (f) s_1 (f) >= deg(f)$ for Boolean-valued $f$—hold for *every* $m >= 2$ and every $f : A^n -> B$? By Remark 2, closing the factor $sqrt(2)$ (for $m = 2^k$) or $2$ (for general $m$) requires moving beyond binary linear covering lifts, perhaps via direct spectral signings of $K_m^(square n)$ or non-binary covering maps.
2. *Non-power-of-two alphabets without rounding loss:* Can one eliminate the power-of-two rounding $m' = 2^(floor(log_2 m))$ in Theorem 1 to obtain $s(f) >= c dot sqrt(deg(f))$ with $c >= 1\/sqrt(2)$ uniformly for all $m >= 2$ (including $m = 2^k - 1$)?
3. *Other complexity measures on $m$-ary domains:* How does the Hamming-code covering lift interact with block sensitivity $op("bs")(f)$, certificate complexity $C(f)$, and approximate polynomial degree on $A_1 times dots.c times A_n$?

#v(0.6em)
#heading(level: 1, numbering: none)[References]
#set par(hanging-indent: 1.5em, first-line-indent: 0em)
#set text(size: 8.8pt)

\[1\] S. Asensio, Y. Filmus, I. García-Marco, and K. Knauer. _Sensitivity and Hamming graphs._ Journal of Graph Theory, 112(3):296–305, 2026. (Preprint `arXiv:2505.08951v2`, Mar. 2026.)

\[2\] S. Asensio, I. García-Marco, and K. Knauer. _Sensitivity of $m$-ary functions and low degree partitions of Hamming graphs._ Preprint, `arXiv:2409.16141`, Sept. 2024.

\[3\] H. Huang. _Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture._ Annals of Mathematics, 190(3):949–955, 2019.

\[4\] S. Laplante, R. Naserasr, and A. Sunny. _Sensitivity Lower Bounds from Linear Dependencies._ In _Proceedings of the 45th International Symposium on Mathematical Foundations of Computer Science (MFCS 2020)_, LIPIcs, Vol. 170, pp. 62:1–62:14, 2020.

\[5\] S. Laplante, R. Naserasr, A. Sunny, and Z. Wang. _Sensitivity Conjecture and Signed Hypercubes._ ACM Transactions on Computation Theory, 2026.

\[6\] N. Nisan and M. Szegedy. _On the degree of Boolean functions as real polynomials._ Computational Complexity, 4(4):301–313, 1994.

\[7\] H. Buhrman and R. de Wolf. _Complexity measures and decision tree complexity: a survey._ Theoretical Computer Science, 288(1):21–43, 2002.

\[8\] F. J. MacWilliams and N. J. A. Sloane. _The Theory of Error-Correcting Codes._ North-Holland, Amsterdam, 1977.
