#let author = "Daniel Berlin"
#let title = "Exact Sensitivity-vs-Degree Bounds on m-ary Product Domains via Fourier-Duplication Spectral Signings and Imbalanced m-ary Tribes"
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
#let CC = $bb(C)$
#let FF = $bb(F)$
#let ZZ = $bb(Z)$
#let deg = $op("deg")$
#let degvar = $op("deg")_"var"$
#let Tr = $op("Tr")$
#let wt = $op("wt")$
#let ev = $op("ev")$
#let opnorm = $op("op")$
#let diag = $op("diag")$
#let qed = [~#h(1fr)$square.filled$]

#align(center)[
  #text(size: 13.2pt, weight: "bold", hyphenate: false)[
    Exact Sensitivity-vs-Degree Bounds on $m$-ary Product Domains via \
    Fourier-Duplication Spectral Signings and Imbalanced $m$-ary Tribes
  ]

  #v(0.35em)
  #author#footnote[Theorems 1 and 2 and Corollary 1 are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/mary-sensitivity-degree")[github.com/dberlin/random-agent-research/tree/main/mary-sensitivity-degree].] \
  28 December 2026
]

#v(0.45em)

*Abstract.* For finite sets $A, B subset RR$ with $|A| = m >= 2$, the sensitivity $s(f)$ of an $m$-ary function $f : A^n -> B$ is the maximum number of Hamming-graph neighbors of $x in A^n$ at which $f$ differs from $f(x)$, and $deg(f)$ is the minimum total degree of a real polynomial representing $f$ on $A^n$. Recently, Asensio, Filmus, García-Marco, and Knauer (_Journal of Graph Theory_, Vol. 112, no. 3, 2026, pp. 296–305; `arXiv:2505.08951v2`) proved the $m$-ary sensitivity lower bound $s(f) >= sqrt(deg(f)\/(m - 1))$ and constructed functions satisfying $s(F) <= sqrt((m - 1) deg(F))$, explicitly leaving open the multiplicative factor-$(m - 1)$ gap between these two bounds.

We prove the lower bound with *sharp universal constant $1$* on every heterogeneous finite product domain $Omega = A_1 times dots.c times A_n subset RR^n$ ($m_i := |A_i| >= 2$) and every finite codomain $B subset RR$. On the lower-bound side (Theorem 1), for every $f : Omega -> B$, every coordinate weight vector $c = (c_1, dots, c_n) in RR^n$, and every nonzero monomial of $f$ (or of any value indicator $f_b$) with variable support $S subset.eq [n]$, the weighted spectral sensitivity $lambda_c (f) := ||A_c (f)||_opnorm$ satisfies
$ lambda_c (f)^2 >= sum_(i in S) c_i^2 (m_i - 1). $
At unit weights, taking $S$ from a *maximum-total-degree* monomial when $f != 0$ (the zero case is immediate) yields the exact Huang inequality $s(f) >= lambda(f) >= sqrt(deg(f))$ for all $f : Omega -> B$, and for Boolean-valued $f : Omega -> {0, 1}$ the asymmetric refinement $s_0 (f) s_1 (f) >= lambda(f)^2 >= sum_(i in S) (m_i - 1) >= deg(f)$. On uniform domains $A^n$, this further strengthens to $s(f) >= lambda(f) >= sqrt((m - 1) degvar(f)) >= sqrt(deg(f))$. The proof uses a *Fourier-duplication spectral construction*—originating from independent review (`side-notes/threshold-joins.md`, §84)—that duplicates intermediate symbols with opposite signs so that a mixed difference witness produces an exact signed count imbalance, a complex Fourier Dirac operator $D$ with $D^2 = (sum_(i in S) c_i^2 (m_i - 1)) I$ yields a cut submatrix of norm at least $sqrt(M)$, and fiber grouping exhibits every sensitive block as a partial matching. On the upper-bound side (Theorem 2), for every $m >= 2$, every finite $A, B subset RR$ ($|A| = m$, $|B| >= 2$), every $ell >= 1$, and every $n >= ell^2 (m - 1)$, our *Imbalanced $m$-ary Tribes* function $F_(m, ell) : A^n -> B$ achieves exact equality $deg(F_(m, ell)) = ell^2 (m - 1)^2$ and $s(F_(m, ell)) = lambda(F_(m, ell)) = ell(m - 1) = sqrt(deg(F_(m, ell)))$ (with $s_0 = s_1 = ell(m - 1)$ when $B = {0, 1}$), confirming that the worst-case constant is *identically $1$* for all $m >= 2$. Finally, we also retain a short, purely coding-theoretic alternative route (Theorem 3) via *Hamming-code covering lifts* that treats Huang's binary theorem as a black box. For Boolean outputs it gives $s_0 (f) s_1 (f) >= sum_(i in S) m'_i\/2$ for every nonzero monomial of $f$. For a maximum-degree monomial of positive degree the sum exceeds $deg(f)\/4$. For arbitrary outputs it gives $s(f) > sqrt(deg(f))\/2$ when $f$ is nonconstant.

= Introduction and main results

The Sensitivity Conjecture of Nisan and Szegedy \[6\]—resolved in a celebrated two-page spectral proof by Huang \[3\]—asserts that every Boolean function $f : {0, 1}^n -> {0, 1}$ satisfies $s(f) >= sqrt(deg(f))$, where $s(f)$ is the sensitivity of $f$ and $deg(f)$ is the degree of its unique multilinear real polynomial representation. Together with the classical Boolean Tribes example showing $s(F) = sqrt(deg(F))$ for infinitely many degrees, this pinned down the worst-case Boolean sensitivity-vs-degree relationship with exact constant $1$.

Following Huang's breakthrough (and signed Cartesian-product generalizations such as Hong, Lai, and Liu \[9\]), Asensio, García-Marco, and Knauer \[2\] (`arXiv:2409.16141`) initiated the systematic study of sensitivity and polynomial degree for *$m$-ary functions* $f : A^n -> B$, where $A, B subset RR$ are finite sets with $|A| = m >= 2$. In this setting, the natural underlying graph is the Hamming graph $H(n, m) = K_m^(square n)$ on $A^n$, where two inputs are adjacent if they differ in exactly one coordinate (with all $m - 1$ symbol replacements allowed), and $deg(f)$ is the minimum total degree of a real polynomial agreeing with $f$ on $A^n$. In a recent follow-up paper, Asensio, Filmus, García-Marco, and Knauer \[1\] (_Journal of Graph Theory_, Vol. 112, no. 3, 2026, pp. 296–305; `arXiv:2505.08951v2`) disproved the *Strong $m$-ary Sensitivity Conjecture* via imbalanced low-degree partitions of $H(n, m)$ and proved the weaker $m$-ary Sensitivity Conjecture:
- *Lower bound* (\[1, Theorem 1.2\]): For every $n >= 1$, finite $A, B subset RR$ with $|A| = m >= 2$, and $f : A^n -> B$,
  $ s(f) >= sqrt((deg(f)) / (m - 1)). $
- *Upper bound* (\[1, Proposition 4.3\]): For every $m >= 2$ and $s >= 1$ (with $n >= s^2$), there exists $F : A^n -> B$ with
  $ s(F) <= sqrt((m - 1) deg(F)). $

In Section 5 (_Questions and conjectures_) of \[1\], the authors explicitly highlighted the remaining gap between these two bounds:
#quote(block: true)[
  _"Concerning sensitivity of $m$-ary functions there remains a small gap between the lower bound of $sqrt(deg(f)\/(m - 1))$ from Theorem 1.2 and the upper bound of $sqrt((m - 1) deg(f))$ from Proposition 4.3."_
]
As the alphabet size $m$ grows, this multiplicative gap is $m - 1 -> infinity$: the lower bound decays as $1\/sqrt(m - 1) -> 0$ relative to $sqrt(deg(f))$, while the upper bound grows as $sqrt(m - 1) -> infinity$.

The sharp universal constant is $1$. We prove the lower bound for arbitrary heterogeneous finite product domains $Omega = A_1 times dots.c times A_n subset RR^n$ ($|A_i| = m_i >= 2$) and finite codomains $B subset RR$, using *weighted spectral sensitivity* on the original Hamming product graph. On uniform domains of sufficient dimension, our construction attains equality simultaneously for degree, spectral sensitivity, and combinatorial sensitivity.

== Main theorems

Throughout the paper, for a function $f : Omega -> B$ on $Omega = A_1 times dots.c times A_n$ ($m_i := |A_i| >= 2$) and any real coordinate weight vector $c = (c_1, dots, c_n) in RR^n$, let $A_c (f)$ be the symmetric weighted adjacency matrix of differing-output Hamming neighbors—putting weight $|c_i|$ on every pair $(x, y) in Omega^2$ differing solely in coordinate $i$ with $f(x) != f(y)$—and define the *weighted spectral sensitivity* $lambda_c (f) := ||A_c (f)||_opnorm$ (with unit-weight *spectral sensitivity* $lambda(f) := lambda_(bold(1))(f)$). For a Boolean-valued function $h : Omega -> {0, 1}$, we adopt the standard convention $s_b (h) := max_(x in h^(-1)(b)) s_x (h)$ with $max emptyset = 0$, and we write $degvar(h)$ for the *variable-support degree* of $h$—the maximum number of distinct variables appearing in a single nonzero monomial of the unique polynomial representation of $h$ (Section 2).

*Theorem 1 (Exact Weighted Spectral Sensitivity Theorem on Product Domains).*
_Let $n >= 1$, let $A_1, dots, A_n, B subset RR$ be finite sets with $m_i := |A_i| >= 2$ for each $i in [n]$, and set $Omega := A_1 times dots.c times A_n$. For every function $f : Omega -> B$ and every coordinate weight vector $c = (c_1, dots, c_n) in RR^n$:_
1. _(Weighted spectral sensitivity)_ _For every monomial $product_(i=1)^n x_i^(mu_i)$ with nonzero coefficient in the unique polynomial representation of $f$ (or of any value indicator $f_b (x) := [f(x) = b]$, $b in B$), letting $S := {i in [n] : mu_i >= 1}$ be its variable support,_
   $ lambda_c (f)^2 >= sum_(i in S) c_i^2 (m_i - 1). $
2. _(Exact unweighted sensitivity lower bound)_ _Setting $c = (1, dots, 1)$ gives $s(f) >= lambda(f) >= sqrt(sum_(i in S) (m_i - 1))$ for every such support $S$. In particular, choosing a maximum-total-degree nonzero monomial of $f$ yields_
   $ s(f) >= lambda(f) >= sqrt(deg(f)). $
3. _(Asymmetric Boolean-valued refinement)_ _If $B = {0, 1}$, then for every nonzero monomial of $f$ with support $S subset.eq [n]$,_
   $ s_0 (f) dot s_1 (f) >= lambda(f)^2 >= sum_(i in S) (m_i - 1), $
   _and choosing a maximum-total-degree nonzero monomial of $f$ yields $s_0 (f) dot s_1 (f) >= lambda(f)^2 >= deg(f)$._

Specializing Theorem 1 to uniform domains $Omega = A^n$ ($|A| = m >= 2$) immediately strengthens $deg(f)$ to $(m - 1) degvar(f)$—which beats $sqrt(deg(f))$ by up to a factor of $sqrt(m - 1)$ on low-individual-degree functions (such as multilinear functions, where $degvar(f) = deg(f)$)—and recovers Huang's exact theorem \[3\] and its asymmetric refinement \[4, 5\] at $m = 2$.

*Corollary 1 (Uniform Alphabets and Variable-Support Strengthening).*
_Let $n >= 1$ and let $A, B subset RR$ be finite sets with $|A| = m >= 2$. For every $f : A^n -> B$,_
$ s(f) >= lambda(f) >= sqrt((m - 1) max_(b in B) degvar(f_b)) >= sqrt((m - 1) degvar(f)) >= sqrt((m - 1) ceil((deg(f)) / (m - 1))) >= sqrt(deg(f)). $
_If $B = {0, 1}$, then moreover_
$ s_0 (f) dot s_1 (f) >= lambda(f)^2 >= (m - 1) degvar(f) >= (m - 1) ceil((deg(f)) / (m - 1)) >= deg(f). $

On the upper-bound side, we show that the $sqrt(m - 1)$ factor in \[1, Proposition 4.3\] can be removed entirely for *every* alphabet size $m >= 2$ and *every* choice of real sets $A, B subset RR$ ($|A| = m$, $|B| >= 2$), matching Theorem 1 with exact equality across degree, spectral sensitivity, and combinatorial sensitivity.

*Theorem 2 (Exact Tight Upper Bound via Imbalanced $m$-ary Tribes).*
_Let $m >= 2$, let $A subset RR$ be any finite set of size $|A| = m$, and let $B subset RR$ be any finite set of size $|B| >= 2$. For every integer $ell >= 1$ and every $n >= ell^2 (m - 1)$, there exists a function $F_(m, ell) : A^n -> B$ such that_
$ deg(F_(m, ell)) = ell^2 (m - 1)^2 quad "and" quad s(F_(m, ell)) = lambda(F_(m, ell)) = ell(m - 1) = sqrt(deg(F_(m, ell))). $
_Moreover, when $B = {0, 1}$, both directional sensitivities attain this exact value: $s_0 (F_(m, ell)) = s_1 (F_(m, ell)) = ell(m - 1) = sqrt(deg(F_(m, ell)))$._

Finally, in Section 5 we retain a short, purely coding-theoretic alternative route to an alphabet-independent lower bound that requires *no* complex Fourier construction and invokes Huang's binary theorem solely as a black box.

*Theorem 3 (Elementary Coding-Theoretic Route via Hamming-Code Covering Lifts).*
_In the setting of Theorem 1, set $m'_i := 2^(floor(log_2 m_i))$. For every Boolean-valued $f : Omega -> {0, 1}$ and every nonzero monomial of $f$ with support $S subset.eq [n]$, $s_0 (f) s_1 (f) >= sum_(i in S) m'_i\/2$. Consequently, every $f : Omega -> B$ satisfies $s(f) >= 1/2 sqrt(deg(f))$ (strictly whenever $deg(f) >= 1$), and on uniform domains $A^n$ with $m = 2^k$, every non-constant $f$ satisfies $s(f) > (1\/sqrt(2)) sqrt(deg(f))$._

== Comparison with prior work and attribution

Table 1 summarizes how Theorems 1–3 and Corollary 1 compare against the prior state of the art from Asensio, Filmus, García-Marco, and Knauer \[1\].

#block(breakable: false)[
#align(center)[
#set text(size: 8.0pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto),
  inset: 4.3pt,
  align: (left, left, left, left),
  stroke: 0.45pt + luma(160),
  fill: (x, y) => if y == 0 { luma(240) } else { none },
  [*Quantity*], [*Asensio–Filmus–García-Marco–Knauer \[1\]*], [*Coding Lift (Theorem 3)*], [*Exact Spectral (Theorems 1–2)*],
  [LB on $s(f)\/sqrt(deg(f))$ (all $m >= 2$)], [$1\/sqrt(m - 1) -> 0$], [$sqrt(m'\/(2(m-1))) > 1\/2$], [*$1$* (exact, via $lambda(f) >= sqrt(deg(f))$)],
  [UB construction $s(F)\/sqrt(deg(F))$], [$sqrt(m - 1) -> infinity$], [*$1$* (Theorem 2)], [*$1$* ($s = lambda = sqrt(deg)$, Theorem 2)],
  [Multiplicative gap (UB / LB)], [$m - 1$ (unbounded)], [$< 2$ ($< sqrt(2)$ for $m = 2^k$)], [*$1$* (exact closure for all $m >= 2$)],
  [Heterogeneous $A_1 times dots.c times A_n$], [Not covered], [$s_0 s_1 >= sum_(i in S) m'_i\/2$], [$lambda_c (f)^2 >= sum_(i in S) c_i^2 (m_i - 1)$],
  [Uniform $A^n$ variable-support LB], [Not covered], [$sqrt((m'\/2) degvar(f_b))$], [$sqrt((m - 1) degvar(f))$],
)
]
#v(0.2em)
#align(center)[#text(size: 8.4pt)[*Table 1.* Comparison of sensitivity-vs-degree bounds on $m$-ary Hamming graphs and general product domains.]]
]

*Attribution.* In an earlier version of this manuscript, we introduced the Imbalanced $m$-ary Tribes construction (Theorem 2) and the Hamming-code covering lift (Theorem 3), closing the factor-$(m - 1)$ gap to $< 2$ and leaving open whether the remaining constant could be tightened to $1$. During independent review of that manuscript (`side-notes/threshold-joins.md`, §84), the doubled-alphabet Fourier-duplication spectral construction and its weighted original-graph strengthening were discovered, closing the gap completely to exact constant $1$ (Theorem 1). We incorporate that proof here in full detail with explicit credit alongside Theorems 2 and 3.

== Proof overview

Why did the previous lower bound \[1, Theorem 1.2\] lose a factor of $sqrt(m - 1)$? Restricting an $m$-ary function to a Boolean subcube preserves sensitivity ($s(g) <= s(f)$), but collapses each coordinate's degree contribution from $m - 1$ down to $1$, discarding all $m - 2$ remaining neighbors along every coordinate fiber.

Our headline proof of Theorem 1 retains *all* $m_i - 1$ neighbors per active coordinate without any rounding loss:
1. *Indicator reduction and mixed difference witness:* Given a nonzero monomial of $f$ with support $S$, one Boolean indicator $f_b$ retains that monomial (with $lambda_c (f_b) <= lambda_c (f)$ by entrywise domination). Fixing off-support coordinates yields $g : product_(i in S) A_i -> {0, 1}$ with a full-support monomial. Applying the mixed difference operator $product_(i in S) (I - ev_(x_i = b_i))$ for arbitrary basepoints $b_i in A_i$ preserves every full-support monomial, so some point $a in product_(i in S) A_i$ (necessarily with $a_i != b_i$ for all $i in S$) achieves a nonzero mixed difference $delta != 0$. Crucially, we do *not* shrink the alphabets $A_i$ to ${a_i, b_i}$.
2. *Doubled-alphabet complex Fourier Dirac operator:* Setting $q_i := m_i - 1$, we form $2 q_i$ signed vertices per coordinate: a $+$ copy of every symbol in $A_i without {b_i}$ and a $-$ copy of every symbol in $A_i without {a_i}$. Every intermediate symbol $x_i in A_i without {a_i, b_i}$ is duplicated once with $+$ and once with $-$. Putting $Z_i = diag(I_(q_i), -I_(q_i))$ and $D_i = mat(0, F_i; F_i^*, 0)$ where $(F_i)_(r s) = exp(2 pi i r s \/ q_i)$ is the unnormalized $q_i times q_i$ DFT matrix gives $D_i^2 = q_i I$ and $D_i Z_i = -Z_i D_i$. Taking the graded tensor sum $D = sum_(i in S) c_i Z_(<i) times.o D_i times.o I_(>i)$ yields $D^2 = M I$ and $D Z = -Z D$, where $M := sum_(i in S) c_i^2 (m_i - 1)$.
3. *Signed cancellation and fiber-grouped partial matching:* Lifting $g$ to the doubled product by forgetting copy labels, all duplicated intermediate symbols cancel in the signed count of lifted $1$-inputs, leaving $|V_1^+| - |V_1^-| = delta != 0$. Assuming $|V_1^+| > |V_1^-|$ (swapping global signs if needed), the map $P_(V_1^-) D|_(CC^(V_1^+))$ has a nonzero kernel vector $v$, so $D v$ is supported entirely on $V_0^-$ with $||D v||_2 = sqrt(M) ||v||_2$. Thus the cut submatrix $C$ from $V_1^+$ to $V_0^-$ satisfies $||C||_opnorm >= sqrt(M)$. Grouping rows and columns of $C$ by original words $x in g^(-1)(0)$ and $y in g^(-1)(1)$, every block $C_(x, y)$ over a sensitive pair in coordinate $i$ is a *partial matching* whose nonzero entries all have modulus $|c_i|$ (since all other copy labels are fixed and at most one opposite-sign copy of $x_i$ or $y_i$ exists). Hence $||C_(x, y)||_opnorm <= A_c (g)_(x, y)$, giving $sqrt(M) <= ||C||_opnorm <= ||A_c (g)||_opnorm <= lambda_c (f)$.

For the upper bound (Theorem 2), the standard Boolean Tribes function with $k = ell$ blocks of size $ell$ becomes unbalanced over an $m$-ary alphabet ($s_0 = ell$ vs. $s_1 = ell(m - 1)$). Taking $k := ell(m - 1)$ disjoint blocks of size $ell$ equalizes both directional sensitivities at $s_0 = s_1 = ell(m - 1)$ while achieving full individual degree $m - 1$ in all $k ell = ell^2(m - 1)$ variables, giving $deg(F_(m, ell)) = ell^2(m - 1)^2$ and $s(F_(m, ell)) = lambda(F_(m, ell)) = sqrt(deg(F_(m, ell)))$ with exact equality.

= Preliminaries and notation

Let $n >= 1$ be an integer, and let $[n] := {1, dots, n}$. Let $A_1, dots, A_n subset RR$ and $B subset RR$ be finite subsets with $m_i := |A_i| >= 2$ for every $i in [n]$, and set the product grid $Omega := A_1 times dots.c times A_n$.

== Unique polynomial representation and variable-support degree

By multivariate Lagrange interpolation on the finite grid $Omega$, every function $f : Omega -> RR$ admits a *unique* real polynomial representation
$ f(x_1, dots, x_n) = sum_(mu in product_(i=1)^n {0, dots, m_i - 1}) c_mu (f) product_(i=1)^n x_i^(mu_i) $
whose individual degree in each variable $x_i$ is at most $m_i - 1$. Because reducing any polynomial modulo the vanishing ideal $chevron.l product_(a in A_i) (x_i - a) : i in [n] chevron.r$ never increases total degree, this unique canonical polynomial achieves the minimum total degree among all real polynomials agreeing with $f$ on $Omega$.

*Definition 1 (Degree and variable-support degree).*
For any function $h : Omega -> RR$ with canonical coefficients $c_mu (h)$:
1. The *(real polynomial) degree* of $h$ is $deg(h) := max{ sum_(i=1)^n mu_i : c_mu (h) != 0 }$, with $deg(0) = 0$.
2. The *variable-support degree* of $h$ is $degvar(h) := max{ |{ i in [n] : mu_i >= 1 }| : c_mu (h) != 0 }$, with $degvar(0) = 0$.

When $Omega = A^n$ is uniform ($|A| = m >= 2$), every nonzero monomial $product_(i=1)^n x_i^(mu_i)$ has $mu_i <= m - 1$ for all $i$, so $sum_(i=1)^n mu_i <= (m - 1) |{i in [n] : mu_i >= 1}|$; taking the maximum over nonzero monomials yields $degvar(h) >= ceil(deg(h)\/(m - 1))$.

*Remark 1 (Choice of monomial for degree comparison, and $degvar$ vs. influential variables).*
Two elementary cautions deserve explicit mention:
1. _Maximum-total-degree monomial required for $deg(f)$ comparison:_ Although Theorem 1 yields $lambda(f)^2 >= sum_(i in S) (m_i - 1)$ for *every* nonzero monomial support $S$ of $f$, deducing $sum_(i in S) (m_i - 1) >= deg(f)$ requires choosing a *maximum-total-degree* nonzero monomial (where $sum_(i in S) mu_i = deg(f)$ and $mu_i <= m_i - 1$). An arbitrary nonzero monomial cannot be used: for Boolean $"OR"_5 (x_1, dots, x_5) = 1 - product_(i=1)^5 (1 - x_i)$, the singleton monomial $x_1$ has nonzero coefficient $1$ and support $S = {1}$, giving $sum_(i in S) (m_i - 1) = 1 < 5 = deg("OR"_5)$.
2. _Distinction between $degvar(h)$ and the number of influential variables:_ The quantity $degvar(h)$ measures the maximum support size of a *single* nonzero monomial, not the total number of variables on which $h$ depends. Indeed, the Boolean address function $"ADDR"_6 : {0, 1}^(6 + 2^6) -> {0, 1}$ depends on all $70$ input variables, yet has $deg("ADDR"_6) = degvar("ADDR"_6) = 7$ and $s_0 = s_1 = s = 7$, so $s_0 s_1 = 49 < 70$ while $s_0 s_1 = 49 >= 7 = degvar("ADDR"_6)$.

== Combinatorial and weighted spectral sensitivity

Equip $Omega = A_1 times dots.c times A_n$ with the Hamming distance $d_H (x, y) := |{i in [n] : x_i != y_i}|$, turning $Omega$ into the Cartesian product of complete graphs $K_(m_1) space square space dots.c space square space K_(m_n)$ (the Hamming graph $H(n, m)$ when $m_1 = dots.c = m_n = m$).

*Definition 2 (Combinatorial and weighted spectral sensitivity).*
Let $f : Omega -> B$ and let $c = (c_1, dots, c_n) in RR^n$ be any real coordinate weight vector.
1. The *local sensitivity* of $f$ at $x in Omega$ is $s_x (f) := |{ y in Omega : d_H (x, y) = 1 " and " f(y) != f(x) }|$, and the *(global) sensitivity* is $s(f) := max_(x in Omega) s_x (f)$. When $B = {0, 1}$, the *$0$-sensitivity* and *$1$-sensitivity* are $s_b (f) := max_(x in f^(-1)(b)) s_x (f)$ ($b in {0, 1}$), with $max emptyset = 0$.
2. The *$c$-weighted sensitive adjacency matrix* $A_c (f) in RR^(Omega times Omega)$ is the symmetric nonnegative matrix with entries
   $ A_c (f)_(x, y) := cases(|c_i| & "if" x "and" y "differ solely in coordinate" i "and" f(x) != f(y)\,, 0 & "otherwise." ) $
   The *$c$-weighted spectral sensitivity* of $f$ is its operator $ell_2 -> ell_2$ norm $lambda_c (f) := ||A_c (f)||_opnorm$ (equivalently, its largest eigenvalue, since $A_c (f)$ is symmetric and entrywise nonnegative). For unit weights $c = bold(1) := (1, dots, 1)$, we write $A_(bold(1))(f)$ and $lambda(f) := lambda_(bold(1))(f)$.

The following elementary properties of $lambda_c (f)$ are used throughout:
- *Entrywise monotonicity:* If $0 <= A_(x, y) <= B_(x, y)$ for all $x, y$ with $A, B$ real symmetric, then for any $v in CC^Omega$ (letting $|v|$ denote entrywise absolute value), $|v^* A v| <= |v|^T A |v| <= |v|^T B |v| <= ||B||_opnorm ||v||_2^2$, whence $||A||_opnorm <= ||B||_opnorm$. In particular, for every value indicator $f_b (x) := [f(x) = b]$ ($b in B$), $f_b (x) != f_b (y) => f(x) != f(y)$ implies $0 <= A_c (f_b) <= A_c (f)$ entrywise, so $lambda_c (f_b) <= lambda_c (f)$.
- *Subgrid monotonicity:* Restricting $f$ to any subgrid $Omega' subset.eq Omega$ extracts a principal submatrix of $A_c (f)$ (and removes Hamming neighbors), so $lambda_c (f|_(Omega')) <= lambda_c (f)$, $s(f|_(Omega')) <= s(f)$, and (when $B = {0, 1}$) $s_b (f|_(Omega')) <= s_b (f)$.
- *Comparison with combinatorial sensitivity:* At unit weights, every row sum of $A_(bold(1))(f)$ is $s_x (f) <= s(f)$, so $lambda(f) = ||A_(bold(1))(f)||_opnorm <= s(f)$. When $B = {0, 1}$, $A_(bold(1))(f) = mat(0, K; K^T, 0)$ is bipartite between $f^(-1)(0)$ and $f^(-1)(1)$, where $K$ has row sums at most $s_0 (f)$ and column sums at most $s_1 (f)$. By the rectangular Schur bound ($||K||_opnorm^2 <= ||K||_infinity ||K||_1 <= s_0 (f) s_1 (f)$), we have
  $ lambda(f)^2 = ||K||_opnorm^2 <= s_0 (f) dot s_1 (f). $

= Proof of Theorem 1: Exact Weighted Spectral Sensitivity

We now give the complete, self-contained proof of Theorem 1 and Corollary 1 using the Fourier-duplication spectral construction (`side-notes/threshold-joins.md`, §84).

*Proof of Theorem 1.*
Fix $f : Omega -> B$, a weight vector $c = (c_1, dots, c_n) in RR^n$, and a nonzero monomial $product_(i=1)^n x_i^(mu_i)$ of $f$ (or of some indicator $f_b$) with support $S := {i in [n] : mu_i >= 1}$. Set
$ M := sum_(i in S) c_i^2 (m_i - 1). $
If $M = 0$, then $lambda_c (f)^2 >= 0 = M$ holds trivially. Assume henceforth that $M > 0$; in particular, $D := |S| >= 1$. Relabel coordinates so that $S = {1, dots, D}$ and $overline(S) = {D + 1, dots, n}$.

*Step 1: Reduction to a full-support Boolean indicator on $Omega_S$.*
If the given nonzero monomial belongs to $f$, decompose $f(x) = sum_(b in B) b dot f_b (x)$, where $f_b (x) := [f(x) = b] in {0, 1}$. By linearity of canonical polynomial coefficients, $c_mu (f) = sum_(b in B) b dot c_mu (f_b) != 0$, so there exists $b in B$ such that $c_mu (f_b) != 0$. (If the monomial was already given for a specific indicator $f_b$, use that $f_b$ directly.) By entrywise monotonicity, $lambda_c (f_b) <= lambda_c (f)$.

Next, fix the coordinates outside $S$. If $D = n$, set $g := f_b$ on $Omega_S := Omega$. Otherwise ($D < n$), write
$ f_b (x_1, dots, x_n) = sum_(alpha in product_(i=1)^D {0, dots, m_i - 1}) Q_alpha (x_(D+1), dots, x_n) product_(i=1)^D x_i^(alpha_i), $
where each $Q_alpha$ has individual degree at most $m_j - 1$ in each $x_j$ ($j > D$). For $alpha^* := (mu_1, dots, mu_D)$, the constant term of $Q_(alpha^*)$ is $c_mu (f_b) != 0$. By uniqueness of canonical polynomial representations on $product_(j=D+1)^n A_j$, there exists $c_(overline(S)) in product_(j=D+1)^n A_j$ with $Q_(alpha^*) (c_(overline(S))) != 0$. Define $g : Omega_S -> {0, 1}$ on $Omega_S := A_1 times dots.c times A_D$ by $g(x_1, dots, x_D) := f_b (x_1, dots, x_D, c_(overline(S)))$. Then $g$ has the nonzero full-support monomial $product_(i=1)^D x_i^(mu_i)$ (with $mu_i >= 1$ for all $i in [D]$), and by subgrid monotonicity,
$ lambda_c (g) <= lambda_c (f_b) <= lambda_c (f), $
where we abuse notation slightly by using the restricted weights $(c_1, dots, c_D)$ on $Omega_S$.

*Step 2: Mixed difference witness $a_i != b_i$.*
Choose arbitrary basepoints $b_i in A_i$ for each $i in [D]$. For each $i in [D]$, let $ev_(x_i = b_i)$ denote the linear evaluation operator on functions $h : Omega_S -> RR$ that substitutes $b_i$ into the $i$-th coordinate:
$ (ev_(x_i = b_i) h)(x_1, dots, x_D) := h(x_1, dots, x_(i-1), b_i, x_(i+1), dots, x_D). $
Because the operators $ev_(x_i = b_i)$ commute for distinct $i$, define the mixed difference function
$ (Delta_b g)(x) := (product_(i=1)^D (I - ev_(x_i = b_i))) g(x) = sum_(T subset.eq [D]) (-1)^(|T|) g(x_([D] without T), b_T), $
where $(x_([D] without T), b_T)$ replaces $x_i$ by $b_i$ for $i in T$ and keeps $x_i$ for $i in.not T$. Acting on any canonical monomial $product_(i=1)^D x_i^(alpha_i)$,
$ (product_(i=1)^D (I - ev_(x_i = b_i))) product_(i=1)^D x_i^(alpha_i) = product_(i=1)^D (x_i^(alpha_i) - b_i^(alpha_i)). $
If $alpha_i = 0$ for any $i$, then $x_i^0 - b_i^0 = 0$ and the monomial is annihilated. If $alpha_i >= 1$ for all $i in [D]$, expanding the product yields $product_(i=1)^D x_i^(alpha_i)$ plus terms in which at least one variable has exponent $0$. Consequently, the canonical polynomial representation of $Delta_b g$ has the *exact same* coefficient as $g$ on every full-support monomial—in particular, a nonzero coefficient on $product_(i=1)^D x_i^(mu_i)$. By uniqueness of canonical polynomial representations on $Omega_S$, $Delta_b g$ is not identically zero on $Omega_S$, so there exists $a = (a_1, dots, a_D) in Omega_S$ such that
$ delta := (Delta_b g)(a) = sum_(T subset.eq [D]) (-1)^(|T|) g(a_([D] without T), b_T) != 0. $
If $a_i = b_i$ for any $i in [D]$, then $(I - ev_(x_i = b_i)) h$ vanishes at $x_i = b_i$, forcing $delta = 0$, a contradiction. Thus $a_i != b_i$ for every $i in [D]$. Crucially, we do *not* shrink the alphabets $A_i$ to ${a_i, b_i}$.

*Step 3: Doubled-alphabet complex Fourier Dirac operator.*
For each $i in [D]$, set $q_i := m_i - 1 >= 1$, and define two $q_i$-element subsets of $A_i$:
$ A_i^+ := A_i without {b_i}, wide A_i^- := A_i without {a_i}. $
Note that $a_i$ belongs only to $A_i^+$, $b_i$ belongs only to $A_i^-$, and every intermediate symbol $x_i in A_i without {a_i, b_i}$ belongs to *both* $A_i^+$ and $A_i^-$. Form the $2 q_i$-element signed copy set
$ V_i := (A_i^+ times {+}) union.sq (A_i^- times {-}). $
Fix arbitrary bijections indexing $A_i^+ <-> {0, dots, q_i - 1}$ and $A_i^- <-> {0, dots, q_i - 1}$. On $CC^(V_i) tilde.equiv CC^(q_i) plus.o CC^(q_i)$, define the $2 q_i times 2 q_i$ Hermitian matrices
$ Z_i := mat(I_(q_i), 0; 0, -I_(q_i)), wide D_i := mat(0, F_i; F_i^*, 0), wide (F_i)_(r, s) := exp((2 pi i r s) / q_i) quad (0 <= r, s < q_i). $
By the geometric sum $sum_(s=0)^(q_i - 1) exp(2 pi i (r - r') s \/ q_i) = q_i delta_(r, r')$, we have $F_i F_i^* = F_i^* F_i = q_i I_(q_i)$, and therefore
$ D_i^* = D_i, wide D_i^2 = q_i I_(2 q_i), wide D_i Z_i = mat(0, -F_i; F_i^*, 0) = -Z_i D_i. $
Moreover, every entry of $F_i$ has unit modulus $|(F_i)_(r, s)| = 1$.

Now form the product vertex set $V := V_1 times dots.c times V_D$, and on $CC^V tilde.equiv times.o.big_(i=1)^D CC^(V_i)$ define
$ Z := times.o.big_(i=1)^D Z_i, wide D := sum_(i=1)^D c_i T_i, wide "where" quad T_i := Z_(<i) times.o D_i times.o I_(>i), $
with $Z_(<i) := Z_1 times.o dots.c times.o Z_(i-1)$ and $I_(>i) := I_(2 q_(i+1)) times.o dots.c times.o I_(2 q_D)$. Each $T_i$ is Hermitian with $T_i^2 = I_(<i) times.o D_i^2 times.o I_(>i) = q_i I$. For $1 <= i < j <= D$,
$ T_i T_j = I_(<i) times.o (D_i Z_i) times.o Z_((i, j)) times.o D_j times.o I_(>j) = -I_(<i) times.o (Z_i D_i) times.o Z_((i, j)) times.o D_j times.o I_(>j) = -T_j T_i, $
so the summands pairwise anticommute. Hence $D$ is Hermitian and satisfies
$ D^2 = sum_(i=1)^D c_i^2 T_i^2 = (sum_(i=1)^D c_i^2 q_i) I = M I, wide D Z = -Z D. $

*Step 4: Signed-copy lifting, exact cancellation, and cut submatrix norm.*
Let $pi : V -> Omega_S$ be the projection forgetting copy signs: $pi((x_1, sigma_1), dots, (x_D, sigma_D)) := (x_1, dots, x_D)$, and lift $g$ to $tilde(g) : V -> {0, 1}$ via $tilde(g)(v) := g(pi(v))$. Each vertex $v = ((x_1, sigma_1), dots, (x_D, sigma_D)) in V$ has global sign $sigma(v) := product_(i=1)^D sigma_i in {+, -}$, which is precisely the diagonal entry $Z_(v, v)$. Partition $V$ into four disjoint sets $V_b^sigma := {v in V : tilde(g)(v) = b " and " sigma(v) = sigma}$ for $b in {0, 1}$ and $sigma in {+, -}$. Grouping by fibers of $pi$,
$ |V_1^+| - |V_1^-| = sum_(v in V) sigma(v) g(pi(v)) = sum_(x in Omega_S) g(x) product_(i=1)^D (sum_(sigma_i : (x_i, sigma_i) in V_i) sigma_i). $
For each coordinate $i$, the inner sum equals $+1$ if $x_i = a_i$, $-1$ if $x_i = b_i$, and $+1 + (-1) = 0$ if $x_i in A_i without {a_i, b_i}$. Every word containing an intermediate symbol therefore cancels identically, leaving only $x in product_(i=1)^D {a_i, b_i}$:
$ |V_1^+| - |V_1^-| = sum_(T subset.eq [D]) (-1)^(|T|) g(a_([D] without T), b_T) = delta != 0. $
Replacing $Z$ by $-Z$ if necessary (which swaps the global labels $+$ and $-$ while preserving $D^2 = M I$ and $D Z = -Z D$), we may assume $|V_1^+| > |V_1^-|$.

Since $D Z = -Z D$, the operator $D$ maps the $+1$-eigenspace $CC^(V_1^+ union.sq V_0^+)$ into the $-1$-eigenspace $CC^(V_1^- union.sq V_0^-)$. Consider the linear map $P_(V_1^-) D|_(CC^(V_1^+)) : CC^(V_1^+) -> CC^(V_1^-)$ obtained by applying $D$ and projecting onto $V_1^-$. Because $dim CC^(V_1^+) = |V_1^+| > |V_1^-| = dim CC^(V_1^-)$, there exists a nonzero kernel vector $v in CC^(V_1^+) without {0}$ such that $(D v)|_(V_1^-) = 0$. Consequently, $D v$ is supported entirely on $V_0^-$. Let $C in CC^(V_0^- times V_1^+)$ be the submatrix of $D$ with rows indexed by $V_0^-$ and columns indexed by $V_1^+$. Since $D$ is Hermitian and $D^2 = M I$,
$ ||C v||_2^2 = ||D v||_2^2 = v^* D^* D v = v^* D^2 v = M ||v||_2^2, $
and therefore $||C||_opnorm >= sqrt(M)$.

*Step 5: Fiber-grouped partial-matching bound.*
Group the rows $V_0^-$ by fibers $V_0^-(x) := {v in V_0^- : pi(v) = x}$ ($x in g^(-1)(0)$) and the columns $V_1^+$ by fibers $V_1^+(y) := {v' in V_1^+ : pi(v') = y}$ ($y in g^(-1)(1)$), and let $C_(x, y) in CC^(V_0^-(x) times V_1^+(y))$ be the corresponding block of $C$. Note that $x != y$ since $g(x) = 0 != 1 = g(y)$ (a same-symbol change never crosses the output cut).

Consider any $v = ((x_1, sigma_1), dots, (x_D, sigma_D)) in V_0^-(x)$ and $v' = ((y_1, tau_1), dots, (y_D, tau_D)) in V_1^+(y)$. By definition of $D = sum_(i=1)^D c_i Z_(<i) times.o D_i times.o I_(>i)$, the entry $D_(v, v')$ can be nonzero only if $v$ and $v'$ agree in all coordinates $j != i$ (both symbol and sign: $(x_j, sigma_j) = (y_j, tau_j)$ for all $j != i$) for some $i in [D]$, and satisfy $sigma_i = -tau_i$ (as $D_i$ is purely off-diagonal between $+$ and $-$ copies). Therefore:
- If $d_H (x, y) >= 2$, then $C_(x, y) = 0$.
- If $d_H (x, y) = 1$, let $i in [D]$ be the unique coordinate with $x_i != y_i$. Only the $i$-th summand $c_i T_i$ can contribute. Given $v' in V_1^+(y)$, the copy labels $(sigma_j)_(j != i) = (tau_j)_(j != i)$ and $sigma_i = -tau_i$ are *uniquely determined*, so at most one $v in V_0^-(x)$ satisfies $(C_(x, y))_(v, v') != 0$. Symmetrically, given $v in V_0^-(x)$, at most one $v' in V_1^+(y)$ satisfies $(C_(x, y))_(v, v') != 0$. Hence $C_(x, y)$ is a *partial matching* (at most one nonzero entry per row and per column), and every nonzero entry has modulus
  $ |(C_(x, y))_(v, v')| = |c_i| dot |(plus.minus 1)| dot |(F_i)_(r, s)| = |c_i| = A_c (g)_(x, y). $
  For any vector $u_y in CC^(V_1^+(y))$, summing over matched pairs gives $||C_(x, y) u_y||_2^2 <= A_c (g)_(x, y)^2 ||u_y||_2^2$, so $||C_(x, y)||_opnorm <= A_c (g)_(x, y)$ for *every* pair $(x, y) in g^(-1)(0) times g^(-1)(1)$.

Now let $w = (w_x)_(x in g^(-1)(0)) in CC^(V_0^-)$ and $u = (u_y)_(y in g^(-1)(1)) in CC^(V_1^+)$ be arbitrary vectors, and define nonnegative vectors $tilde(w), tilde(u) in RR_(>= 0)^(Omega_S)$ by $tilde(w)_x := ||w_x||_2$ for $x in g^(-1)(0)$ (else $0$) and $tilde(u)_y := ||u_y||_2$ for $y in g^(-1)(1)$ (else $0$). Then $||tilde(w)||_2 = ||w||_2$, $||tilde(u)||_2 = ||u||_2$, and
$ |w^* C u| <= sum_(x in g^(-1)(0)) sum_(y in g^(-1)(1)) ||C_(x, y)||_opnorm ||w_x||_2 ||u_y||_2 <= sum_(x, y in Omega_S) A_c (g)_(x, y) tilde(w)_x tilde(u)_y = tilde(w)^T A_c (g) tilde(u) <= ||A_c (g)||_opnorm ||w||_2 ||u||_2. $
Taking the supremum over unit vectors $w, u$ yields
$ sqrt(M) <= ||C||_opnorm <= ||A_c (g)||_opnorm = lambda_c (g) <= lambda_c (f_b) <= lambda_c (f). $
Squaring both sides establishes Part 1: $lambda_c (f)^2 >= sum_(i in S) c_i^2 (m_i - 1)$.

*Step 6: Deduction of Parts 2 and 3.*
Setting $c = bold(1)$ in Part 1 and combining with $lambda(f) <= s(f)$ gives $s(f) >= lambda(f) >= sqrt(sum_(i in S) (m_i - 1))$ for every nonzero monomial support $S$ of $f$ (or of any $f_b$). For $f = 0$ the degree and both sensitivities vanish, so the degree bounds hold directly. Otherwise, choosing $mu$ to be a *maximum-total-degree* nonzero monomial of $f$ (so $sum_(i in S) mu_i = deg(f)$ and $1 <= mu_i <= m_i - 1$ for all $i in S$) gives
$ sum_(i in S) (m_i - 1) >= sum_(i in S) mu_i = deg(f), $
proving $s(f) >= lambda(f) >= sqrt(deg(f))$ (Part 2). When $B = {0, 1}$, combining Part 1 at $c = bold(1)$ with the rectangular Schur bound $s_0 (f) s_1 (f) >= lambda(f)^2$ yields $s_0 (f) s_1 (f) >= lambda(f)^2 >= sum_(i in S) (m_i - 1)$, and choosing a maximum-total-degree nonzero monomial gives $s_0 (f) s_1 (f) >= lambda(f)^2 >= deg(f)$ (Part 3). #qed

*Proof of Corollary 1.*
When $A_1 = dots.c = A_n = A$ ($|A| = m >= 2$), for each attained $b in B$ choosing a nonzero monomial of $f_b$ whose support $S$ attains $|S| = degvar(f_b)$ gives $lambda(f)^2 >= (m - 1) degvar(f_b)$ by Theorem 1. For an unused label the indicator is zero, so this bound follows from $degvar(0) = 0$. Taking the maximum over $b in B$ and using $max_(b in B) degvar(f_b) >= degvar(f)$ (since $f = sum_(b in B) b dot f_b$) together with $degvar(f) >= ceil(deg(f)\/(m - 1)) >= deg(f)\/(m - 1)$ and $s(f) >= lambda(f)$ (resp. $s_0 (f) s_1 (f) >= lambda(f)^2$ for $B = {0, 1}$) yields both chains of inequalities. #qed

= Tight upper bound: Imbalanced $m$-ary Tribes

We now prove Theorem 2 by constructing, for every $m >= 2$ and every $ell >= 1$, an explicit function $F_(m, ell) : A^n -> B$ achieving exact equality $s(F_(m, ell)) = lambda(F_(m, ell)) = sqrt(deg(F_(m, ell)))$.

*Proof of Theorem 2.*
Fix $m >= 2$, $ell >= 1$, $n >= ell^2(m - 1)$, an arbitrary distinguished element $a_0 in A$, and two distinct elements $b_0, b_1 in B$. Set $k := ell(m - 1)$, so that $k ell = ell^2(m - 1) <= n$. Partition the first $k ell$ coordinates ${1, dots, k ell}$ into $k$ pairwise disjoint blocks $P_1, dots, P_k$, each of size $|P_j| = ell$:
$ P_j := { (j - 1) ell + 1, dots, j ell } quad (j in [k]). $
Define the *Imbalanced $m$-ary Tribes* function $F_(m, ell) : A^n -> B$ by
$ F_(m, ell)(x_1, dots, x_n) := cases(b_1 & "if" exists j in [k] "such that" x_i = a_0 "for all" i in P_j\,, b_0 & "otherwise." ) $
(Any remaining coordinates $i > k ell$ are dummy variables.)

1. *Exact polynomial degree:* For each coordinate $i in [k ell]$, the univariate indicator of $a_0$ on $A$ is the Lagrange basis polynomial $[x_i = a_0] = product_(a in A without {a_0}) (x_i - a)\/(a_0 - a)$, which has degree $m - 1$ and nonzero leading coefficient $alpha := product_(a in A without {a_0}) (a_0 - a)^(-1) != 0$. For each block $j in [k]$, the block indicator $B_j (x) := product_(i in P_j) [x_i = a_0]$ has individual degree $m - 1$ in every $x_i$ ($i in P_j$), total degree $ell(m - 1)$, and unique maximum-degree term $alpha^ell product_(i in P_j) x_i^(m - 1)$. Because the blocks $P_1, dots, P_k$ are pairwise disjoint, the real polynomial
   $ P(x) := b_0 + (b_1 - b_0) (1 - product_(j=1)^k (1 - B_j (x))) $
   has individual degree at most $m - 1$ in every variable and agrees with $F_(m, ell)$ on $A^n$, so $P$ is the unique canonical polynomial representation of $F_(m, ell)$. Expanding $product_(j=1)^k (1 - B_j (x))$, the unique maximum-degree term is $(-1)^(k - 1) (b_1 - b_0) alpha^(k ell) product_(i=1)^(k ell) x_i^(m - 1)$, whose coefficient is nonzero since $b_1 != b_0$ and $alpha != 0$. Therefore
   $ deg(F_(m, ell)) = k ell (m - 1) = ell^2 (m - 1)^2. $

2. *Exact combinatorial and spectral sensitivity:* Fix any input $x in A^n$. Dummy coordinates $i > k ell$ never affect $F_(m, ell)(x)$.
   - *Case 1: $F_(m, ell)(x) = b_0$.* Every block $P_j$ contains at least one index $i in P_j$ with $x_i != a_0$. Modifying a single coordinate $x_i$ ($i in P_j$) changes the output to $b_1$ if and only if $i$ is the *unique* index in $P_j$ with $x_i != a_0$ *and* $x_i$ is changed to the *unique* value $a_0$. Hence each block contributes at most $1$ sensitive neighbor, giving $s_x (F_(m, ell)) <= k = ell(m - 1)$, attained whenever each block has exactly one non-$a_0$ entry (possible since $m >= 2$).
   - *Case 2: $F_(m, ell)(x) = b_1$.* If two or more blocks are all-$a_0$, then $s_x (F_(m, ell)) = 0$. If a *unique* block $P_(j^*)$ is all-$a_0$, then changing any coordinate $i in P_(j^*)$ to any of the $m - 1$ elements of $A without {a_0}$ flips the output to $b_0$, while changing any coordinate outside $P_(j^*)$ preserves $b_1$. Hence $s_x (F_(m, ell)) = |P_(j^*)|(m - 1) = ell(m - 1)$, attained when $P_1$ is all-$a_0$ and $P_2, dots, P_k$ each contain a non-$a_0$ entry.

   Combining both cases gives $s(F_(m, ell)) = ell(m - 1) = sqrt(deg(F_(m, ell)))$, and when $B = {0, 1}$ (with $b_0 = 0, b_1 = 1$), $s_0 (F_(m, ell)) = s_1 (F_(m, ell)) = ell(m - 1)$. Finally, sandwiching Theorem 1 between $sqrt(deg(F_(m, ell)))$ and $s(F_(m, ell))$ forces $lambda(F_(m, ell)) = ell(m - 1)$ as well: all three quantities coincide identically. #qed

*Remark 2 (Why balancing $s_0$ and $s_1$ closes the upper-bound gap).*
In a balanced $m$-ary Tribes construction with $k = ell$ blocks of size $ell$ (as in \[1, Proposition 4.3\]), $s_0 = ell$, $s_1 = ell(m - 1)$, and $deg = ell^2(m - 1)$, giving $s = sqrt((m - 1) deg)$. Increasing the number of blocks to $k = ell(m - 1)$ raises $s_0$ to $ell(m - 1)$ without increasing $s_1$, while multiplying $deg$ by $m - 1$ to $ell^2(m - 1)^2$, dropping $s\/sqrt(deg)$ from $sqrt(m - 1)$ down to exactly $1$.

= Elementary coding-theoretic route: Hamming-code covering lifts

Although Theorem 1 achieves the exact constant $1$ directly via complex Fourier duplication, it is also instructive to record our purely coding-theoretic proof of Theorem 3, which eliminates the $m$-dependence using only binary Hamming/Simplex codes and Huang's binary theorem as a black box.

*Lemma 1 (Asymmetric Huang Sensitivity Theorem \[3, 4, 5\]).*
_For every Boolean function $G : {0, 1}^N -> {0, 1}$, $s_0 (G) dot s_1 (G) >= deg(G)$._

(This is a special case of Theorem 1 at $m_i = 2$, and is also directly proved in two lines from Huang's signed hypercube matrix $A_d$ \[3\] via the two-sided $ell_infinity$ eigenvector estimate on $U = U_0 union.sq U_1$ \[4, 5\].)

*Lemma 2 (Support-Preserving Power-of-Two Subgrid Reduction).*
_Let $f : A_1 times dots.c times A_n -> {0, 1}$ ($|A_i| = m_i >= 2$) have a nonzero monomial $product_(i=1)^n x_i^(mu_i)$ with support $S = {i : mu_i >= 1}$ ($|S| = D >= 1$). Then there exist constants $c_j in A_j$ ($j in.not S$) and subsets $A'_i subset.eq A_i$ of size $m'_i := 2^(floor(log_2 m_i))$ ($i in S$) such that $g(x_S) := f(x_S, c_(overline(S)))$ on $product_(i in S) A'_i$ satisfies $s_0 (g) <= s_0 (f)$, $s_1 (g) <= s_1 (f)$, and has a nonzero full-support monomial $product_(i in S) x_i^(gamma_i)$ ($gamma_i >= 1$ for all $i in S$)._

*Proof.*
Relabel so $S = [D]$, and fix $c_(overline(S))$ exactly as in Step 1 of Theorem 1 to obtain $g_0 : product_(i=1)^D A_i -> {0, 1}$ with a full-support monomial. Inductively for $r = 1, dots, D$, write $g_(r-1) (x_1, dots, x_D) = sum_beta x_(-r)^beta P_beta (x_r)$. For $beta^* = (gamma_i)_(i != r)$ (all entries $>= 1$), $P_(beta^*) (x_r)$ has a nonzero term $x_r^(gamma_r)$ ($gamma_r >= 1$), so it is non-constant on $A_r$; pick distinct $a_r, b_r in A_r$ with $P_(beta^*) (a_r) != P_(beta^*) (b_r)$. Choose any $A'_r subset.eq A_r$ of size $m'_r >= 2$ containing ${a_r, b_r}$. The interpolating polynomial $tilde(P)_(beta^*)$ on $A'_r$ still separates $a_r$ and $b_r$, hence is non-constant, preserving a full-support monomial. Setting $g := g_D$ completes the induction. #qed

*Lemma 3 (Hamming-Code Covering Lift).*
_Let $m'_i := 2^(k_i)$ and $N_i := m'_i - 1$ ($k_i >= 1$, $i in [D]$), and let $g : product_(i=1)^D A'_i -> {0, 1}$ ($|A'_i| = m'_i$) have a nonzero full-support monomial. Then there exists $G : {0, 1}^(sum_(i=1)^D N_i) -> {0, 1}$ with $s_0 (G) = s_0 (g)$, $s_1 (G) = s_1 (g)$, and $deg(G) >= sum_(i=1)^D m'_i\/2$._

*Proof.*
Fix bijections $tau_i : FF_2^(k_i) -> A'_i$ and set $tilde(g)(y_1, dots, y_D) := g(tau_1 (y_1), dots, tau_D (y_D))$ on $Gamma := product_(i=1)^D FF_2^(k_i)$, preserving $s_0$ and $s_1$. Expand $tilde(g)(y) = sum_(u in Gamma) hat(tilde(g))(u) product_(i=1)^D (-1)^(chevron.l u_i, y_i chevron.r)$. Some $u^* = (u_1^*, dots, u_D^*)$ with all $u_i^* != 0$ must satisfy $hat(tilde(g))(u^*) != 0$: otherwise every nonzero term would omit at least one coordinate $x_j$ after transporting back via $tau_i^(-1)$, contradicting the full-support monomial of $g$.

For each $i in [D]$, let $H_i in FF_2^(k_i times N_i)$ be the parity-check matrix of the binary Hamming code of length $N_i = 2^(k_i) - 1$ whose columns are all $2^(k_i) - 1$ nonzero vectors of $FF_2^(k_i)$ \[8\], and define $G(z^((1)), dots, z^((D))) := tilde(g)(H_1 z^((1)), dots, H_D z^((D)))$.
- *Exact sensitivity preservation:* Flipping bit $r in [N_i]$ of $z^((i))$ shifts $H_i z^((i))$ by column $r$ of $H_i$, mapping the hypercube neighborhood of $z$ bijectively onto the Hamming-graph neighborhood of $(H_1 z^((1)), dots, H_D z^((D)))$. Since each $H_i$ has full row rank $k_i$, the map is surjective, so $s_0 (G) = s_0 (tilde(g)) = s_0 (g)$ and $s_1 (G) = s_1 (tilde(g)) = s_1 (g)$.
- *Degree lower bound via the Simplex code:* Substituting $y_i = H_i z^((i))$ gives $G(z) = sum_(u in Gamma) hat(tilde(g))(u) product_(i=1)^D (-1)^(chevron.l H_i^T u_i, z^((i)) chevron.r)$. Since each $H_i^T$ is injective, the characters are pairwise distinct (zero cancellation), so the Fourier coefficient at $w^* := (H_1^T u_1^*, dots, H_D^T u_D^*)$ is $hat(tilde(g))(u^*) != 0$. Each $H_i^T u_i^*$ is a nonzero codeword of the dual *Simplex code*, which has exact Hamming weight $2^(k_i - 1) = m'_i\/2$ \[8\]. Hence $deg(G) >= wt(w^*) = sum_(i=1)^D m'_i\/2$. #qed

*Proof of Theorem 3.*
Combining Lemmas 1–3 gives $s_0 (f) s_1 (f) >= s_0 (G) s_1 (G) >= deg(G) >= sum_(i in S) m'_i\/2$ for every Boolean-valued $f : Omega -> {0, 1}$ and nonzero monomial support $S$. Choosing a *maximum-total-degree* nonzero monomial and using $m'_i >= (m_i + 1)\/2 > (m_i - 1)\/2$ yields $s_0 (f) s_1 (f) >= sum_(i in S) m'_i\/2 > (1\/4) deg(f)$ whenever $deg(f) >= 1$. For constant $f$, both sides of the non-strict sensitivity bound vanish. For general nonconstant $f : Omega -> B$, picking $b in B$ with $deg(f_b) >= deg(f)$ gives $s(f) >= sqrt(s_0 (f_b) s_1 (f_b)) > (1\/2) sqrt(deg(f))$ (and $> (1\/sqrt(2)) sqrt(deg(f))$ when $m_i = 2^k$). #qed

*Remark 3 (Plotkin-bound barrier for binary linear coverings).*
Suppose a surjective binary linear lift $z |-> H z$ preserves $s(G) <= s(g)$ for every Boolean labeling $g$ of the $2^k$ symbols. Delete zero columns, which never change the symbol. For any nonzero $u in FF_2^k$, take $g(y) = chevron.l u, y chevron.r$ over $FF_2$. Its sensitivity on the complete alphabet graph is $2^(k-1)$, whereas its lift has sensitivity $wt(H^T u)$. Thus *every* nonzero codeword has weight at most $2^(k-1)$. If the minimum attains this bound, summing the weights over $u$ gives $N dot 2^(k-1) = (2^k - 1) 2^(k-1)$ for the remaining length $N$. The column multiplicity function then has Walsh transform $N$ at zero and $N - 2 wt(H^T u) = -1$ elsewhere. Fourier inversion gives one copy of each nonzero column, precisely the Simplex code up to permutation. This gives the sharp Plotkin bound \[8\] in the setting of Lemma 3.

= Computational verification and open problems

== Computational verification

The Lean project proves Theorem 1, Corollary 1 and Theorem 2, including the minimum-degree characterization and sharp examples. It derives the inequalities of Theorem 3 from Theorem 1, not by the alternative coding argument. The accompanying `verify_mary_sensitivity.py` checks finite examples. It combines rational interpolation and integer Walsh transforms with floating-point spectral computations and numerical interpolation in the exhaustive small-grid tests:

1. *Direct verification of the Fourier-duplication operator (Theorem 1):* Explicitly constructs $V_i, Z_i, D_i, Z, D$, and the cut submatrix $C$ on heterogeneous grids (`[3, 4]`, `[3, 5]`, `[2, 3, 4]`, `[3, 3, 3]`) with unit, mixed-sign, and zero-entry weights ($25$ full-support tests), verifying $D^* = D$, $D^2 = M I$, $D Z = -Z D$, exact integer cancellation $|V_1^+| - |V_1^-| = delta$, the fiber-grouped partial-matching property on every $(x, y)$ block, and $sqrt(M) <= ||C||_opnorm <= lambda_c (g)$.
2. *Weighted and unweighted spectral sensitivity on heterogeneous non-equally-spaced grids (Theorem 1):* Uses exact rational (`Fraction`) tensor-product Vandermonde inversion on grids of sizes `[3, 5]`, `[3, 3, 3]`, and `[6, 6]`, testing constant edge cases ($deg = 0$, $lambda_c = s_0 = s_1 = s = 0$) and $50$ random functions per grid ($|B| = 2$ and $|B| = 4$) across multiple weight vectors and *every* nonzero monomial, confirming $lambda_c (f)^2 >= sum_(i in S) c_i^2 (m_i - 1)$, $s(f)^2 >= lambda(f)^2 >= deg(f)$, and (for $|B| = 2$) $s_0 (f) s_1 (f) >= lambda(f)^2 >= deg(f)$.
3. *Exhaustive verification on small Hamming graphs:* Verifies *every* non-constant Boolean function on $H(2, 3)$ ($510$ functions, including full spectral check $lambda(f)^2\/deg(f)$) and $H(2, 4)$ (65,534 functions), finding a minimum ratio of $1.000000$ in all cases.
4. *Imbalanced $m$-ary Tribes (Theorem 2):* Verifies on non-equally-spaced rational alphabets for $(m, ell) in {(2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1)}$ exact equality $deg(F_(m, ell)) = ell^2(m - 1)^2$ and $s_0 = s_1 = s = lambda = ell(m - 1) = sqrt(deg)$.
5. *Hamming-code covering lifts (Theorem 3) and Remarks:* Verifies Simplex weights, injectivity of $H^T$, and local bijectivity for $k in {1, 2, 3, 4}$, $100$ random lifted functions, $c(m) > 1\/2$ for $m in [2, 1000]$, the $"ADDR"_6$ variable-support example ($49 < 70$), and the $"OR"_5$ singleton-monomial example ($M = 1 < 5 = deg("OR"_5)$).

== Open problems

1. *Large induced subgraphs of Hamming graphs:* While Theorem 1 completely resolves the sensitivity-vs-degree question in \[1, §5\], it makes no assertion about the separate induced-subgraph question of \[1, §5\] (determining the minimum maximum degree of induced subgraphs of $H(n, m)$ just above the imbalanced partition threshold of \[1\]). Can the Fourier-duplication method or signed-product techniques \[9\] shed light on that combinatorial threshold?
2. *Extremal functions for weighted spectral sensitivity:* Theorem 2 shows exact tightness of Theorem 1 at unit weights on uniform alphabets $A^n$. Which functions achieve exact equality $lambda_c (f)^2 = sum_(i in S) c_i^2 (m_i - 1)$ for general unequal coordinate weights $c_i$ and unequal alphabet sizes $m_i$?
3. *Other complexity measures on heterogeneous $m$-ary domains:* How do block sensitivity $op("bs")(f)$, certificate complexity $C(f)$, and approximate polynomial degree behave relative to $deg(f)$ and $degvar(f)$ on $A_1 times dots.c times A_n$?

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

\[9\] Z.-M. Hong, H.-J. Lai, and J.-B. Liu. _Induced subgraphs of product graphs and a generalization of Huang's theorem._ Preprint, `arXiv:2001.00730`, Jan. 2020.
