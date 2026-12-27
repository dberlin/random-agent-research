#let author = "Daniel Berlin"
#let title = "Tight Theta(n^(3/2)) Complexity for Multi-Output Planar Arithmetic Circuits and Theta(n^2) for Multi-Output Formulas"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let FF = $bb(F)$
#let RR = $bb(R)$
#let CC = $bb(C)$
#let calB = $cal(B)$
#let rank = $op("rank")$
#let span = $op("span")$
#let rowsp = $op("row")$
#let SizePl = $op("Size")_(upright("planar"))$
#let SizeForm = $op("Size")_(upright("formula"))$
#let Stot = $S_(upright("tot"))$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Tight $Theta(n^(3\/2))$ Complexity for Multi-Output Planar Arithmetic Circuits \
    and $Theta(n^2)$ for Multi-Output Formulas
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/planar-arithmetic-circuits")[github.com/dberlin/random-agent-research/planar-arithmetic-circuits]]
]

#v(0.45em)

*Abstract.* We determine the tight asymptotic complexity of computing explicit linear transformations by multi-output planar arithmetic circuits and multi-output arithmetic formulas (allowing arbitrary repetition of input variables, arbitrary fan-in $+ \/ times$ gates, and nonlinear intermediate cancellations under formal-polynomial semantics).
(1) *Planar lower bound (Theorem 1):* Over *every* field $FF$, any multi-output planar arithmetic circuit computing $y = A x$ for a matrix $A in FF^(m times n)$ with pairwise distinct rows and the $(alpha, gamma)$-submatrix-rank property requires size $s >= (alpha sqrt(floor((1 - gamma) n)) \/ 64) m = Omega(m sqrt(n))$. Via a four-line translation-averaging column-basis proof, this yields $Omega(n^(3\/2))$ lower bounds for the character table of *every* finite abelian group $G$ of order $n$ over *every* splitting field $FF$ (in particular, the Walsh–Hadamard transform $H_n$ over every field of $op("char")(FF) != 2$ and the Discrete Fourier Transform $F_n$ over every field containing a primitive $n$-th root of unity), as well as Cauchy matrices ($abs(FF) >= 2 n$) and row-generator matrices $A = G_(upright("col"))^T in FF_q^(K times N)$ of explicit asymptotically good linear codes (e.g., Justesen codes over $FF_2$), improving the $Omega(n^(4\/3))$ bound of Ramya and Shastri (`arXiv:2509.11322`, 2025) by a polynomial factor $n^(1\/6)$.
(2) *Matching planar upper bound (Theorem 2):* For *every* finite abelian group $G$ of order $n = m_1 m_2$ over *every* splitting field $FF$, we construct an explicit fan-in-$2$ multi-output planar linear circuit of size exactly $2 m_1 n + 3 m_2 n$ with an explicit crossing-free 2D straight-line embedding computing the character table transform $A_G x$ (unifying $F_n$, $H_n$, and all mixed-radix abelian Fourier transforms). For balanced factorizations $m_1, m_2 = Theta(sqrt(n))$—in particular, every square $n = m^2$ (size $5 n^(3\/2)$) and every power of two $n = 2^k$ (size at most $5 n^(3\/2)$, and $(7\/sqrt(2)) n^(3\/2) approx 4.950 n^(3\/2)$ for odd $k$)—this pins down $SizePl (A_G) = Theta(n^(3\/2))$ over every splitting field (in particular $SizePl (H_n) = SizePl (F_n) = Theta(n^(3\/2))$).
(3) *Treewidth-$k$, tight $Theta(n^2)$ multi-output formulas, genus-$g$, and Baur–Strassen (Theorem 3):* Extending the same framework via Robertson–Seymour and Gilbert–Hutchinson–Tarjan separators yields unconditional lower bounds $s >= (alpha floor((1 - gamma) n) \/ (16 (k + 1))) m = Omega(m n \/ k)$ for treewidth-$<= k$ circuits and $s = Omega(m sqrt(n) \/ sqrt(g + 1))$ for orientable genus-$<= g$ circuits. At $k = 1$ (multi-output arithmetic formulas), this removes the $log n$ factor from Ramya and Shastri's $Omega(n^2 \/ log n)$ bound, establishing tight $Theta(n^2)$ complexity, an unconditional $Omega(sqrt(n))$ separation between multi-output planar circuits and multi-output formulas on all balanced abelian character tables ($H_n, F_n$, etc.), and sharpened Baur–Strassen failures of $Omega(n^(3\/2))$ (planar) and $Omega(n^2)$ (multi-output formulas).

= Introduction, model, and main results

Understanding how topological constraints on the underlying graph of an arithmetic circuit govern its computational power is a central question in algebraic complexity. When each input variable is allowed to appear only once (*read-once* or *unilective* circuits), Lipton and Tarjan \[5\] and Valiant \[12\] already showed that planar circuits computing explicit $n$-output linear maps require $Omega(n^2)$ size. In the far more powerful *multilective* model—where input variables may be repeated at arbitrarily many input leaves—the complexity drops sharply, and proving superlinear lower bounds requires controlling information flow simultaneously across many overlapping regions.

== Circuit model and formal-polynomial semantics

Let $FF$ be an arbitrary field. A *multi-output arithmetic circuit* $C$ over $FF$ computing $m$ polynomials $f_1, dots, f_m in FF[x_1, dots, x_n]$ is a directed acyclic graph (DAG) $G = (V, E)$ of size $s := abs(V)$ such that:
- Each source (vertex of in-degree $0$) is labeled either by an input variable $x_i$ ($i in [n]$) or by a field constant $c in FF$. Input variables may appear at arbitrarily many sources (multilective model).
- Each internal vertex $v in V$ is either a *weighted addition gate*, computing $P_v = sum_(u -> v) alpha_(u, v) P_u$ with $alpha_(u, v) in FF$, or a *multiplication gate*, computing $P_v = product_(u -> v) P_u$, both of arbitrary fan-in (our lower bounds allow unbounded fan-in; our upper bound uses fan-in at most $2$).
- Designated output vertices $o_1, dots, o_m in V$ satisfy $P_(o_i) = f_i$ as *formal polynomials* in $FF[x_1, dots, x_n]$.

We say that $C$ is *planar* (resp. has *treewidth at most $k$*, or *orientable genus at most $g$*) if the underlying undirected simple graph of $G$ is planar (resp. has treewidth $<= k$, or embeds without crossings on a closed orientable surface of genus $<= g$). Following Ramya and Shastri \[1, Definition 2\], a *multi-output arithmetic formula* is a multi-output arithmetic circuit whose underlying undirected graph is acyclic (a tree or forest, i.e., treewidth $<= 1$); note that internal vertices may be designated as outputs and may have fan-out $>= 2$. A *linear circuit* is an arithmetic circuit containing only weighted addition gates, variable leaves, and constant-$0$ leaves.

== Prior art and positioning

*Ramya and Shastri (2025).* In recent work, Ramya and Shastri \[1\] studied precisely this multilective planar arithmetic circuit model \[1, Definition 3\] and multi-output formula model \[1, Definition 2\]. For any totally regular $n times n$ matrix $M in FF^(n times n)$, they proved:
- *Theorem 40 of \[1\]:* every multi-output planar arithmetic circuit computing $M x$ has size $Omega(n^(4\/3))$;
- *Theorem 44 of \[1\]:* every multi-output arithmetic formula computing $M x$ has size $Omega(n^2 \/ log n)$;
- *Corollaries 45–46 of \[1\]:* corresponding failures of the Baur–Strassen derivative theorem \[11\] for planar circuits ($Omega(n^(4\/3))$) and multi-output formulas ($Omega(n^2 \/ log n)$).

Their planar lower bound stopped at $n^(4\/3)$ because they invoked Savage's partition lemma \[7, Theorem 12\] (\[6, 7\]), which bounds each region's separator individually by $O(sqrt(s))$ rather than bounding the *sum* of all region boundaries by $O(s \/ sqrt(r))$ via planar $r$-divisions. Their formula bound lost a $log n$ factor from a balanced binary recursion tree of depth $O(log n)$.

*Turán (1995) in Boolean complexity.* In the *Boolean* circuit model, György Turán \[2\] proved an $Omega(n log n)$ lower bound for a single-output decision problem and an $Omega(n^(3\/2))$ lower bound for an explicit multi-output Boolean function computed by multilective planar Boolean circuits, using planar separators and crossing-sequence / information-theoretic arguments. Over $FF_2$, linear circuits are Boolean XOR circuits, so our $FF_2$ instantiation of Theorem 1 parallels Turán's multilective Boolean lower bound. Our contribution is in the general *algebraic* circuit model (with $+$, $times$, arbitrary field constants, and nonlinear intermediate cancellations under formal-polynomial semantics) over *arbitrary fields*—including infinite fields $RR$ and $CC$ where Boolean counting arguments do not apply—together with the matching $O(n^(3\/2))$ explicit planar linear circuit upper bound for $F_n$ and $H_n$ (Theorem 2), the tight $Theta(n^2)$ characterization for multi-output formulas, the treewidth-$k$ and genus-$g$ generalizations, and the sharpened Baur–Strassen failures (Theorem 3).

*Planar $r$-divisions (Frederickson 1987).* The key graph-theoretic tool replacing Savage's partition lemma is the planar $r$-division of Frederickson \[3\], which decomposes an $s$-vertex planar graph into regions of size at most $r$ whose boundary sizes sum to $O(s \/ sqrt(r))$. Lemma 2 below gives a completely self-contained, degree-unrestricted proof via recursive Lipton–Tarjan separators \[4, Theorem 4\] with an explicit constant $64 s \/ sqrt(r)$.

== Main results

#block(breakable: false)[
#align(center)[
#set text(size: 8.3pt)
#set par(justify: false)
#table(
  columns: (1.58in, 1.48in, 1.85in, 1.59in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Circuit class*], [*Previous SOTA \[1\]*], [*This paper*], [*Tightness / notes*],
  [Planar arithmetic circuits (multilective)], [$Omega(n^(4\/3))$ (\[1, Thm 40\])], [$Omega(m sqrt(n))$ (Thm 1); $O(n^(3\/2))$ for abelian $A_G$ (Thm 2)], [*Tight $Theta(n^(3\/2))$* for balanced $n = m_1 m_2$ ($H_n, F_n$, all abelian $A_G$ over splitting $FF$)],
  [Multi-output formulas (treewidth $<= 1$)], [$Omega(n^2 \/ log n)$ (\[1, Thm 44\])], [$Omega(m n)$ (Thm 3, $k = 1$)], [*Tight $Theta(n^2)$* ($m = n$); $Omega(sqrt(n))$ gap vs. planar],
  [Treewidth $<= k$ circuits], [—], [$Omega(m n \/ k)$ (Thm 3)], [Valid for all $n, m, k >= 1$],
  [Genus $<= g$ circuits], [—], [$Omega(m sqrt(n) \/ sqrt(g + 1))$ (Thm 3)], [Valid for all $n, m, g >= 0$],
  [Baur–Strassen failure (planar / formula)], [$Omega(n^(4\/3))$ / $Omega(n^2 \/ log n)$ (\[1, Cors. 45–46\])], [$Omega(n^(3\/2))$ / $Omega(n^2)$ (Cor. 3.1)], [Polynomial & $log n$ improvements],
)
#v(0.15em)
#text(size: 8.1pt)[*Table 1:* Comparison of multi-output arithmetic circuit bounds with Ramya–Shastri (`arXiv:2509.11322`, 2025).]
]
]

*Definition 1.1 ($(alpha, gamma)$-Submatrix-Rank Property).* Let $alpha in (0, 1]$ and $gamma in (0, 1)$. A matrix $A in FF^(m times n)$ has the *$(alpha, gamma)$-submatrix-rank property* if for every row subset $O subset.eq [m]$ with $abs(O) <= floor((1 - gamma) n)$ and every column subset $S subset.eq [n]$ with $abs(S) >= ceil(gamma n)$,
$ rank(A_(O, S)) >= alpha abs(O). $

*Theorem 1 (Unconditional $Omega(n^(3\/2))$ Lower Bound for Multi-Output Planar Arithmetic Circuits).* _Let $A in FF^(m times n)$ have *pairwise distinct rows* and satisfy the $(alpha, gamma)$-submatrix-rank property, and let $n >= 3201 \/ (1 - gamma)$. Then every multi-output planar arithmetic circuit over $FF$ computing $y = A x$ (as formal polynomials) has size_
$ s >= (alpha sqrt(floor((1 - gamma) n))) / 64 dot m. $
_In particular, for $n >= 6402$ (or $n = Omega(1 \/ delta)$ for codes), $s = Omega(n^(3\/2))$ holds for:_
1. _Cauchy matrices $A_(i j) = (alpha_i + beta_j)^(-1)$ over any field with $abs(FF) >= 2 n$ ($m = n, alpha = 1, gamma = 1\/2$): $s >= (sqrt(floor(n\/2)) \/ 64) n$;_
2. _the character table $A_G in FF^(n times n)$ of *any* finite abelian group $G$ of order $n$ over *any* splitting field $FF$ (i.e., $op("char")(FF) divides.not n$ and $FF$ contains a primitive $exp(G)$-th root of unity), with $m = n, alpha = 1\/2, gamma = 1\/2$: $s >= (sqrt(floor(n\/2)) \/ 128) n$. In particular, this holds for $H_n$ ($G = bb(Z)_2^k$) over every field of $op("char")(FF) != 2$ and for $F_n$ ($G = bb(Z)_n$) over every field containing a primitive $n$-th root of unity;_
3. _the row-generator matrix $A = G_(upright("col"))^T in FF_q^(K times N)$ ($m = K = Theta(N)$ outputs, $n = N$ inputs) of any explicit $[N, K, D]_q$ asymptotically good linear code of relative distance $delta = D \/ N > 0$ (e.g., Justesen's 1972 binary code \[10\] over $FF_2$), with $alpha = 1, gamma = 1 - delta \/ 2$: $s >= (sqrt(floor(delta N \/ 2)) \/ 64) K = Omega(sqrt(delta) N^(3\/2))$._

*Theorem 2 (Matching $O(n^(3\/2))$ Planar Linear Circuit Upper Bound for All Finite Abelian Group Character Tables).* _Let $G$ be any finite abelian group of order $n = m_1 m_2$ ($m_1, m_2 >= 1$) and let $FF$ be any splitting field for $G$ (i.e., $op("char")(FF) divides.not n$ and $FF$ contains a primitive $exp(G)$-th root of unity). Then there is an explicit fan-in-$2$ multi-output planar linear circuit over $FF$ of size *exactly* $2 m_1 n + 3 m_2 n$ (admitting an explicit crossing-free 2D straight-line embedding) computing the character-table transform $y = A_G x$ (unifying $F_n$ for $G = bb(Z)_n$, $H_n$ for $G = bb(Z)_2^k$, and all mixed-radix abelian Fourier transforms). Consequently, for every balanced factorization $m_1, m_2 = Theta(sqrt(n))$:_
- _for every square $n = m^2$ ($m_1 = m_2 = sqrt(n)$), the size is exactly $5 n^(3\/2)$;_
- _for every power of two $n = 2^k$, choosing $m_1 = m_2 = sqrt(n)$ for even $k$ gives $5 n^(3\/2)$, and choosing $m_1 = sqrt(2 n), m_2 = sqrt(n \/ 2)$ for odd $k$ gives $(7 \/ sqrt(2)) n^(3\/2) approx 4.950 n^(3\/2) < 5 n^(3\/2)$._

_Combined with Theorem 1, for every finite abelian group $G$ of order $n = m_1 m_2$ with $m_1, m_2 = Theta(sqrt(n))$ (in particular all squares and powers of two), $SizePl (A_G) = Theta(n^(3\/2))$ over every splitting field $FF$ (in particular $SizePl (H_n) = Theta(n^(3\/2))$ over every field of $op("char")(FF) != 2$ and $SizePl (F_n) = Theta(n^(3\/2))$ over every field containing a primitive $n$-th root of unity)._

*Theorem 3 (Treewidth-$<= k$, Tight $Theta(n^2)$ Multi-Output Formulas, Genus-$<= g$, and Baur–Strassen).* _Let $A in FF^(m times n)$ have pairwise distinct rows and satisfy the $(alpha, gamma)$-submatrix-rank property, and set $r := floor((1 - gamma) n)$._
1. _*Treewidth $<= k$:* For all integers $n, m, k >= 1$, every multi-output arithmetic circuit over $FF$ of treewidth at most $k$ computing $y = A x$ has size_
   $ s >= (alpha r) / (16 (k + 1)) dot m = Omega((m n) / k). $
   _In particular, for $k = 1$ (multi-output arithmetic formulas) and $m = n$, $s = Omega(n^2)$. Since every $n times n$ linear map has a trivial $O(n^2)$-size multi-output formula (one $O(n)$-size binary tree per output), $SizeForm (A) = Theta(n^2)$ is *tight*, yielding an unconditional $Omega(sqrt(n))$ separation between planar arithmetic circuits and multi-output formulas on $H_n$ and $F_n$._
2. _*Orientable genus $<= g$:* Setting $c_g := 6 sqrt(g) + 2 sqrt(2) + 1$, for all integers $n, m >= 1$ and $g >= 0$, every multi-output arithmetic circuit of orientable genus at most $g$ computing $y = A x$ has size_
   $ s >= (alpha sqrt(r)) / (24 c_g) dot m = Omega((m sqrt(n)) / sqrt(g + 1)). $

*Corollary 3.1 (Sharpened Baur–Strassen Failures).* _Over any infinite field $FF$, for the family of single-output polynomials ${f_n}_(n >= 1)$ of Ramya and Shastri \[1, Corollaries 45–46\]—which are computable by single-output formulas (and hence planar circuits) of size $n^(1 + o(1))$ and whose first-order partial derivatives include $M x$ for an explicit totally regular $n times n$ matrix $M in FF^(n times n)$—simultaneously computing all first-order partial derivatives of $f_n$ requires size $Omega(n^(3\/2))$ for multi-output planar arithmetic circuits and size $Omega(n^2)$ for multi-output arithmetic formulas, sharpening \[1, Corollaries 45–46\] from $Omega(n^(4\/3))$ and $Omega(n^2 \/ log n)$._

= Core lemmas: homogenization, $r$-divisions, and rank bottleneck

Our lower bounds factor cleanly into three self-contained lemmas: eliminating nonlinear gates without changing the underlying DAG (Lemma 1), decomposing the DAG into small regions with small total boundary (Lemma 2), and bounding the submatrix rank of outputs inside a region by its boundary size (Lemma 3).

*Lemma 1 (Planarity-Preserving Degree-1 Homogenization).* _Let $C$ be any multi-output arithmetic circuit over an arbitrary field $FF$ on DAG $G = (V, E)$ computing $m$ homogeneous linear forms $y_i = (A x)_i$ ($i in [m]$) under formal-polynomial semantics in $FF[x_1, dots, x_n]$. Then there exists a linear circuit $C'$ on the *exact same DAG* $G = (V, E)$ (preserving size, planarity, treewidth, and genus) computing the exact same linear forms $y = A x$._

*Proof.* For each vertex $v in V$, write its formal polynomial $P_v (x) in FF[x_1, dots, x_n]$ uniquely as
$ P_v (x) = c_v + L_v (x) + H_v (x), $
where $c_v := P_v (0) in FF$ is the constant term, $L_v (x)$ is the homogeneous degree-$1$ part, and $H_v (x)$ consists of all monomials of total degree at least $2$. We verify by induction on topological order that $L_v$ is a fixed $FF$-linear combination of the degree-$1$ parts of $v$'s in-neighbors:
- *Variable or constant leaf:* If $v$ is labeled by $x_i$, then $L_v = x_i$; if $v$ is labeled by a constant $c in FF$ (including $c = 0$), then $L_v = 0$.
- *Weighted addition gate:* If $P_v = sum_(j=1)^d alpha_j P_(u_j)$ (with $P_v = 0$ if $d = 0$), then by linearity of extracting the homogeneous degree-$1$ component, $L_v = sum_(j=1)^d alpha_j L_(u_j)$.
- *Multiplication gate:* If $P_v = product_(j=1)^d P_(u_j)$ with fan-in $d = 0$ (empty product $P_v = 1$), then $L_v = 0$, so $v$ becomes a constant-$0$ leaf. For $d >= 1$, expanding $product_(j=1)^d (c_(u_j) + L_(u_j) + H_(u_j))$ in $FF[x_1, dots, x_n]$ and collecting all terms of total degree $1$ yields
  $ L_v (x) = sum_(j=1)^d beta_(v, j) L_(u_j)(x), quad beta_(v, j) := product_(j' != j) c_(u_(j')) in FF, $
  where an empty product ($d = 1$) equals $1$. Note that if any factor has $c_(u_(j')) = 0$ (for instance, multiplication by a constant-$0$ leaf or by a polynomial with zero constant term), then $beta_(v, j) = 0$ for all $j != j'$, and if two or more factors have zero constant term then $beta_(v, j) = 0$ for every $j$; in every case, $L_v$ is an exact $FF$-linear combination of $L_(u_1), dots, L_(u_d)$.

Replacing every constant leaf (and empty multiplication gate) by a constant-$0$ leaf and every multiplication gate $v$ by a weighted addition gate with fixed field weights $beta_(v, j)$ yields a linear circuit $C'$ on the identical DAG $G = (V, E)$ computing $L_v (x)$ at every vertex $v in V$. Since each output $P_(o_i) = (A x)_i$ is homogeneous of degree $1$, we have $L_(o_i) = (A x)_i$ for every $i in [m]$. #h(1fr) $square$

*Remark 2.1 (Formal-polynomial vs. function semantics).* Lemma 1 works over *every* field $FF$—including $FF_2$—because equality is in the polynomial ring $FF[x_1, dots, x_n]$. Under *function* semantics over a finite field $FF_q$, where $x_i^q = x_i$ as functions $FF_q^n -> FF_q$, degree-$q$ terms can collapse to degree-$1$ functions and degree-$1$ homogenization does not apply directly.

*Lemma 2 (Explicit Degree-Unrestricted Planar $r$-Division, after Frederickson \[3\]).* _Let $G = (V, E)$ be any $s$-vertex planar graph and let $r >= 3200$ be an integer. There exists a family of induced subgraphs (regions) $R_1, dots, R_q$ of $G$ with designated boundary subsets $partial R_j subset.eq V(R_j)$ such that:_
1. _$union.big_(j=1)^q V(R_j) = V(G)$, and $abs(V(R_j)) <= r$ for all $j in [q]$;_
2. _*(Separation Invariant)* for every $j in [q]$, no edge of $G$ connects a vertex in $V(R_j) without partial R_j$ to a vertex in $V(G) without V(R_j)$;_
3. _*(Total Boundary Bound)* $sum_(j=1)^q abs(partial R_j) <= (64 s) / sqrt(r)$._

*Proof.* Planar $r$-divisions with total boundary $O(s \/ sqrt(r))$ were introduced by Frederickson \[3\]; we give a self-contained, degree-unrestricted proof with explicit constant $64$.

*Case $s <= r$:* Take $q = 1$, $R_1 = G$, and $partial R_1 = emptyset$ ($0$ splits). All three properties hold trivially ($0 <= 64 s \/ sqrt(r)$).

*Case $s > r$:* Maintain a collection of region-boundary pairs $(R, partial R)$, initialized to ${(G, emptyset)}$. While some region $(R, partial R)$ has $N := abs(V(R)) > r$, apply the *Lipton–Tarjan Planar Separator Theorem* \[4, Theorem 4\] to the planar induced subgraph $R$: there exists a partition $V(R) = A union.sq B union.sq S$ such that $abs(A), abs(B) <= (2\/3) N$, $abs(S) <= c sqrt(N)$ with $c := 2 sqrt(2)$, and no edge of $R$ connects $A$ to $B$. Replace $(R, partial R)$ by the two child regions
$ R_1 := R[A union S], quad partial R_1 := (partial R inter A) union S; quad R_2 := R[B union S], quad partial R_2 := (partial R inter B) union S. $
Set $N_1 := abs(V(R_1)) = abs(A) + abs(S)$ and $N_2 := abs(V(R_2)) = abs(B) + abs(S)$, so $N_1 + N_2 = N + abs(S)$.

- *Size bounds, termination, and leaf lower bound:* At every internal node of the recursion tree we have $N > r >= 3200$. Since $c = 2 sqrt(2) < 2.8285$, we obtain $abs(S) <= c sqrt(N) < (2.8285 \/ sqrt(3200)) N < 0.05 N$. Hence
  $ N_1, N_2 <= (2 / 3 + 0.05) N < 0.72 N < N, $
  ensuring strict termination. On the other hand, since $N_1 + N_2 = N + abs(S) >= N$, we have $N_1 = N + abs(S) - N_2 > (1 - 0.72) N = 0.28 N$ (indeed, $N_1 = N - abs(B) >= N\/3 > 0.28 N$), and symmetrically $N_2 > 0.28 N$. Because the root has $s > r$ and *every* internal node has $N > r$, every child of an internal node—and therefore *every leaf* of the recursion tree—satisfies $0.28 r < N <= r$ (in particular, $N > r \/ 4$).

- *Separation invariant:* We prove property (2) by induction on the number of splits. The initial pair $(G, emptyset)$ satisfies it vacuously. Suppose $(R, partial R)$ satisfies (2) and $v in V(R_1) without partial R_1 = A without partial R$. Then $v$ has no edge in $G$ to $V(G) without V(R)$ (by the induction hypothesis on $R$) and no edge in $R$ to $B = V(R) without V(R_1)$ (since $S$ separates $A$ from $B$ in $R$). Thus every neighbor of $v$ in $G$ lies in $V(R_1)$. The argument for $R_2$ is symmetric.

- *Total boundary bound:* At each split, since $A$ and $B$ are disjoint,
  $ abs(partial R_1) + abs(partial R_2) = abs(partial R inter A) + abs(partial R inter B) + 2 abs(S) <= abs(partial R) + 2 abs(S). $
  For any node $R$ in the recursion tree, define $Stot (R)$ to be the sum of $abs(S)$ (counted *once* per split) over all internal splits in the subtree rooted at $R$. Summing the boundary inequality over all splits from the root $(G, emptyset)$ gives $sum_(j=1)^q abs(partial R_j) <= 2 Stot (G)$. We prove by induction on $N = abs(V(R))$ that every node $R$ in the recursion tree (which satisfies $N > 0.28 r$) obeys
  $ Stot (R) <= (32 N) / sqrt(r) - 16 sqrt(N). $
  - *Base case (leaf, $0.28 r < N <= r$):* $Stot (R) = 0$, whereas
    $ (32 N) / sqrt(r) - 16 sqrt(N) = sqrt(N) (32 sqrt(N / r) - 16) > sqrt(N) (32 sqrt(0.28) - 16) > 0.93 sqrt(N) > 0. $
  - *Inductive step (internal node, $N > r$):* Write $N_1 = x N$ and $N_2 = y N$, where $x, y in (0.28, 0.72)$ and $x + y = (N + abs(S)) \/ N >= 1$. By concavity of $t |-> sqrt(t)$ on $[0.28, 0.72]$,
    $ sqrt(x) + sqrt(y) >= sqrt(x) + sqrt(1 - x) >= sqrt(0.28) + sqrt(0.72) > 1.3776, $
    so $sqrt(N_1) + sqrt(N_2) > 1.3776 sqrt(N)$. Applying the induction hypothesis to $R_1$ and $R_2$ and using $N_1 + N_2 = N + abs(S)$ gives
    $ Stot (R) = abs(S) + Stot (R_1) + Stot (R_2) <= (32 N) / sqrt(r) + abs(S) (1 + 32 / sqrt(r)) - 16 dot 1.3776 sqrt(N). $
    Since $abs(S) <= 2 sqrt(2) sqrt(N) < 2.8285 sqrt(N)$ and $sqrt(r) >= sqrt(3200) > 56.56$, we have $abs(S) (1 + 32 \/ sqrt(r)) < 4.43 sqrt(N)$, whereas $16 dot 0.3776 sqrt(N) > 6.04 sqrt(N)$. Hence $Stot (R) <= (32 N) \/ sqrt(r) - 16 sqrt(N)$.

  Evaluating at the root $G$ gives $sum_(j=1)^q abs(partial R_j) <= 2 Stot (G) <= (64 s) \/ sqrt(r)$. #h(1fr) $square$

*Lemma 3 (Region Rank-Bottleneck).* _Let $C'$ be a linear circuit on DAG $G = (V, E)$ computing $y = A x$ ($A in FF^(m times n)$), and let $(R_j, partial R_j)$ satisfy the Separation Invariant of Lemma 2 with $abs(V(R_j)) <= r$. Let $O_j subset.eq [m]$ be any set of outputs whose designated output gates lie in $V(R_j)$, and let $I_j subset.eq [n]$ be the set of variables appearing as input leaves in $V(R_j) without partial R_j$. Set $S_j := [n] without I_j$. Then $abs(S_j) >= n - r$ and_
$ rank(A_(O_j, S_j)) <= abs(partial R_j). $

*Proof.* Each variable leaf in $V(R_j) without partial R_j$ contributes at most one index to $I_j$, so $abs(I_j) <= abs(V(R_j) without partial R_j) <= r$ and hence $abs(S_j) >= n - r$. Set all variables $x_i$ ($i in I_j$) to $0$, and write $L_v |_(S_j)$ for the resulting linear form in $x_(S_j)$ computed at vertex $v in V$. Let $W_j := span {L_w |_(S_j) : w in partial R_j}$, so $dim(W_j) <= abs(partial R_j)$. We prove by induction on a topological ordering of $G$ that $L_v |_(S_j) in W_j$ for every $v in V(R_j)$:
1. If $v in partial R_j$, then $L_v |_(S_j) in W_j$ by definition of $W_j$.
2. If $v in V(R_j) without partial R_j$ is a source, then either $L_v = 0$ or $L_v = x_i$ with $i in I_j$, so $L_v |_(S_j) = 0 in W_j$.
3. If $v in V(R_j) without partial R_j$ is an internal linear gate, then by the Separation Invariant every in-neighbor $u$ of $v$ in $G$ lies in $V(R_j)$ and precedes $v$ in topological order; by induction $L_u |_(S_j) in W_j$, hence $L_v |_(S_j) in W_j$.

For every $i in O_j$, the output gate $o_i$ lies in $V(R_j)$, so the $i$-th row of $A_(O_j, S_j)$ (which is the coefficient vector of $L_(o_i) |_(S_j)$) belongs to $W_j$. Thus $rank(A_(O_j, S_j)) <= dim(W_j) <= abs(partial R_j)$. #h(1fr) $square$

= Planar arithmetic circuits: $Omega(n^(3\/2))$ lower bound and matching $O(n^(3\/2))$ upper bound

== Proof of Theorem 1 and explicit instantiations

*Proof of Theorem 1.* If $m = 0$ the bound is trivial; assume $m >= 1$. By Lemma 1, replace $C$ by a planar linear circuit $C'$ on the exact same $s$-vertex planar DAG $G = (V, E)$ computing $y = A x$. Set $r := floor((1 - gamma) n)$; since $n >= 3201 \/ (1 - gamma)$, we have $r >= 3200$. Because the $m$ rows of $A$ are *pairwise distinct*, the $m$ designated output vertices $o_1, dots, o_m in V$ must be pairwise distinct.

Apply Lemma 2 to $G$ with parameter $r$ to obtain regions $(R_1, partial R_1), dots, (R_q, partial R_q)$. First note that $s <= r$ is impossible: if $s <= r$, Lemma 2 gives $q = 1$, $R_1 = G$, and $partial R_1 = emptyset$; picking any subset $O'_1 subset.eq [m]$ of size $min(m, r) >= 1$, Lemma 3 yields $abs(S_1) >= n - r >= ceil(gamma n)$ and $rank(A_(O'_1, S_1)) <= abs(partial R_1) = 0$, contradicting $rank(A_(O'_1, S_1)) >= alpha abs(O'_1) > 0$.

Thus $s > r$. Assign each output $i in [m]$ to one region $R_j$ containing $o_i$, partitioning $[m] = O_1 union.sq dots union.sq O_q$. Because $o_1, dots, o_m$ are pairwise distinct vertices, $abs(O_j) <= abs(V(R_j)) <= r = floor((1 - gamma) n)$ for every $j in [q]$. By Lemma 3, $abs(S_j) >= n - r >= ceil(gamma n)$ and $rank(A_(O_j, S_j)) <= abs(partial R_j)$. Combining this with the $(alpha, gamma)$-submatrix-rank property and summing over $j = 1, dots, q$ via Lemma 2(3) gives
$ m = sum_(j=1)^q abs(O_j) <= 1 / alpha sum_(j=1)^q rank(A_(O_j, S_j)) <= 1 / alpha sum_(j=1)^q abs(partial R_j) <= (64 s) / (alpha sqrt(r)), $
which rearranges to $s >= (alpha sqrt(floor((1 - gamma) n)) \/ 64) m$. #h(1fr) $square$

*Verification of the three explicit instantiations:*
1. *Cauchy matrices ($abs(FF) >= 2 n$):* Choose $2 n$ distinct elements $alpha_1, dots, alpha_n, -beta_1, dots, -beta_n in FF$ and set $A_(i j) = (alpha_i + beta_j)^(-1)$. Every square submatrix of $A$ is nonsingular, so all rows are pairwise distinct and $rank(A_(O, S)) = min(abs(O), abs(S)) = abs(O)$ whenever $abs(O) <= floor(n\/2)$ and $abs(S) >= ceil(n\/2)$. Thus $alpha = 1, gamma = 1\/2$, giving $s >= (sqrt(floor(n\/2)) \/ 64) n$ for $n >= 6402$.
2. *Character tables $A_G$ of arbitrary finite abelian groups $G$ over any splitting field $FF$:* Let $G$ be a finite abelian group of order $n$ and let $FF$ be a splitting field for $G$ ($op("char")(FF) divides.not n$ and $FF$ contains a primitive $exp(G)$-th root of unity), so the character group $hat(G) = op("Hom")(G, FF^times)$ has cardinality $n$ and its character table $A = (chi(g))_(chi in hat(G), g in G) in FF^(n times n)$ is invertible (hence its rows are linearly independent and pairwise distinct). Fix any row subset $O subset.eq hat(G)$ and choose a subset $J subset.eq G$ of $abs(J) = abs(O)$ linearly independent columns of $A_(O, *)$. For every $g in G$, translating $J |-> J + g$ multiplies each row $chi in O$ by the nonzero scalar $chi(g) in FF^times$, i.e., $A_(O, J + g) = op("diag")(chi(g))_(chi in O) A_(O, J)$, so the columns $J + g$ remain linearly independent on $O$. Consequently, for every column subset $S subset.eq G$, the columns indexed by $(J + g) inter S$ are linearly independent in $A_(O, S)$, whence
   $ rank(A_(O, S)) >= max_(g in G) abs((J + g) inter S) >= 1 / n sum_(g in G) abs((J + g) inter S) = (abs(J) dot abs(S)) / n = (abs(O) dot abs(S)) / n. $
   For $abs(S) >= ceil(n\/2)$, this yields $rank(A_(O, S)) >= (1\/2) abs(O)$ ($alpha = 1\/2, gamma = 1\/2$), giving $s >= (sqrt(floor(n\/2)) \/ 128) n$ for $n >= 6402$. In particular, this covers $H_n$ ($G = bb(Z)_2^k$) over every field of $op("char")(FF) != 2$ (whereas over $FF_2$, $H_n$ is the all-ones rank-$1$ matrix with a trivial $O(n)$ planar circuit), $F_n$ ($G = bb(Z)_n$) over every field containing a primitive $n$-th root of unity (including $CC$ and finite fields $FF_q$ with $n divides (q - 1)$), and all mixed-radix finite abelian groups.
3. *Row-generator matrices of explicit good linear codes over any finite field $FF_q$:* Let $C_0 subset.eq FF_q^N$ be an explicit $[N, K, D]_q$ linear code with rate $K \/ N = Theta(1)$ and relative distance $delta = D \/ N > 0$ (for example, Justesen's explicit binary codes \[10\] over $FF_2$). Let $G_(upright("col")) in FF_q^(N times K)$ be a column-generator matrix of $C_0$, and define $A := G_(upright("col"))^T in FF_q^(K times N)$ ($m = K$ outputs, $n = N$ inputs), so that the row space $rowsp(A) = C_0$ has minimum Hamming weight $D = delta N$. (Note that the transpose orientation is essential: a systematic column-generator matrix $G_(upright("col")) = binom(I_K, P)$ fails the submatrix-rank property because $G_(upright("col"))$ has zero submatrices in its top $K$ rows.) Since the $K$ rows of $A$ are linearly independent, they are pairwise distinct. Set $gamma := 1 - delta \/ 2$, so $r = floor((delta \/ 2) N) < D$. For any $S subset.eq [N]$ with $abs(S) >= ceil(gamma N) >= N - r$, we have $abs([N] without S) <= r < D$. Hence no nonzero codeword $v^T A in rowsp(A)$ can vanish identically on $S$, which forces $rank(A_(O, S)) = abs(O)$ for every $O subset.eq [K]$ ($alpha = 1$). Theorem 1 therefore yields $s >= (sqrt(floor(delta N \/ 2)) \/ 64) K = Omega(sqrt(delta) N^(3\/2))$.

== Proof of Theorem 2: explicit crossing-free $O(n^(3\/2))$ planar linear circuits

*Proof of Theorem 2.* Fix any finite abelian group $G$ of order $n = m_1 m_2$ ($m_1, m_2 >= 1$) and any splitting field $FF$ for $G$. We first construct a crossing-free $m times m$ planar matrix-vector grid over any field $FF$, and then assemble $m_1$ disjoint components via a subgroup-coset decomposition of $G$.

*Step 1: Crossing-free $m times m$ planar matrix-vector grid (size $3 m^2 + 2 m$).* Let $M in FF^(m times m)$ be any matrix over any field $FF$. We compute $y = M z$ from inputs $z_0, dots, z_(m-1)$ using fan-in-$2$ linear gates placed at explicit integer 2D coordinates:
- Place $m$ bottom input vertices $B_(0, j)$ carrying $z_j$ at $(4 j, -2)$ for $j in {0, dots, m - 1}$.
- Place $m$ left constant-$0$ leaves $L_(i, 0)$ at $(-2, 4 i)$ for $i in {0, dots, m - 1}$.
- For each cell $(i, j) in {0, dots, m - 1}^2$, let $L_(i, j)$ be the left input ($L_(i, 0)$ if $j = 0$, or $R_(i, j - 1)$ at $(4 j - 3, 4 i)$ if $j >= 1$) and $B_(i, j)$ be the bottom input ($B_(0, j)$ if $i = 0$, or $T_(i - 1, j)$ at $(4 j, 4 i - 3)$ if $i >= 1$). Place three fan-in-$2$ linear gates:
  - $C_(i, j) := L_(i, j) + B_(i, j)$ at $(4 j, 4 i)$, with incoming edges $L_(i, j) -> C_(i, j)$ and $B_(i, j) -> C_(i, j)$;
  - $T_(i, j) := C_(i, j) - L_(i, j) = B_(i, j)$ at $(4 j, 4 i + 1)$, with incoming edges $C_(i, j) -> T_(i, j)$ and $L_(i, j) -> T_(i, j)$;
  - $R_(i, j) := C_(i, j) + (M_(i, j) - 1) B_(i, j) = L_(i, j) + M_(i, j) B_(i, j)$ at $(4 j + 1, 4 i)$, with incoming edges $C_(i, j) -> R_(i, j)$ and $B_(i, j) -> R_(i, j)$.

By induction on $i$ and $j$, $T_(i, j) = z_j$ propagates upward unchanged through column $j$, while $R_(i, j) = sum_(r=0)^j M_(i, r) z_r$ accumulates row $i$ from left to right, so the rightmost gates $R_(i, m - 1)$ compute $(M z)_i$ for all $i in {0, dots, m - 1}$. This algebraic identity holds over *every* field $FF$ (including $FF_2$, where $-1 = 1$).

*Proof of crossing-freeness of the grid:* Partition the drawing into axis-aligned bounding boxes $calB_(i, j) := [x_L (j), 4 j + 1] times [y_B (i), 4 i + 1]$, where $x_L (0) = -2$, $x_L (j) = 4 j - 3$ ($j >= 1$), $y_B (0) = -2$, and $y_B (i) = 4 i - 3$ ($i >= 1$). Adjacent boxes share only boundary segments along $x = 4 j - 3$ (meeting solely at the shared vertex $R_(i, j - 1) = L_(i, j)$) or $y = 4 i - 3$ (meeting solely at $T_(i - 1, j) = B_(i, j)$). Inside $calB_(i, j)$, the six edges consist of four axis-aligned segments meeting only at $C_(i, j) = (4 j, 4 i)$—namely $L_(i, j) -> C_(i, j)$, $B_(i, j) -> C_(i, j)$, $C_(i, j) -> T_(i, j)$, and $C_(i, j) -> R_(i, j)$—plus two open diagonals: $L_(i, j) -> T_(i, j)$ lying strictly inside the open upper-left quadrant $(x_L (j), 4 j) times (4 i, 4 i + 1)$, and $B_(i, j) -> R_(i, j)$ lying strictly inside the open lower-right quadrant $(4 j, 4 j + 1) times (y_B (i), 4 i)$. Since these open quadrants are disjoint from each other and from all four axis-aligned segments, no two edges cross anywhere in the grid. The grid has $m$ bottom inputs, $m$ left zero-leaves, and $3 m^2$ gates.

*Step 2: $m_1$ disjoint components via subgroup-coset decomposition of $G$.* By the fundamental theorem of finite abelian groups (decomposing $G$ into cyclic prime-power summands, or via Sylow subgroups), $G$ possesses a subgroup $H <= G$ of order $abs(H) = m_1$. Choose a transversal ${r_0, dots, r_(m_2 - 1)} subset.eq G$ for the $m_2 = abs(G \/ H)$ cosets of $H$ in $G$, so $G = union.sq_(z=0)^(m_2 - 1) (r_z + H)$.

Partition the $n$ characters $chi in hat(G)$ into fibers according to their restriction $chi|_H = theta in hat(H)$:
$ Phi_theta := {chi in hat(G) : chi|_H = theta} quad (theta in hat(H)). $
Any two characters $chi, chi' in Phi_theta$ agree on $H$, so $chi' chi^(-1)$ descends to a character of $G \/ H$; hence $abs(Phi_theta) <= abs(G \/ H) = m_2$. Since $abs(hat(H)) = m_1$ and $sum_(theta in hat(H)) abs(Phi_theta) = abs(hat(G)) = m_1 m_2$, every fiber $Phi_theta$ has size *exactly* $m_2$. For every $theta in hat(H)$, every $chi in Phi_theta$, and every $x in FF^G$,
$ (A_G x)_chi = sum_(z = 0)^(m_2 - 1) sum_(h in H) chi(r_z + h) x_(r_z + h) = sum_(z = 0)^(m_2 - 1) chi(r_z) underbrace((sum_(h in H) theta(h) x_(r_z + h)), y_(z, theta)). $
Index the $m_1$ characters $theta in hat(H)$ by $t in {0, dots, m_1 - 1}$. For each $theta = theta_t$, build an independent planar component shifted horizontally by $x_(upright("off")) = (4 m_2 + 4) t$ (so all $m_1$ components occupy pairwise disjoint vertical bands of width $4 m_2 + 3$):
1. *Tree layer (below $y = -2$):* For each $z in {0, dots, m_2 - 1}$, build a balanced fan-in-$2$ binary tree with $m_1$ fresh input leaves $x_(r_z + h)$ ($h in H$) and $m_1 - 1$ internal weighted addition gates computing $y_(z, theta)$ at its root $(x_(upright("off")) + 4 z, -2)$ (if $m_1 = 1$, then $H = {0}$, $theta(0) = 1$, and the root is simply the single leaf $x_(r_z)$ with $0$ internal gates; for $m_1 >= 2$, the weights $theta(h)$ are folded into the leaf-to-parent wire weights). Draw the $z$-th tree inside the vertical strip $[x_(upright("off")) + 4 z - 1, x_(upright("off")) + 4 z + 1] times (-infinity, -2]$ by recursively halving the $x$-interval at each level down ($y -> y - 1$) and placing each node at the midpoint of its $x$-interval. Since the $m_2$ strips are pairwise disjoint and lie below $y = -2$, all $m_2$ trees are crossing-free and meet the grid solely at their roots $(x_(upright("off")) + 4 z, -2)$.
2. *Grid layer (above $y = -2$):* Feed the $m_2$ tree roots $y_(0, theta), dots, y_(m_2 - 1, theta)$ directly as the bottom inputs $B_(0, 0), dots, B_(0, m_2 - 1)$ of the Step 1 grid for the $m_2 times m_2$ matrix $M^(theta)$ with entries $M^(theta)_(chi, z) := chi(r_z)$ ($chi in Phi_theta, 0 <= z < m_2$). The rightmost gates $R_(chi, m_2 - 1)$ output $(A_G x)_chi$ for all $chi in Phi_theta$.

Each component has $m_2 m_1 = n$ input leaves, $m_2 (m_1 - 1)$ tree gates, $m_2$ left zero-leaves, and $3 m_2^2$ grid gates, totaling $n + m_2 (m_1 - 1) + m_2 + 3 m_2^2 = 2 n + 3 m_2^2$ vertices. Taking the disjoint union over all $m_1$ fibers $theta in hat(H)$ yields a crossing-free fan-in-$2$ planar linear circuit over $FF$ of size *exactly*
$ m_1 (2 n + 3 m_2^2) = 2 m_1 n + 3 m_2 n. $
Specializing to $G = bb(Z)_n$ (with $H = m_2 bb(Z)_n$) recovers the Cooley–Tukey factorization of $F_n$, and specializing to $G = bb(Z)_2^k$ recovers the Kronecker factorization $H_n = H_(m_1) times.o H_(m_2)$ (whose $plus.minus 1$ weights are valid over any field).

*Balanced factorizations:* When $n = m^2$, taking $m_1 = m_2 = sqrt(n)$ gives size $5 n^(3\/2)$. When $n = 2^k$ with $k$ even, $m_1 = m_2 = 2^(k\/2)$ gives $5 n^(3\/2)$; when $k$ is odd, choosing the larger factor as $m_1 = 2^((k+1)\/2) = sqrt(2 n)$ and $m_2 = 2^((k-1)\/2) = sqrt(n \/ 2)$ gives
$ 2 sqrt(2) n^(3\/2) + 3 / sqrt(2) n^(3\/2) = 7 / sqrt(2) n^(3\/2) approx 4.950 n^(3\/2) < 5 n^(3\/2). $
In general, for any finite abelian group $G$ of order $n = m_1 m_2$ with $m_1, m_2 = Theta(sqrt(n))$, the size is $O(n^(3\/2))$, matching Theorem 1 up to a constant factor. #h(1fr) $square$

*Remark 3.1 (Generic $Theta(n^2)$ vs. abelian $Theta(n^(3\/2))$ and explicit totally regular matrices).* By Euler's formula, any $s$-vertex simple planar graph has at most $3 s - 6 < 3 s$ edges. Combined with Lemma 1, any planar arithmetic circuit of size $s$ computing an $n times n$ linear map over an infinite field $FF$ is determined by at most $3 s$ field weights on a fixed planar DAG; by dimension counting (Zariski closure), a generic matrix $A in FF^(n times n)$ therefore requires $3 s >= n^2$, i.e., $s >= n^2 \/ 3$, matching the $3 n^2 + 2 n$ planar grid of Step 1 ($Theta(n^2)$ for generic matrices). By contrast, Theorems 1 and 2 show that $Theta(n^(3\/2))$ is tight for all balanced finite abelian group character tables ($H_n, F_n$, etc.). Determining whether explicit totally regular matrices such as Cauchy matrices require $omega(n^(3\/2))$ (or $Omega(n^2)$) planar circuit size remains an intriguing open question.

= Treewidth-$<= k$, tight $Theta(n^2)$ multi-output formulas, genus-$<= g$, and Baur–Strassen

*Proof of Theorem 3.* If $m = 0$, both bounds are trivial ($s >= 0$); assume henceforth that $m >= 1$. Let $C$ be a multi-output arithmetic circuit on DAG $G = (V, E)$ of size $s$ computing $y = A x$, where $A in FF^(m times n)$ has pairwise distinct rows and satisfies the $(alpha, gamma)$-submatrix-rank property. Set $r := floor((1 - gamma) n)$. By Lemma 1, replace $C$ by a linear circuit $C'$ on the exact same DAG $G$ (preserving treewidth and genus). Because the rows of $A$ are pairwise distinct, the $m$ output vertices $o_1, dots, o_m$ are pairwise distinct, so in particular $s >= m >= 1$.

== Part 1: Treewidth $<= k$ and tight $Theta(n^2)$ multi-output formulas

We split into two exhaustive cases depending on $r$ versus $8 (k + 1)$:
- *Case 1 ($r < 8 (k + 1)$):* Since $alpha <= 1$ and $s >= m$,
  $ (alpha r) / (16 (k + 1)) dot m < (1 dot 8 (k + 1)) / (16 (k + 1)) dot m = m / 2 < m <= s, $
  so the claimed lower bound holds trivially (including when $r = 0$).
- *Case 2 ($r >= 8 (k + 1)$):* By the Robertson–Seymour balanced separator theorem \[9\], every $N$-vertex graph of treewidth $<= k$ admits a partition $V(R) = A union.sq B union.sq S$ with $abs(A), abs(B) <= (2\/3) N$, $abs(S) <= k + 1$, and no edges between $A$ and $B$. Run the recursive splitting procedure of Lemma 2 starting from ${(G, emptyset)}$ until all regions have size at most $r$. As in Theorem 1, $s <= r$ is impossible for $m >= 1$ (since $q = 1, partial R_1 = emptyset$ contradicts Lemma 3 on any $O'_1 subset.eq [m]$ of size $min(m, r)$). Hence $s > r$.

  At every internal node ($N > r >= 8 (k + 1)$), we have $abs(S) <= k + 1 <= r \/ 8 < N \/ 8$, so
  $ N_1 = abs(A) + abs(S) <= (2 / 3 + 1 / 8) N = 19 / 24 N < N, $
  and symmetrically $N_2 < N$ (strict termination), while $N_1 = N - abs(B) >= N \/ 3 > r \/ 3$ and $N_2 = N - abs(A) >= N \/ 3 > r \/ 3$. Thus every leaf satisfies $r \/ 3 < N <= r$. Let $T(R)$ denote the total number of splits in the recursion subtree rooted at $R$. We prove by induction on $N$ that $T(R) <= (8 N) \/ r - 2$:
  - *Base case ($r \/ 3 < N <= r$):* $T(R) = 0 < 8 \/ 3 - 2 = 2 \/ 3$.
  - *Inductive step ($N > r$):* Using $N_1 + N_2 = N + abs(S)$ and $abs(S) <= k + 1 <= r \/ 8$,
    $ T(R) = 1 + T(R_1) + T(R_2) <= 1 + (8 (N + abs(S))) / r - 4 = (8 N) / r - 2 + ((8 abs(S)) / r - 1) <= (8 N) / r - 2. $

  Since each split increases the total boundary by at most $2 abs(S) <= 2 (k + 1)$, summing over all splits gives
  $ sum_(j=1)^q abs(partial R_j) <= 2 (k + 1) T(G) <= (16 (k + 1) s) / r. $
  Partitioning $[m] = O_1 union.sq dots union.sq O_q$ with $o_i in V(R_j)$ (so $abs(O_j) <= abs(V(R_j)) <= r$ by distinctness of $o_1, dots, o_m$) and applying Lemma 3 gives
  $ m = sum_(j=1)^q abs(O_j) <= 1 / alpha sum_(j=1)^q abs(partial R_j) <= (16 (k + 1) s) / (alpha r) ==> s >= (alpha r) / (16 (k + 1)) dot m. $

For $k = 1$ (multi-output arithmetic formulas) and $m = n$, this yields $s >= (alpha floor((1 - gamma) n) \/ 32) n = Omega(n^2)$—removing the $log n$ factor from Ramya and Shastri \[1, Theorem 44\]. Conversely, every $n times n$ linear map is trivially computed by $n$ disjoint $O(n)$-size binary trees (one per output), giving an $O(n^2)$ multi-output formula. Hence $SizeForm (A) = Theta(n^2)$ is tight, and comparing with Theorem 2 yields an unconditional $Omega(sqrt(n))$ separation between multi-output planar arithmetic circuits and multi-output formulas on $H_n$ and $F_n$.

== Part 2: Orientable genus $<= g$

Let $c_g := 6 sqrt(g) + 2 sqrt(2) + 1$. Again split into two exhaustive cases:
- *Case 1 ($r < 400 c_g^2$):* Then $sqrt(r) < 20 c_g$, so since $alpha <= 1$ and $s >= m$,
  $ (alpha sqrt(r)) / (24 c_g) dot m < (20 c_g) / (24 c_g) dot m = 5 / 6 m < m <= s. $
- *Case 2 ($r >= 400 c_g^2$):* By the Gilbert–Hutchinson–Tarjan separator theorem \[8\], every $N$-vertex graph of orientable genus at most $g$ admits a partition $V(R) = A union.sq B union.sq S$ with $abs(A), abs(B) <= (2\/3) N$, $abs(S) <= 6 sqrt(g N) + 2 sqrt(2 N) + 1 <= c_g sqrt(N)$, and no edges between $A$ and $B$. For $N > r >= 400 c_g^2$, we have $abs(S) <= c_g sqrt(N) <= (c_g \/ (20 c_g)) N = 0.05 N$, so $N_1, N_2 <= (2\/3 + 0.05) N < 0.72 N < N$ and $N_1, N_2 >= N \/ 3 > r \/ 3$. Writing $N_1 = x N, N_2 = y N$ with $x, y in [1\/3, 0.72]$ and $x + y >= 1$, concavity gives $sqrt(x) + sqrt(y) >= sqrt(1\/3) + sqrt(2\/3) > 1.3938$. Inductively, the one-counted separator sum $Stot (R)$ satisfies
  $ Stot (R) <= (12 c_g N) / sqrt(r) - 6 c_g sqrt(N): $
  - *Base case ($r \/ 3 < N <= r$):* $0 < c_g sqrt(N) (12 \/ sqrt(3) - 6) = c_g sqrt(N) (4 sqrt(3) - 6) > 0.928 c_g sqrt(N)$.
  - *Inductive step ($N > r$):* Since $abs(S) <= c_g sqrt(N)$ and $12 c_g \/ sqrt(r) <= 12 \/ 20 = 0.6$, we have $abs(S) (1 + 12 c_g \/ sqrt(r)) <= 1.6 c_g sqrt(N)$, whereas $6 dot 0.3938 c_g sqrt(N) > 2.36 c_g sqrt(N)$, so $abs(S) + Stot (R_1) + Stot (R_2) <= (12 c_g N) \/ sqrt(r) - 6 c_g sqrt(N)$.

  Therefore $sum_(j=1)^q abs(partial R_j) <= 2 Stot (G) <= (24 c_g s) \/ sqrt(r)$, and Lemma 3 yields $s >= (alpha sqrt(r) \/ (24 c_g)) m$. #h(1fr) $square$

*Proof of Corollary 3.1.* Any totally regular matrix $M in FF^(n times n)$ (every square submatrix nonsingular) has pairwise distinct rows and satisfies the $(1, 1\/2)$-submatrix-rank property. Applying Theorem 1 and Theorem 3 ($k = 1$) to the partial-derivative vector of the $n^(1 + o(1))$-size formula family ${f_n}$ of Ramya and Shastri \[1, Corollaries 45–46\] immediately gives $Omega(n^(3\/2))$ for multi-output planar circuits and $Omega(n^2)$ for multi-output formulas. #h(1fr) $square$

= Computational verification

All constructions, potential inequalities, and algebraic reductions were verified programmatically in `verify_planar_circuits.py`:
- *Theorem 2 full 2D straight-line embedding:* Built the exact rational-coordinate 2D drawing of all $m_1$ components ($m_2$ binary trees + $m_2$ left zero-leaves + $m_2 times m_2$ 3-gate crossover-and-add grid) for $(m_1, m_2) in {(1, 4), (2, 2), (2, 4), (4, 2), (3, 5), (4, 4)}$ on $F_n$, ${(2, 2), (4, 2), (2, 4), (4, 4)}$ on $H_n$, and non-cyclic/non-Boolean finite abelian group character tables over finite splitting fields—namely $bb(Z)_2 times bb(Z)_4$ over $FF_(17)$ ($(m_1, m_2) in {(4, 2), (2, 4)}$) and $bb(Z)_3 times bb(Z)_3$ over $FF_(19)$ ($(m_1, m_2) = (3, 3)$). Verified exact vertex count $2 m_1 n + 3 m_2 n$, fan-in $<= 2$, *zero edge crossings* across all pairs of segments via exact rational CCW intersection geometry, exact evaluation (error $<= 8.9 times 10^(-14)$ over $CC$, exact $0$ over $RR$ and $FF_(17) \/ FF_(19)$), the translation-averaging rank bound over $FF_(17) \/ FF_(19)$, and the odd-$k$ balanced ratio $7 \/ sqrt(2) approx 4.9497 < 5$ for all $1 <= k <= 12$.
- *Adversarial splitting potentials:* Verified the base-case and worst-case inductive margins of Lemma 2 ($r >= 3200$), Theorem 3(1) ($r >= 8 (k + 1)$), and Theorem 3(2) ($r >= 400 c_g^2$).
- *Homogenization, bottleneck, and code orientation:* Verified Lemma 1 (including zero-multiplication and quadratic cancellation), Lemma 3 on a $6 times 6$ planar Cauchy grid over $FF_(1009)$, and the row-generator orientation $A = G_(upright("col"))^T$ on the $[7, 4, 3]_2$ Hamming code over $FF_2$.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] C. Ramya and P. Shastri. _Lower bounds for planar Arithmetic Circuits._ Preprint, September 14, 2025 (`arXiv:2509.11322`). \
\[2\] G. Turán. _On the complexity of planar Boolean circuits._ Computational Complexity 5(1), 1995, pp. 24–42. \
\[3\] G. N. Frederickson. _Fast algorithms for shortest paths in planar graphs, with applications._ SIAM Journal on Computing 16(6), 1987, pp. 1004–1022. \
\[4\] R. J. Lipton and R. E. Tarjan. _A separator theorem for planar graphs._ SIAM Journal on Applied Mathematics 36(2), 1979, pp. 177–189. \
\[5\] R. J. Lipton and R. E. Tarjan. _Applications of a planar separator theorem._ SIAM Journal on Computing 9(3), 1980, pp. 615–627. \
\[6\] J. E. Savage. _Planar circuit complexity and the performance of VLSI algorithms._ In _VLSI Systems and Computations_, Computer Science Press, 1981, pp. 61–68. \
\[7\] J. E. Savage. _The performance of multilective VLSI algorithms._ Journal of Computer and System Sciences 29(2), 1984, pp. 243–272. \
\[8\] J. R. Gilbert, J. P. Hutchinson, and R. E. Tarjan. _A separator theorem for graphs of bounded genus._ Journal of Algorithms 5(3), 1984, pp. 391–407. \
\[9\] N. Robertson and P. D. Seymour. _Graph minors. II. Algorithmic aspects of tree-width._ Journal of Algorithms 7(3), 1986, pp. 309–322. \
\[10\] J. Justesen. _A class of constructive asymptotically good algebraic codes._ IEEE Transactions on Information Theory 18(5), 1972, pp. 652–656. \
\[11\] W. Baur and V. Strassen. _The complexity of partial derivatives._ Theoretical Computer Science 22(3), 1983, pp. 317–330. \
\[12\] L. G. Valiant. _Graph-theoretic arguments in low-level complexity._ In _Mathematical Foundations of Computer Science 1977_, LNCS 53, Springer, 1977, pp. 162–176.
