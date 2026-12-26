#let author = "Daniel Berlin"
#let title = "The Paired Subcube Theorem and Full Depth-Shift for Arbitrary-Real-Weight Threshold Circuit Gate Lower Bounds in NC¹"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.0in, y: 0.9in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let THR = math.sans("THR")
#let MAJ = math.sans("MAJ")
#let AC = math.sans("AC")
#let MOD = math.sans("MOD")
#let AND = math.sans("AND")
#let OR = math.sans("OR")
#let NOT = math.sans("NOT")
#let NC = math.sans("NC")
#let PP = math.sans("PP")
#let Pclass = math.sans("P")
#let PARITY = math.sans("PARITY")
#let IP = math.op("IP")
#let GIP = math.op("GIP")
#let rank = math.op("rank")
#let EE = $bb(E)$
#let FF = $bb(F)$
#let RR = $bb(R)$
#let ZZ = $bb(Z)$
#let Pr = math.op("Pr")
#let oplus = $xor$
#let qed = $square$

#align(center)[
  #text(size: 15.5pt, weight: "bold", hyphenate: false)[
    The Paired Subcube Theorem and Full Depth-Shift for \
    Arbitrary-Real-Weight $THR^d$ Gate Lower Bounds in $NC^1 subset.eq Pclass$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* We fuse two recent breakthroughs from `anthropics/crypto-notes`—the $Omega(n\/m)$ subcube constancy theorem for arbitrary-real-weight linear threshold functions (`000147`) and the $2^(Omega(n^(1\/12)))$ depth-two threshold lower bound and odd-characteristic rigidity for inner product (`000146`)—via a self-contained *Paired Subcube Theorem* on the literal inner product function $IP_n (x, y) = sum_(i=1)^n x_i y_i mod 2 in NC^1 subset.eq Pclass$. Any $m$ arbitrary-real-weight linear threshold functions on $2n$ paired inputs $(x_1, y_1, dots, x_n, y_n)$ are simultaneously constant on a $2k$-dimensional *paired subcube* leaving $k$ matched pairs $(x_i, y_i)$ ($i in I$) free whenever $k >= log_2^2 (32m)$ and $n >= 10^6 m k$. Because fixing unmatched pairs $(x_j, y_j)$ ($j in.not I$) restricts $IP_n$ literally to $IP_k oplus c$ with zero affine or cross-terms—and preserves arbitrary-real-weight $THR$ gates with arbitrary skip connections—this bypasses the explicit Ramsey barrier for hereditary $FF_2$-rank on quadratic forms and yields a full depth-shift at every depth $d >= 3$:
(1) Every depth-$d$ arbitrary-real-weight $THR^d$ circuit (with arbitrary skip connections) computing $IP_n$ requires $S > (d - 2)\/10^6 dot (n \/ K(n))^(1\/(d-2)) - (d - 2)$ gates, where $K(n) = ceil(C_2 (log_2 n)^12)$, giving $Omega(n \/ log^12 n)$ gates at $d = 3$ (tight up to $log^12 n$ against the $(2n + 1)$-gate $MAJ^3$ upper bound of Hajnal et al., and a quadratic jump over `000147`'s $tilde(Omega)(n^(1\/2))$ bound for $PARITY_n$).
(2) Whenever the bottom $d - 2$ layers satisfy $product_(j=1)^(d-2) max(m_j, 1) <= n^(1 - epsilon)$ (with $10^(6(d-2)) log_2^2 (32n) <= n^(epsilon\/2)$), layer $d - 1$ suffers an exponential blowup $m_(d-1) >= 2^(Omega_d (n^(epsilon\/12)))$.
(3) For every odd prime $p$ and constant depths $d, h >= 1$, any $AC^0_h [p] compose PP_("sep") compose THR^d$ circuit with separated arbitrary Alice/Bob preprocessing computing $IP_n$ requires total size $Omega_(d,h,p)((n \/ (log n)^(2h+2))^(1\/d))$.
Eighteen core algebraic, combinatorial, Chernoff-budget, AM-GM, and Ramsey-barrier lemmas are formally verified in Lean 4.36 (`ThrDepthShiftIp.lean`, zero warnings, zero `sorry`).

= Introduction and Main Results

Proving unconditional gate lower bounds for constant-depth circuits of arbitrary-real-weight linear threshold gates ($THR^d$) computing explicit functions in $NC^1 subset.eq Pclass$ has been a central challenge in circuit complexity since the foundational work of Hajnal, Maass, Pudlák, Szegedy, and Turán \[1\] and Impagliazzo, Paturi, and Saks \[2\]. Recently, two complementary notes in `anthropics/crypto-notes` achieved major advances at opposite ends of the depth spectrum:
- Note `000147-parity-threshold-circuit-size` \[3\] proved that any $m$ arbitrary-real-weight linear threshold functions on $N$ Boolean variables are simultaneously constant on a $k$-dimensional subcube whenever $N = Omega(m k)$ and $k >= log_2^2 (32m)$, yielding a depth-$d$ gate lower bound of $Omega_d ((n \/ log^2 n)^(1\/(d-1)))$ for $PARITY_n$ (in particular, $tilde(Omega)(n^(1\/2))$ at $d = 3$).
- Note `000146-inner-product-depth-two-threshold` \[4\] proved an exponential depth-two lower bound $2^(Omega(n^(1\/12)))$ for $IP_n (x, y) = sum_(i=1)^n x_i y_i mod 2$ against $THR^2$ circuits with arbitrary real weights (`thm:main`), together with odd-characteristic rigidity for the Walsh–Hadamard matrix $H_n$ (`thm:rigid`(b)), implying $2^(Omega(n^(1\/(2h+2))))$ lower bounds for $AC^0_h$ circuits with arbitrary Alice/Bob preprocessing (`cor:ph`).

A natural goal is to combine `000147`'s linear layer-peeling with `000146`'s exponential depth-two base case to shift the exponent in the gate lower bound from $1\/(d-1)$ to $1\/(d-2)$—and in particular to jump from $tilde(Omega)(n^(1\/2))$ to $tilde(Omega)(n)$ at depth $3$. However, applying `000147`'s *unpaired* subcube theorem directly to $IP_n$ fails: an arbitrary subset of $2k$ variables out of $\{x_1, y_1, dots, x_n, y_n\}$ may contain no matched pairs $(x_i, y_i)$ at all, collapsing $IP_n$ to a linear function! Attempting to replace $IP_n$ by a general quadratic form $x^top M x mod 2$ on a single variable set runs immediately into the explicit Ramsey barrier for hereditary $FF_2$-rank (Section 5).

In this paper, we resolve this obstruction cleanly via a *Paired Subcube Theorem* (Theorem 1): by observing that `000147`'s dial–profit margin lemma leaves fewer than $N\/4 = n\/2$ non-candidate coordinates, strictly more than $n\/2$ *matched pairs* $(x_i, y_i)$ have *both* coordinates in the candidate set, allowing us to sample $k$ intact pairs directly while preserving the exact MGF/Chernoff concentration.

== Circuit Model and Conventions

Let $n >= 1$. We consider Boolean circuits on $2n$ paired inputs $(x_1, y_1, dots, x_n, y_n) in {0,1}^(2n)$ computing the inner product modulo $2$:
$ IP_n (x, y) := sum_(i=1)^n x_i y_i mod 2 in NC^1 subset.eq Pclass. $
A *linear threshold gate* ($THR$) on Boolean inputs $u_1, dots, u_r in {0,1}$ is specified by arbitrary real weights $w_1, dots, w_r in RR$ and threshold $theta in RR$, and outputs $bold(1)[theta + sum_(t=1)^r w_t u_t >= 0] in {0,1}$. A depth-$d$ *arbitrary-real-weight threshold circuit* ($THR^d$) has $d$ layers of $THR$ gates with layer sizes $m_1, m_2, dots, m_(d-1), m_d = 1$ (where layer $d$ is the single output gate, and intermediate layers may have $m_j >= 0$). Every gate in layer $j$ may have *arbitrary skip connections* reading any subset of the inputs $(x, y)$ and any gates from earlier layers $1, dots, j - 1$. The *size* (total gate count) of the circuit is $S := sum_(j=1)^d m_j$. All logarithms are base $2$ unless written $ln$.

== Main Theorems

#block(breakable: false)[
*Theorem 1 (Paired Subcube Theorem).* _Let $m, k >= 1$ be positive integers satisfying $k >= log_2^2 (32m)$ and $n >= 10^6 m k$. Let $f_1, dots, f_m : {0,1}^(2n) -> {0,1}$ be arbitrary-real-weight linear threshold functions on the paired variables $(x_1, y_1, dots, x_n, y_n)$. Then there exist a subset $I subset.eq [n]$ of size $|I| = k$ and constants $(a_j, b_j) in {0,1}^2$ for all $j in [n] without I$ such that all $m$ functions $f_1, dots, f_m$ are simultaneously constant on the $2k$-dimensional paired subcube_
$ cal(S)_(I, a, b) := { (x, y) in {0,1}^(2n) : x_j = a_j, space y_j = b_j " for all " j in [n] without I }. $
]

#block(breakable: false)[
*Theorem 2 (Full Depth-Shift for $THR^d$ on $IP_n$).* _There exists a universal constant $C_2 >= 36$ such that, setting $K(n) := ceil(C_2 (log_2 n)^12)$, for every depth $d >= 3$ and every $n >= 2$, any arbitrary-real-weight $THR^d$ circuit (with arbitrary skip connections) computing $IP_n$ on $2n$ inputs has total gate count_
$ S > frac(d - 2, 10^6) (frac(n, K(n)))^(1\/(d-2)) - (d - 2). $
_In particular, for every fixed $d >= 3$, the bound is nontrivial in the explicit regime $n > 10^(6(d-2)) K(n)$ (i.e., $n >= n_0 (d) = Theta(10^(6(d-2)) d^12)$), where $S = Omega_d ((n \/ log^12 n)^(1\/(d-2)))$._
]

*Corollary 2.1 (Near-Tight Depth-3 Gate Lower Bound).* _For $d = 3$, any arbitrary-real-weight $THR^3$ circuit computing $IP_n$ requires $S > n \/ (10^6 K(n)) - 1 = Omega(n \/ log^12 n)$ gates (nontrivial for $n > 10^6 K(n)$). This matches the $(2n + 1)$-gate $MAJ^3$ upper bound of \[1\] up to a $log^12 n$ factor and achieves a quadratic improvement over `000147`'s $tilde(Omega)(n^(1\/2))$ lower bound for $PARITY_n$._

*Corollary 2.2 (Sub-Threshold Exponential Layer-$(d-1)$ Blowup).* _Let $d >= 3$ and $epsilon in (0, 1)$, and let $k_0 >= 1$ and $c_0 > 0$ be the minimum-$k$ threshold and universal exponent constant from `000146` Theorem 1.1. Suppose a $THR^d$ circuit computing $IP_n$ has bottom $d - 2$ layers satisfying $product_(j=1)^(d-2) max(m_j, 1) <= n^(1 - epsilon)$, and $n$ satisfies $10^(6(d-2)) max(log_2^2 (32n), k_0) <= n^(epsilon\/2)$. Then layer $d - 1$ requires_
$ m_(d-1) >= 2^(c'_0 dot 10^(-(d-2)\/2) dot n^(epsilon\/12)) - 2n - 1 = 2^(Omega_d (n^(epsilon\/12))) $
_gates, where $c'_0 := 2^(-1\/12) c_0 > 0$._

#block(breakable: false)[
*Theorem 3 ($AC^0_h [p] compose PP_("sep") compose THR^d$ on $IP_n$ for Odd Prime $p$).* _Let $p >= 3$ be an odd prime and let $d, h >= 1$ be integers. Consider any circuit consisting of a bottom $THR^d$ subcircuit of $S_("bot") = sum_(j=1)^d m_j$ arbitrary-real-weight gates (reading all $(x, y)$ with arbitrary skip connections), followed by arbitrary (possibly uncomputable) separated preprocessing functions $f_1 (x, u(x,y)) in {0,1}^(s_1)$ and $f_2 (y, u(x,y)) in {0,1}^(s_2)$ (where $u(x,y) in {0,1}^(S_("bot"))$ is the vector of bottom $THR^d$ outputs), followed by a depth-$h$ $AC^0_h [p]$ circuit of size $s_("top") >= max(s_1, s_2)$. If this circuit computes $IP_n$, then there exists an explicit threshold $n_0 (d, h, p)$ such that for all $n >= n_0 (d, h, p)$, its total size $S = S_("bot") + s_("top")$ satisfies_
$ S = Omega_(d, h, p) ((frac(n, (log n)^(2h+2)))^(1\/d)). $
]

#block(breakable: false)[
#align(center)[
#set text(size: 9pt)
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Reference*], [*Circuit class*], [*Target*], [*Depth-$3$ bound*], [*General depth-$d$ bound*],
  [`000147` \[3\]], [$THR^d$ (real weights)], [$PARITY_n$], [$Omega((n \/ log^2 n)^(1\/2))$], [$Omega_d ((n \/ log^2 n)^(1\/(d-1)))$],
  [`000146` \[4\]], [$THR^2$ (real weights)], [$IP_n$], [— ($d = 2$ only)], [$2^(Omega(n^(1\/12)))$ at $d = 2$],
  [*Theorem 2*], [$THR^d$ (real weights + skips)], [$IP_n in NC^1$], [*$Omega(n \/ log^12 n)$*], [*$Omega_d ((n \/ log^12 n)^(1\/(d-2)))$*],
  [*Corollary 2.2*], [$THR^d$ ($product_(j<=d-2) M_j <= n^(1-epsilon)$)], [$IP_n in NC^1$], [$m_2 >= 2^(Omega(n^(epsilon\/12)))$], [$m_(d-1) >= 2^(Omega_d (n^(epsilon\/12)))$],
  [*Theorem 3*], [$AC^0_h [p] compose PP_("sep") compose THR^d$ ($p >= 3$)], [$IP_n in NC^1$], [—], [$Omega_(d,h,p)((n \/ (log n)^(2h+2))^(1\/d))$],
  [*Prop. 3.1*], [$AC^0_h [p] compose THR^d$ (all primes $p$)], [$PARITY_n \/ MOD_3$], [—], [$Omega_(d,h,p)((n \/ (log n)^(2h))^(1\/d))$],
)
#v(0.2em)
#text(size: 9pt)[*Table 1:* Comparison of arbitrary-real-weight threshold gate lower bounds and our depth-shift results.]
]
]

= Proof of Theorem 1: The Paired Subcube Theorem

We now give the complete, explicit proof of Theorem 1 by combining the dial–profit margin lemma of `000147` \[3\] with paired-coordinate survival and an MGF/Chernoff concentration bound over a balanced $k$-partition of intact pairs.

== Perturbation and Parameter Setup

Write each linear threshold function $f_g : {0,1}^N -> {0,1}$ ($g in [m]$, $N := 2n$) as $f_g (z) = bold(1)[ell_g (z) >= 0]$, where $ell_g (z) = theta_g + sum_(b in [N]) w_(g,b) z_b$ with $theta_g, w_(g,b) in RR$, and $[N]$ indexes the $2n$ variables $\{x_1, y_1, dots, x_n, y_n\}$. For each $g in [m]$, let $delta_g := min { -ell_g (z) : z in {0,1}^N, space ell_g (z) < 0 }$ (or $delta_g := 1$ if $ell_g >= 0$ everywhere), and replace $theta_g$ by $theta_g + delta_g \/ 2$. This preserves $f_g (z)$ identically on every $z in {0,1}^N$ while guaranteeing $ell_g (z) != 0$ for all $g in [m]$ and $z in {0,1}^N$.

Set the parameters:
$ N := 2n >= 2 dot 10^6 m k, quad L := log_2 (32m) >= 5, quad r_0 := ceil(frac(N, 16m)), $
$ J := { j in ZZ_(>= 0) : r_j := 2^j r_0 <= N }, quad u_j := ceil(2400 k sqrt(frac(r_j, N)) + 320 L) quad (j in J), $
and define $D := m sum_(j in J) u_j$. Observe that $k >= L^2 >= 25$. We first verify the exact numerical bounds on $|J|$, $sum_(j in J) sqrt(r_j \/ N)$, and $D$:
1. *Bucket count $|J| <= L$:* For every $j in J$, $2^j (N\/(16m)) <= 2^j r_0 = r_j <= N$, so $2^j <= 16m$, hence $j <= log_2 (16m) = L - 1$. Since $j >= 0$, we have $|J| <= floor(L - 1) + 1 <= L$.
2. *Geometric square-root sum:* Let $j_(max) := max J$. Then $r_(j_(max)) <= N$ and $r_j \/ N = 2^(-(j_(max) - j)) (r_(j_(max)) \/ N) <= 2^(-(j_(max) - j))$, whence
   $ sum_(j in J) sqrt(frac(r_j, N)) <= sum_(t=0)^infinity 2^(-t\/2) = frac(1, 1 - 2^(-1\/2)) = 2 + sqrt(2) < 3.415 < 3.5. $
3. *Total budget $D <= 8721 m k$:* Using $u_j < 2400 k sqrt(r_j \/ N) + 320 L + 1$, $|J| <= L$, $L^2 <= k$, and $L <= L^2 \/ 5 <= k \/ 5$ (as $L >= 5$),
   $ sum_(j in J) u_j < 2400 k dot 3.5 + (320 L + 1) L = 8400 k + 320 L^2 + L <= 8400 k + 320 k + frac(k, 5) < 8721 k, $
   and therefore $D = m sum_(j in J) u_j <= 8721 m k$.

== Dial–Profit Margin Point and Good-Pair Counting

For each $g in [m]$, order the $N$ coordinates $[N]$ in nonincreasing order of $|w_(g,b)|$, breaking ties arbitrarily, and partition the coordinates of rank $> r_0$ into dyadic rank buckets $R_(g,j) := { b in [N] : r_j < "rank"_g (b) <= min(2 r_j, N) }$ for $j in J$. (Every coordinate of rank $> r_0$ lies in a unique bucket $R_(g,j)$, and $|R_(g,j)| <= r_j$.)

*Lemma A (Dial–Profit Margin Lemma, `000147` \[3\]).* _For the nonvanishing affine forms $ell_1, dots, ell_m$ and parameters $(r_j, u_j)_(j in J)$ with $D = m sum_(j in J) u_j$, there exist a base point $z in {0,1}^N$ and a subset $B_("marg") subset.eq [N]$ of size $|B_("marg")| <= 18 D$ such that for every $g in [m]$, every $j in J$, and every coordinate $b in R_(g,j) without B_("marg")$, the margin share $y_(g,b) := |w_(g,b)| \/ |ell_g (z)|$ satisfies_
$ y_(g,b) < frac(40, u_j). $

Let $B_("top") := union.big_(g=1)^m "Top"_(r_0)(g)$ be the union of the $r_0$ heaviest coordinates of each $f_g$ (so $|B_("top")| <= m r_0$), and define the set of *non-candidate bits* $B := B_("marg") union B_("top")$; all coordinates in $[N] without B$ are *candidate bits*.

*Non-candidate budget (Lean: `non_candidate_budget`).* Since $r_0 = ceil(N\/(16m)) <= N\/(16m) + 1$, we have $m r_0 <= N\/16 + m$. Combined with $D <= 8721 m k$, $N >= 2 dot 10^6 m k$, $k >= 25$, and $m <= m k$,
$ |B| <= 18 D + m r_0 <= 18 dot 8721 m k + frac(N, 16) + m <= (frac(156978, 2 dot 10^6) + frac(1, 16) + frac(1, 5 dot 10^7)) N < 0.141 N < frac(N, 4) = frac(n, 2). $

*Good pairs (Lean: `good_pairs_card_ge`, `good_pairs_count`).* Call a pair index $i in [n]$ a *good pair* if *both* $x_i in.not B$ and $y_i in.not B$, and let $G subset.eq [n]$ be the set of good pairs. Each non-candidate bit in $B$ spoils at most one pair index $i in [n]$, so
$ |G| >= n - |B| > n - frac(n, 2) = frac(n, 2). $
Thus strictly more than $n\/2$ matched pairs survive with both coordinates in the candidate set!

== Margin-Share Bounds, Balanced $k$-Partition, and Chernoff Concentration

For every $g in [m]$ and every candidate bit $b in [N] without B$, we have $b in.not B_("top")$, so $b in R_(g,j)$ for a unique $j in J$. Lemma A therefore yields:
- *Pointwise bound:* $y_(g,b) < 40 \/ u_j <= 40 \/ (320 L) = 1 \/ (8 L)$.
- *Sum bound (Lean: `margin_share_sum_bound`):* Since $|R_(g,j)| <= r_j$ and $u_j >= 2400 k sqrt(r_j \/ N)$,
  $ sum_(b in [N] without B) y_(g,b) <= sum_(j in J) |R_(g,j)| dot frac(40, u_j) <= sum_(j in J) r_j dot frac(40, 2400 k sqrt(r_j \/ N)) = frac(40, 2400) frac(N, k) sum_(j in J) sqrt(frac(r_j, N)) < frac(1, 60) dot 3.5 dot frac(N, k) = frac(7, 120) frac(N, k) < frac(N, 16 k). $

*Balanced $k$-partition (Lean: `part_size_lower_bound`).* Because $|G| >= n\/2$ and $n >= 10^6 m k >= 4 k$, we may choose $k$ pairwise disjoint subsets $P_1, dots, P_k subset.eq G$, each of size $s := floor(n \/ (2k))$. Since $n \/ (2k) >= 2$, we have
$ s = floor(frac(n, 2k)) > frac(n, 2k) - 1 >= frac(n, 4k) = frac(N, 8k). $

Independently and uniformly sample $i_t in P_t$ for each $t in [k]$, and set $I := {i_1, dots, i_k}$ (so $|I| = k$). For each $g in [m]$ and $t in [k]$, define
$ Z_(g,t) := y_(g, x_(i_t)) + y_(g, y_(i_t)), quad Y_g := sum_(t=1)^k Z_(g,t). $
Since both $x_(i_t)$ and $y_(i_t)$ are candidate bits, $Z_(g,t) in [0, 1\/(4L)]$. Because $P_1, dots, P_k$ are pairwise disjoint and $|P_t| = s >= N\/(8k)$, the expectation of $Y_g$ satisfies
$ EE[Y_g] = sum_(t=1)^k frac(1, s) sum_(i in P_t) (y_(g, x_i) + y_(g, y_i)) <= frac(8k, N) sum_(b in [N] without B) y_(g,b) < frac(8k, N) dot frac(N, 16k) = frac(1, 2). $

*MGF and union bound (Lean: `exp_two_pow_le`, `chernoff_base_lt_half`, `union_bound_lt_one`).* For any $u in [0, 1]$, convexity of $u |-> 2^u$ gives $2^u <= 1 + u <= e^u$. Applying this to $u = 4 L Z_(g,t) in [0, 1]$ and using the independence of $i_1, dots, i_k$:
$ EE[2^(4 L Y_g)] = product_(t=1)^k EE[2^(4 L Z_(g,t))] <= product_(t=1)^k EE[1 + 4 L Z_(g,t)] <= product_(t=1)^k e^(4 L EE[Z_(g,t)]) = e^(4 L EE[Y_g]) < e^(2 L). $
By Markov's inequality and $e^2 \/ 16 < 7.4 \/ 16 < 1\/2$,
$ Pr[Y_g >= 1] = Pr[2^(4 L Y_g) >= 2^(4 L)] <= frac(e^(2 L), 16^L) = (frac(e^2, 16))^L < 2^(-L) = frac(1, 32 m). $
By a union bound over $g in [m]$, $Pr[exists g in [m] : Y_g >= 1] < m dot (1\/(32m)) = 1\/32 < 1$. Hence there exists a realization $I = {i_1, dots, i_k} subset.eq [n]$ such that $Y_g < 1$ for every $g in [m]$.

*Sign constancy on the paired subcube (Lean: `ltf_const_of_margin_bound`, `ltf_margin_lower_bound`).* Fix $(x_j, y_j) := (z_(x_j), z_(y_j))$ for every $j in [n] without I$. For any point $z' in {0,1}^N$ in the resulting $2k$-dimensional paired subcube $cal(S)_(I, a, b)$, $z'$ differs from $z$ only on $\{x_i, y_i : i in I\}$, so for every $g in [m]$:
$ |ell_g (z') - ell_g (z)| <= sum_(i in I) (|w_(g, x_i)| + |w_(g, y_i)|) = Y_g |ell_g (z)| < |ell_g (z)|. $
Consequently, $ell_g (z')$ has the exact same strict sign as $ell_g (z)$, and every $f_g$ is constant on $cal(S)_(I, a, b)$. This completes the proof of Theorem 1. $qed$

== Extension to $r$-Tuples

The same proof immediately generalizes from pairs ($r = 2$) to arbitrary $r$-tuples of Boolean variables (useful for generalized inner products $GIP_(n, r)$ or $r$-party functions).

*Proposition 1.1 ($r$-Tuple Subcube Theorem).* _Let $r >= 1$ and $m, k >= 1$ be integers with $k >= log_2^2 (32 r m)$ and $n >= 10^6 r^2 m k$. Any $m$ arbitrary-real-weight linear threshold functions on $N = r n$ variables partitioned into $n$ disjoint $r$-tuples are simultaneously constant on an $(r k)$-dimensional $r$-tuple subcube leaving $k$ intact $r$-tuples free and fixing all coordinates in the remaining $n - k$ $r$-tuples to constants._

_Proof._ Set $L := log_2 (32 r m)$, $r_0 := ceil(N \/ (8 r m))$, $J := { j >= 0 : 2^j r_0 <= N }$ (so $|J| <= L$ and $sum_(j in J) sqrt(r_j \/ N) < 3.5$), and $u_j := ceil(1200 r k sqrt(r_j \/ N) + 160 r L)$. Then $D = m sum_(j in J) u_j <= 4361 r m k$, so the non-candidate set satisfies
$ |B| <= 18 D + m r_0 <= 78498 r m k + frac(N, 8 r) + m < frac(N, 2 r) = frac(n, 2), $
leaving $> n\/2$ intact $r$-tuples. Partitioning them into $k$ parts of size $floor(n\/(2k)) >= n\/(4k) = N\/(4 r k)$, each candidate bit in bucket $j$ satisfies $y_(g,b) < 40 \/ u_j <= min(1\/(30 r k sqrt(r_j \/ N)), 1\/(4 r L))$. Thus each $r$-tuple sum $Z_(g,t)$ lies in $[0, 1\/(4L)]$, the candidate sum is $< (7\/60)(N\/(r k))$, and $EE[Y_g] < (4 r k \/ N)(7\/60)(N\/(r k)) = 7\/15 < 1\/2$. The identical MGF and union bound yield $Y_g < 1$ for all $g in [m]$. $qed$

= Proof of Theorem 2: Paired-Restriction Closure and Full Depth-Shift

== Paired-Restriction Closure with Arbitrary Skip Connections

*Lemma 1 (Paired-Restriction Closure; Lean: `ip_paired_restriction`, `ip_paired_restriction_const_shift`, `ltf_restriction_is_ltf`).* _Let $C$ be a depth-$d$ arbitrary-real-weight $THR^d$ circuit (with arbitrary skip connections) computing $IP_n$ on ${0,1}^(2n)$, with layer sizes $m_1, m_2, dots, m_(d-1), m_d = 1$. Suppose a paired restriction fixes $(x_j, y_j) = (a_j, b_j) in {0,1}^2$ for all $j in [n] without I$ ($|I| = k$) such that all $m_1$ layer-$1$ gates are constant on $cal(S)_(I, a, b)$. Then:_
1. _*Literal inner product with pure constant shift:* On $cal(S)_(I, a, b)$, each pinned pair contributes only the constant $a_j b_j in {0,1}$, so_
   $ IP_n (x, y) = sum_(i in I) x_i y_i + sum_(j in.not I) a_j b_j = IP_k (x_I, y_I) oplus c quad (mod 2), $
   _where $c := sum_(j in.not I) a_j b_j mod 2 in {0,1}$ is a pure constant (zero cross-terms, zero affine terms)._
2. _*Closure of layers $2, dots, d$ and skip connections:* Every arbitrary-real-weight $THR$ gate in layers $2, dots, d$—including arbitrary skip connections from inputs $(x, y)$ and from layer $1$—restricts to an arbitrary-real-weight $THR$ gate on $(x_I, y_I)$ and the remaining gates of layers $2, dots, d$, with all pinned inputs and constant layer-$1$ gate outputs absorbed into the threshold bias $theta'_g = theta_g + sum_("pinned " u) w_(g,u) c_u$ (equivalently, $theta'_g = theta_g - sum_("pinned " u) w_(g,u) c_u$ under the $sum w_i z_i >= theta$ convention used in Lean's `ltf_restriction_is_ltf`)._
3. _*Constant-shift elimination:* If $c = 1$, negating the top output gate (replacing $ell_("out") (z) >= 0$ after nonvanishing perturbation by $-ell_("out") (z) >= 0$, which preserves arbitrary-real-weight $THR$) yields a depth-$(d-1)$ arbitrary-real-weight $THR^(d-1)$ circuit computing literal $IP_k (x_I, y_I)$ with layer sizes $m_2, m_3, dots, m_(d-1), m_d = 1$._

_Proof._ Item (1) is immediate from the coordinatewise additivity of $IP_n$ over matched pairs: fixing both $x_j$ and $y_j$ turns $x_j y_j$ into the constant $a_j b_j$. Item (2) follows by splitting each gate's affine form into its free terms and pinned/constant terms. Item (3) follows because after the nonvanishing perturbation of Section 2.1, $ell_("out") (z) != 0$ everywhere, so $1 - bold(1)[ell_("out") (z) >= 0] = bold(1)[-ell_("out") (z) >= 0]$. $qed$

== Proof of Theorem 2 and Corollaries 2.1–2.2

By `000146` Theorem 1.1 (`thm:main`, \[4\]) specialized to worst-case computation ($alpha = 1\/2$), there exist universal constants $c_0 > 0$ and $k_0 >= 1$ such that any layered arbitrary-real-weight $THR^2$ circuit computing $IP_k$ on $2k$ inputs ($k >= k_0$) has size $s >= 2^(c_0 k^(1\/12))$. Fix a universal constant $C_2 >= max(36, k_0)$ large enough that $c_0 C_2^(1\/12) >= 13 + log_2 (1 + 4 C_2)$, and set
$ K(n) := ceil(C_2 (log_2 n)^12). $
For every $n >= 2$, we have $log_2 n >= 1$ and $log_2 (32n) = 5 + log_2 n <= 6 log_2 n$, hence
$ K(n) >= max(k_0, 36 (log_2 n)^2) >= max(k_0, log_2^2 (32n)), $
and moreover $2 K(n) <= 4 C_2 (log_2 n)^12 <= 4 C_2 n^12$, so
$ 2^(c_0 K(n)^(1\/12)) >= n^(c_0 C_2^(1\/12)) >= (1 + 4 C_2) n^13 > (1 + 4 C_2) n^12 >= n + 2 K(n). $

_Proof of Theorem 2._ Let $C$ be a $THR^d$ circuit ($d >= 3$) computing $IP_n$ ($n >= 2$) with layer sizes $m_1, dots, m_(d-1), m_d = 1$ and total size $S = sum_(j=1)^d m_j$. To handle possibly empty intermediate layers ($m_j = 0$) uniformly, define $M_j := max(m_j, 1)$ for $j = 1, dots, d - 2$, so $m_j <= M_j <= m_j + 1$.

We consider two cases according to the product $P := product_(j=1)^(d-2) M_j$:

*Case 1: $10^(6(d-2)) P K(n) > n$.* Then $P > n \/ (10^(6(d-2)) K(n))$ (Lean: `iterated_paired_bound`). By the AM–GM inequality applied to $M_1, dots, M_(d-2) > 0$ (Lean: `am_gm_gate_lower_bound`),
$ sum_(j=1)^(d-2) M_j > (d - 2) (frac(n, 10^(6(d-2)) K(n)))^(1\/(d-2)) = frac(d - 2, 10^6) (frac(n, K(n)))^(1\/(d-2)). $
Since $M_j <= m_j + 1$ and the output gate contributes $m_d = 1$,
$ S >= 1 + sum_(j=1)^(d-2) m_j >= 1 + sum_(j=1)^(d-2) M_j - (d - 2) > frac(d - 2, 10^6) (frac(n, K(n)))^(1\/(d-2)) - (d - 2). $

*Case 2: $10^(6(d-2)) P K(n) <= n$.* Define the backward sequence of pair counts
$ k_(d-2) := K(n), quad k_(j-1) := 10^6 M_j k_j quad (j = d - 2, d - 3, dots, 1). $
Then $k_0 = 10^(6(d-2)) P K(n) <= n$, avoiding any floor loss across layers! Moreover, for every $j in {1, dots, d - 2}$, we have $10^6 M_j <= k_0 <= n$, so $M_j <= n$ and therefore
$ k_j >= k_(d-2) = K(n) >= log_2^2 (32n) >= log_2^2 (32 M_j). $
First fix $n - k_0$ arbitrary pairs to $(0, 0)$ to obtain a $THR^d$ circuit computing $IP_(k_0)$. Then for $j = 1, 2, dots, d - 2$ in order:
- If $m_j = 0$, layer $j$ is empty; trivially fix $k_(j-1) - k_j$ pairs to $(0, 0)$ and drop the empty layer.
- If $m_j >= 1$, then $M_j = m_j$, $k_(j-1) = 10^6 m_j k_j$, and $k_j >= log_2^2 (32 m_j)$. Applying Theorem 1 and Lemma 1 collapses layer $j$ and produces a depth-$(d - j)$ $THR$ circuit computing literal $IP_(k_j)$ with remaining layer sizes $m_(j+1), dots, m_(d-1), 1$.

After $d - 2$ steps, we obtain a depth-$2$ $THR^2$ circuit computing literal $IP_(K(n)) (x_I, y_I)$ with $m_(d-1)$ gates in layer $d - 1$, one output gate in layer $d$, and possibly direct input skip wires from the $2 K(n)$ free inputs $(x_I, y_I)$ into the top gate. Eliminating every such skip wire by adding at most $2 K(n)$ identity $THR$ gates ($x_i = bold(1)[x_i - 1\/2 >= 0]$, $y_i = bold(1)[y_i - 1\/2 >= 0]$) to layer $d - 1$ yields a strictly layered $THR^2$ circuit of size at most $m_(d-1) + 2 K(n) + 1$ computing literal $IP_(K(n))$. By `000146` Theorem 1.1 (applicable since $K(n) >= k_0$) and our choice of $C_2$,
$ m_(d-1) + 2 K(n) + 1 >= 2^(c_0 K(n)^(1\/12)) > n + 2 K(n), $
whence $S >= m_(d-1) + 1 > n$.
Finally, we verify that $n >= (d - 2)\/10^6 dot (n \/ K(n))^(1\/(d-2)) - (d - 2)$ for all $d >= 3$ and $n >= 2$: let $x := (n \/ K(n))^(1\/(d-2))$. If $x <= 10^6$, the right-hand side is $<= 0 < n$. If $x > 10^6$, then since $K(n) >= 36$, $n >= 36 x^(d-2) > (d - 2) x \/ 10^6$ (as $36 dot 10^(6(d-3)) > d - 2$ for every $d >= 3$). Thus $S > (d - 2)\/10^6 dot (n \/ K(n))^(1\/(d-2)) - (d - 2)$ holds in both cases.

The bound is strictly positive (nontrivial) whenever $(n \/ K(n))^(1\/(d-2)) > 10^6$, i.e., $n > 10^(6(d-2)) K(n)$. $qed$

_Proof of Corollary 2.1._ Setting $d = 3$ in Theorem 2 directly yields $S > n \/ (10^6 K(n)) - 1 = Omega(n \/ log^12 n)$ for $n > 10^6 K(n)$ (Lean: `thr3_gate_lb_explicit`). $qed$

_Proof of Corollary 2.2._ Put $P := product_(j=1)^(d-2) max(m_j, 1) <= n^(1 - epsilon)$ and set $k_(d-2) := floor(n \/ (10^(6(d-2)) P)) <= n$. By `subthreshold_layer_exp` in Lean, $n \/ (10^(6(d-2)) P) >= n^epsilon \/ 10^(6(d-2))$. Using $10^(6(d-2)) max(log_2^2 (32n), k_0) <= n^(epsilon\/2)$ (which also implies $n^(epsilon\/2) >= 25 > 2$ and hence $n^epsilon \/ 10^(6(d-2)) >= 2 max(log_2^2 (32n), k_0) >= 2$), we have
$ k_(d-2) >= frac(n^epsilon, 2 dot 10^(6(d-2))) >= max(log_2^2 (32n), k_0). $
Running the exact backward induction of Case 2 with this $k_(d-2)$ yields $k_0' := 10^(6(d-2)) P k_(d-2) <= n$, collapses the bottom $d - 2$ layers, and leaves a depth-$2$ $THR^2$ circuit computing literal $IP_(k_(d-2))$ with $m_(d-1)$ gates in layer $d - 1$, one output gate, and at most $2 k_(d-2)$ direct input skip wires into the top gate. Eliminating those skip wires via at most $2 k_(d-2)$ identity $THR$ gates ($x_i = bold(1)[x_i - 1\/2 >= 0]$, $y_i = bold(1)[y_i - 1\/2 >= 0]$) in layer $d - 1$ and invoking `000146` Theorem 1.1 (since $k_(d-2) >= k_0$) yields
$ m_(d-1) + 2 k_(d-2) + 1 >= 2^(c_0 k_(d-2)^(1\/12)) >= 2^(c_0 (2 dot 10^(6(d-2)))^(-1\/12) n^(epsilon\/12)) = 2^(c'_0 dot 10^(-(d-2)\/2) dot n^(epsilon\/12)), $
where $c'_0 := 2^(-1\/12) c_0$. Since $k_(d-2) <= n$, subtracting $2 k_(d-2) + 1$ yields $m_(d-1) >= 2^(c'_0 dot 10^(-(d-2)\/2) dot n^(epsilon\/12)) - 2 k_(d-2) - 1 >= 2^(c'_0 dot 10^(-(d-2)\/2) dot n^(epsilon\/12)) - 2n - 1 = 2^(Omega_d (n^(epsilon\/12)))$. $qed$

= Proof of Theorem 3: $AC^0_h [p] compose PP_("sep") compose THR^d$ for Odd Prime $p$

== Separated Preprocessing Model

In the $AC^0_h [p] compose PP_("sep") compose THR^d$ model on $2n$ inputs $(x, y) in {0,1}^(2n)$:
1. A bottom $THR^d$ subcircuit of $d$ layers with sizes $m_1, dots, m_d$ ($S_("bot") := sum_(j=1)^d m_j$) reads all inputs $(x, y)$ (with arbitrary skip connections) and outputs a bit-vector $u(x, y) in {0,1}^(S_("bot"))$.
2. Arbitrary (possibly uncomputable) separated preprocessing functions $f_1 (x, u(x, y)) in {0,1}^(s_1)$ (Alice) and $f_2 (y, u(x, y)) in {0,1}^(s_2)$ (Bob) each read their own half of the input together with the bottom $THR^d$ outputs.
3. A top depth-$h$ $AC^0_h [p]$ circuit $C_("top")$ of unbounded fan-in $AND, OR, NOT, MOD_p$ gates of size $s_("top") >= max(s_1, s_2)$ computes the final output $C_("top")(f_1 (x, u(x,y)), f_2 (y, u(x,y)))$.

The total size is $S := S_("bot") + s_("top")$. Crucially, once a paired restriction fixes all $S_("bot")$ bottom $THR^d$ gates to a constant vector $u^* in {0,1}^(S_("bot"))$, the restricted preprocessing functions $tilde(f)_1 (x_I) := f_1 (x_I, a_(overline(I)), u^*)$ and $tilde(f)_2 (y_I) := f_2 (y_I, b_(overline(I)), u^*)$ depend *exclusively* on $x_I$ and $y_I$, respectively!

== Razborov–Smolensky + Odd-Characteristic Rigidity

_Proof of Theorem 3._ Fix an odd prime $p >= 3$ and integers $d, h >= 1$. Suppose first that an $AC^0_h [p]$ circuit $C_("top")$ of size $s_("top")$ computes $IP_k (x_I, y_I) oplus c$ on ${0,1}^(2k)$ from separated inputs $tilde(f)_1 (x_I) in {0,1}^(s_1)$ and $tilde(f)_2 (y_I) in {0,1}^(s_2)$ ($s_1, s_2 <= s_("top")$). Let $k' := 2 floor(k \/ 2)$ be the largest even integer $<= k$ (fixing at most one pair to $(0, 0)$ if $k$ is odd), and suppose $k' >= 4000$.

Set $delta := 2^(-256) \/ 3$. By the Razborov–Smolensky probabilistic polynomial theorem \[5, 6\] over $FF_p$, each $AND, OR, MOD_p$ gate in $C_("top")$ can be replaced by a random $FF_p$-polynomial of degree $O_p (log((s_("top") + 2) \/ delta))$ with pointwise error at most $delta \/ s_("top")$. Composing across all $h$ layers yields a distribution over $FF_p$-polynomials $P$ of degree
$ D_("RS") <= (C_p log_2 ((s_("top") + 2) \/ delta))^h = O_(h, p) ((log_2 (s_("top") + 2))^h) $
in the $s_1 + s_2 <= 2 s_("top")$ input wires of $C_("top")$, such that $Pr_P [P(tilde(f)_1 (x), tilde(f)_2 (y)) != C_("top")(tilde(f)_1 (x), tilde(f)_2 (y))] <= delta$ for every $(x, y) in {0,1}^(2k')$. By averaging over $(x, y)$, there exists a deterministic polynomial $P$ of degree $<= D_("RS")$ agreeing with $IP_(k') oplus c$ on at least a $1 - delta$ fraction of ${0,1}^(2k')$.

Each monomial of $P(tilde(f)_1 (x), tilde(f)_2 (y))$ factors as a product of a function of $x$ alone and a function of $y$ alone, and hence defines a rank-$1$ matrix over $FF_p$. The number of monomials of degree $<= D_("RS")$ in at most $2 s_("top")$ variables is at most $(2 s_("top") + 1)^(D_("RS"))$. Because $p >= 3$ is odd, the affine map $v |-> (-1)^c (1 - 2 v)$ over $FF_p$ sends $IP_(k') (x, y) oplus c$ to the Walsh–Hadamard entry $(-1)^(IP_(k')(x, y)) = (H_(k'))_(x, y) in FF_p$ and increases matrix rank by at most $1$. Thus $L := (-1)^c (1 - 2 P(tilde(f)_1 (x), tilde(f)_2 (y)))$ is a $2^(k') times 2^(k')$ matrix over $FF_p$ differing from $H_(k')$ in at most a $delta = 2^(-256)\/3$ fraction of entries, with
$ rank_(FF_p)(L) <= (2 s_("top") + 1)^(D_("RS")) + 1. $
By `000146` Theorem 1.2 (`thm:rigid`(b), \[4\]), we must have $rank_(FF_p)(L) > 2^(sqrt(k')\/45) - 1$, whence
$ D_("RS") log_2 (2 s_("top") + 1) = Omega(sqrt(k)) ==> (log_2 (s_("top") + 2))^(h+1) = Omega_(h, p)(sqrt(k)) ==> s_("top") >= 2^(c_(h,p) k^(1\/(2h+2))) $
for an explicit constant $c_(h,p) > 0$ depending only on $h$ and $p$.

Now choose $C_(h,p)$ large enough that $K_(h,p)(n) := ceil(C_(h,p) (log_2 n)^(2h+2))$ satisfies $K_(h,p)(n) >= max(4001, log_2^2 (32n))$ and $2^(c_(h,p) K_(h,p)(n)^(1\/(2h+2))) > n$ for all $n >= 2$. Applying the backward peeling of Theorem 2 to all *$d$* bottom $THR$ layers (with $M_j := max(m_j, 1)$ for $j = 1, dots, d$):
- If $10^(6d) (product_(j=1)^d M_j) K_(h,p)(n) <= n$, then all $d$ bottom layers collapse simultaneously on a $2 K_(h,p)(n)$-dimensional paired subcube, forcing $S >= s_("top") > n$.
- Otherwise, $product_(j=1)^d M_j > n \/ (10^(6d) K_(h,p)(n))$, and AM–GM gives
  $ S >= S_("bot") >= sum_(j=1)^d M_j - d > frac(d, 10^6) (frac(n, K_(h,p)(n)))^(1\/d) - d = Omega_(d,h,p)((frac(n, (log n)^(2h+2)))^(1\/d)) $
  for all $n >= n_0 (d, h, p)$, where $n_0 (d, h, p)$ is the explicit threshold satisfying $n > 10^(6d) K_(h,p)(n)$. $qed$

*Proposition 3.1 (Plain $AC^0_h [p] compose THR^d$ for Every Prime $p$, Including $p = 2$).* _Without separated preprocessing, for every prime $p$ (including $p = 2$) and integers $d, h >= 1$, any $AC^0_h [p] compose THR^d$ circuit computing $PARITY_n$ (when $p >= 3$) or $MOD_(3, n)$ (when $p = 2$) has total size $S = Omega_(d,h,p)((n \/ (log n)^(2h))^(1\/d))$ for all $n >= n'_0 (d, h, p)$._

_Proof._ Peeling all $d$ bottom $THR$ layers via `000147`'s unpaired subcube theorem leaves an $AC^0_h [p]$ circuit computing $PARITY_k oplus c$ (when $p >= 3$) or $bold(1)[sum_(i in I) x_i equiv r (mod 3)]$ (when $p = 2$, where fixing at most $2$ variables to $1$ reduces any residue $r$ to $r = 0$ on $k - 2$ variables), which by Smolensky's theorem \[6\] requires $FF_p$-polynomial degree $Omega(sqrt(k))$ and hence size $s_("top") >= 2^(Omega_(h,p)(k^(1\/(2h))))$. Setting $K'_(h,p)(n) = Theta_(h,p)((log n)^(2h))$ and applying AM–GM across the $d$ bottom layers yields the stated bound. $qed$

= Structural Barriers and Honest Limitations

We highlight three natural structural boundaries clarifying the exact scope of our results:

1. *Why hereditary $FF_2$-rank hits the explicit Ramsey barrier (Lean: `clique_offdiag_rank_le_one`):* A natural attempt to combine `000147`'s *unpaired* subcube theorem with a depth-two lower bound is to replace $IP_n$ by a quadratic form $q_M (x) = x^top M x mod 2$ on $N$ variables, where $M in FF_2^(N times N)$ is the adjacency matrix of a graph $G$. Under an arbitrary unpaired restriction to a subset $S subset.eq [N]$ of size $k$, the quadratic part restricts to $M[S, S]$. For $q_M|_S$ to remain hard, *every* $k$-subset $S$ would need a bipartition $S = A union.sq B'$ whose *off-diagonal bipartite block* $M[A, B']$ has large $FF_2$-rank. However, by Ramsey's theorem, every graph on $N$ vertices contains a clique or independent set $S$ of size $Omega(log N)$—and on a $k$-clique, although the full adjacency submatrix $M[S, S] = J_k - I_k$ has $FF_2$-rank $k$ (even $k$) or $k - 1$ (odd $k$), for *every* bipartition $S = A union.sq B'$ the off-diagonal bipartite block $M[A, B'] = J_(|A|, |B'|)$ has $FF_2$-rank at most $1$ (machine-verified in `clique_offdiag_rank_le_one`), collapsing $q_M|_S$ to the symmetric function $binom(|x_S|_1, 2) mod 2$! Even bypassing cliques requires explicit Ramsey graphs avoiding $k$-cliques and $k$-independent sets, a notorious open problem beyond $k = 2^((log log N)^(O(1)))$. Theorem 1 completely bypasses this barrier by preserving *matched* pairs $(x_i, y_i)$ of $IP_n$, keeping the restricted bipartite matrix literally equal to the identity $I_k$ of full rank $k$.

2. *Why $IP_n$ itself cannot yield $omega(n)$ gates at depth $d = 3$:* By Hajnal et al. \[1\], $IP_n in MAJ^3$ with only $2n + 1$ gates (layer $1$ computes the $n$ conjunctions $x_i y_i = bold(1)[x_i + y_i >= 2]$; layer $2$ computes the $n$ prefix thresholds $bold(1)[sum_(i=1)^n x_i y_i >= t]$ for $t = 1, dots, n$; layer $3$ computes their parity via alternating weights $plus.minus 1$). Therefore Corollary 2.1's $Omega(n \/ log^12 n)$ bound for $THR^3$ is tight up to $log^12 n$, and proving superlinear $omega(n)$ gate lower bounds for $THR^3$ requires a strictly harder target function than $IP_n$.

3. *Tightness of $k = Theta(n\/m)$ for simultaneous subcube constancy:* Any $m$ linear threshold functions on $2n$ variables can compute $m$ disjoint majorities on $m$ blocks of $n\/m$ pairs; forcing all $m$ to be constant requires fixing at least half the variables in every block, leaving at most $O(n\/m)$ free pairs. Consequently, single-layer subcube peeling cannot exceed $k = Theta(n\/m)$ per layer, which is why iterated peeling yields $n^(1\/(d-2))$ rather than superpolynomial bounds for $THR^d$.

= Formal Verification in Lean 4.36

Eighteen core algebraic, combinatorial, Chernoff-budget, iterated depth-shift, AM–GM, and Ramsey-barrier theorems underlying Theorems 1–2 and Section 5 are formally verified in Lean 4.36 (with Mathlib) in `ThrDepthShiftIp.lean` (`namespace ThrDepthShiftIp`). The file builds cleanly in 11 seconds under `lake build --wfail` with *zero warnings*, *zero `sorry`*, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*Scope of formalization (partial).* Table 2 lists the exact 18 formally verified theorems. We emphasize that this is a *partial formalization*: the dial–profit margin lemma of `000147` (Lemma A), the depth-two lower bound and odd-characteristic rigidity of `000146` (`thm:main`, `thm:rigid`), and the end-to-end circuit lower bounds (Theorems 1–3) remain paper proofs here (while `000146` and `000147` carry their own standalone Lean formalizations in `anthropics/crypto-notes`).

#block(breakable: false)[
#align(center)[
#set text(size: 8.8pt)
#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 4pt,
  [*\#*], [*Lean Theorem (`ThrDepthShiftIp.*`)*], [*Role in Paper*],
  [1], [`ip_paired_restriction`], [Lemma 1(1): paired restriction splits $IP_n$ into $IP_k + sum_(j in.not I) a_j b_j$],
  [2], [`ip_paired_restriction_const_shift`], [Lemma 1(1): $IP_n$ reduces literally to $IP_k$ or $IP_k + 1$ over $FF_2$],
  [3], [`ltf_restriction_is_ltf`], [Lemma 1(2): restricted $THR$ gate remains $THR$ (in $sum w_i z_i >= theta$ form)],
  [4], [`ltf_const_of_margin_bound`], [Thm. 1: $|ell(z') - ell(z)| <= |ell(z)| Y$ ($Y < 1$) preserves strict sign],
  [5], [`ltf_margin_lower_bound`], [Thm. 1: perturbed linear form keeps margin $>= |ell(z)|(1 - Y) > 0$],
  [6], [`good_pairs_card_ge`], [Thm. 1: $|G| + |B| >= n$ for good pairs avoiding non-candidate set $B$],
  [7], [`good_pairs_count`], [Thm. 1: $|B| < n\/2 ==> |G| > n\/2$ intact good pairs],
  [8], [`non_candidate_budget`], [Thm. 1: $18 D + m r_0 < N\/4$ under $N = 2n >= 2 dot 10^6 m k$],
  [9], [`part_size_lower_bound`], [Thm. 1: balanced part size $floor(n\/(2k)) >= n\/(4k)$],
  [10], [`margin_share_sum_bound`], [Thm. 1: $(8k\/N) sum y_(g,b) < 1\/2$ from geometric sum $< 3.5$],
  [11], [`exp_two_pow_le`], [Thm. 1: MGF steps $2^u <= 1 + u$ ($u in [0, 1]$) and $1 + x <= e^x$],
  [12], [`chernoff_base_lt_half`], [Thm. 1: Chernoff base inequality $e^2 \/ 16 < 1\/2$],
  [13], [`union_bound_lt_one`], [Thm. 1: union bound $m (1\/2)^(log_2 (32m)) = 1\/32 < 1$],
  [14], [`iterated_paired_bound`], [Thm. 2: $10^(6r) (product M_j) K > n ==> product M_j > n \/ (10^(6r) K)$],
  [15], [`am_gm_gate_lower_bound`], [Thm. 2: weighted AM–GM $product M_j > X ==> sum M_j > r X^(1\/r)$],
  [16], [`thr3_gate_lb_explicit`], [Cor. 2.1: explicit $d = 3$ gate lower bound $M_1 > n \/ (10^6 K)$],
  [17], [`subthreshold_layer_exp`], [Cor. 2.2: $P <= n^(1-epsilon) ==> n^epsilon \/ 10^(6r) <= n \/ (10^(6r) P)$],
  [18], [`clique_offdiag_rank_le_one`], [§5: clique off-diagonal block $J_(a, b)$ over $FF_2$ has rank $<= 1$ (Ramsey barrier)],
)
#v(0.2em)
#text(size: 9pt)[*Table 2:* All 18 machine-verified theorems in `ThrDepthShiftIp.lean` (`lake build --wfail`, 11s, 0 warnings, 0 `sorry`).]
]
]

= References

#set par(hanging-indent: 1.8em, first-line-indent: 0em)
\[1\] A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, and G. Turán, "Threshold circuits of bounded depth," _Journal of Computer and System Sciences_, 46(2):129–154, 1993.

\[2\] R. Impagliazzo, R. Paturi, and M. E. Saks, "Size-depth tradeoffs for threshold circuits," _SIAM Journal on Computing_, 26(3):693–707, 1997.

\[3\] `anthropics/crypto-notes`, Note `000147-parity-threshold-circuit-size`: "How many threshold gates parity needs," 2026.

\[4\] `anthropics/crypto-notes`, Note `000146-inner-product-depth-two-threshold`: "Inner product is hard for depth-two threshold circuits," 2026.

\[5\] A. A. Razborov, "Lower bounds on the size of bounded depth circuits over a complete basis with logical addition," _Mathematical Notes_, 41(4):333–338, 1987.

\[6\] R. Smolensky, "Algebraic methods in the theory of lower bounds for Boolean circuit complexity," _Proceedings of the 19th Annual ACM Symposium on Theory of Computing (STOC)_, pp. 77–82, 1987.
