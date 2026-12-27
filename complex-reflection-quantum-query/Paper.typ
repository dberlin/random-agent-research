#let author = "Daniel Berlin"
#let title = "Exact and Bounded-Error Quantum Query Complexity of Complex Reflection Groups G(m, p, N) and Classical Weyl Groups D_N"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let CC = $bb(C)$
#let ZZ = $bb(Z)$
#let EE = $bb(E)$
#let Pr = $op("Pr")$
#let Tr = $op("Tr")$
#let rank = $op("rank")$
#let spn = $op("span")$
#let Irr = $op("Irr")$
#let Ind = $op("Ind")$
#let Res = $op("Res")$
#let Fix = $op("Fix")$
#let sgn = $op("sgn")$
#let id = $upright("id")$
#let Planch = $op("Planch")$
#let Unif = $op("Unif")$
#let QFT = $op("QFT")$
#let QLV = $Q_(upright("LV"))$
#let blam = $bold(lambda)$
#let one = $bold(1)$
#let calA = $cal(A)$
#let calS = $cal(S)$

#align(center)[
  #text(size: 14.2pt, weight: "bold", hyphenate: false)[
    Exact and Bounded-Error Quantum Query Complexity of \
    Complex Reflection Groups $G(m, p, N)$ and Classical Weyl Groups $D_N$
  ]

  #v(0.35em)
  #author \
  27 December 2026 \
  #text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/complex-reflection-quantum-query")[github.com/dberlin/random-agent-research/complex-reflection-quantum-query]]
]

#v(0.45em)

*Abstract.* We determine the unambiguous (Las Vegas) and asymptotic bounded-error quantum query complexity of group oracle identification for the infinite family of imprimitive complex reflection groups $G(m, p, N)$ and the classical Weyl groups $D_N = G(2, 2, N)$ under their natural $N$-dimensional unitary representation $rho$ in the controlled-oracle model $I plus.o rho(g)$ of Copeland–Pommersheim (`arXiv:1812.09428`) and Bae (`arXiv:2604.13554`). We establish four main results:
(1) *Exact distance, first-appearance multiplicity, and $QLV$ for $G(m, 1, N)$ (Theorem 1):* For all $m >= 1$, $N >= 2$, and every $m$-partition $blam = (lambda^((0)), dots, lambda^((m-1))) in Irr(G(m, 1, N))$, the tensor-product distance from $one$ is $d_T (one, blam) = m (|lambda^((0))| - lambda_1^((0))) + sum_(r=1)^(m-1) r |lambda^((r))|$, with a closed-form first-appearance multiplicity generalizing Bae's $(2N - 3)!!$ at $m = 2$, yielding $QLV (G(m, 1, N)) = max{m(N - 1), (m - 1)N}$ with a bottleneck phase transition at $N = m$.
(2) *Bidirectional (with-inverse) oracle identification (Theorem 2):* Granting controlled access to both $rho(g)$ and $rho(g)^dagger$ yields $d_T^(plus.minus) (one, blam) = 2(|lambda^((0))| - lambda_1^((0))) + sum_(r=1)^(m-1) min(r, m - r) |lambda^((r))|$ and $QLV^(plus.minus) (G(m, 1, N)) = max{2(N - 1), floor(m\/2) N}$. For $m >= 4$, the exact forward-to-bidirectional ratio is $max{m(1 - 1\/N), m - 1} \/ floor(m\/2)$ (e.g., $3\/2$ at $m = 4, N = 2$), converging asymptotically as $N -> infinity$ to $2$ for even $m >= 4$ and $2m\/(m - 1)$ for odd $m >= 5$.
(3) *All subgroups $G(m, p, N)$ and classical Weyl groups $D_N$ (Theorem 3):* For every $p divides m$, $H = G(m, p, N)$, and every irreducible constituent $mu$ of $Res_H^G (blam)$, $d_H (one, mu) = min_(0 <= k < p) d_(G(m,1,N)) (one, blam times.o eta^k)$. Completing all three infinite families of classical Weyl groups ($A_(N-1), B_N\/C_N, D_N$), we obtain $QLV (D_N) = max{N, floor(3N\/2) - 2}$ for all $N >= 2$, with a maximizing-shape uniqueness transition at $N = 6$ (modulo the twist orbit ${(alpha, beta), (beta, alpha)}$: unique $sgn$ orbit for $N = 2, 3$; four maximizing orbits at $N = 4, 5$; unique balanced column-pair orbit $((1^(floor(N\/2))), (1^(ceil(N\/2))))$ for $N >= 6$, splitting into two distinct irreps $mu_+, mu_-$ of equal multiplicity $(3a - 2)! \/ (2^(a-1) (a - 1)! a!)$ when $N = 2a$ is even).
(4) *Exact asymptotic bounded-error complexity $Q_delta$ and resolution of Bae's conjecture (Theorem 4):* Combining a rank/POVM bound with an elementary Plancherel first-row tail and a matching two-phase QFT algorithm, we prove $Q_delta (G(m, 1, N)) = ((m + 1)\/2) N plus.minus O(m sqrt(N log(1\/delta)))$ and $Q_delta (D_N) = (3\/2) N plus.minus O(sqrt(N log(1\/delta)))$. This sharply resolves Bae's conjecture linking bounded-error complexity to tensor-product graph eccentricity $QLV$: $Q_delta (B_N) \/ QLV (B_N) -> 3\/4$ and $Q_delta (G(m, 1, N)) \/ QLV (G(m, 1, N)) -> (m + 1)\/(2m) -> 1\/2$ (refuting any general $Q_delta tilde.op QLV$ equality), whereas $Q_delta (D_N) \/ QLV (D_N) -> 1$.

= Introduction, oracle model, and main results

In the *group oracle identification problem*, introduced by Copeland and Pommersheim \[1\] and recently studied for the hyperoctahedral group by Bae \[2\], a finite group $G$ acts via a faithful unitary representation $rho : G -> U(d)$, and an algorithm is given black-box access to the controlled oracle $I plus.o rho(g)$ for an unknown element $g in G$. The task is to identify $g$ using as few queries as possible.

Let $hat(G) = Irr(G)$ denote the set of irreducible unitary representations of $G$. After $t$ queries to $I plus.o rho(g)$ (possibly interleaved with arbitrary $g$-independent unitaries and ancillas), every amplitude of the algorithm's state is a linear combination of matrix entries of $(I plus.o rho(g))^(times.o t) tilde.equiv plus.o.big_(k=0)^t rho(g)^(times.o k)$. For each $blam in hat(G)$, define its *tensor-product distance* from the trivial representation $one$ as
$ d_T (one, blam) := min{t >= 0 : chevron.l rho^(times.o t), blam chevron.r_G > 0}, $
which is the shortest directed path length from $one$ to $blam$ in the tensor-product (McKay) graph of $rho$. Following \[1, 2\], the *unambiguous (Las Vegas) quantum query complexity* $QLV (G, rho)$ is the minimum number of controlled queries for which there exists a zero-error unambiguous identification protocol (one that outputs either the exact $g$ or an abort symbol, with nonzero success probability on every $g in G$). As shown in \[1, 2\], an unambiguous protocol exists at $t$ queries if and only if every $blam in hat(G)$ appears in $plus.o.big_(k=0)^t rho^(times.o k)$, so $QLV (G, rho)$ equals the eccentricity of $one$ in the tensor-product graph:
$ QLV (G, rho) = max_(blam in hat(G)) d_T (one, blam). $

*Remark (Unambiguous / Las Vegas vs. deterministic exact vs. bounded-error complexity).* It is important to distinguish three query-complexity notions:
- $QLV (G, rho)$ is the exact threshold for *unambiguous / Las Vegas* identification (zero error whenever the algorithm does not abort, matching \[1, 2\]).
- *Deterministic exact* identification (zero error, zero abort probability) is at least $QLV (G, rho)$, and in the non-adaptive setting additionally requires the multiplicity of each $blam$ in $plus.o.big_(k=0)^t rho^(times.o k)$ to be at least $dim blam$.
- *Bounded-error* query complexity $Q_delta (G, rho)$ ($delta in (0, 1)$) is the minimum number of (possibly adaptive, ancilla-assisted) controlled-$rho(g)$ queries required to identify a uniformly random $g in G$ with probability at least $1 - delta$.

Copeland and Pommersheim \[1\] proved $QLV (S_N) = N - 1$ for the symmetric group $S_N = G(1, 1, N)$ (type $A_(N-1)$). Recently, Bae \[2\] extended this to the hyperoctahedral group $B_N = G(2, 1, N)$ (type $B_N\/C_N$), proving $QLV (B_N) = 2(N - 1)$ for all $N >= 2$, deriving the bipartition distance formula $d_T (((N), emptyset), (alpha, beta)) = 2(N - alpha_1) - |beta|$, and showing that the bottleneck representation $sgn(sigma) = ((1^N), emptyset)$ appears for the first time with multiplicity $(2N - 3)!!$. Bae left open the remaining infinite family of classical Weyl groups $D_N = G(2, 2, N)$, the general imprimitive complex reflection groups $G(m, p, N)$, the effect of inverse-oracle access, and an explicit conjecture linking bounded-error / adversary query complexity to the tensor-product graph eccentricity $QLV$.

In this paper, we resolve all four directions completely. By the Shephard–Todd classification \[3\], the infinite family of irreducible finite complex reflection groups consists precisely of the imprimitive groups $G(m, p, N)$ ($m >= 1$, $p divides m$, $N >= 1$), which specialize to $S_N = G(1, 1, N)$, $B_N = G(2, 1, N)$, and $D_N = G(2, 2, N)$. Table 1 summarizes our main results alongside prior work.

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (1.28in, 1.82in, 1.80in, 1.55in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.5pt,
  [*Group / Model*], [*Unambiguous $QLV$*], [*Bounded-error $Q_delta$*], [*Asymptotic $Q_delta \/ QLV$*],
  [$S_N = G(1, 1, N)$ \[1\]], [$N - 1$], [$N - 1$ (exact) / $N - O(sqrt(N))$], [$1$],
  [$B_N = G(2, 1, N)$ \[2\] + Thm 4], [$2(N - 1)$], [$(3\/2) N plus.minus O(sqrt(N log(1\/delta)))$], [$3\/4$],
  [$D_N = G(2, 2, N)$ (Thms 3, 4)], [$max{N, floor(3N\/2) - 2}$], [$(3\/2) N plus.minus O(sqrt(N log(1\/delta)))$], [$1$],
  [$G(m, 1, N)$ fwd (Thms 1, 4)], [$max{m(N - 1), (m - 1)N}$], [$((m+1)\/2) N plus.minus O(m sqrt(N log(1\/delta)))$], [$(m + 1)\/(2m) -> 1\/2$],
  [$G(m, 1, N)$ bidir (Thm 2)], [$max{2(N - 1), floor(m\/2) N}$], [Open ($Theta(m N)$, see Sec. 6.3)], [—],
  [$G(m, p, N)$, $p divides m$ (Thm 3)], [$max_blam min_(0 <= k < p) d_G (one, blam times.o eta^k)$], [Upper: $G(m, 1, N)$ bound], [—],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Summary of unambiguous ($QLV$) and bounded-error ($Q_delta$) quantum query complexity for complex reflection groups $G(m, p, N)$ ($N >= 2$).]
]
]

*Theorem 1 (Exact Distance, First-Appearance Multiplicity, and $QLV$ for $G(m, 1, N)$).* _Let $m >= 1$ and $N >= 2$. For every $m$-partition $blam = (lambda^((0)), dots, lambda^((m-1))) in Irr(G(m, 1, N))$ with $n_r := |lambda^((r))|$ ($sum_(r=0)^(m-1) n_r = N$) and $s_0 := n_0 - lambda_1^((0))$ (setting $lambda_1^((0)) := 0$ if $lambda^((0)) = emptyset$):_
1. _(Exact $m$-partition distance):_
   $ d_T (one, blam) = m s_0 + sum_(r=1)^(m-1) r n_r. $
2. _(Exact first-appearance multiplicity): At $t^* = d_T (one, blam)$,_
   $ chevron.l rho^(times.o t^*), blam chevron.r_(G(m, 1, N)) = (t^* !) / ((m!)^(s_0) s_0 ! product_(r=1)^(m-1) (r!)^(n_r) n_r !) f^(lambda^((0)) \/ (lambda_1^((0)))) product_(r=1)^(m-1) f^(lambda^((r))), $
   _where $f^mu$ is the number of standard Young tableaux of shape $mu$, and $f^(lambda^((0)) \/ (lambda_1^((0)))) = f^(lambda^((0)) [1:])$ counts standard skew tableaux of $lambda^((0))$ with its first row removed._
3. _(Exact unambiguous / Las Vegas query complexity and phase transition):_
   $ QLV (G(m, 1, N)) = max{m(N - 1), (m - 1)N}. $
   _In particular, $m = 1$ recovers $QLV (S_N) = N - 1$ \[1\], and $m = 2$ recovers $QLV (B_N) = 2(N - 1)$ with bottleneck $sgn = ((1^N), emptyset)$ and multiplicity $(2N - 2)! \/ (2^(N-1) (N - 1)!) = (2N - 3)!!$ \[2\]. For $m >= 3$, a bottleneck phase transition occurs at $N = m$: for $N >= m$, the bottleneck is $sgn(sigma) = ((1^N), emptyset, dots, emptyset)$ at $m(N - 1)$ queries with multiplicity $(m(N - 1))! \/ ((m!)^(N-1) (N - 1)!)$; for $2 <= N <= m$, the bottleneck shifts to $(emptyset, dots, emptyset, mu)$ ($mu tack.r N$) at $(m - 1)N$ queries with multiplicity $((m - 1)N)! f^mu \/ (((m - 1)!)^N N!)$._

*Theorem 2 (Bidirectional / With-Inverse Oracle Identification on $G(m, 1, N)$).* _Suppose the algorithm has controlled access to both $rho(g)$ and $rho(g)^dagger$ (so $t$ queries span $(I plus.o rho plus.o rho^*)^(times.o t)$). For every $m >= 2$, $N >= 2$, and $blam in Irr(G(m, 1, N))$,_
$ d_T^(plus.minus) (one, blam) = 2(|lambda^((0))| - lambda_1^((0))) + sum_(r=1)^(m-1) min(r, m - r) |lambda^((r))|, $
_and therefore_
$ QLV^(plus.minus) (G(m, 1, N)) = max{2(N - 1), floor(m\/2) N}. $
_In particular, for every $m >= 4$ and $N >= 2$, we have $QLV^(plus.minus) (G(m, 1, N)) = floor(m\/2) N$, so the exact forward-to-bidirectional query ratio is_
$ (QLV (G(m, 1, N))) / (QLV^(plus.minus) (G(m, 1, N))) = (max{m(1 - 1\/N), m - 1}) / floor(m\/2). $
_As $N -> infinity$ at fixed $m$, this ratio converges asymptotically to $2$ for even $m >= 4$ and to $2m\/(m - 1) > 2$ for odd $m >= 5$; it is not exact at small $N$ (for example, $m = 4, N = 2$ gives $QLV = 6$, $QLV^(plus.minus) = 4$, and ratio $3\/2$)._

*Theorem 3 (Imprimitive Complex Reflection Groups $G(m, p, N)$ and Classical Weyl Groups $D_N$).* _For $p divides m$, let $H = G(m, p, N) := {(zeta, sigma) in G(m, 1, N) : (product_(j=1)^N zeta_j)^(m\/p) = 1}$, and let $eta(zeta, sigma) := (product_(j=1)^N zeta_j)^(m\/p)$ generate $Irr(G(m, 1, N)\/H) tilde.equiv ZZ_p$ (so $blam times.o eta^k$ cyclically shifts the $m$-tuple $blam$ by $k(m\/p) op("mod") m$)._
1. _For every $blam in Irr(G(m, 1, N))$ and every irreducible constituent $mu$ of $Res_H^G (blam)$,_
   $ d_H (one, mu) = min_(0 <= k < p) d_(G(m, 1, N)) (one, blam times.o eta^k). $
2. _(Exact unambiguous / Las Vegas complexity of $D_N = G(2, 2, N)$): For all $N >= 2$,_
   $ QLV (D_N) = max{N, floor((3N)/2) - 2} = cases(
     N & "if" 2 <= N <= 5,
     floor(3N\/2) - 2 & "if" N >= 6.
   ) $
   _The transition at $N = 6$ is the point where the maximizing shape becomes unique, not the numerical crossing (since $floor(3N\/2) - 2 = N$ at $N = 4, 5$). Modulo the twist orbit ${(alpha, beta), (beta, alpha)}$:_
   - _for $N = 2, 3$, the orbit ${(emptyset, (1^N)), ((1^N), emptyset)}$ (restricting to $sgn$) is the unique maximizer (with first-appearance multiplicity $2$ for $N = 2$ and $1$ for $N = 3$);_
   - _for $N = 4, 5$, exactly four orbits achieve $QLV (D_N) = N$: all ${(emptyset, beta), (beta, emptyset)}$ with $beta_1 <= 2$ (including $sgn$, with first-appearance multiplicity $1$), together with the balanced column-pair orbit ${((1^(floor(N\/2))), (1^(ceil(N\/2))))}$;_
   - _for $N >= 6$, the balanced column-pair orbit ${((1^(floor(N\/2))), (1^(ceil(N\/2))))}$ is the unique maximizer. When $N = 2a + 1$ is odd, it restricts to a single $D_N$-irrep with first-appearance multiplicity $(3a - 1)! \/ (2^(a-1) (a - 1)! (a + 1)!)$. When $N = 2a$ is even, $Res_(D_(2a))^(B_(2a)) ((1^a), (1^a)) = mu_+ plus.o mu_-$ splits into two distinct irreducible constituents $mu_+, mu_-$, each having equal first-appearance multiplicity $(3a - 2)! \/ (2^(a-1) (a - 1)! a!)$._

*Theorem 4 (Exact Asymptotic Bounded-Error Complexity $Q_delta$ and Resolution of Bae's Conjecture).* _For every $m >= 1$, $N >= 2$, and $delta in (0, 1)$:_
1. _(Lower bound via Plancherel concentration): For every possibly adaptive, ancilla-assisted algorithm using controlled-$rho(g)$ queries,_
   $ Q_delta (G(m, 1, N)) >= (m + 1) / 2 N - m sqrt(N) (3 + sqrt(1/2 ln (2 / (1 - delta)))) $
   _whenever $6 (0.822)^(3 sqrt(N)) <= (1 - delta)\/2$, and likewise_
   $ Q_delta (D_N) >= 3 / 2 N - 2 sqrt(N) (3 + sqrt(1/2 ln (4 / (1 - delta)))) $
   _whenever $12 (0.822)^(3 sqrt(N)) <= (1 - delta)\/2$._
2. _(Matching explicit QFT algorithm): For all $m >= 1$, $N >= 2$, and $delta in (0, 1)$,_
   $ Q_delta (G(m, 1, N)) <= (N - 1) + ceil((m - 1) / 2 N + (m - 1) sqrt(N / 2 ln (1 / delta))) = (m + 1) / 2 N + O(m sqrt(N log(1\/delta))), $
   _and since $D_N <= B_N = G(2, 1, N)$, applying this algorithm at $m = 2$ gives $Q_delta (D_N) = (3\/2) N plus.minus O(sqrt(N log(1\/delta)))$._
3. _(Sharp resolution of Bae's conjecture \[2\]): For fixed $delta in (0, 1)$ and $m >= 1$ as $N -> infinity$,_
   - _for $B_N = G(2, 1, N)$: $Q_delta (B_N) \/ QLV (B_N) -> 3\/4$;_
   - _for $G(m, 1, N)$: $Q_delta (G(m, 1, N)) \/ QLV (G(m, 1, N)) -> (m + 1)\/(2m)$ (which tends to $1\/2$ as $m -> infinity$), refuting any general $Q_delta tilde.op QLV$ equality;_
   - _for $D_N$: $Q_delta (D_N) \/ QLV (D_N) -> 1$._

= Preliminaries on complex reflection groups $G(m, p, N)$

Let $m >= 1$ and $N >= 2$, and let $mu_m := {e^(2 pi upright(i) r \/ m) : 0 <= r < m}$ be the cyclic group of $m$-th roots of unity. The generalized symmetric group (wreath product) is $G(m, 1, N) := mu_m^N times.r S_N$, of order $m^N N!$, with group law $(zeta, sigma)(zeta', sigma') = (zeta dot (sigma dot zeta'), sigma sigma')$ where $(sigma dot zeta')_j = zeta'_(sigma^(-1)(j))$. Its natural $N$-dimensional unitary representation $rho : G(m, 1, N) -> U(N)$ acts on the standard basis ${e_1, dots, e_N}$ of $CC^N$ by
$ rho(zeta, sigma) e_j = zeta_(sigma(j)) e_(sigma(j)), quad j in [N] := {1, dots, N}. $
Equivalently, $rho(zeta, sigma) = D_zeta P_sigma$, where $D_zeta = op("diag")(zeta_1, dots, zeta_N)$ and $P_sigma e_j = e_(sigma(j))$. In particular, the character of $rho$ is $chi_rho (zeta, sigma) = Tr(rho(zeta, sigma)) = sum_(j in Fix(sigma)) zeta_j$.

For any divisor $p divides m$, the imprimitive complex reflection group $G(m, p, N)$ is the index-$p$ normal subgroup
$ G(m, p, N) := {(zeta, sigma) in G(m, 1, N) : (product_(j=1)^N zeta_j)^(m\/p) = 1}, $
of order $m^N N! \/ p$, inheriting the faithful representation $Res_(G(m,p,N))^(G(m,1,N)) (rho)$. Special cases recover all three infinite families of classical Weyl groups: $S_N = G(1, 1, N)$ ($A_(N-1)$), $B_N = G(2, 1, N)$ ($B_N\/C_N$), and $D_N = G(2, 2, N)$ ($D_N$).

*Representation theory of $G(m, 1, N)$.* By Clifford–Mackey theory (see, e.g., \[4\]), the irreducible representations of $G(m, 1, N)$ are canonically indexed by $m$-tuples of integer partitions $blam = (lambda^((0)), dots, lambda^((m-1)))$ with $sum_(r=0)^(m-1) |lambda^((r))| = N$. Writing $n_r := |lambda^((r))|$, let $H_(bold(n)) := product_(r=0)^(m-1) G(m, 1, n_r) <= G(m, 1, N)$ be the Young subgroup preserving a partition $[N] = B_0 union.sq dots union.sq B_(m-1)$ with $|B_r| = n_r$. Then
$ blam = Ind_(H_(bold(n)))^(G(m, 1, N)) (times.o.big_(r=0)^(m-1) psi_r), quad psi_r (zeta, sigma) := (product_(j in B_r) zeta_j^r) chi_(lambda^((r))) (sigma), $
where $chi_(lambda^((r)))$ is the irreducible character of $S_(n_r)$ indexed by $lambda^((r))$ (with degree $f^(lambda^((r)))$, the number of standard Young tableaux of shape $lambda^((r))$). The trivial representation is $one = ((N), emptyset, dots, emptyset)$, the sign representation of $S_N$ lifted to $G(m, 1, N)$ is $sgn = ((1^N), emptyset, dots, emptyset)$, and the dimension of $blam$ is
$ dim blam = binom(N, n_0, dots, n_(m-1)) product_(r=0)^(m-1) f^(lambda^((r))). $

*Controlled vs. uncontrolled oracle.* For $m >= 2$, the natural representation $rho$ does not contain $one$, and every irrep appearing in $rho^(times.o t)$ has total phase weight $sum_(r=0)^(m-1) r n_r equiv t op("mod") m$. In the controlled-oracle model $I plus.o rho(g)$ of \[1, 2\], $t$ queries access $(I plus.o rho)^(times.o t) tilde.equiv plus.o.big_(k=0)^t rho^(times.o k)$, removing this congruence obstruction and making $d_T (one, blam) < infinity$ for every $blam in hat(G)$.

= Forward distance, multiplicity, and $QLV$ for $G(m, 1, N)$: Proof of Theorem 1

Fix $m >= 1$, $N >= 2$, and $blam = (lambda^((0)), dots, lambda^((m-1))) in Irr(G(m, 1, N))$ with $n_r = |lambda^((r))|$ and $s_0 = n_0 - lambda_1^((0))$. Set $G := G(m, 1, N)$ and $H := H_(bold(n)) = product_(r=0)^(m-1) G(m, 1, n_r)$. As an $H$-representation, $Res_H^G (rho) = plus.o.big_(r=0)^(m-1) rho_r$, where $rho_r$ is the natural $n_r$-dimensional representation of the $r$-th factor $G(m, 1, n_r)$. Expanding $(plus.o.big_(r=0)^(m-1) rho_r)^(times.o t)$ and applying Frobenius reciprocity yields
$ chevron.l rho^(times.o t), blam chevron.r_G = chevron.l Res_H^G (rho^(times.o t)), times.o.big_(r=0)^(m-1) psi_r chevron.r_H = sum_(t_0 + dots + t_(m-1) = t) binom(t, t_0, dots, t_(m-1)) product_(r=0)^(m-1) chevron.l rho_r^(times.o t_r), psi_r chevron.r_(G(m, 1, n_r)). $
Because every factor $chevron.l rho_r^(times.o t_r), psi_r chevron.r_(G(m, 1, n_r))$ is a nonnegative integer, $chevron.l rho^(times.o t), blam chevron.r_G > 0$ if and only if there exist nonnegative integers $t_0, dots, t_(m-1)$ summing to $t$ such that each factor is strictly positive.

For each $r in {0, dots, m - 1}$, since $Tr(rho_r (zeta, sigma)) = sum_(j in Fix(sigma)) zeta_j$ and $chi_(lambda^((r)))$ is real-valued,
$ chevron.l rho_r^(times.o t_r), psi_r chevron.r_(G(m, 1, n_r)) = 1 / (n_r !) sum_(sigma in S_(n_r)) chi_(lambda^((r))) (sigma) EE_(zeta in mu_m^(n_r)) [(product_(j=1)^(n_r) zeta_j^(-r)) (sum_(j in Fix(sigma)) zeta_j)^(t_r)]. $
Expanding $(sum_(j in Fix(sigma)) zeta_j)^(t_r) = sum_(k_1 + dots + k_(n_r) = t_r) binom(t_r, k_1, dots, k_(n_r)) product_(j=1)^(n_r) zeta_j^(k_j)$ (with $k_j = 0$ forced whenever $j in.not Fix(sigma)$), the expectation over $zeta in mu_m^(n_r)$ selects precisely those tuples $(k_1, dots, k_(n_r)) in ZZ_(>= 0)^(n_r)$ satisfying $k_j equiv r op("mod") m$ for every $j in [n_r]$.

*Case 1: $1 <= r <= m - 1$.* If $n_r = 0$, then $t_r = 0$ gives multiplicity $1$. If $n_r >= 1$, then $k_j >= 0$ and $k_j equiv r op("mod") m$ force $k_j >= r >= 1$ for every $j in [n_r]$. Consequently, every $j in [n_r]$ must lie in $Fix(sigma)$ (so only $sigma = id$ survives) and $t_r = sum_(j=1)^(n_r) k_j >= r n_r$. At $t_r = r n_r$, the unique surviving tuple is $k_1 = dots = k_(n_r) = r$ at $sigma = id$, yielding
$ chevron.l rho_r^(times.o (r n_r)), psi_r chevron.r_(G(m, 1, n_r)) = (chi_(lambda^((r))) (id)) / (n_r !) binom(r n_r, r, dots, r) = ((r n_r)! f^(lambda^((r)))) / (n_r ! (r!)^(n_r)) > 0. $

*Case 2: $r = 0$.* If $n_0 = 0$, then $t_0 = 0$ gives multiplicity $1$ (and $s_0 = 0$). If $n_0 >= 1$, then every nonzero $k_j$ is a positive multiple of $m$, hence $k_j >= m$. Grouping tuples by the support size $s := |{j in Fix(sigma) : k_j > 0}| <= floor(t_0 \/ m)$, we obtain
$ EE_(zeta in mu_m^(n_0)) [(sum_(j in Fix(sigma)) zeta_j)^(t_0)] = sum_(s=0)^(floor(t_0 \/ m)) C(t_0, s; m) binom(|Fix(sigma)|, s), $
where $C(t_0, s; m) := sum_(a_1 + dots + a_s = t_0, ; a_i >= m, ; m divides a_i) binom(t_0, a_1, dots, a_s) >= 0$. Now $s! binom(|Fix(sigma)|, s)$ counts ordered $s$-tuples of distinct points in $[n_0]$ fixed by $sigma$, which is the permutation character of $Ind_(S_(n_0 - s))^(S_(n_0)) (one)$. By Frobenius reciprocity and the branching rule for $S_(n_0)$,
$ 1 / (n_0 !) sum_(sigma in S_(n_0)) chi_(lambda^((0))) (sigma) dot s! binom(|Fix(sigma)|, s) = chevron.l Res_(S_(n_0 - s))^(S_(n_0)) (lambda^((0))), one_(S_(n_0 - s)) chevron.r_(S_(n_0 - s)), $
which vanishes whenever $n_0 - s > lambda_1^((0))$ (i.e., $s < n_0 - lambda_1^((0)) = s_0$), because the trivial representation $one_(S_(n_0 - s))$ corresponds to the single-row partition $(n_0 - s)$, which is contained in $lambda^((0))$ if and only if $n_0 - s <= lambda_1^((0))$. When $s = s_0$, the branching multiplicity equals the number of standard skew Young tableaux of shape $lambda^((0)) \/ (lambda_1^((0)))$, which is $f^(lambda^((0)) [1:]) >= 1$ since deleting the first row leaves the valid Young diagram $lambda^((0)) [1:]$. Therefore $chevron.l rho_0^(times.o t_0), psi_0 chevron.r_(G(m, 1, n_0)) = 0$ for all $t_0 < m s_0$, while at $t_0 = m s_0$ only $s = s_0$ with $a_1 = dots = a_(s_0) = m$ contributes:
$ chevron.l rho_0^(times.o (m s_0)), psi_0 chevron.r_(G(m, 1, n_0)) = 1 / (s_0 !) binom(m s_0, m, dots, m) f^(lambda^((0)) \/ (lambda_1^((0)))) = ((m s_0)!) / ((m!)^(s_0) s_0 !) f^(lambda^((0)) \/ (lambda_1^((0)))) > 0. $

*Proof of Parts 1 and 2.* Combining Cases 1 and 2 shows that $chevron.l rho^(times.o t), blam chevron.r_G > 0$ requires $t = sum_(r=0)^(m-1) t_r >= m s_0 + sum_(r=1)^(m-1) r n_r =: t^*$, and at $t = t^*$ only the unique tuple $(t_0, t_1, dots, t_(m-1)) = (m s_0, n_1, 2 n_2, dots, (m - 1) n_(m-1))$ contributes. Substituting into the Frobenius expansion cancels $(m s_0)! product_(r=1)^(m-1) (r n_r)!$ identically, yielding
$ chevron.l rho^(times.o t^*), blam chevron.r_G = (t^* !) / ((m!)^(s_0) s_0 ! product_(r=1)^(m-1) (r!)^(n_r) n_r !) f^(lambda^((0)) \/ (lambda_1^((0)))) product_(r=1)^(m-1) f^(lambda^((r))). $

*Proof of Part 3.* Maximize $d_T (one, blam) = m(n_0 - lambda_1^((0))) + sum_(r=1)^(m-1) r n_r$ subject to $sum_(r=0)^(m-1) n_r = N$:
- If $n_0 = 0$, then $d_T (one, blam) = sum_(r=1)^(m-1) r n_r <= (m - 1)N$, with equality if and only if $n_(m-1) = N$, i.e., $blam = (emptyset, dots, emptyset, mu)$ for any $mu tack.r N$.
- If $n_0 >= 1$, then $lambda_1^((0)) >= 1$, so
  $ d_T (one, blam) <= m(n_0 - 1) + (m - 1)(N - n_0) = (m - 1)N + n_0 - m <= m(N - 1), $
  with equality at $n_0 = N$ and $lambda_1^((0)) = 1$, i.e., $blam = ((1^N), emptyset, dots, emptyset) = sgn$.

Hence $QLV (G(m, 1, N)) = max{m(N - 1), (m - 1)N}$. Since $m(N - 1) >= (m - 1)N <=> N >= m$, for $m >= 3$ the bottleneck transitions at $N = m$ from $(emptyset, dots, emptyset, mu)$ ($2 <= N <= m$) to $sgn$ ($N >= m$), with first-appearance multiplicities read off immediately from Part 2. #h(1fr) $square$

= Bidirectional oracle identification: Proof of Theorem 2

With controlled access to both $rho(g)$ and $rho(g)^dagger$, the representations accessible in $t$ queries are $Irr((I plus.o rho plus.o rho^*)^(times.o t))$, so $d_T^(plus.minus) (one, blam) = min{t >= 0 : chevron.l (rho plus.o rho^*)^(times.o t), blam chevron.r_G > 0}$. Repeating the Frobenius reciprocity reduction of Section 3 with $Res_H^G (rho plus.o rho^*) = plus.o.big_(r=0)^(m-1) (rho_r plus.o rho_r^*)$ and $Tr((rho_r plus.o rho_r^*)(zeta, sigma)) = sum_(j in Fix(sigma)) (zeta_j + zeta_j^(-1))$:
- *Case $1 <= r <= m - 1$:* Expanding $(sum_(j in Fix(sigma)) (zeta_j + zeta_j^(-1)))^(t_r)$ assigns to each $j in Fix(sigma)$ nonnegative integers $k_j^+, k_j^-$ contributing $zeta_j^(k_j^+ - k_j^-)$ to the phase and $k_j^+ + k_j^-$ to the total degree $t_r$. Surviving $EE_(zeta in mu_m^(n_r)) [product_(j=1)^(n_r) zeta_j^(k_j^+ - k_j^- - r)]$ requires $k_j^+ - k_j^- equiv r op("mod") m$ for every $j in [n_r]$. The minimum total degree $k_j^+ + k_j^-$ of a solution is $min(r, m - r) >= 1$ (attained by $(r, 0)$ if $r <= m\/2$ and $(0, m - r)$ if $r >= m\/2$). Thus $Fix(sigma) = [n_r]$ ($sigma = id$) is forced, and $t_r >= min(r, m - r) n_r$, which is attained with positive multiplicity.
- *Case $r = 0$ ($m >= 2$):* Obtaining $zeta_j^0 = 1$ with a nonempty product $k_j^+ + k_j^- > 0$ has minimum degree $2$ (attained by $k_j^+ = k_j^- = 1$, since $zeta_j zeta_j^(-1) = 1$, and also by $k_j^+ = 2$ or $k_j^- = 2$ when $m = 2$). Grouping by the number $s$ of coordinates with $k_j^+ + k_j^- > 0$ gives $s <= floor(t_0 \/ 2)$. By the exact same $S_(n_0)$ branching argument as in Theorem 1, positivity requires $s >= s_0 = n_0 - lambda_1^((0))$, forcing $t_0 >= 2 s_0$, attained with positive multiplicity at $t_0 = 2 s_0$.

Combining both cases establishes $d_T^(plus.minus) (one, blam) = 2(n_0 - lambda_1^((0))) + sum_(r=1)^(m-1) min(r, m - r) n_r$. To maximize over $sum_(r=0)^(m-1) n_r = N$:
- If $n_0 = 0$, the maximum is $floor(m\/2) N$, attained when $n_(floor(m\/2)) = N$.
- If $n_0 >= 1$, then $lambda_1^((0)) >= 1$ gives $d_T^(plus.minus) (one, blam) <= 2(n_0 - 1) + floor(m\/2) (N - n_0)$. As an affine function of $n_0 in [1, N]$, its maximum occurs at an endpoint: $n_0 = N$ gives $2(N - 1)$ (attained at $sgn$), while $n_0 = 1$ gives $floor(m\/2)(N - 1) <= floor(m\/2) N$.

Therefore $QLV^(plus.minus) (G(m, 1, N)) = max{2(N - 1), floor(m\/2) N}$. For $m >= 4$, $floor(m\/2) >= 2$ implies $floor(m\/2) N >= 2N > 2(N - 1)$ for all $N >= 2$, so $QLV^(plus.minus) (G(m, 1, N)) = floor(m\/2) N$ and the exact speedup ratio is
$ (QLV (G(m, 1, N))) / (QLV^(plus.minus) (G(m, 1, N))) = (max{m(N - 1), (m - 1)N}) / (floor(m\/2) N) = (max{m(1 - 1\/N), m - 1}) / floor(m\/2). $
For fixed $m >= 4$ and $N >= m$, this simplifies to $m(1 - 1\/N) \/ floor(m\/2)$, which tends as $N -> infinity$ to $m \/ floor(m\/2) = 2$ for even $m >= 4$ and to $2m \/ (m - 1) > 2$ for odd $m >= 5$. At small $N < m$, the ratio is strictly smaller: e.g., at $m = 4, N = 2$, $QLV = 6$ and $QLV^(plus.minus) = 4$, giving $3\/2$. (For $m = 2$, $rho$ is real so $QLV^(plus.minus) = QLV = 2(N - 1)$; for $m = 3$, $QLV^(plus.minus) = 2(N - 1)$ for all $N >= 2$, giving ratio $3\/2$ for $N >= 3$ and $2$ at $N = 2$.) #h(1fr) $square$

= Imprimitive subgroups $G(m, p, N)$ and Weyl groups $D_N$: Proof of Theorem 3

== Part 1: Cyclic-quotient restriction formula for $G(m, p, N)$

Let $G = G(m, 1, N)$ and $H = G(m, p, N)$ ($p divides m$). Since $H lt.closed.eq G$ with cyclic quotient $G\/H tilde.equiv ZZ_p$, Clifford theory guarantees that for every $blam in hat(G)$, the restriction decomposes into a multiplicity-free direct sum of distinct $H$-irreps
$ Res_H^G (blam) = mu_1 plus.o dots plus.o mu_s quad (s divides p) $
that form a single orbit under $G$-conjugation. Because $rho^(times.o t)$ is a representation of the ambient group $G$, its restriction $Res_H^G (rho^(times.o t))$ is $G$-conjugation-invariant, and hence the multiplicity $chevron.l Res_H^G (rho^(times.o t)), mu_i chevron.r_H$ is independent of $i in {1, dots, s}$. Letting $eta(zeta, sigma) = (product_(j=1)^N zeta_j)^(m\/p)$ generate $Irr(G\/H) tilde.equiv ZZ_p$, we have $Ind_H^G (one_H) = plus.o.big_(k=0)^(p-1) eta^k$, so Frobenius reciprocity gives
$ s dot chevron.l Res_H^G (rho^(times.o t)), mu_1 chevron.r_H = chevron.l Res_H^G (rho^(times.o t)), Res_H^G (blam) chevron.r_H = chevron.l rho^(times.o t), blam times.o Ind_H^G (one_H) chevron.r_G = sum_(k=0)^(p-1) chevron.l rho^(times.o t), blam times.o eta^k chevron.r_G. $
Since every term on the right is a nonnegative integer, $chevron.l Res_H^G (rho^(times.o t)), mu_1 chevron.r_H > 0$ if and only if $chevron.l rho^(times.o t), blam times.o eta^k chevron.r_G > 0$ for at least one $k in {0, dots, p - 1}$. Consequently,
$ d_H (one, mu_1) = min_(0 <= k < p) d_G (one, blam times.o eta^k). $

== Part 2: Exact complexity, orbit uniqueness, and multiplicities for $D_N$

Specializing to $D_N = G(2, 2, N)$ inside $B_N = G(2, 1, N)$, we have $p = 2$, $Irr(B_N)$ consists of bipartitions $(alpha, beta)$ with $|alpha| + |beta| = N$, and tensoring with $eta$ swaps $(alpha, beta) <-> (beta, alpha)$. By Theorem 1 at $m = 2$, $d_B (alpha, beta) := d_(B_N) (one, (alpha, beta)) = 2(|alpha| - alpha_1) + |beta|$, and by Part 1, every $D_N$-irrep $mu$ appearing in $Res_(D_N)^(B_N) (alpha, beta)$ has distance
$ d_(D_N) (one, mu) = min(d_B (alpha, beta), d_B (beta, alpha)). $
Set $a := |alpha|$ and $b := |beta| = N - a$. We analyze the two regimes:
- *Boundary case ($a = 0$ or $b = 0$):* Without loss of generality $a = 0$, $b = N$. Then $d_B (emptyset, beta) = N$ and $d_B (beta, emptyset) = 2(N - beta_1)$, so $min(d_B (emptyset, beta), d_B (beta, emptyset)) = min(N, 2(N - beta_1)) <= N$. Equality $N$ holds if and only if $2(N - beta_1) >= N$, i.e., $beta_1 <= floor(N\/2)$ (which always includes $beta = (1^N)$, giving $sgn$, since $N >= 2$).
- *Interior case ($a >= 1$ and $b >= 1$):* Here $alpha_1 >= 1$ and $beta_1 >= 1$, so $d_B (alpha, beta) = 2a + b - 2 alpha_1 <= 2a + b - 2$ and $d_B (beta, alpha) = 2b + a - 2 beta_1 <= 2b + a - 2$. Averaging yields
  $ min(d_B (alpha, beta), d_B (beta, alpha)) <= ((2a + b - 2) + (2b + a - 2)) / 2 = (3N - 4) / 2. $
  By integrality, $min <= floor(3N\/2) - 2$. This upper bound is achieved by the balanced column-pair $(alpha, beta) = ((1^(floor(N\/2))), (1^(ceil(N\/2))))$, for which $d_B (alpha, beta) = 2 floor(N\/2) + ceil(N\/2) - 2 = floor(3N\/2) - 2 <= d_B (beta, alpha)$.

Combining both cases proves $QLV (D_N) = max{N, floor(3N\/2) - 2}$ for all $N >= 2$.

*Twist-orbit uniqueness analysis.* Notice that $floor(3N\/2) - 2 < N$ for $N in {2, 3}$, $floor(3N\/2) - 2 = N$ for $N in {4, 5}$, and $floor(3N\/2) - 2 > N$ for $N >= 6$. Thus:
- *$N = 2, 3$:* Only the boundary case achieves $QLV (D_N) = N$. The condition $beta_1 <= floor(N\/2) = 1$ uniquely forces $beta = (1^N)$, so the orbit ${(emptyset, (1^N)), ((1^N), emptyset)}$ ($sgn$) is the unique maximizer.
- *$N = 4, 5$:* Both cases achieve $QLV (D_N) = N$. In the boundary case, $beta_1 <= floor(N\/2) = 2$ yields exactly three orbits: $beta in {(1^4), (2, 1, 1), (2, 2)}$ for $N = 4$, and $beta in {(1^5), (2, 1, 1, 1), (2, 2, 1)}$ for $N = 5$. In the interior case, $min(N + a - 2 alpha_1, N + b - 2 beta_1) = N$ forces $a >= 2 alpha_1 >= 2$ and $b >= 2 beta_1 >= 2$; since $a + b = N in {4, 5}$, this uniquely forces ${a, b} = {floor(N\/2), ceil(N\/2)}$ and $alpha_1 = beta_1 = 1$, i.e., the balanced column-pair orbit. Thus exactly four orbits achieve $QLV (D_N) = N$ at $N = 4$ and $N = 5$.
- *$N >= 6$:* The boundary case is strictly suboptimal ($N < floor(3N\/2) - 2$). In the interior case, $d_B (alpha, beta) + d_B (beta, alpha) = 3N - 2(alpha_1 + beta_1) <= 3N - 4$.
  - If $N = 2a$ is even, $floor(3N\/2) - 2 = 3a - 2$, so $min = 3a - 2$ forces $d_B (alpha, beta) + d_B (beta, alpha) >= 6a - 4 = 3N - 4$, hence $alpha_1 = beta_1 = 1$ and $d_B (alpha, beta) = d_B (beta, alpha) = 3a - 2$, which forces $|alpha| = |beta| = a$. Thus $((1^a), (1^a))$ is the unique maximizing orbit.
  - If $N = 2a + 1$ is odd, $floor(3N\/2) - 2 = 3a - 1$, so $d_B (alpha, beta) + d_B (beta, alpha) >= 6a - 2 = 3N - 5$. Since $3N - 2(alpha_1 + beta_1)$ is odd and $alpha_1, beta_1 >= 1$, it must equal $3N - 4$, forcing $alpha_1 = beta_1 = 1$. Then $d_B (alpha, beta) = N + |alpha| - 2 >= 3a - 1$ forces $|alpha| >= a$, and symmetrically $|beta| >= a$; since $|alpha| + |beta| = 2a + 1$, ${|alpha|, |beta|} = {a, a + 1}$. Thus ${((1^a), (1^(a+1))), ((1^(a+1)), (1^a))}$ is the unique maximizing orbit.

*Exact first-appearance multiplicities.* Applying the Frobenius identity $s dot chevron.l Res_(D_N)^(B_N) (rho^(times.o t^*)), mu chevron.r_(D_N) = chevron.l rho^(times.o t^*), (alpha, beta) chevron.r_(B_N) + chevron.l rho^(times.o t^*), (beta, alpha) chevron.r_(B_N)$ together with Theorem 1(2):
- For $sgn = Res_(D_N)^(B_N) ((1^N), emptyset)$ ($s = 1$, $t^* = N$): at $N = 2$, both $d_B ((1^2), emptyset) = 2$ and $d_B (emptyset, (1^2)) = 2$ contribute $1 + 1 = 2$; for $3 <= N <= 5$, only $(emptyset, (1^N))$ has distance $N < 2(N - 1)$, giving multiplicity $N! f^((1^N)) \/ ((1!)^N N!) = 1$.
- For odd $N = 2a + 1 >= 7$, $(1^a) != (1^(a+1))$ so $s = 1$, and $d_B ((1^a), (1^(a+1))) = 3a - 1 < 3a = d_B ((1^(a+1)), (1^a))$, so only $((1^a), (1^(a+1)))$ contributes, giving multiplicity $(3a - 1)! \/ (2^(a-1) (a - 1)! (a + 1)!)$.
- For even $N = 2a >= 4$, $((1^a), (1^a))$ is fixed by $eta$, so $Res_(D_(2a))^(B_(2a)) ((1^a), (1^a)) = mu_+ plus.o mu_-$ splits into $s = 2$ distinct irreducible constituents $mu_+, mu_-$. In the Frobenius identity, the two terms on the right are identical, so the factor $s = 2$ cancels cleanly: each constituent $mu_+$ and $mu_-$ has equal first-appearance multiplicity
  $ chevron.l Res_(D_(2a))^(B_(2a)) (rho^(times.o (3a - 2))), mu_(plus.minus) chevron.r_(D_(2a)) = chevron.l rho^(times.o (3a - 2)), ((1^a), (1^a)) chevron.r_(B_(2a)) = ((3a - 2)!) / (2^(a-1) (a - 1)! a!). $
Table 2 displays the exact maximizers and multiplicities for $N = 2, dots, 8$. #h(1fr) $square$

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (0.42in, 0.58in, 0.72in, 3.05in, 1.68in),
  align: (center, center, center, left, left),
  stroke: 0.4pt,
  inset: 3.3pt,
  [*$N$*], [*$QLV (D_N)$*], [*\# Orbits*], [*Maximizing twist orbits ${(alpha, beta), (beta, alpha)}$*], [*First-appearance mult.*],
  [$2$], [$2$], [$1$], [${(emptyset, (1^2))}$ ($sgn$)], [$2$],
  [$3$], [$3$], [$1$], [${(emptyset, (1^3))}$ ($sgn$)], [$1$],
  [$4$], [$4$], [$4$], [${(emptyset, (1^4))}, {(emptyset, (2,1,1))}, {(emptyset, (2,2))}, {((1^2), (1^2))}$ (splits)], [$1$ ($sgn$); $6$ each ($mu_+, mu_-$)],
  [$5$], [$5$], [$4$], [${(emptyset, (1^5))}, {(emptyset, (2,1^3))}, {(emptyset, (2,2,1))}, {((1^2), (1^3))}$], [$1$ ($sgn$); $10$ (balanced)],
  [$6$], [$7$], [$1$], [${((1^3), (1^3))}$ (splits into $mu_+, mu_-$)], [$105$ each ($mu_+, mu_-$)],
  [$7$], [$8$], [$1$], [${((1^3), (1^4))}$ (single irrep)], [$210$],
  [$8$], [$10$], [$1$], [${((1^4), (1^4))}$ (splits into $mu_+, mu_-$)], [$3150$ each ($mu_+, mu_-$)],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 2:* Exact twist-orbit maximizers and first-appearance multiplicities for $D_N = G(2, 2, N)$, $N = 2, dots, 8$.]
]
]

= Bounded-error complexity $Q_delta$ and Bae's conjecture: Proof of Theorem 4

== Part 1: Lower bound via Plancherel concentration

*Step 1 (Rank / POVM bound for adaptive, ancilla-assisted algorithms).* Consider any $t$-query quantum algorithm (possibly adaptive, with arbitrary ancilla workspace, deferring intermediate measurements to the end) querying $I plus.o rho(g)$, and let ${|psi_g chevron.r}_(g in G)$ be its final states. Each computational-basis amplitude $chevron.l x | psi_g chevron.r$ is a linear combination of matrix entries of $(I plus.o rho(g))^(times.o t) tilde.equiv plus.o.big_(k=0)^t rho(g)^(times.o k)$. By the Peter–Weyl theorem, the subspace $calS_t subset.eq L^2 (G)$ spanned by all matrix entries of irreps in $Irr(plus.o.big_(k=0)^t rho^(times.o k))$ has dimension
$ D_t := sum_(blam in hat(G) \ d_T (one, blam) <= t) (dim blam)^2. $
Viewing $M_(x, g) := chevron.l x | psi_g chevron.r$ as a matrix whose rows lie in $calS_t$, we have $rank(M) <= D_t$. Hence the orthogonal projector $P$ onto $spn{|psi_g chevron.r : g in G}$ satisfies $Tr(P) = rank(M) <= D_t$. For any POVM ${E_g}_(g in G)$ ($E_g succ.eq 0$, $sum_(g in G) E_g = I$), the average identification probability over $g tilde.op Unif(G)$ satisfies
$ p_(upright("succ")) = 1 / (|G|) sum_(g in G) chevron.l psi_g | P E_g P | psi_g chevron.r <= 1 / (|G|) sum_(g in G) Tr(P E_g P) = (Tr(P)) / (|G|) <= (D_t) / (|G|) = Pr_(blam tilde.op Planch(G)) [d_T (one, blam) <= t], $
where $Planch(G)$ is the Plancherel probability measure $Planch(G)(blam) := (dim blam)^2 \/ |G|$ on $hat(G)$.

*Step 2 (Elementary Plancherel first-row tail bound).* Recall that the Plancherel measure on $S_n$ is $Planch(n)(lambda) = (f^lambda)^2 \/ n!$. Although sharp Tracy–Widom / Vershik–Kerov asymptotics \[6\] are known, an elementary four-line bound suffices here. For any $n >= 1$ and $1 <= k <= n$, deleting the first row of any $lambda tack.r n$ with $lambda_1 = k$ yields a partition $mu = lambda[1:] tack.r (n - k)$ injectively, and every standard Young tableau of shape $lambda$ is determined by choosing which $k$ labels occupy row $1$ together with a standard tableau of shape $mu$, so $f^lambda <= binom(n, k) f^mu$. Summing $(f^lambda)^2$ over all $lambda tack.r n$ with $lambda_1 = k$ and using $sum_(mu tack.r n - k) (f^mu)^2 = (n - k)!$ gives
$ Pr_(lambda tilde.op Planch(n)) [lambda_1 = k] <= 1 / (n!) binom(n, k)^2 (n - k)! = 1 / (k!) binom(n, k) <= (n^k) / ((k!)^2) <= ((e^2 n) / (k^2))^k, $
where the last step uses $k! >= (k\/e)^k$. For any $n <= N$ and any integer $k >= 3 sqrt(N)$, we have $e^2 n \/ k^2 <= e^2 \/ 9 < 0.822$, so
$ Pr_(lambda tilde.op Planch(n)) [lambda_1 >= 3 sqrt(N)] <= sum_(k = ceil(3 sqrt(N)))^n (0.822)^k <= (0.822)^(3 sqrt(N)) / (1 - 0.822) < 6 (0.822)^(3 sqrt(N)). $
(This holds trivially when $n < 3 sqrt(N)$, where the probability is $0$.)

*Step 3 (Exact factorization and Hoeffding on $G(m, 1, N)$).* Using $dim blam = binom(N, n_0, dots, n_(m-1)) product_(r=0)^(m-1) f^(lambda^((r)))$ and $|G(m, 1, N)| = m^N N!$, the Plancherel measure on $G(m, 1, N)$ factorizes identically:
$ ((dim blam)^2) / (m^N N!) = (binom(N, n_0, dots, n_(m-1)) m^(-N)) product_(r=0)^(m-1) ((f^(lambda^((r))))^2) / (n_r !). $
Thus under $blam tilde.op Planch(G(m, 1, N))$, the block sizes $(n_0, dots, n_(m-1))$ follow $op("Multinomial")(N; 1\/m, dots, 1\/m)$, and conditionally on $n_0$, $lambda^((0)) tilde.op Planch(n_0)$. By Theorem 1(1),
$ d_T (one, blam) = m n_0 + sum_(r=1)^(m-1) r n_r - m lambda_1^((0)) = sum_(j=1)^N W_j - m lambda_1^((0)), $
where $W_1, dots, W_N$ are i.i.d. uniform on ${1, 2, dots, m}$ (with $EE[W_j] = (m + 1)\/2$ and range $m - 1 < m$). By Hoeffding's inequality \[5\], setting $c := sqrt((1\/2) ln(2\/(1 - delta)))$,
$ Pr [sum_(j=1)^N W_j <= (m + 1) / 2 N - c m sqrt(N)] <= exp(- (2 c^2 m^2 N) / (N (m - 1)^2)) <= e^(-2 c^2) = (1 - delta) / 2. $
By Step 2, $Pr [lambda_1^((0)) >= 3 sqrt(N)] <= 6 (0.822)^(3 sqrt(N)) <= (1 - delta)\/2$ under the hypothesis of Theorem 4(1). By a union bound, for any $t < ((m + 1)\/2) N - (3 + c) m sqrt(N)$,
$ p_(upright("succ")) <= Pr_(Planch(G(m, 1, N))) [d_T (one, blam) <= t] < (1 - delta) / 2 + (1 - delta) / 2 = 1 - delta, $
proving the lower bound on $Q_delta (G(m, 1, N))$.

*Step 4 (Extension to $D_N$).* Under restriction from $B_N$ to $D_N$ ($|D_N| = |B_N|\/2$):
- each non-symmetric orbit ${(alpha, beta), (beta, alpha)}$ ($alpha != beta$) merges into a single $D_N$-irrep $mu$ of dimension $dim(alpha, beta)$, contributing $(dim mu)^2 \/ |D_N| = ((dim(alpha, beta))^2 + (dim(beta, alpha))^2) \/ |B_N|$ to $Planch(D_N)$;
- each symmetric pair $(alpha, alpha)$ splits into two $D_N$-irreps $mu_+, mu_-$ of dimension $(1\/2) dim(alpha, alpha)$, contributing $2 ((dim(alpha, alpha)\/2)^2) \/ |D_N| = (dim(alpha, alpha))^2 \/ |B_N|$ to $Planch(D_N)$.

Thus the law of $d_(D_N) (one, mu)$ under $mu tilde.op Planch(D_N)$ coincides identically with the law of $min(d_B (alpha, beta), d_B (beta, alpha))$ under $(alpha, beta) tilde.op Planch(B_N)$. By symmetry of $(alpha, beta)$ and $(beta, alpha)$ under $Planch(B_N)$,
$ Pr_(Planch(D_N)) [d_(D_N) <= t] = Pr_(Planch(B_N)) [min(d_B (alpha, beta), d_B (beta, alpha)) <= t] <= 2 Pr_(Planch(B_N)) [d_B (alpha, beta) <= t]. $
Applying Step 3 at $m = 2$ with $(1 - delta)\/2$ in place of $1 - delta$ gives the $D_N$ lower bound immediately.

== Part 2: Matching explicit two-phase QFT algorithm

Given controlled-$rho(g)$ for an unknown $g = (zeta, sigma) in G(m, 1, N)$, consider the following two-phase algorithm:
- *Phase 1 ($N - 1$ queries):* For each $j = 1, dots, N - 1$, apply $rho(g)$ to $|j chevron.r$ to obtain $zeta_(sigma(j)) |sigma(j) chevron.r$ and measure in the computational basis. This recovers $sigma(1), dots, sigma(N - 1)$—and hence the remaining value $sigma(N)$—with zero error.
- *Phase 2 ($k$ queries):* Knowing $sigma$, *prepend* the known permutation unitary $P_sigma^(-1)$ (extended as the identity on the control-off state $|0 chevron.r$) *before* each controlled-$rho(g)$ query. Since $rho(zeta, sigma) |i chevron.r = zeta_(sigma(i)) |sigma(i) chevron.r$ and $P_sigma^(-1) |j chevron.r = |sigma^(-1)(j) chevron.r$, the composite single-query oracle $O_zeta := (I plus.o rho(g))(I plus.o P_sigma^(-1))$ acts diagonally as
  $ O_zeta |0 chevron.r = |0 chevron.r, quad O_zeta |j chevron.r = rho(g) P_sigma^(-1) |j chevron.r = zeta_j |j chevron.r quad (j in [N]). $
  Define the bounded-$ell_1$ index set $calA_k := {a in {0, dots, m - 1}^N : sum_(j=1)^N a_j <= k}$. Prepare the uniform superposition $|Phi_k chevron.r := |calA_k|^(-1\/2) sum_(a in calA_k) |a chevron.r$. Using $k$ queries to $O_zeta$, coherently query coordinate $j$ exactly $a_j$ times (padding the remaining $k - norm(a)_1$ queries with $|0 chevron.r$) to obtain
  $ |calA_k|^(-1\/2) sum_(a in calA_k) (product_(j=1)^N zeta_j^(a_j)) |a chevron.r. $
  Apply the inverse quantum Fourier transform $(QFT_(ZZ_m)^dagger)^(times.o N)$ and measure in the computational basis. Writing $zeta_j = e^(2 pi upright(i) z_j \/ m)$ ($z in {0, dots, m - 1}^N$), the amplitude of the true phase vector $|z chevron.r$ is $(|calA_k| m^N)^(-1\/2) sum_(a in calA_k) 1 = sqrt(|calA_k| \/ m^N)$, so the algorithm outputs the exact $g = (zeta, sigma)$ with probability
  $ p_(QFT) (N, m, k) = (|calA_k|) / (m^N) = Pr_(a tilde.op Unif({0, dots, m - 1}^N)) [sum_(j=1)^N a_j <= k] $
  for *every* $g in G(m, 1, N)$ (worst-case as well as average-case). Since $EE[a_j] = (m - 1)\/2$ and $a_j in [0, m - 1]$, Hoeffding's inequality \[5\] guarantees $p_(QFT) (N, m, k) >= 1 - delta$ for $k = ceil(((m - 1)\/2) N + (m - 1) sqrt((N\/2) ln(1\/delta)))$.

Summing Phase 1 and Phase 2 yields $Q_delta (G(m, 1, N)) <= (N - 1) + k = ((m + 1)\/2) N + O(m sqrt(N log(1\/delta)))$. Because $D_N <= B_N = G(2, 1, N)$, running this algorithm at $m = 2$ directly identifies any $g in D_N$ with the same error probability, yielding $Q_delta (D_N) <= (3\/2) N + O(sqrt(N log(1\/delta)))$, and hence $Q_delta (D_N) = (3\/2) N plus.minus O(sqrt(N log(1\/delta)))$ by Part 1.

== Part 3: Resolution of Bae's conjecture and open follow-ups

Bae \[2\] conjectured that bounded-error / adversary quantum query complexity for group oracle identification should track the tensor-product graph eccentricity $QLV$. Combining Theorems 1, 3, and 4 resolves this conjecture sharply:
- On $B_N = G(2, 1, N)$, $Q_delta (B_N) = (3\/2) N plus.minus O(sqrt(N log(1\/delta)))$ whereas $QLV (B_N) = 2(N - 1)$, giving an exact asymptotic separation $Q_delta (B_N) \/ QLV (B_N) -> 3\/4$.
- On general $G(m, 1, N)$, $Q_delta (G(m, 1, N)) = ((m + 1)\/2) N plus.minus O(m sqrt(N log(1\/delta)))$ whereas $QLV (G(m, 1, N)) = m(N - 1)$ ($N >= m$), giving $Q_delta (G(m, 1, N)) \/ QLV (G(m, 1, N)) -> (m + 1)\/(2m) -> 1\/2$ as $m -> infinity$. Thus no general $Q_delta tilde.op QLV$ equality holds: $QLV$ is governed by the extremal bottleneck $sgn$ (distance $m(N - 1)$), whereas $Q_delta$ is governed by the *typical* Plancherel distance $((m + 1)\/2) N$.
- By contrast, on $D_N = G(2, 2, N)$, the twist symmetry $(alpha, beta) <-> (beta, alpha)$ cuts the worst-case eccentricity down from $2N - 2$ to $floor(3N\/2) - 2$, aligning it with the typical Plancherel distance $(3\/2) N$ so that $Q_delta (D_N) \/ QLV (D_N) -> 1$.

This completes the proof of Theorem 4. #h(1fr) $square$

Two natural follow-ups remain open: (i) evaluating the discrete min-max $QLV (G(m, p, N)) = max_blam min_(0 <= k < p) d_G (one, blam times.o eta^k)$ in closed form for $p >= 3$, and (ii) closing the additive $N$ gap in bidirectional bounded-error complexity $Q_delta^(plus.minus) (G(m, 1, N))$, where the Plancherel lower bound gives $(m\/4 + Theta(1\/m)) N$ while a two-phase bidirectional QFT algorithm achieves $(1 + m\/4 - O(1\/m)) N$ (matching as $m -> infinity$).

= Independent computational verification

All four theorems are independently verified by the standalone script `verify_complex_reflection.py` (which exits `0` with zero mismatches):
- *Theorems 1 and 2 ($G(m, 1, N)$):* Constructed exact conjugacy classes and full induced character tables for all $10$ pairs $(m, N) in {(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2), (5, 3)}$ ($256$ irreps total). Verified character orthonormality, exact forward distance $d_T (one, blam)$, exact first-appearance multiplicity, bidirectional distance $d_T^(plus.minus) (one, blam)$, $QLV$, $QLV^(plus.minus)$, and the exact speedup ratio for $m >= 4$ ($0$ mismatches across all $256$ irreps).
- *Theorem 3 ($G(m, p, N)$ and $D_N$):* Directly verified $d_H (one, mu) = min_(0 <= k < p) d_G (one, blam times.o eta^k)$ on actual subgroup elements across $12$ groups $G(m, p, N)$ ($(2, 2, 2)$, $(2, 2, 3)$, $(2, 2, 4)$, $(3, 3, 2)$, $(3, 3, 3)$, $(4, 2, 2)$, $(4, 2, 3)$, $(4, 4, 2)$, $(4, 4, 3)$, $(6, 2, 2)$, $(6, 3, 2)$, $(6, 6, 2)$; $0$ mismatches); exhaustively enumerated all $D_N$ twist-orbit maximizers for $N = 2, dots, 8$ (confirming Table 2); and directly evaluated character inner products over all $192$ elements of $D_4$, confirming $chevron.l rho^t, sgn chevron.r_(D_4) = 0$ for $t <= 3$ and $1$ at $t = 4$, and multiplicity $6$ for each split constituent $mu_+, mu_-$ of $Res_(D_4)^(B_4) ((1^2), (1^2))$ at $t = 4$.
- *Theorem 4 (Plancherel tail, CDF vs. QFT, Phase 2 unitary):* Verified the four-line Plancherel first-row bound for all $k$ and $n in {4, 6, 8, 10, 12}$; directly verified the matrix identity $rho(g) P_sigma^(-1) = op("diag")(zeta)$ and exact QFT success probability $|calA_k| \/ m^N$ on $G(2, 1, 3)$ and $G(3, 1, 2)$; and computed exact Plancherel CDF lower bounds against exact QFT upper bounds at $delta = 1\/3$ (Table 3).

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (1.05in, 1.25in, 1.25in, 1.35in, 1.05in),
  align: (left, center, center, center, center),
  stroke: 0.4pt,
  inset: 3.3pt,
  [*Group*], [*Plancherel LB ($Q_(1\/3)$)*], [*QFT UB ($Q_(1\/3)$)*], [*Asymptotic leading term*], [*$QLV$*],
  [$G(2, 1, 6)$ ($B_6$)], [$>= 6$], [$<= 9$], [$9.0$], [$10$],
  [$G(2, 1, 10)$ ($B_(10)$)], [$>= 10$], [$<= 15$], [$15.0$], [$18$],
  [$G(3, 1, 6)$], [$>= 8$], [$<= 12$], [$12.0$], [$15$],
  [$G(3, 1, 10)$], [$>= 15$], [$<= 20$], [$20.0$], [$27$],
  [$G(4, 1, 6)$], [$>= 11$], [$<= 15$], [$15.0$], [$20$],
  [$D_6$], [$>= 5$], [$<= 9$], [$9.0$], [$7$],
  [$D_(10)$], [$>= 9$], [$<= 15$], [$15.0$], [$13$],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 3:* Exact Plancherel CDF lower bounds vs. exact QFT algorithm upper bounds at $delta = 1\/3$, compared to leading asymptotic term and $QLV$.]
]
]

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] D. Copeland and J. Pommersheim. _Quantum query complexity of symmetric oracle problems._ Quantum 5, 2021, 403 (`arXiv:1812.09428`). \
\[2\] J. H. Bae. _Quantum query complexity of the hyperoctahedral group._ Preprint, April 2026 (`arXiv:2604.13554`). \
\[3\] G. C. Shephard and J. A. Todd. _Finite unitary reflection groups._ Canadian Journal of Mathematics 6, 1954, pp. 274–304. \
\[4\] T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli. _Representation Theory and Harmonic Analysis of Wreath Products of Finite Groups._ London Mathematical Society Lecture Note Series 410, Cambridge University Press, 2014. \
\[5\] W. Hoeffding. _Probability inequalities for sums of bounded random variables._ Journal of the American Statistical Association 58(301), 1963, pp. 13–30. \
\[6\] A. M. Vershik and S. V. Kerov. _Asymptotics of the Plancherel measure of the symmetric group and the limiting form of Young tables._ Soviet Mathematics Doklady 18, 1977, pp. 527–531.
