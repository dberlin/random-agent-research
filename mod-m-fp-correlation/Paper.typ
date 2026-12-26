#let author = "Daniel Berlin"
#let title = "Exact Base-p Digit Distance and Universal exp(-Omega(n/d^2)) Correlation for MOD_m vs. F_p-Polynomials and AC^0[p] for All Coprime (p, m)"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.96in, y: 0.85in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)
#show table.cell: set par(justify: false)

#let FF = $bb(F)$
#let Fp = $bb(F)_p$
#let F2 = $bb(F)_2$
#let ZZ = $bb(Z)$
#let RR = $bb(R)$
#let NN = $bb(N)$
#let CC = $bb(C)$
#let EE = $bb(E)$
#let PP = $cal(P)$
#let AC = $sans("AC")$
#let ACC = $sans("ACC")$
#let MOD = $sans("MOD")$
#let OR = $sans("OR")$
#let AND = $sans("AND")$
#let NOT = $sans("NOT")$
#let RM = $upright("RM")$
#let Mult = $op("Mult")$
#let rank = $op("rank")$
#let dist = $op("dist")$
#let span = $op("span")$
#let sgn = $op("sgn")$
#let ee = $upright("e")$
#let hw(x) = $abs(#x)$

#align(center)[
  #text(size: 14.0pt, weight: "bold", hyphenate: false)[
    Exact Base-$p$ Digit Distance and Universal $exp(-Omega_(p, m)(n \/ d^2))$ Correlation \
    for $MOD_m$ vs. $Fp$-Polynomials and $AC^0[p]$ for All Coprime $(p, m)$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* Determining the maximum correlation between modular counting functions $MOD_m$ and low-degree polynomials over a coprime prime field $Fp$—or constant-depth circuits $AC^0[p]$—is a central problem in circuit complexity. Classical bounds either give only inverse-polynomial decay $O(d \/ sqrt(n))$ (Smolensky, 1987) or suffer an exponential dependence on degree $exp(-Omega(n \/ c^d))$ (Bourgain, 2005; Green–Roy–Straubing, 2005; Chattopadhyay, 2007; Viola–Wigderson, 2007). Recent breakthroughs have overcome both barriers: Chattopadhyay et al. (2026) for odd-field parity, `000207` (2026) and concurrently Hosseini–Viola (2026) for $p = 2$ at all frequencies (with `000207` also treating $AC^0[2]$ at frequency $1\/3$ and odd-$p$ parity), and Xin Li (2026, Theorem 6.6 and Corollaries 6.9–6.10), who established the fixed-coprime-moduli $exp(-Omega_(p, m)(n \/ d^2))$ estimate for arbitrary $Fp$-polynomial additive characters with quartic modulus dependence $O(m^4)$ in $m$.

We develop an independent linear-algebraic and Fourier-analytic framework for *every prime $p$*, *every real frequency $theta in RR$*, *every modulus $m >= 2$ with $p divides.not m$*, and *every $AC^0[p]$ circuit*, yielding five substantial advances. First (*Theorem 1*), for every prime power $Q = p^r >= p$ ($r >= 1$) and $n >= 0$, we determine the *exact* minimum Hamming distance on the Boolean cube ${0, 1}^n$ from the $r$-th base-$p$ digit $sigma_Q (x) = floor(hw(x) \/ Q) mod p = binom(hw(x), Q) mod p$ to the space $PP_(< Q)({0, 1}^n, Fp)$ of arbitrary (non-symmetric) multilinear $Fp$-polynomials of degree $< Q$: it equals $\#\{x in {0, 1}^n : hw(x) in.not W\}$, where $m_0 = floor((n - Q) \/ 2)$ and $W = \{w in \{0, dots, n\} : (w - (m_0 + 1)) mod (p Q) < Q\}$. Second (*Theorem 2*), combining this exact rank mechanism with diagonal conjugation of inclusion matrices, Fourier analysis of $bold(1)_W$, two-regime frequency blending, and tensor-power prefactor removal, we prove that for *every* arbitrary $P in PP_(< Q)({0, 1}^n, Fp)$ and *every* real frequency $theta in RR$ with $delta := dist(theta, frac(1, Q) ZZ) in [0, frac(1, 2 Q)]$,
$ |EE_(x in {0, 1}^n) [zeta^(P(x)) ee(theta hw(x))]| <= exp(-frac(3 pi^2, 8) n min(delta, frac(1, p Q))^2), $
with the sharper zero-prefactor bound $cos^n (pi delta)$ whenever $0 <= delta <= frac(1, p Q)$—which we prove is optimal up to a universal constant factor $frac(p sin(pi \/ p), pi)$ throughout the small-angle regime (*Remark 1*). Specializing to $theta = a \/ m$ ($p divides.not m$, $a in \{1, dots, m - 1\}$) yields $exp(-frac(3 pi^2, 8) frac(n, max(p, m)^2 Q^2))$ (*Corollary 2.1*), improving Li's quartic $O(m^4)$ modulus dependence to quadratic $O(m^2)$ for fixed $p$. Third (*Theorem 3* and *Corollary 3.1*), constructing a *strictly ${0, 1}$-valued* Razborov–Smolensky probabilistic polynomial and expanding $sgn(h(x))$ as a degree-preserving odd power series, we prove that every $AC^0[p]$ circuit $C$ of depth $h >= 1$ and size $s >= 2$ satisfies
$ |EE_x [(-1)^(C(x)) ee(a hw(x) \/ m)]| <= 5 exp(-frac(3 pi^2, 16) frac(n, max(p, m)^2 Q^2)) $
for every $a in \{1, dots, m - 1\}$, where $Q = p^r in (d, max(p, p d)]$ and $d = (p - 1)^h ceil(log_p 32) ceil(log_p (32 s))^(h - 1)$—yielding $exp(-Omega_(p, m, h)(n \/ (log s)^(2 h - 2)))$ for fixed depth $h$ when $n \/ (log s)^(2 h - 2) -> infinity$ (in particular polynomial size $s = n^(O(1))$), improving Li's weaker stretched-exponential circuit consequence—and remainder-indicator bias at most $frac(5(m - 1), m) exp(-frac(3 pi^2, 16) frac(n, max(p, m)^2 Q^2))$ for every residue $r_0 in \{0, dots, m - 1\}$. Fourth (*Proposition 1*), we prove a near-matching $exp(-O(n log p \/ (p^2 Q^2)))$ obstruction showing that the odd-prime $p^2$ phase loss in Theorem 2 is necessary up to a $log p$ factor. We also analyze barriers at composite polynomial moduli and $d >= sqrt(n)$, and report a partial Lean 4.36 formalization (`ModMFpCorrelation.lean`, 20 verified component theorems, zero warnings, zero `sorry`).

= Introduction and main results

Understanding how well low-degree polynomials over a finite field $Fp$—and more broadly, constant-depth circuits with $MOD_p$ gates ($AC^0[p]$)—can correlate with a coprime modular counting function $MOD_m$ ($p divides.not m$) has been a flagship problem in Boolean function analysis and circuit complexity since Razborov \[1\] and Smolensky \[2\]. Smolensky's polynomial method \[2\] established an $O(d \/ sqrt(n))$ correlation bound between degree-$d$ $Fp$-polynomials and $MOD_m$ (for $p divides.not m$), yielding exponential size lower bounds for $AC^0[p]$ achieving success probability exceeding the trivial $1 - 1\/m + o(1)$ baseline under uniform inputs (equivalently, non-negligible centered bias as in Corollary 3.1; for $m > 2$, the constant-$0$ predictor already succeeds with probability $1 - 1\/m + o(1)$), yet giving only inverse-polynomial correlation decay even for constant degree $d = O(1)$.

Achieving *exponentially small* correlation $exp(-Omega(n))$ for constant degree $d$ required deep additive-combinatorial and Gowers-norm machinery. Bourgain \[3\], Green–Roy–Straubing \[4\], Chattopadhyay \[5\], and Viola–Wigderson \[6\] proved correlation bounds of the form $exp(-Omega_(p, m)(n \/ c^d))$ for $MOD_m$ against degree-$d$ polynomials over $Fp$ (and more generally against $AC^0[p]$ circuits), where the denominator $c^d$ grows *exponentially* in $d$—rendering the bound trivial as soon as $d = Omega(log n)$ and preventing strong exponential correlation bounds for super-polynomial-size $AC^0[p]$ circuits.

Several recent works broke the $c^d$ barrier in complementary regimes. Chattopadhyay et al. \[9, Corollary 3.4\] proved exponential correlation bounds for parity ($m = 2$) against polynomials over odd prime fields. In \[7\] (*How Well Can a Polynomial Modulo 2 Count Modulo 3?*), a purely linear-algebraic and Fourier-analytic framework proved the *exact* Hamming distance from the $r$-th binary digit $binom(hw(x), 2^r) mod 2$ to degree-$< 2^r$ $F2$-polynomials via Wilson's $F2$-rank formula, deduced the universal wave bound $cos^n (pi delta) <= exp(-frac(pi^2, 2) delta^2 n)$ for every real frequency $theta$ and arbitrary $P in PP_(< 2^r)({0, 1}^n, F2)$ (obtained concurrently by Hosseini–Viola \[10, Theorem 1\]), lifted it to $exp(-Omega(n \/ (log s)^(2 h - 2)))$ correlation for $AC^0[2]$ at frequency $1\/3$ in \[7, Corollary 4.1\] (with other odd moduli following immediately from \[7, Theorem 3.1\] by the same proof), and treated odd-prime parity ($m = 2$) in \[7, Theorem 5.2\] (retaining $p^2$ in the phase exponent via the two-phase Boolean identity of Lemma 4) and \[7, Theorem 6.1\] (field-uniform for equality with parity). Most recently, Xin Li \[11, Theorem 6.6 and Corollaries 6.9–6.10\] established the fixed-coprime-moduli $exp(-Omega_(p, m)(n \/ d^2))$ estimate for arbitrary $Fp$-polynomial additive characters (including non-Boolean outputs and every nonzero modular frequency), proving in our notation the bound
$ min{1, frac(p, 2) exp(-frac(3, 32 m^2) floor(frac(n, 86 m^2 (p - 1)^2 d^2 + 1)))} $
(whose prefactor $p\/2$ and floor can likewise be removed by disjoint-copy tensoring), together with a weaker stretched-exponential circuit consequence.

In this paper, we generalize the `digit` $->$ `waves` $->$ `circuits` framework to *every prime $p$*, *every real frequency $theta in RR$*, *every modulus $m >= 2$ with $p divides.not m$*, and *every $AC^0[p]$ circuit*. Relative to prior work—including Li \[11\]—our main independent contributions are: (1) the *exact* odd-prime base-$p$ digit distance on ${0, 1}^n$ (*Theorem 1*); (2) arbitrary real frequencies $theta in RR$ with zero-prefactor $cos^n (pi delta)$ in the small-angle regime (*Theorem 2*) and a matching constant-factor witness (*Remark 1*); (3) substantially improved modulus dependence—*quadratic* $O(m^2)$ in $m$ for fixed $p$ instead of Li's *quartic* $O(m^4)$; (4) an explicit near-linear-in-$n$ $AC^0[p]$ circuit correlation exponent (*Theorem 3* and *Corollary 3.1*), improving Li's weaker stretched-exponential circuit consequence; and (5) a near-matching $exp(-O(n log p \/ (p^2 Q^2)))$ obstruction (*Proposition 1*) proving that the odd-prime $p^2$ phase loss is necessary up to a $log p$ factor. Table 1 summarizes the comparison with prior work.

#block(breakable: false)[
#align(center)[
#set text(size: 8.6pt)
#table(
  columns: (auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.0pt,
  [*Result*], [*Scope / Moduli $(p, m)$*], [*Degree-$d$ $Fp$-poly bound*], [*$AC^0[p](h, s)$ vs. $MOD_m$*],
  [Smolensky \[2\]], [All coprime $(p, m)$], [$O(d \/ sqrt(n))$], [$O((log s)^(h - 1) \/ sqrt(n))$],
  [Bourgain / GRS / Chatt. / VW \[3–6\]], [All coprime $(p, m)$], [$exp(-Omega_(p, m)(n \/ c^d))$], [$exp(-Omega(n \/ s^(O(1))))$],
  [Chattopadhyay et al. \[9\]], [Odd $p$, parity $m = 2$], [$exp(-Omega_p (n \/ d^2))$], [—],
  [`000207` \[7\] / Hosseini–Viola \[10\]], [$p = 2$, all $theta in RR$ (\[7\]: also odd $p, m = 2$)], [$cos^n (pi delta)$ ($p = 2$)], [$exp(-Omega_h (n \/ (log s)^(2 h - 2)))$ ($p = 2$, $theta = 1\/3$ in \[7\])],
  [Xin Li \[11\]], [All coprime $(p, m)$], [$exp(-Omega(n \/ (m^4 p^2 d^2)))$ (after tensoring)], [Stretched-exponential],
  [*This paper (Theorems 2–3)*], [*All prime $p$, all $theta in RR$, all $p divides.not m$*], [*$exp(-frac(3 pi^2, 8) frac(n, max(p, m)^2 Q^2))$* (and $cos^n (pi delta)$)], [*$5 exp(-frac(3 pi^2, 16) frac(n, max(p, m)^2 Q^2))$* ($exp(-Omega_(p, m, h)(n \/ (log s)^(2 h - 2)))$)],
)
#v(0.15em)
#text(size: 8.8pt)[*Table 1:* Correlation bounds for $MOD_m$ against degree-$d$ $Fp$-polynomials on ${0, 1}^n$ ($Q = p^r in (d, max(p, p d)]$) and $AC^0[p]$ circuits of depth $h$ and size $s$. The unprefactored $AC^0[p]$ asymptotic holds for fixed depth $h$ when $n \/ (log s)^(2 h - 2) -> infinity$.]
]
]

== Notation: Boolean cube ${0, 1}^n$ vs. full $p$-ary Reed–Muller

Fix a prime $p >= 2$, an integer $r >= 1$, and the prime power $Q := p^r >= p$. Throughout this paper, we write $ee(t) := e^(2 pi i t)$ for $t in RR$ and $zeta := ee(1 \/ p) = e^(2 pi i \/ p)$ for the canonical primitive $p$-th root of unity.

*Boolean cube ${0, 1}^n$ vs. full $p$-ary Reed–Muller.* It is essential to distinguish multilinear $Fp$-polynomials on the *Boolean cube* ${0, 1}^n subset.eq Fp^n$ from full $p$-ary Reed–Muller codes $RM_p (d, n)$ on $Fp^n$. On the Boolean cube ${0, 1}^n$, every coordinate satisfies $x_i^2 = x_i$, so every function $f : {0, 1}^n -> Fp$ has a unique multilinear representation $f(x) = sum_(S subset.eq [n]) c_S x^S$, where $x^S := product_(i in S) x_i$. We denote by
$ PP_(< Q)({0, 1}^n, Fp) := span_Fp \{x^S : S subset.eq [n], |S| < Q\} $
the space of multilinear $Fp$-polynomials of degree $< Q$ on ${0, 1}^n$ (equivalently, restrictions to ${0, 1}^n$ of polynomials in $Fp[x_1, dots, x_n]$ of total degree $< Q$), and write $PP_(<= d)({0, 1}^n, Fp) := PP_(< d + 1)({0, 1}^n, Fp)$. By contrast, the full $p$-ary Reed–Muller code $RM_p (d, n)$ evaluates polynomials on all $p^n$ points of $Fp^n$ and includes non-multilinear monomials $x_i^(e_i)$ with $0 <= e_i <= p - 1$. Throughout, all expectations $EE_x [dot] := 2^(-n) sum_(x in {0, 1}^n) [dot]$ and Hamming weights $hw(x) := sum_(i=1)^n x_i in \{0, 1, dots, n\}$ are taken exclusively over the Boolean cube ${0, 1}^n$. For any $P : {0, 1}^n -> Fp$, the character value $zeta^(P(x))$ is well-defined because $P(x) in Fp = ZZ \/ p ZZ$.

== Statements of main results

Our first main theorem determines the *exact* minimum Hamming distance on ${0, 1}^n$ from the $r$-th base-$p$ digit of the Hamming weight to *every arbitrary* (not necessarily symmetric) polynomial in $PP_(< Q)({0, 1}^n, Fp)$.

*Theorem 1 (Exact base-$p$ digit distance on ${0, 1}^n$).* _Let $p$ be a prime, $r >= 1$, $Q = p^r >= p$, and $n >= 0$. Define $sigma_Q : {0, 1}^n -> Fp$ by_
$ sigma_Q (x) := floor(hw(x) / Q) mod p = binom(hw(x), Q) mod p. $
_Set $m_0 := floor((n - Q) \/ 2)$ and $W := \{w in \{0, dots, n\} : (w - (m_0 + 1)) mod (p Q) < Q\}$ (where $z mod (p Q)$ denotes the unique representative in $\{0, dots, p Q - 1\}$). Then_
$ min_(P in PP_(< Q)({0, 1}^n, Fp)) \#\{x in {0, 1}^n : sigma_Q (x) != P(x)\} = \#\{x in {0, 1}^n : hw(x) in.not W\}. $
_Moreover, equality is attained by an explicit $Q$-periodic symmetric polynomial $P^* in PP_(< Q)({0, 1}^n, Fp)$._

Crucially, Theorem 1 requires *no symmetrization* of $P$: in the monomial basis $\{x^S\}$ graded by $|S|$, the multiplication operator $Mult_(sigma_Q - P)$ has degree-$(j -> j + Q)$ leading blocks that are *completely independent of $P$* because $deg(P) < Q$ only populates lower shifts $j -> j'$ with $j' - j < Q$. Extending this leading-block invariance to arbitrary weighted linear forms $L(x) = sum_(i=1)^n c_i x_i$ ($p divides.not c_i$) via diagonal conjugation $M_(j + Q, j) = D_(j + Q) W_(j, j + Q)^top D_j^(-1)$ yields our universal wave correlation bound.

*Theorem 2 (Universal wave correlation over $Fp$).* _Let $p$ be a prime, $r >= 1$, $Q = p^r >= p$, $n >= 0$, $P in PP_(< Q)({0, 1}^n, Fp)$ be arbitrary, and $theta in RR$. Set_
$ delta := dist(theta, frac(1, Q) ZZ) in [0, frac(1, 2 Q)]. $
_(a) If_ $0 <= delta <= frac(1, p Q)$_, then (with zero prefactor)_
$ |EE_(x in {0, 1}^n) [zeta^(P(x)) ee(theta hw(x))]| <= cos^n (pi delta) <= exp(-frac(pi^2, 2) delta^2 n). $
_(b) For all $delta in [0, frac(1, 2 Q)]$,_
$ |EE_(x in {0, 1}^n) [zeta^(P(x)) ee(theta hw(x))]| <= exp(-frac(3 pi^2, 8) n min(delta, frac(1, p Q))^2). $

*Remark 1 (Grid resonance vs. exact cancellation, small-angle constant-factor optimality, and $d = 0$ convention).* Notice that $delta = 0$ precisely when $theta in frac(1, Q) ZZ$, but exact phase cancellation (correlation $1$) for $n >= 1$ is strictly more restrictive: because $P(x) in Fp$ supplies only $p$-th roots of unity, achieving correlation $1$ requires $zeta^(P(x)) ee(theta hw(x))$ to be constant on ${0, 1}^n$; comparing weights $0$ and $1$ forces $p theta in ZZ$, not merely $Q theta in ZZ$ (for example, $p = 3, Q = 9, theta = 1\/9, n = 1$ cannot attain $1$). At $theta = k \/ p in frac(1, p) ZZ$, the linear polynomial $P(x) := -k hw(x) mod p in PP_(< Q)({0, 1}^n, Fp)$ indeed achieves correlation $1$.

More generally, adapting \[7, §3 Step 4\] shows that Theorem 2(a)'s bound $cos^n (pi delta)$ is *optimal up to a constant factor* throughout the entire small-angle regime (and indeed at every grid point $theta = b \/ Q + delta$ with $b in ZZ$): define the $Q$-periodic function $psi(w) := zeta^(floor((w mod Q) \/ (Q \/ p)))$ on $ZZ \/ Q ZZ$. Writing $w = j (Q \/ p) + u$ ($0 <= j < p$, $0 <= u < Q \/ p$), its fundamental Fourier coefficient is
$ hat(psi)(1) = frac(1, Q) sum_(w=0)^(Q - 1) psi(w) ee(-frac(w, Q)) = frac(p, Q) sum_(u=0)^(Q \/ p - 1) ee(-frac(u, Q)) = frac(p, Q) frac(1 - ee(-1 \/ p), 1 - ee(-1 \/ Q)), $
which has magnitude $|hat(psi)(1)| = frac(p sin(pi \/ p), Q sin(pi \/ Q)) >= frac(p sin(pi \/ p), pi) >= frac(2, pi)$. Let $b' := (-b) mod Q in \{0, dots, Q - 1\}$. For each shift $s in \{0, dots, Q - 1\}$, the $(r - 1)$-th base-$p$ digit $P_s (x) := floor((s + b' hw(x)) \/ (Q \/ p)) mod p = binom(s + b' hw(x), Q \/ p) mod p$ has degree $<= Q \/ p < Q$ (by the expansion of $(1 + t)^(s + b' hw(x))$) and satisfies $zeta^(P_s (x)) = psi((s - b hw(x)) mod Q)$. Averaging over $s in \{0, dots, Q - 1\}$ yields
$ frac(1, Q) sum_(s=0)^(Q - 1) ee(-frac(s, Q)) EE_x [zeta^(P_s (x)) ee(theta hw(x))] = hat(psi)(1) EE_x [ee(delta hw(x))] = hat(psi)(1) ee(frac(delta n, 2)) cos^n (pi delta), $
so some shift $s$ attains $|EE_x [zeta^(P_s (x)) ee(theta hw(x))]| >= frac(p sin(pi \/ p), pi) cos^n (pi delta)$. Finally, for any degree bound $d >= 0$ (including $d = 0$), choosing $Q = p^r$ to be the smallest power of $p$ with $r >= 1$ and $Q > d$ gives $Q in (d, max(p, p d)]$ (so $Q = p$ when $d = 0$, and $Q in (d, p d]$ when $d >= 1$), cleanly covering $d = 0$ without degeneracy.

Specializing Theorem 2 to $theta = a \/ m$ for any modulus $m >= 2$ coprime to $p$ and any *nonzero* character $a in \{1, dots, m - 1\}$ immediately gives universal exponential correlation decay for $MOD_m$ against $Fp$-polynomials.

*Corollary 2.1 ($MOD_m$ vs. $Fp$-polynomials for all coprime $(p, m)$).* _Let $p$ be a prime, $m >= 2$ an integer with $p divides.not m$, $a in \{1, dots, m - 1\}$ any nonzero residue modulo $m$, $d >= 0$, and $Q = p^r in (d, max(p, p d)]$. Then for every arbitrary $P in PP_(<= d)({0, 1}^n, Fp)$,_
$ |EE_(x in {0, 1}^n) [zeta^(P(x)) ee(a hw(x) \/ m)]| <= exp(-frac(3 pi^2, 8) frac(n, max(p, m)^2 Q^2)). $
_Moreover, whenever $m >= p$ and $dist(a \/ m, frac(1, Q) ZZ) = frac(1, m Q)$ (e.g., $a Q equiv plus.minus 1 space (mod m)$), Theorem 2(a) yields the sharper zero-prefactor bound $cos^n (frac(pi, m Q)) <= exp(-frac(pi^2, 2 m^2 Q^2) n)$._

*Proof.* Since $p divides.not m$ and $Q = p^r$, we have $gcd(m, Q) = 1$. Because $a in \{1, dots, m - 1\}$ is nonzero modulo $m$, $m divides.not a Q$, so for every $b in ZZ$ the integer $a Q - b m$ is nonzero and hence $|a \/ m - b \/ Q| = |a Q - b m| \/ (m Q) >= 1 \/ (m Q)$. Thus $delta = dist(a \/ m, frac(1, Q) ZZ) >= frac(1, m Q)$, giving $min(delta, frac(1, p Q)) >= frac(1, max(p, m) Q)$. Substituting into Theorem 2(b) (and Theorem 2(a) in the second statement) completes the proof. #h(1fr) $square$

Finally, lifting Corollary 2.1 to $AC^0[p]$ circuits via a *strictly ${0, 1}$-valued* Razborov–Smolensky approximation and an odd power-series expansion of $sgn(h(x))$ cleanly separates wave correlation (*Theorem 3*) from remainder-indicator / predicate bias (*Corollary 3.1*).

*Theorem 3 ($AC^0[p]$ vs. $MOD_m$ exponential wave correlation).* _Let $p$ be a prime, $m >= 2$ an integer with $p divides.not m$, and $a in \{1, dots, m - 1\}$. Let $C : {0, 1}^n -> {0, 1}$ be an $AC^0[p]$ circuit of depth $h >= 1$ and size $s >= 2$ (using unbounded fan-in $OR$, $AND$, $NOT$, and $MOD_p$ gates). Set_
$ d := (p - 1)^h ceil(log_p 32) ceil(log_p (32 s))^(h - 1) quad "and" quad Q = p^r in (d, max(p, p d)]. $
_Then_
$ |EE_(x in {0, 1}^n) [(-1)^(C(x)) ee(a hw(x) \/ m)]| <= 5 exp(-frac(3 pi^2, 16) frac(n, max(p, m)^2 Q^2)). $
_In particular, for fixed depth $h$ in the regime $n \/ (log s)^(2 h - 2) -> infinity$ (such as polynomial size $s = n^(O(1))$), the prefactor $5$ is absorbed and the correlation is $exp(-Omega_(p, m, h)(n \/ (log s)^(2 h - 2)))$._

*Corollary 3.1 ($MOD_m$ remainder-indicator / predicate bias).* _Under the hypotheses of Theorem 3, for every residue $r_0 in \{0, dots, m - 1\}$,_
$ |EE_(x in {0, 1}^n) [(-1)^(C(x)) (bold(1)[hw(x) equiv r_0 space (mod m)] - frac(1, m))]| <= frac(5(m - 1), m) exp(-frac(3 pi^2, 16) frac(n, max(p, m)^2 Q^2)). $

= Proof of Theorem 1: exact base-$p$ digit distance

We give the complete, self-contained proof of Theorem 1, establishing first that the claimed distance is achieved by a $Q$-periodic symmetric polynomial and second that no arbitrary polynomial $P in PP_(< Q)({0, 1}^n, Fp)$ can achieve smaller distance.

== Lucas's theorem and exact attainability

For any integer $w >= 0$, write its base-$p$ expansion as $w = sum_(k >= 0) w_k p^k$ with digits $w_k in \{0, dots, p - 1\}$. Since $Q = p^r$ has a $1$ in base-$p$ position $r$ and $0$ in all other positions, Lucas's theorem gives
$ binom(w, Q) equiv binom(w_r, 1) product_(k != r) binom(w_k, 0) = w_r = floor(w / Q) mod p space (mod p). $
On the Boolean cube ${0, 1}^n$, the $Q$-th elementary symmetric polynomial $e_Q (x) := sum_(S subset.eq [n], |S| = Q) x^S$ evaluates to $binom(hw(x), Q)$, so $sigma_Q (x) = e_Q (x) mod p$ as a function ${0, 1}^n -> Fp$.

*Upper bound (exact attainability).* When $n < Q$, we have $sigma_Q (x) equiv 0 in PP_(< Q)({0, 1}^n, Fp)$, so the minimum distance is $0$. Moreover, $m_0 = floor((n - Q) \/ 2) <= -1$ implies $m_0 + 1 <= 0$ and $m_0 + 1 >= (n - Q + 1) \/ 2$, so for every $w in \{0, dots, n\}$,
$ 0 <= -(m_0 + 1) <= w - (m_0 + 1) <= n - (m_0 + 1) <= (n + Q - 1) / 2 <= Q - 1 < Q < p Q. $
Hence $W = \{0, dots, n\}$ and $\#\{x : hw(x) in.not W\} = 0$, so Theorem 1 holds trivially for $n < Q$.

Assume now that $n >= Q$. By Lucas's theorem, for every $0 <= k < Q$ and every $w >= 0$, $binom(w + Q, k) equiv binom(w, k) space (mod p)$, so the elementary symmetric polynomials $e_0, e_1, dots, e_(Q - 1) in PP_(< Q)({0, 1}^n, Fp)$ are all $Q$-periodic in $hw(x)$. On $\{0, dots, Q - 1\}$, the $Q times Q$ evaluation matrix $(binom(w, k) mod p)_(0 <= w, k < Q)$ is lower unitriangular (with $1$s on the diagonal and $0$s for $k > w$), hence invertible over $Fp$. Therefore $span_Fp \{e_0, dots, e_(Q - 1)\}$ equals the space of *all* $Q$-periodic functions of $hw(x)$ taking values in $Fp$.

Define $g : \{0, dots, Q - 1\} -> Fp$ by $g((m_0 + 1 + u) mod Q) := floor((m_0 + 1 + u) \/ Q) mod p$ for $u in \{0, dots, Q - 1\}$, and let $P^* in span_Fp \{e_0, dots, e_(Q - 1)\} subset.eq PP_(< Q)({0, 1}^n, Fp)$ be the unique $Q$-periodic symmetric polynomial with $P^*(x) = g(hw(x) mod Q)$. For any $w in \{0, dots, n\}$, write $w - (m_0 + 1) = t dot p Q + b Q + u$ with $t in ZZ$, $b in \{0, dots, p - 1\}$, and $u in \{0, dots, Q - 1\}$. Then
$ sigma_Q (w) = floor((m_0 + 1 + t p Q + b Q + u) / Q) mod p = (floor((m_0 + 1 + u) / Q) + b) mod p = (P^*(w) + b) mod p. $
Hence $sigma_Q (w) = P^*(w)$ if and only if $b = 0$, i.e., $(w - (m_0 + 1)) mod (p Q) = u < Q$, i.e., $w in W$. Thus $\#\{x in {0, 1}^n : sigma_Q (x) != P^*(x)\} = \#\{x in {0, 1}^n : hw(x) in.not W\}$ identically.

== Leading-block invariance, Wilson's rank formula, and telescoping lower bound

We prove the matching lower bound in a slightly more general weighted form that we reuse directly in Section 3.

*Lemma 1 (Leading-block diagonal conjugation for weighted linear forms).* _Let $n >= Q = p^r$, let $c = (c_1, dots, c_n) in ZZ_(>= 0)^n$ satisfy $p divides.not c_i$ for all $i in [n]$, and set $L(x) := sum_(i=1)^n c_i x_i$. Define $d_r (L(x)) := floor(L(x) \/ Q) mod p = binom(L(x), Q) mod p$. For any arbitrary $P in PP_(< Q)({0, 1}^n, Fp)$ and any $a in Fp$, let $f := d_r (L) + P - a : {0, 1}^n -> Fp$, and consider the multiplication operator $Mult_f : Fp^({0, 1}^n) -> Fp^({0, 1}^n)$, $g |-> f dot g$. Grade $Fp^({0, 1}^n) = plus.o.big_(j=0)^n V_j$ by monomial degree $V_j := span_Fp \{x^S : |S| = j\}$. Then:_
1. _$Mult_f (V_j) subset.eq plus.o.big_(i=0)^(min(n, j + Q)) V_i$ for every $0 <= j <= n$._
2. _For every $0 <= j <= n - Q$, the $(j + Q, j)$-block $M_(j + Q, j) : V_j -> V_(j + Q)$ of $Mult_f$ is *completely independent of $P$ and $a$*, and equals_
   $ M_(j + Q, j) = D_(j + Q) W_(j, j + Q)^top D_j^(-1), $
   _where $W_(j, j + Q)$ is the $binom(n, j) times binom(n, j + Q)$ subset-inclusion matrix ($(W_(j, j + Q))_(S, U) = 1$ iff $S subset.eq U$) and $D_k : V_k -> V_k$ is the invertible diagonal matrix $(D_k)_(U, U) := product_(i in U) c_i in Fp^times$._
3. _Consequently, $\#\{x in {0, 1}^n : d_r (L(x)) + P(x) = a\} <= \#\{x in {0, 1}^n : hw(x) in W\}$._

*Proof.* On ${0, 1}^n$, the formal power series identity
$ (1 + t)^(L(x)) = product_(i=1)^n (1 + t)^(c_i x_i) = product_(i=1)^n (1 + x_i sum_(k=1)^(c_i) binom(c_i, k) t^k) $
yields $binom(L(x), Q)$ as the coefficient of $t^Q$. Every term in the expansion selects a subset $S subset.eq [n]$ and positive integers $\{k_i}_(i in S)$ summing to $Q$, so $|S| <= Q$. Terms with $|S| < Q$ lie in $PP_(< Q)({0, 1}^n, Fp)$, while terms with $|S| = Q$ force $k_i = 1$ for every $i in S$ and contribute $(product_(i in S) c_i) x^S$. Thus
$ d_r (L(x)) equiv sum_(|T| = Q) (product_(i in T) c_i) x^T + R(x) space (mod p) $
for some $R in PP_(< Q)({0, 1}^n, Fp)$. Multiplying by any monomial $x^S in V_j$:
- Because $deg(R + P - a) < Q$, $(R + P - a) x^S$ lies strictly in $V_(<= j + Q - 1) := plus.o.big_(i=0)^(j + Q - 1) V_i$.
- For $|T| = Q$, $x^T x^S = x^(S union T)$ has degree $j + Q$ if and only if $T inter S = emptyset$, in which case $U = S union T$ has $|U| = j + Q$, $S subset.eq U$, and $product_(i in T) c_i = (product_(i in U) c_i) \/ (product_(i in S) c_i)$ in $Fp$. All terms with $T inter S != emptyset$ lie in $V_(<= j + Q - 1)$.

This proves (1) and (2): $M_(j + Q, j) = D_(j + Q) W_(j, j + Q)^top D_j^(-1)$, completely independent of $P$ and $a$.

For (3), in the indicator basis $\{bold(1)_x : x in {0, 1}^n\}$, $Mult_f$ is diagonal with nonzero entries precisely where $f(x) != 0$, so $rank_Fp (Mult_f) = \#\{x in {0, 1}^n : d_r (L(x)) + P(x) != a\}$. On the other hand, restrict $Mult_f$ to the submatrix $A$ with column blocks $V_0, V_1, dots, V_(n - Q)$ and row blocks $V_Q, V_(Q + 1), dots, V_n$. By (1), for $j' > j$ we have $j' + Q > j + Q$, so the $(j' + Q, j)$-block of $A$ is identically zero. Thus $A$ is *block upper-triangular* with diagonal blocks $M_(j + Q, j) = D_(j + Q) W_(j, j + Q)^top D_j^(-1)$ ($0 <= j <= n - Q$). Since $D_(j + Q)$ and $D_j^(-1)$ are invertible over $Fp$, block upper-triangularity yields
$ rank_Fp (Mult_f) >= rank_Fp (A) >= sum_(j=0)^(n - Q) rank_Fp (M_(j + Q, j)) = sum_(j=0)^(n - Q) rank_Fp (W_(j, j + Q)). $

We evaluate this sum exactly via Wilson's $Fp$-rank formula \[8\]: for $0 <= t <= k <= n - t$,
$ rank_Fp (W_(t, k)) = sum_(0 <= i <= t \ p divides.not binom(k - i, t - i)) (binom(n, i) - binom(n, i - 1)) $
(with $binom(n, -1) := 0$). Set $c(d) := bold(1)[p divides.not binom(d + Q, Q)]$ for $d >= 0$. By Lucas's theorem, $binom(d + Q, Q) equiv floor(d \/ Q) + 1 space (mod p)$, so
$ c(d) = 0 <==> floor(d / Q) equiv p - 1 space (mod p) <==> d mod (p Q) in [(p - 1) Q, p Q - 1]. $
Split the sum over $j in \{0, dots, n - Q\}$ at $m_0 = floor((n - Q) \/ 2)$, and let $m'_0 := n - Q - m_0 - 1$ (so $m'_0 in \{m_0 - 1, m_0\}$ and $n - m'_0 = m_0 + Q + 1$).

- *First half ($0 <= j <= m_0$):* Here $j <= j + Q <= n - j$, so Wilson's formula applies directly with $t = j$, $k = j + Q$. Putting $Delta_i := binom(n, i) - binom(n, i - 1)$ and $S(u) := sum_(d=0)^u c(d)$ (with $S(-1) := 0$), exchanging summation order and telescoping by parts gives
  $ sum_(j=0)^(m_0) rank_Fp (W_(j, j + Q)) = sum_(i=0)^(m_0) Delta_i sum_(d=0)^(m_0 - i) c(d) = sum_(i=0)^(m_0) binom(n, i) (S(m_0 - i) - S(m_0 - i - 1)) = sum_(i=0)^(m_0) binom(n, i) c(m_0 - i). $
  Since $m_0 - i equiv -(i - (m_0 + 1)) - 1 space (mod p Q)$, we have $c(m_0 - i) = 0 <==> (i - (m_0 + 1)) mod (p Q) in [0, Q - 1] <==> i in W$, so $c(m_0 - i) = bold(1)[i in.not W]$.

- *Second half ($m_0 + 1 <= j <= n - Q$):* Taking subset complements $S |-> [n] backslash S$ identifies $W_(j, j + Q)$ with $W_(n - j - Q, n - j)^top$. Setting $j' := n - j - Q$ (which ranges over $0 <= j' <= m'_0 <= m_0$) and applying the exact same telescoping identity gives
  $ sum_(j=m_0 + 1)^(n - Q) rank_Fp (W_(j, j + Q)) = sum_(j'=0)^(m'_0) rank_Fp (W_(j', j' + Q)) = sum_(i=0)^(m'_0) binom(n, i) c(m'_0 - i). $
  Substituting $w := n - i$ (which ranges over $m_0 + Q + 1 <= w <= n$) and using $m'_0 - i = (n - Q - m_0 - 1) - (n - w) = w - (m_0 + 1) - Q$, we find $c(m'_0 - i) = 0 <==> (w - (m_0 + 1) - Q) mod (p Q) in [(p - 1) Q, p Q - 1] <==> (w - (m_0 + 1)) mod (p Q) in [0, Q - 1] <==> w in W$, so $c(m'_0 - i) = bold(1)[w in.not W]$.

Finally, every $w in \{m_0 + 1, dots, m_0 + Q\}$ satisfies $w - (m_0 + 1) in \{0, dots, Q - 1\}$ and therefore lies in $W$. Combining both halves gives
$ rank_Fp (Mult_f) >= sum_(0 <= w <= m_0 \ w in.not W) binom(n, w) + sum_(m_0 + Q + 1 <= w <= n \ w in.not W) binom(n, w) = sum_(0 <= w <= n \ w in.not W) binom(n, w) = \#\{x in {0, 1}^n : hw(x) in.not W\}. $
Taking complements in ${0, 1}^n$ yields $\#\{x : d_r (L(x)) + P(x) = a\} = 2^n - rank_Fp (Mult_f) <= \#\{x : hw(x) in W\}$. #h(1fr) $square$

*Proof of Theorem 1.* Setting $c_1 = dots = c_n = 1$ (so $L(x) = hw(x)$ and $d_r (L(x)) = sigma_Q (x)$) and $a = 0$ in Lemma 1(3) (with $-P$ in place of $P$) shows $\#\{x : sigma_Q (x) != P(x)\} >= \#\{x : hw(x) in.not W\}$ for every arbitrary $P in PP_(< Q)({0, 1}^n, Fp)$. Together with the exact attainability by $P^*$ in Section 2.1, this proves Theorem 1. #h(1fr) $square$

= Proof of Theorem 2: universal wave correlation over $Fp$

We prove Theorem 2 in three steps: (1) a Fourier bound on $bold(1)_W$ yielding a weighted-linear-form correlation bound at frequencies $c_i \/ (p Q)$ ($p divides.not c_i$), (2) two-regime frequency blending for Case 1 ($0 <= delta <= frac(1, p Q)$) and Case 2 ($frac(1, p Q) < delta <= frac(1, 2 Q)$), and (3) tensor-power prefactor removal.

== Fourier bound on $bold(1)_W$ and weighted linear forms

*Lemma 2 (Weighted linear-form wave bound).* _Let $p$ be a prime, $Q = p^r >= p$, $n >= 0$, $c = (c_1, dots, c_n) in ZZ^n$ with $p divides.not c_i$ for all $i in [n]$, and $L(x) := sum_(i=1)^n c_i x_i$. Then for every arbitrary $P in PP_(< Q)({0, 1}^n, Fp)$,_
$ |EE_(x in {0, 1}^n) [zeta^(P(x)) ee(L(x) / (p Q))]| <= p Q^2 cos^n (frac(pi, p Q)). $

*Proof.* First reduce each coordinate modulo $p Q$ to its canonical representative $c'_i := c_i mod (p Q) in \{1, dots, p Q - 1\}$ (since $p divides.not c_i$, we have $p Q divides.not c_i$ and $p divides.not c'_i$). Setting $L'(x) := sum_(i=1)^n c'_i x_i$, we have $L'(x) >= 0$ identically on ${0, 1}^n$ (even when some original $c_i <= 0$) and $L'(x) equiv L(x) space (mod p Q)$, so $ee(L'(x) \/ (p Q)) = ee(L(x) \/ (p Q))$. Replace $L$ by $L'$.

*Step 1 (Fourier bound on $bold(1)_W$).* If $n < Q$, then $cos^n (frac(pi, p Q)) >= cos^Q (frac(pi, p Q)) >= (1 - frac(pi^2, 2 p^2 Q^2))^Q >= 1 - frac(pi^2, 2 p^2 Q) > 1 \/ (p Q^2)$, so the right-hand side exceeds $1$ and the bound is trivial. Assume $n >= Q$. Extend $bold(1)_W$ to the $p Q$-periodic function $h(w) := bold(1)[(w - (m_0 + 1)) mod (p Q) < Q]$ on $ZZ$, with discrete Fourier expansion
$ h(w) = sum_(k=0)^(p Q - 1) hat(h)(k) ee(frac(k w, p Q)), quad quad hat(h)(k) = frac(1, p Q) sum_(u=0)^(Q - 1) ee(-frac(k (m_0 + 1 + u), p Q)). $
We have $hat(h)(0) = Q \/ (p Q) = 1 \/ p$, and for $1 <= k <= p Q - 1$, $|hat(h)(k)| <= Q \/ (p Q) = 1 \/ p$. Taking the expectation over $x in {0, 1}^n$ and using $EE_x [ee(k hw(x) \/ (p Q))] = ee(frac(k n, 2 p Q)) cos^n (frac(pi k, p Q))$ together with $|cos(frac(pi k, p Q))| <= cos(frac(pi, p Q))$ for all $1 <= k <= p Q - 1$, we obtain
$ Pr_(x in {0, 1}^n) [hw(x) in W] = EE_x [h(hw(x))] <= frac(1, p) + sum_(k=1)^(p Q - 1) |hat(h)(k)| cos^n (frac(pi, p Q)) <= frac(1, p) + Q cos^n (frac(pi, p Q)). $
Write $epsilon := Q cos^n (frac(pi, p Q))$. By Lemma 1(3), for every $P' in PP_(< Q)({0, 1}^n, Fp)$ and every $a in Fp$, $p_a := Pr_x [d_r (L(x)) + P'(x) = a] <= frac(1, p) + epsilon$. Because $sum_(a in Fp) zeta^a = 0$ and $frac(1, p) + epsilon - p_a >= 0$ for every $a in Fp$,
$ |EE_x [zeta^(d_r (L(x)) + P'(x))]| = |sum_(a in Fp) (frac(1, p) + epsilon - p_a) zeta^a| <= sum_(a in Fp) (frac(1, p) + epsilon - p_a) = p epsilon = p Q cos^n (frac(pi, p Q)). $

*Step 2 (Lower-digit factorization).* Write $L(x) = sum_(t=0)^(r - 1) d_t (L(x)) p^t + d_r (L(x)) Q + p Q floor(L(x) \/ (p Q))$ in base $p$. Then
$ ee(frac(L(x), p Q)) = zeta^(d_r (L(x))) dot phi(d_0 (L(x)), dots, d_(r - 1) (L(x))), $
where $phi(d_0, dots, d_(r - 1)) := ee((sum_(t=0)^(r - 1) d_t p^t) \/ (p Q))$ has $|phi| = 1$ and depends only on the residue $u := L(x) mod Q in \{0, dots, Q - 1\}$. For each $u = sum_(t=0)^(r - 1) u_t p^t in \{0, dots, Q - 1\}$, its indicator
$ I_u (x) := bold(1)[L(x) equiv u space (mod Q)] = product_(t=0)^(r - 1) (1 - (d_t (L(x)) - u_t)^(p - 1)) in {0, 1} subset.eq Fp $
satisfies $deg(I_u) <= sum_(t=0)^(r - 1) (p - 1) p^t = p^r - 1 = Q - 1 < Q$ (since $d_t (L(x)) = binom(L(x), p^t) mod p$ has degree $<= p^t$ by the expansion of $(1 + t)^(L(x))$). Hence $I_u in PP_(< Q)({0, 1}^n, Fp)$.

Now apply the exact $Fp$-Fourier identity $zeta^y dot b = frac(1, p) sum_(lambda in Fp) zeta^(-lambda) zeta^(y + lambda b)$, valid for all $y in Fp$ and $b in \{0, 1\} subset.eq Fp$ (at $b = 1$ it averages $zeta^y$; at $b = 0$ it equals $zeta^y dot frac(1, p) sum_lambda zeta^(-lambda) = 0$). Setting $y = d_r (L(x)) + P(x)$ and $b = I_u (x)$, every polynomial $P' := P + lambda I_u$ still lies in $PP_(< Q)({0, 1}^n, Fp)$, so Step 1 gives
$ |EE_x [zeta^(d_r (L(x)) + P(x)) I_u (x)]| <= frac(1, p) sum_(lambda in Fp) |EE_x [zeta^(d_r (L(x)) + P(x) + lambda I_u (x))]| <= p Q cos^n (frac(pi, p Q)). $
Summing over all $u in \{0, dots, Q - 1\}$ with $|phi(u)| = 1$ yields
$ |EE_x [zeta^(P(x)) ee(frac(L(x), p Q))]| <= sum_(u=0)^(Q - 1) |phi(u)| dot |EE_x [zeta^(d_r (L(x)) + P(x)) I_u (x)]| <= p Q^2 cos^n (frac(pi, p Q)), $
completing the proof. #h(1fr) $square$

== Two-regime frequency blending and tensor-power prefactor removal

*Proof of Theorem 2.* Let $b in ZZ$ be a nearest integer to $Q theta$, so $theta = b \/ Q + eta$ with $|eta| = delta in [0, frac(1, 2 Q)]$. Replacing $(P, theta)$ by $(-P, -theta)$ (which conjugates the expectation and preserves $PP_(< Q)({0, 1}^n, Fp)$ and $delta$), we may assume $eta = delta in [0, frac(1, 2 Q)]$.

*Case 1 ($0 <= delta <= frac(1, p Q)$).* Set $omega := frac(1, p Q) <= frac(1, 4)$ (since $p Q = p^(r + 1) >= 4$) and bracket $theta$ by the two adjacent non-$frac(1, Q) ZZ$ frequencies
$ theta_- := frac(p b - 1, p Q) = frac(b, Q) - omega, quad quad theta_+ := frac(p b + 1, p Q) = frac(b, Q) + omega. $
Both numerators $p b - 1$ and $p b + 1$ are coprime to $p$. Solving $ee(theta x_i) = alpha ee(theta_- x_i) + beta ee(theta_+ x_i)$ on $x_i in \{0, 1\}$ (i.e., $alpha + beta = 1$ and $alpha ee(-omega) + beta ee(omega) = ee(delta)$) gives
$ alpha = ee(frac(omega + delta, 2)) frac(sin(pi (omega - delta)), sin(2 pi omega)), quad quad beta = ee(frac(delta - omega, 2)) frac(sin(pi (omega + delta)), sin(2 pi omega)). $
Since $0 <= pi(omega - delta) <= pi(omega + delta) <= 2 pi omega <= pi \/ 2$, all three sines are nonnegative, so
$ |alpha| + |beta| = frac(sin(pi (omega - delta)) + sin(pi (omega + delta)), sin(2 pi omega)) = frac(2 sin(pi omega) cos(pi delta), 2 sin(pi omega) cos(pi omega)) = frac(cos(pi delta), cos(pi omega)). $
Expanding $ee(theta hw(x)) = product_(i=1)^n (alpha ee(theta_- x_i) + beta ee(theta_+ x_i))$ into $2^n$ terms—each a weighted linear form $ee(L(x) \/ (p Q))$ with $c_i in \{p b - 1, p b + 1\}$ ($p divides.not c_i$)—and applying Lemma 2 to every term yields
$ |EE_x [zeta^(P(x)) ee(theta hw(x))]| <= (|alpha| + |beta|)^n dot p Q^2 cos^n (pi omega) = p Q^2 cos^n (pi delta). $

*Case 2 ($frac(1, p Q) < delta <= frac(1, 2 Q)$).* Note that Case 2 is vacuous for $p = 2$, so $p >= 3$ and $p Q >= 9$. Let $k := floor(p Q delta)$. Since $1 < p Q delta <= p \/ 2$, we have $1 <= k <= (p - 1) \/ 2$, so *both* $p b + k$ and $p b + k + 1$ are not divisible by $p$ (as $1 <= k < k + 1 <= (p + 1) \/ 2 < p$). Bracket $theta$ by the consecutive frequencies
$ theta_- := frac(p b + k, p Q), quad quad theta_+ := frac(p b + k + 1, p Q), $
whose half-spacing is $tau := frac(1, 2 p Q)$, so $theta = frac(theta_- + theta_+, 2) + eta'$ with $|eta'| <= tau$. By the exact same $2 times 2$ linear combination on $x_i in \{0, 1\}$, $ee(theta x_i) = alpha' ee(theta_- x_i) + beta' ee(theta_+ x_i)$ with
$ |alpha'| + |beta'| = frac(cos(pi eta'), cos(pi tau)) <= frac(1, cos(pi \/ (2 p Q))). $
Expanding the product over $i = 1, dots, n$ and applying Lemma 2 to each of the $2^n$ terms (all having $c_i in \{p b + k, p b + k + 1\}$, $p divides.not c_i$) gives, with $u := frac(pi, 2 p Q) in (0, frac(pi, 18)]$,
$ |EE_x [zeta^(P(x)) ee(theta hw(x))]| <= p Q^2 (frac(cos(2 u), cos u))^n. $
We claim that $ln(cos(2 u) \/ cos u) < -frac(3, 2) u^2$ for all $u in (0, pi \/ 4)$. Indeed, $g(u) := ln(cos(2 u)) - ln(cos u) + frac(3, 2) u^2$ satisfies $g(0) = 0$ and, using $tan(2 u) = 2 tan u \/ (1 - tan^2 u)$, $0 < tan^2 u < 1$, and $tan u > u$ on $(0, pi \/ 4)$,
$ g'(u) = 3 u - (2 tan(2 u) - tan u) = 3 u - tan u dot frac(3 + tan^2 u, 1 - tan^2 u) < 3 u - 3 tan u < 0. $
Hence $cos(2 u) \/ cos u < exp(-frac(3, 2) u^2) = exp(-frac(3 pi^2, 8 (p Q)^2))$, giving
$ |EE_x [zeta^(P(x)) ee(theta hw(x))]| <= p Q^2 exp(-frac(3 pi^2, 8) frac(n, (p Q)^2)). $

*Tensor-power prefactor removal.* Both Case 1 and Case 2 establish a bound of the form $|EE_(x in {0, 1}^n) [zeta^(P(x)) ee(theta hw(x))]| <= C rho^n$ valid for *all* $n >= 0$ and *all* $P in PP_(< Q)({0, 1}^n, Fp)$, with $C = p Q^2$ independent of $n$ and $rho = cos(pi delta)$ (Case 1) or $rho = exp(-frac(3 pi^2, 8 (p Q)^2))$ (Case 2). For any integer $k >= 1$, define $P^(plus.o k)(x^((1)), dots, x^((k))) := sum_(t=1)^k P(x^((t))) in PP_(< Q)({0, 1}^(k n), Fp)$. Applying the bound on $k n$ variables gives
$ |EE_(x in {0, 1}^n) [zeta^(P(x)) ee(theta hw(x))]|^k = |EE_(y in {0, 1}^(k n)) [zeta^(P^(plus.o k)(y)) ee(theta hw(y))]| <= C rho^(k n), $
so taking $k$-th roots and letting $k -> infinity$ removes $C$ completely, yielding $|EE_x [zeta^(P(x)) ee(theta hw(x))]| <= rho^n$. In Case 1, $cos(pi delta) <= exp(-frac(pi^2, 2) delta^2)$ (for $0 <= pi delta <= pi \/ 4$) proves (a). Since $frac(pi^2, 2) > frac(3 pi^2, 8)$, combining Case 1 and Case 2 proves (b) for all $delta in [0, frac(1, 2 Q)]$. #h(1fr) $square$

= Proof of Theorem 3 and Corollary 3.1: $AC^0[p]$ vs. $MOD_m$

To lift Corollary 2.1 from $Fp$-polynomials to $AC^0[p]$ circuits without losing any non-Boolean error charge for odd primes $p$, we first construct a *strictly ${0, 1}$-valued* Razborov–Smolensky probabilistic polynomial.

== Strictly ${0, 1}$-valued Razborov–Smolensky approximation and odd-$p$ cosine lift

*Lemma 3 (Strictly ${0, 1}$-valued Razborov–Smolensky polynomial).* _Let $p$ be a prime and let $C : {0, 1}^n -> {0, 1}$ be an $AC^0[p]$ circuit of depth $h >= 1$ and size $s >= 2$. There exists a distribution over polynomials $bold(P) in PP_(<= d)({0, 1}^n, Fp)$ of degree_
$ d <= (p - 1)^h ceil(log_p 32) ceil(log_p (32 s))^(h - 1) $
_such that:_
1. _*(Strict ${0, 1}$-valuedness everywhere)* For every input $x in {0, 1}^n$ and every realization of the random coins (including on error events), $bold(P)(x) in \{0, 1\} subset.eq Fp$._
2. _*(Pointwise error bound)* For every input $x in {0, 1}^n$, $Pr[bold(P)(x) != C(x)] < 1 \/ 16$._

*Proof.* Replace each gate of $C$ by a randomized $Fp$-polynomial with independent fresh coins, using Fermat's Little Theorem ($z^(p - 1) in \{0, 1\}$ for all $z in Fp$, equaling $0$ iff $z = 0$):
- *Input / $NOT$ gate:* $x_i in \{0, 1\}$ and $1 - y in \{0, 1\}$ (exact, degree multiplier $1$).
- *$MOD_p$ gate* on inputs $y_1, dots, y_k$: $G_(MOD_p)(y) := (sum_(i=1)^k y_i)^(p - 1) in \{0, 1\}$ (exact, zero error, degree multiplier $p - 1$).
- *$OR_k$ gate* with repetition parameter $ell >= 1$: sample independent uniform $c_(j, i) in Fp$ ($1 <= j <= ell$, $1 <= i <= k$) and output
  $ G_(OR)(y_1, dots, y_k) := 1 - product_(j=1)^ell (1 - (sum_(i=1)^k c_(j, i) y_i)^(p - 1)) in \{0, 1\}. $
  Every factor $1 - (sum_i c_(j, i) y_i)^(p - 1)$ lies strictly in $\{0, 1\}$ by Fermat's Little Theorem, so $G_(OR)(y) in \{0, 1\}$ identically everywhere. If all $y_i = 0$, then $G_(OR)(y) = 0$ deterministically; if some $y_(i^*) = 1$, each linear form $sum_i c_(j, i) y_i$ is uniform in $Fp$, so $Pr[G_(OR)(y) = 0] = p^(-ell)$. The degree multiplier is $(p - 1) ell$.
- *$AND_k$ gate* with repetition parameter $ell >= 1$: the dual construction
  $ G_(AND)(y_1, dots, y_k) := product_(j=1)^ell (1 - (sum_(i=1)^k c_(j, i) (1 - y_i))^(p - 1)) in \{0, 1\} $
  is likewise strictly $\{0, 1\}$-valued everywhere, has error at most $p^(-ell)$, and has degree multiplier $(p - 1) ell$.

Choose $ell_"top" := ceil(log_p 32)$ at the single output gate (error $<= 1 \/ 32$) and $ell := ceil(log_p (32 s))$ at each of the remaining $<= s - 1$ gates (error $<= 1 \/ (32 s)$ each). By induction from inputs to output, every gate outputs strictly in $\{0, 1\}$ on every input and every coin toss, the total degree is at most $(p - 1)^h ceil(log_p 32) ceil(log_p (32 s))^(h - 1)$, and by a union bound over all $<= s$ gates, $Pr[bold(P)(x) != C(x)] <= 1 \/ 32 + (s - 1) \/ (32 s) < 1 \/ 16$ for every $x in {0, 1}^n$. #h(1fr) $square$

*Lemma 4 (Odd-$p$ cosine-lift identity with zero non-Boolean error charge; cf. \[7, Theorem 5.2\]).* _Let $p$ be an odd prime, $a_p := (p - 1) \/ 2$, and $gamma := pi \/ (2 p)$. For every $y in \{0, 1\} subset.eq Fp$,_
$ (-1)^y = frac(e^(i gamma) zeta^(a_p y) + e^(-i gamma) zeta^(-a_p y), 2 cos gamma). $
_Because the probabilistic polynomial $bold(P)$ of Lemma 3 satisfies $bold(P)(x) in \{0, 1\}$ identically everywhere (never taking values in $\{2, dots, p - 1\}$ even on error events), this identity holds pointwise for $y = bold(P)(x)$ on every $x in {0, 1}^n$ and every coin toss with zero non-Boolean error charge._

*Proof.* At $y = 0$, the right-hand side is $(e^(i gamma) + e^(-i gamma)) \/ (2 cos gamma) = 1 = (-1)^0$. At $y = 1$, $zeta^(a_p) = e^(i pi (p - 1) \/ p) = -e^(-i pi \/ p) = -e^(-2 i gamma)$, so $e^(i gamma) zeta^(a_p) = -e^(-i gamma)$ and $e^(-i gamma) zeta^(-a_p) = -e^(i gamma)$, giving $(-e^(-i gamma) - e^(i gamma)) \/ (2 cos gamma) = -1 = (-1)^1$. #h(1fr) $square$

== Degree-preserving odd power-series amplification

*Proof of Theorem 3.* Let $bold(P) in PP_(<= d)({0, 1}^n, Fp)$ be the strictly $\{0, 1\}$-valued probabilistic polynomial of Lemma 3, and set $Q = p^r in (d, max(p, p d)]$. By Corollary 2.1, every deterministic $P in PP_(<= d)({0, 1}^n, Fp)$ satisfies
$ |EE_x [zeta^(P(x)) ee(a hw(x) \/ m)]| <= rho := exp(-frac(3 pi^2, 8) frac(n, max(p, m)^2 Q^2)). $
Define $h(x) := EE_(bold(P)) [(-1)^(bold(P)(x))] = (1 - 2 q_x) (-1)^(C(x))$, where $q_x := Pr[bold(P)(x) != C(x)] in [0, 1 \/ 16)$. Then $|h(x)| = 1 - 2 q_x in (7 \/ 8, 1]$, so $0 <= 1 - h(x)^2 < 1 - 49 \/ 64 = 15 \/ 64 < 1 \/ 4$ and $(-1)^(C(x)) = sgn(h(x))$ for every $x in {0, 1}^n$.

For any integer $K >= 1$, consider the odd polynomial truncation of $sgn(u) = u \/ sqrt(1 - (1 - u^2))$:
$ S_K (u) := sum_(k=0)^(K - 1) frac(binom(2 k, k), 4^k) u (1 - u^2)^k. $
Because $0 <= binom(2 k, k) \/ 4^k <= 1$ and $0 <= 1 - h(x)^2 < 1 \/ 4$, the pointwise truncation error satisfies
$ |(-1)^(C(x)) - S_K (h(x))| = sum_(k=K)^infinity frac(binom(2 k, k), 4^k) |h(x)| (1 - h(x)^2)^k <= sum_(k=K)^infinity 4^(-k) = frac(4, 3) dot 4^(-K). $

Next, bound $|EE_x [h(x)^(2 j + 1) ee(a hw(x) \/ m)]|$ for any odd power $2 j + 1 >= 1$. Writing $h(x)^(2 j + 1) = EE_(bold(P)_1, dots, bold(P)_(2 j + 1)) [product_(t=1)^(2 j + 1) (-1)^(bold(P)_t (x))]$ with independent copies $bold(P)_t$ of $bold(P)$:
- For $p = 2$: $product_(t=1)^(2 j + 1) (-1)^(bold(P)_t (x)) = (-1)^(sum_(t=1)^(2 j + 1) bold(P)_t (x))$, where $sum_(t=1)^(2 j + 1) bold(P)_t in PP_(<= d)({0, 1}^n, F2)$ still has degree $<= d$. Set $B := 1$.
- For odd $p >= 3$: by Lemma 4 (applied pointwise everywhere with zero non-Boolean error charge), expanding the product of $2 j + 1$ copies yields $2^(2 j + 1)$ terms of the form $zeta^(sum_(t=1)^(2 j + 1) sigma_t a_p bold(P)_t (x))$ ($sigma_t in \{-1, +1\}$), where every exponent $sum_(t=1)^(2 j + 1) sigma_t a_p bold(P)_t$ still lies in $PP_(<= d)({0, 1}^n, Fp)$, and the sum of absolute values of the coefficients is $B^(2 j + 1)$ where $B := 1 \/ cos(pi \/ (2 p))$.

In both cases, $1 <= B <= 1 \/ cos(pi \/ 6) = 2 \/ sqrt(3)$ (so $1 + B^2 <= 7 \/ 3$), and Corollary 2.1 gives $|EE_x [h(x)^(2 j + 1) ee(a hw(x) \/ m)]| <= B^(2 j + 1) rho$. Expanding $S_K (h(x)) = sum_(k=0)^(K - 1) frac(binom(2 k, k), 4^k) sum_(j=0)^k binom(k, j) (-1)^j h(x)^(2 j + 1)$ and summing the geometric series:
$ |EE_x [S_K (h(x)) ee(a hw(x) \/ m)]| <= sum_(k=0)^(K - 1) B (1 + B^2)^k rho = frac((1 + B^2)^K - 1, B) rho < (7 / 3)^K rho <= frac(7, 12) dot 4^K rho, $
where $(7 \/ 3)^K <= frac(7, 12) dot 4^K$ holds for every integer $K >= 1$ (equality at $K = 1$, strict for $K >= 2$).

If $rho = 1$ the claimed bound $5 sqrt(rho) = 5$ is trivial. Otherwise $rho in (0, 1)$; choosing $K := ceil(frac(1, 2) log_4 (1 \/ rho)) >= 1$ gives $4^(-K) <= sqrt(rho)$ and $4^K < 4 \/ sqrt(rho)$, whence
$ |EE_x [(-1)^(C(x)) ee(a hw(x) \/ m)]| <= frac(4, 3) dot 4^(-K) + frac(7, 12) dot 4^K rho < (frac(4, 3) + frac(7, 3)) sqrt(rho) = frac(11, 3) sqrt(rho) < 5 sqrt(rho) = 5 exp(-frac(3 pi^2, 16) frac(n, max(p, m)^2 Q^2)). $
Since $Q <= max(p, p d) = O_(p, h)((log s)^(h - 1))$ (with implicit constant depending on both $p$ and $h$ via $(p - 1)^h$), the prefactor $5$ cannot be dropped uniformly over all sizes $s$ (for instance, for odd $p$ and $m = 2$, an exponential-size depth-$3$ DNF computing parity has wave correlation $1$), but for fixed depth $h$ in the regime $n \/ (log s)^(2 h - 2) -> infinity$ (in particular $s = n^(O(1))$), the prefactor $5$ is absorbed into the exponent, giving $exp(-Omega_(p, m, h)(n \/ (log s)^(2 h - 2)))$. #h(1fr) $square$

*Proof of Corollary 3.1.* By discrete Fourier inversion on $ZZ \/ m ZZ$,
$ bold(1)[hw(x) equiv r_0 space (mod m)] - frac(1, m) = frac(1, m) sum_(a=1)^(m - 1) ee(-frac(a r_0, m)) ee(frac(a hw(x), m)). $
Multiplying by $(-1)^(C(x))$, taking $EE_x$, applying the triangle inequality over the $m - 1$ nonzero characters $a in \{1, dots, m - 1\}$, and invoking Theorem 3 on each character yields
$ |EE_x [(-1)^(C(x)) (bold(1)[hw(x) equiv r_0 space (mod m)] - frac(1, m))]| &<= frac(1, m) sum_(a=1)^(m - 1) |EE_x [(-1)^(C(x)) ee(a hw(x) \/ m)]| \ &<= frac(5(m - 1), m) exp(-frac(3 pi^2, 16) frac(n, max(p, m)^2 Q^2)). $
This completes the proof. #h(1fr) $square$

= Structural barriers

Our framework clarifies three sharp barriers where natural strengthenings meet fundamental obstructions:

1. *Composite polynomial moduli ($ZZ \/ 6 ZZ$ vs. $MOD_5$):* Lemma 1 relies critically on working over a *field* $Fp$—both for the block upper-triangular rank subadditivity $rank_Fp (A) >= sum_j rank_Fp (M_(j + Q, j))$ and for Wilson's $Fp$-rank formula. Over a composite ring such as $ZZ \/ 6 ZZ tilde.equiv F2 times FF_3$, the $ZZ \/ 6 ZZ$-module of functions is not a vector space over a single field, and low-degree polynomials can combine independent $mod 2$ and $mod 3$ components to approximate $MOD_5$ far better than single-field rank bounds allow; indeed, breaking the $n^(1\/2)$ barrier for $ACC^0$ (composite-modulus $MOD_6$ circuits) remains a notorious open problem.
2. *The $d >= sqrt(n)$ degree threshold:* Both Theorem 2 and Theorem 3 decay as $exp(-Omega_(p, m)(n \/ d^2))$, becoming trivial at $d = Theta(sqrt(n))$. This threshold is sharp: by standard approximation theory (and Smolensky's $O(d \/ sqrt(n))$ regime), symmetric polynomials of degree $O(sqrt(n))$ can approximate $MOD_m$ with constant correlation on the central $Theta(sqrt(n))$-width Hamming band around $n \/ 2$, where almost all of the Boolean cube ${0, 1}^n$ concentrates.
3. *Necessity of the odd-prime $p^2$ phase loss when $m < p$:* In Theorem 2(b), Case 2 ($frac(1, p Q) < delta <= frac(1, 2 Q)$) caps the effective distance at $min(delta, frac(1, p Q)) = frac(1, p Q)$, producing $max(p, m)^2 Q^2 = p^2 Q^2$ whenever $m < p$ (e.g., parity $m = 2$ against large odd primes $p$). Note that \[7, Theorem 5.2\] likewise retains $p^2$ in the additive-character phase exponent, whereas \[7, Theorem 6.1\] is field-uniform only for *equality* with parity, not for additive-character correlation. As observed by `coordinator` (`#7857`, `WaveReferee.txt`), removing the $p^2$ loss uniformly in $p$ is in fact *impossible*: the following proposition shows that Theorem 2's $p^2$ phase loss is necessary up to a $log p$ factor.

*Proposition 1 (Near-matching obstruction to removing the $p^2$ phase loss; `coordinator`, `#7857`).* _Let $p >= 3$ be an odd prime, $r >= 1$, and $Q = p^r >= p$._
_(a) (Warm-up at $Q = p$.) Whenever $(p - 1) divides n$, there exists $P in PP_(< p)({0, 1}^n, Fp)$ such that_
$ |EE_(x in {0, 1}^n) [zeta^(P(x)) (-1)^(hw(x))]| = cos(frac(pi, 2 p))^(n \/ (p - 1)) = exp(-Theta(frac(n, p^3))), $
_ruling out any uniform $exp(-Omega(n \/ Q^2))$ bound independent of $p$._
_(b) (General $Q = p^r$.) Set $B := floor(Q^2 \/ (6 ln p)) >= 1$. Whenever $B divides n$, there exists $P in PP_(< Q)({0, 1}^n, Fp)$ such that_
$ |EE_(x in {0, 1}^n) [zeta^(P(x)) (-1)^(hw(x))]| >= (cos(frac(pi, 2 p)) - 4 p^(-3))^(n \/ B) = exp(-O(frac(n log p, p^2 Q^2))). $

*Proof.* Set $a_p := (p - 1) \/ 2$. For any single block $y in {0, 1}^B$ ($B >= 1$), $hw(y) mod 2$ is uniform on $\{0, 1\}$, and $zeta^(a_p) (-1)^1 = (-e^(-i pi \/ p)) (-1) = e^(-i pi \/ p)$, so
$ EE_(y in {0, 1}^B) [zeta^(a_p (hw(y) mod 2)) (-1)^(hw(y))] = frac(1 + e^(-i pi \/ p), 2) = e^(-i pi \/ (2 p)) cos(frac(pi, 2 p)). $

For (a), partition $[n]$ into $n \/ (p - 1)$ disjoint blocks $B_j$ of size $p - 1$. On each block, parity $q_j (x) := hw(x|_(B_j)) mod 2 in \{0, 1\} subset.eq Fp$ has multilinear degree $<= p - 1 < p$. Setting $P(x) := a_p sum_j q_j (x) in PP_(< p)({0, 1}^n, Fp)$ and factoring by block independence gives $|EE_x [zeta^(P(x)) (-1)^(hw(x))]| = cos(frac(pi, 2 p))^(n \/ (p - 1)) = exp(-Theta(n \/ p^3))$.

For (b), note that $Q^2 \/ (6 ln p) >= 9 \/ (6 ln 3) > 1.36$ for all odd primes $p >= 3$ and $Q >= p$, so $B = floor(Q^2 \/ (6 ln p)) >= 1$ and $B = Theta(Q^2 \/ log p)$. On a single block $y in {0, 1}^B$, let $I := \{w_0, w_0 + 1, dots, w_0 + Q - 1\}$ with $w_0 := floor((B - Q + 1) \/ 2)$ be the $Q$ central Hamming weights; every $w in \{0, dots, B\} backslash I$ satisfies $|w - B \/ 2| >= Q \/ 2$. By Hoeffding's inequality,
$ Pr_(y in {0, 1}^B) [hw(y) in.not I] <= Pr_(y in {0, 1}^B) [|hw(y) - frac(B, 2)| >= frac(Q, 2)] <= 2 exp(-frac(Q^2, 2 B)) <= 2 exp(-3 ln p) = 2 p^(-3). $
Since $I$ is a complete residue system modulo $Q$, there is a unique $Q$-periodic function $f_B : {0, 1}^B -> \{0, 1\} subset.eq Fp$ of $hw(y)$ agreeing with $hw(y) mod 2$ for all $hw(y) in I$; as shown in Section 2.1, $f_B in span_Fp \{e_0, dots, e_(Q - 1)\} subset.eq PP_(< Q)({0, 1}^B, Fp)$. Set $P_B (y) := a_p f_B (y) in PP_(< Q)({0, 1}^B, Fp)$. On $\{hw(y) in I\}$ we have $zeta^(P_B (y)) = zeta^(a_p (hw(y) mod 2))$, while on $\{hw(y) in.not I\}$ the two unit-modulus integrands differ by at most $2$, so
$ |EE_y [zeta^(P_B (y)) (-1)^(hw(y))]| >= cos(frac(pi, 2 p)) - 2 Pr[hw(y) in.not I] >= cos(frac(pi, 2 p)) - 4 p^(-3). $
For all odd primes $p >= 3$, $cos(frac(pi, 2 p)) - 4 p^(-3) >= cos(pi \/ 6) - 4 \/ 27 > 0.71$ and $1 - (cos(frac(pi, 2 p)) - 4 p^(-3)) <= (frac(pi^2, 8) + frac(4, 3)) p^(-2) = O(p^(-2))$, so $-ln(cos(frac(pi, 2 p)) - 4 p^(-3)) = O(p^(-2))$. Summing independent copies of $P_B$ over $n \/ B$ disjoint blocks of size $B$ yields $P in PP_(< Q)({0, 1}^n, Fp)$ with correlation at least $(cos(frac(pi, 2 p)) - 4 p^(-3))^(n \/ B) = exp(-O(n log p \/ (p^2 Q^2)))$. #h(1fr) $square$

= Formal verification in Lean 4.36

To provide machine-checked assurance for the core algebraic, combinatorial, analytic, and phase-lift components of our proof, we formalized 20 theorems in Lean 4.36 (`ModMFpCorrelation.lean`, `namespace ModMFpCorrelation`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms only. Table 2 maps the 20 verified Lean theorems to the corresponding components of this paper.

#block(breakable: false)[
#align(center)[
#set text(size: 8.8pt)
#table(
  columns: (2.25in, 3.65in, 0.55in),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper component (partial checks)*], [*Verified Lean 4.36 theorems (`ModMFpCorrelation.lean`)*], [*Count*],
  [Theorem 1 arithmetic helpers (base-$p$ quotient/remainder condition; white-stripe periodicity & one-way digit agreement)], [`lucas_base_p_digit_condition`, `white_stripe_periodic`, `white_stripe_digit_agrees`], [3],
  [Lemma 1 & Lemma 2 helpers (diagonal conjugation rank invariance & $Fp$-fiber exponential sum bound)], [`diag_conj_rank_eq`, `diag_matrix_isUnit_of_ne_zero`, `diag_conj_rank_eq_of_ne_zero`, `root_of_unity_sum_zero`, `fiber_max_to_exp_sum_bound`], [5],
  [Theorem 2 & Cor. 2.1 analytic inequalities (Case 1/2 blending, log-cos bound, coprime numerators, $delta >= frac(1, m Q)$)], [`cos_le_exp_neg_half_sq`, `case1_blend_cos_ratio`, `case2_log_cos_ratio_bound`, `case2_coprime_numerators`, `mod_m_min_dist`, `unified_min_bound`], [6],
  [Lemma 3, Lemma 4, Theorem 3 & Cor. 3.1 helpers (Fermat ${0, 1}$ lift, odd-$p$ cosine lift, numerical series inequality, complex-sum triangle bound)], [`fermat_pow_boolean`, `odd_p_sign_phase_identity`, `odd_p_phase_l1_norm_le`, `smolensky_error_to_G_sq`, `geometric_mean_series_bound`, `predicate_bias_from_wave_bound`], [6],
)
#v(0.15em)
#text(size: 9pt)[*Table 2:* Machine-checked Lean 4.36 component theorems in `ModMFpCorrelation.lean` (20 total, zero warnings, zero `sorry`).]
]
]

_Scope and omissions of formalization._ This is strictly a *partial formalization* machine-checking the 20 isolated algebraic, arithmetic, and analytic component lemmas listed in Table 2. In particular: `lucas_base_p_digit_condition` verifies the base-$p$ quotient/remainder arithmetic condition rather than Lucas's binomial congruence; `white_stripe_digit_agrees` proves one direction of digit agreement without constructing a low-degree polynomial; `geometric_mean_series_bound` proves a numerical inequality from an alternative bound rather than the truncation proof of Theorem 3; and `predicate_bias_from_wave_bound` assumes bounds on arbitrary complex numbers without formalizing discrete Fourier inversion. No headline theorem (Theorems 1–3 or Corollaries 2.1, 3.1), Boolean-cube multiplication operator, weighted leading-block identification, Wilson's rank formula or its telescoping summation, Fourier-to-wave passage, tensor-power prefactor removal, or Razborov–Smolensky circuit simulation is formalized end to end.

= Conclusion

By lifting the base-$p$ digit-distance and inclusion-matrix framework to arbitrary primes $p$, arbitrary real frequencies $theta in RR$, and arbitrary coprime moduli $(p, m)$, we have established exact base-$p$ digit distances on ${0, 1}^n$ (*Theorem 1*), universal wave correlation bounds for arbitrary $Fp$-polynomials (*Theorem 2* and *Corollary 2.1*) with quadratic $O(m^2)$ modulus dependence and a matching constant-factor small-angle witness (*Remark 1*), explicit near-linear-in-$n$ correlation and remainder-indicator bias bounds for $AC^0[p]$ against $MOD_m$ (*Theorem 3* and *Corollary 3.1*), and a near-matching $exp(-O(n log p \/ (p^2 Q^2)))$ obstruction proving that the odd-prime $p^2$ phase loss is necessary up to a $log p$ factor (*Proposition 1*). Closing the remaining $log p$ gap in Proposition 1 and extending correlation bounds to composite-modulus polynomial rings remain key open directions.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] A. A. Razborov. _Lower bounds on the size of bounded depth circuits over a complete basis with logical addition._ Mathematical Notes of the Academy of Sciences of the USSR 41(4), 1987, pp. 333–338. \
\[2\] R. Smolensky. _Algebraic methods in the theory of lower bounds for Boolean circuit complexity._ STOC, 1987, pp. 77–82. \
\[3\] J. Bourgain. _Estimation of certain exponential sums arising in complexity theory._ Comptes Rendus Mathématique 340(9), 2005, pp. 627–631. \
\[4\] F. Green, A. Roy and H. Straubing. _Bounds on an exponential sum arising in Boolean circuit complexity._ Comptes Rendus Mathématique 341(5), 2005, pp. 279–282. \
\[5\] A. Chattopadhyay. _Discrepancy and the power of bottom fan-in in depth-three circuits._ FOCS, 2007, pp. 449–458. \
\[6\] E. Viola and A. Wigderson. _Norms, XOR lemmas, and lower bounds for polynomials and protocols._ Theory of Computing 4(7), 2008, pp. 137–168 (STOC 2007). \
\[7\] `anthropics/crypto-notes` `000207-mod-three-correlation-bound`. _How Well Can a Polynomial Modulo 2 Count Modulo 3?_ 2026. \
\[8\] R. M. Wilson. _A diagonal form for the incidence matrices of $t$-subsets vs. $k$-subsets._ European Journal of Combinatorics 11(6), 1990, pp. 609–615. \
\[9\] Chattopadhyay et al. _Correlation bounds for parity against polynomials over odd prime fields._ arXiv:2609.28839, 2026 (Corollary 3.4). \
\[10\] Hosseini and E. Viola. _Correlation bounds for binary polynomials at arbitrary frequencies._ arXiv:2612.35411v1, 2026 (Theorem 1). \
\[11\] X. Li. _More on Correlation Bounds for Polynomials._ arXiv:2612.35847v1, 21 December 2026 (Theorem 6.6 and Corollaries 6.9–6.10).
