#let author = "Daniel Berlin"
#let title = "p-Adic Fourier Denominators for AC⁰ ∘ MOD_q: Layer Separations, Exponentially Small Correlation, and Unbounded-Preprocessing Lower Bounds for Every Prime Power q = p^k"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.0in, y: 0.9in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let AC = math.sans("AC")
#let ACC = math.sans("ACC")
#let MOD = math.sans("MOD")
#let MAJ = math.sans("MAJ")
#let THR = math.sans("THR")
#let AND = math.sans("AND")
#let OR = math.sans("OR")
#let NOT = math.sans("NOT")
#let PARITY = math.sans("PARITY")
#let IP = math.op("IP")
#let GIP = math.op("GIP")
#let poly = math.op("poly")
#let polylog = math.op("polylog")
#let Bin = math.op("Bin")
#let span = math.op("span")
#let rank = math.op("rank")
#let ker = math.op("ker")
#let im = math.op("im")
#let Frac = math.op("Frac")
#let End = math.op("End")
#let corr = math.op("corr")
#let RR = $cal(R)$
#let LL = $Lambda_("Bool")$
#let varphi = $phi$
#let varpi = $ϖ$
#let oplus = $xor$
#let qed = $square$

#align(center)[
  #text(size: 16pt, weight: "bold", hyphenate: false)[
    $p$-Adic Fourier Denominators for $AC^0 compose MOD_q$: \
    Layer Separations, Exponentially Small Correlation, and \
    Unbounded-Preprocessing Lower Bounds for Every Prime Power $q = p^k$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* We lift the $2$-adic Fourier denominator method for $AC^0 compose MOD_2$ (from `anthropics/crypto-notes` note `000149`) to the cyclotomic discrete valuation ring $RR = bb(Z)[zeta_q]_((pi))$ with uniformizer $pi = 1 - zeta_q$, ramification valuation $v_pi (q) = k varphi(q)$, and residue field $RR \/ pi RR tilde.equiv bb(F)_p$, establishing unconditional circuit lower bounds, layer separations, and exponentially small correlation bounds for *every prime power* $q = p^k$ ($p$ prime, $k >= 1$) and arbitrary accepting-set modular gates $MOD_q^S$. Our main results are:
(1) A two-basis Smith Normal Form (SNF) over $RR$ for the phase kernel $j(x,y) = zeta_q^(x y)$ combined with parity-free Valiant–Vazirani probabilistic polynomials yields exponential worst-case size $2^(Omega((m \/ (k varphi(q))^2)^(1\/(4h))))$ and average-case hardness (for error $epsilon < 1\/(2 q dot 4^(q-1)) - o(1)$) for $IP_(m,q)$ against $AC^0_h compose MOD_q^S$, separating bottom-layer $AC^0 compose MOD_p^S subset.neq AC^0[p]$.
(2) A separate *Composed-Gadget Lifting Theorem* using the ramified uniformizer $varpi = pi^(1\/D)$ and Håstad's switching lemma proves a quasi-polynomial separation between *one arbitrary-position* $MOD_p^S$ layer and *two* $MOD_p$ layers ($MOD_p compose AND_r compose MOD_p$ of size $O(m^(3\/2))$) for every prime $p$.
(3) A characteristic-free Künneth conjugation algebra modulo $pi$ yields exponentially small correlation bounds: advantage $<= 2^(-(m \/ (k varphi(q))^2)^(1\/3 - o(1)))$ for $PARITY_m$ and $IP_(m,2)$ against $AC^0 compose MOD_q^S$ for every odd prime power $q = p^k$, and advantage $<= 2^(-(m \/ (2^(varphi(q)) (k varphi(q))^2))^(1\/3 - o(1)))$ for $GIP_(m, 2^(k-1)+1, 2)$ against $AC^0 compose MOD_(2^k)^S$ for every $k >= 2$, ruling out $MAJ compose AC^0 compose MOD_q^S$ for all prime powers $q$.
(4) For every odd prime power $q = p^k$, an asymmetrically weighted ramified lattice ($varpi = pi^(1\/m)$) with exact $m$-cancellation preserves the $2^(-(m \/ (k varphi(q) + 1)^2)^(1\/3 - o(1)))$ correlation bound for $IP_(m,2)$ even when every bottom gate has the form $MOD_q^S (p(x) + a dot y)$ with an *arbitrary, possibly uncomputable* function $p(x)$ of Alice's input.
We also analyze four structural barriers (composite moduli $m$, Mayer $p$-complexes, unrestricted-weight $THR$, and the tight $m^(1\/3)$ correlation barrier). Twenty-four core algebraic, determinantal, Künneth, cancellation, and combinatorial theorems are formally verified in Lean 4.36 (`Ac0ModqPadic.lean`, zero warnings, zero `sorry`).

= Introduction and Main Results

Understanding the power of constant-depth Boolean circuits augmented with modular counting gates—and in particular separating layers of $MOD_q$ gates or bounding their correlation with explicit functions—is a central theme in circuit complexity since the foundational polynomial-method lower bounds of Razborov \[1\] and Smolensky \[2\]. Recently, note `000149-inner-product-not-in-ac0-parity` of `anthropics/crypto-notes` \[3\] introduced an elegant $2$-adic valuation framework over $bb(Z)_((2))$ for $AC^0 compose MOD_2$, replacing finite-field degree arguments with $2$-adic Fourier denominators in a scaled Boolean monomial lattice and a Künneth conjugation argument modulo $2$.

In this paper, we generalize this valuation-theoretic framework from $q = 2$ to *every prime power* $q = p^k$ ($p$ prime, $k >= 1$) by lifting the ambient ring from $bb(Z)_((2))$ to the cyclotomic discrete valuation ring
$ RR := bb(Z)[zeta_q]_((pi)), quad pi := 1 - zeta_q, quad v_pi (q) = k varphi(q), quad RR \/ pi RR tilde.equiv bb(F)_p, $
where $zeta_q = e^(2 pi i \/ q)$ is a primitive $q$-th root of unity and $varphi(q) = p^(k-1)(p-1)$. Crucially, for every odd prime $p$, $2 in RR^times$ is a unit in $RR$, which unlocks clean single-basis sign algebras and characteristic-free Künneth conjugation in odd characteristic, while for even prime powers $q = 2^k$ ($k >= 2$), $v_pi (2) = varphi(2^k) = 2^(k-1)$ naturally induces a degree-$(2^(k-1)+1)$ generalized inner product lower bound.

== Circuit Model, Accepting-Set Gates, and Boolean Encodings

Let $q = p^k$ ($p$ prime, $k >= 1$) be a fixed prime power.

- *Arbitrary accepting-set $MOD_q^S$ gates:* A $MOD_q^S$ gate on Boolean inputs $z in {0,1}^n$ is specified by a coefficient vector $a in (bb(Z)\/q bb(Z))^n$, an offset $b in bb(Z)\/q bb(Z)$, and an *arbitrary* accepting set $S subset.eq bb(Z)\/q bb(Z)$ with indicator $psi = bold(1)_S : bb(Z)\/q bb(Z) -> {0,1}$. The gate computes
  $ g(z) = psi(a dot z + b mod q) in {0,1}. $
  This strictly subsumes singleton-residue gates ($S = {r}$), negated modular gates ($S = (bb(Z)\/q bb(Z)) without {r}$), and arbitrary periodic predicates modulo $q$.

- *Circuit size convention:* A circuit $C in AC^0_h compose MOD_q^S$ of depth $h$ and size $S$ consists of a depth-$h$ unbounded fan-in $AC^0$ circuit (of $AND$, $OR$, and unary $NOT$ gates) fed by a bottom layer of $MOD_q^S$ gates. Throughout this paper, *the circuit size $S <= 2^ell$ counts the $MOD_q^S$ gates* together with the $AC^0$ gates.

*Remark 1 (Necessity of counting $MOD_q^S$ gates when $p > n$).* Unlike the $q = 2$ setting where parity gates are linear over $bb(F)_2$, an *uncounted* bottom layer of negated $MOD_p$ (or general $MOD_p^S$) gates trivializes circuit complexity whenever $p > n$: for any Boolean conjunction $C_(A,B)(z) = and.big_(i in A) z_i and and.big_(j in B) (1 - z_j)$, the nonnegative integer sum $sum_(i in A) (1 - z_i) + sum_(j in B) z_j$ lies in ${0, 1, dots, n} subset.eq {0, 1, dots, p-1}$ and therefore equals $0$ if and only if it is congruent to $0 mod p$. Hence a single $MOD_p^({0})$ gate computes any term on $n$ variables, and a single top $OR$ over $2^n$ uncounted $MOD_p$ gates computes every Boolean function on ${0,1}^n$. Counting the $MOD_q^S$ gates in $S$ is therefore both standard and essential.

- *Boolean target functions:* We work exclusively with Boolean-valued encodings on ${0,1}^N$:
  1. *Modular inner product:* For $x, y in {0,1}^m$, let $chevron.l x, y chevron.r_q := sum_(i=1)^m x_i y_i mod q$ and define
     $ IP_(m,q)(x, y) := bold(1)[chevron.l x, y chevron.r_q equiv 0 (mod q)]. $
  2. *Generalized modular inner product:* For $z in {0,1}^(m r)$, define
     $ GIP_(m,r,q)(z) := bold(1)[sum_(i=1)^m product_(j=1)^r z_(i,j) equiv 0 (mod q)]. $
  3. *Parity and composed gadget:* $PARITY_m (x) := sum_(i=1)^m x_i mod 2$, and for $r = floor(1\/2 log_p m)$ and $x in {0,1}^(m^2 r)$,
     $ f_(m,p)(x) := bold(1)[sum_(i=1)^m product_(j=1)^r (sum_(t=1)^m x_(i,j,t)) equiv 0 (mod p)]. $

== Main Theorems

*Theorem 1 ($IP_(m,q) in.not AC^0_h compose MOD_q^S$ and bottom-layer separation).* _Let $q = p^k$ be any prime power, $h >= 1$, and $m >= 1$. Any $AC^0_h compose MOD_q^S$ circuit of size $S <= 2^ell$ (with $ell >= log_2(4q)$) computing $IP_(m,q)$ on ${0,1}^(2m)$ with error $epsilon$ satisfies:_
- _(Worst-case, $epsilon = 0$): $S = 2^(Omega((m \/ (k varphi(q))^2)^(1\/(4h))))$._
- _(Average-case): For every $epsilon < 1\/(2 q dot 4^(q-1)) - o(1)$, $S = 2^(Omega((m \/ (k varphi(q))^2)^(1\/(4h))))$._
_In particular, for every prime $p$, since $IP_(m,p) in MOD_p compose AND_2 subset.eq AC^0[p]$, we obtain an exponential separation of the bottom-layer class: $AC^0 compose MOD_p^S subset.neq AC^0[p]$._

*Remark 2 (Bottom-layer vs. arbitrary-position layer separation).* Because $IP_(m,p) in MOD_p compose AND_2$ uses only *one* $MOD_p$ layer placed *above* $AND_2$, Theorem 1 separates bottom-layer $AC^0 compose MOD_p^S$ from $AC^0[p]$, but does *not* by itself separate circuits having one $MOD_p^S$ layer at an arbitrary depth from circuits having two $MOD_p$ layers. That stronger layer separation is established next.

*Theorem 2 (Composed-Gadget Lifting: 1 arbitrary-position $MOD_p^S$ layer vs. 2 $MOD_p$ layers).* _Let $p$ be any prime._
- _(Part A — Degree-$D$ bottom polynomials): For any integers $D >= 1$, $h >= 1$, and $m >= 1$ with $m dot 2^(-D) = omega((D(p-1))^2)$, any $AC^0_h compose MOD_p^S compose poly_(bb(F)_p, D)$ circuit computing $GIP_(m, D+1, p)$ on ${0,1}^(m(D+1))$ requires size $S = 2^(Omega((m dot 2^(-D) \/ (D(p-1))^2)^(1\/(4h))))$._
- _(Part B — Arbitrary-position layer separation): Let $r = floor(1\/2 log_p m)$. The composed Boolean function $f_(m,p)$ on $N = m^2 r$ variables is computed by a depth-$3$ $MOD_p compose AND_r compose MOD_p$ circuit (two $MOD_p$ layers) of size $O(m dot p^r) = O(m^(3\/2))$. In contrast, any depth-$h$ $AC^0$ circuit containing one $MOD_p^S$ layer at an arbitrary position (i.e., $AC^0_(h_("top")) compose MOD_p^S compose AC^0_(h_("bot"))$ with $h_("top") + h_("bot") = h$) that computes $f_(m,p)$ requires quasi-polynomial size $S = 2^(Omega((log m)^2 \/ h))$._

*Theorem 3 (Exponentially small correlation and $MAJ compose AC^0 compose MOD_q^S$ lower bounds).* _Let $q = p^k$ be any prime power and $h >= 1$ be a constant. For any $AC^0_h compose MOD_q^S$ circuit $C$ of size $S = 2^(m^(o(1)))$:_
- _(Odd prime powers, $p >= 3$): For $f in {PARITY_m, IP_(m,2)}$,_
  $ abs(bb(E)[(-1)^(f(z) xor C(z))]) <= 2^(-(m \/ (k varphi(q))^2)^(1\/3 - o(1))). $
  _Consequently, $PARITY_m, IP_(m,2) in.not MAJ compose AC^0 compose MOD_q^S$ (for any polynomial-size, or even $2^(m^(o(1)))$-size, circuits)._
- _(Even prime powers, $q = 2^k$, $k >= 2$): For $f = GIP_(m, 2^(k-1)+1, 2)$,_
  $ abs(bb(E)[(-1)^(f(z) xor C(z))]) <= 2^(-(m \/ (2^(varphi(q)) (k varphi(q))^2))^(1\/3 - o(1))). $
  _Consequently, $GIP_(m, 2^(k-1)+1, 2) in.not MAJ compose AC^0 compose MOD_(2^k)^S$._

*Theorem 4 (Arbitrary/uncomputable $g(x)$ + $bb(Z)\/q bb(Z)$-affine $g'(y)$ lower bound).* _Let $q = p^k$ be any odd prime power ($p >= 3$) and $h >= 1$ be a constant. Let $C$ be any depth-$h$ size-$S = 2^(m^(o(1)))$ $AC^0_h$ circuit whose bottom gates are of the form $g_j (x, y) = psi_j (p_j (x) + a_j dot y mod q)$, where $p_j : {0,1}^m -> bb(Z)\/q bb(Z)$ is an *arbitrary (possibly uncomputable)* function of $x$, $a_j in (bb(Z)\/q bb(Z))^m$, and $psi_j = bold(1)_(S_j)$ for an arbitrary $S_j subset.eq bb(Z)\/q bb(Z)$. Then_
$ abs(bb(E)_(x,y)[(-1)^(IP_(m,2)(x,y) xor C(x,y))]) <= 2^(-(m \/ (k varphi(q) + 1)^2)^(1\/3 - o(1))), $
_and hence $IP_(m,2) in.not MAJ compose AC^0 compose MOD_q^S (p(x) + a dot y)$._

#block(breakable: false)[
#align(center)[
#set text(size: 9pt)
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4pt,
  [*Theorem*], [*Modulus $q = p^k$*], [*Circuit class*], [*Target function*], [*Bound*],
  [Thm. 1], [All $p^k$], [$AC^0_h compose MOD_q^S$], [$IP_(m,q)$], [Size $2^(Omega((m\/(k varphi(q))^2)^(1\/(4h))))$; \ avg-case $epsilon < 1\/(2 q dot 4^(q-1)) - o(1)$],
  [Thm. 2A], [Prime $p$], [$AC^0_h compose MOD_p^S \ compose poly_(bb(F)_p, D)$], [$GIP_(m, D+1, p)$], [Size \ $2^(Omega((m 2^(-D) \/ (D(p-1))^2)^(1\/(4h))))$],
  [Thm. 2B], [Prime $p$], [$AC^0_(h_("top")) compose MOD_p^S \ compose AC^0_(h_("bot"))$], [$f_(m,p)$ ($O(m^(3\/2))$ \ in 2-layer $MOD_p$)], [Size $2^(Omega((log m)^2 \/ h))$; \ 1 arbitrary vs. 2 $MOD_p$ layers],
  [Thm. 3 (odd)], [Odd $p^k$ \ ($p >= 3$)], [$MAJ compose AC^0 \ compose MOD_q^S$], [$PARITY_m$, \ $IP_(m,2)$], [Corr. \ $<= 2^(-(m\/(k varphi(q))^2)^(1\/3 - o(1)))$],
  [Thm. 3 (even)], [Even $2^k$ \ ($k >= 2$)], [$MAJ compose AC^0 \ compose MOD_(2^k)^S$], [$GIP_(m, 2^(k-1)+1, 2)$], [Corr. \ $<= 2^(-(m\/(2^(varphi(q))(k varphi(q))^2))^(1\/3 - o(1)))$],
  [Thm. 4], [Odd $p^k$ \ ($p >= 3$)], [$MAJ compose AC^0 compose \ MOD_q^S (p(x) + a dot y)$], [$IP_(m,2)$], [Corr. $<= 2^(-(m\/(k varphi(q)+1)^2)^(1\/3 - o(1)))$ \ (uncomputable $p(x)$)],
)
#text(size: 9.5pt)[*Table 1.* Summary of main circuit lower bounds, layer separations, and correlation bounds across prime powers $q = p^k$.]
]
]

= Cyclotomic DVR Preliminaries and Probabilistic Polynomials

Let $q = p^k$ ($p$ prime, $k >= 1$), let $zeta_q = e^(2 pi i \/ q)$, and let $Phi_q (X)$ be the $q$-th cyclotomic polynomial of degree $varphi(q) = p^(k-1)(p-1)$ (Lean: `prime_power_valuation`).

*Lemma 1 (Cyclotomic DVR structure).* _Set $pi := 1 - zeta_q in bb(Z)[zeta_q]$ and $RR := bb(Z)[zeta_q]_((pi))$. Then:_
1. _$RR$ is a discrete valuation ring (DVR) with uniformizer $pi$, maximal ideal $pi RR$, and residue field $RR \/ pi RR tilde.equiv bb(F)_p$._
2. _$v_pi (p) = varphi(q)$ and $v_pi (q) = k varphi(q)$. For every integer $c$, $1 - zeta_q^c in pi RR$._
3. _If $p$ is odd, then $2 in RR^times$. If $p = 2$ ($q = 2^k$), then $v_pi (2) = varphi(q) = 2^(k-1)$._

_Proof._ Since $q = p^k$, we have $Phi_q (1) = product_(gcd(a,q)=1) (1 - zeta_q^a) = p$ \[10\]. For every $a$ coprime to $q$, $1 - zeta_q^a = (1 - zeta_q)(1 + zeta_q + dots + zeta_q^(a-1))$ and symmetrically $1 - zeta_q = 1 - (zeta_q^a)^(a^(-1))$ is divisible by $1 - zeta_q^a$, so $(1 - zeta_q^a) \/ pi in bb(Z)[zeta_q]^times$. Thus $(p) = (pi)^(varphi(q))$ in $bb(Z)[zeta_q]$, giving $v_pi (p) = varphi(q)$, $v_pi (q) = k varphi(q)$, and $bb(Z)[zeta_q] \/ (pi) tilde.equiv bb(F)_p$. Localizing at the prime ideal $(pi)$ yields the DVR $RR$. For any $c in bb(Z)$, $1 - zeta_q^c = (1 - zeta_q) sum_(j=0)^(c-1) zeta_q^j in pi RR$ (for $c >= 0$, and similarly for $c < 0$). Finally, $2 in pi RR$ iff $p | 2$, so $2 in RR^times$ for odd $p$ and $v_pi (2) = varphi(2^k) = 2^(k-1)$ for $p = 2$. $qed$

For any $n >= 1$, let $cal(F)_n := RR[{0,1}^n]$ be the ring of $RR$-valued functions on the Boolean hypercube ${0,1}^n$. Every $f in cal(F)_n$ has a unique multilinear expansion $f(z) = sum_(T subset.eq [n]) c_T z_T$ where $z_T := product_(i in T) z_i$. Define the *$pi$-scaled Boolean monomial lattice*
$ LL^((n)) := span_RR { pi^(abs(T)) z_T : T subset.eq [n] } subset.eq cal(F)_n. $
Notice that $LL^((n))$ is a free $RR$-module of rank $2^n$ and is *closed under multiplication*: for $T_1, T_2 subset.eq [n]$,
$ (pi^(abs(T_1)) z_(T_1)) (pi^(abs(T_2)) z_(T_2)) = pi^(abs(T_1 inter T_2)) dot pi^(abs(T_1 union T_2)) z_(T_1 union T_2) in LL^((n)). $

*Lemma 2 ($pi$-adic denominator of $MOD_q^S$ gates).* _For every $MOD_q^S$ gate $g(z) = psi(a dot z + b mod q)$ on ${0,1}^n$ (with arbitrary $psi = bold(1)_S$), we have $pi^(k varphi(q)) g in LL^((n))$._

_Proof._ By discrete Fourier inversion on $bb(Z)\/q bb(Z)$,
$ g(z) = 1/q sum_(t=0)^(q-1) hat(psi)(t) zeta_q^(t b) product_(i=1)^n zeta_q^(t a_i z_i), quad hat(psi)(t) := sum_(u in bb(Z)\/q bb(Z)) psi(u) zeta_q^(-t u) in bb(Z)[zeta_q]. $
Because $z_i in {0,1}$, we have $zeta_q^(t a_i z_i) = 1 - (1 - zeta_q^(t a_i)) z_i$. By Lemma 1, $1 - zeta_q^(t a_i) = u_i pi$ for some $u_i in RR$, so $1 - (1 - zeta_q^(t a_i)) z_i = 1 - u_i (pi z_i) in LL^((n))$. Since $LL^((n))$ is closed under multiplication, $q g(z) in LL^((n))$. By Lemma 1, $q = u dot pi^(k varphi(q))$ for a unit $u in RR^times$, so $pi^(k varphi(q)) g = u^(-1) (q g) in LL^((n))$. $qed$

*Lemma 3 (Parity-free Valiant–Vazirani probabilistic polynomials over $RR$).* _Let $C in AC^0_h compose MOD_q^S$ be a circuit of depth $h$ and size $S <= 2^ell$ (counting $MOD_q^S$ gates), with $ell >= 3$. Then there is a distribution $cal(D)$ over polynomials $P = Q(g_1, dots, g_s)$ of degree $w <= (8 ell^2)^h$ in the bottom $MOD_q^S$ gates $g_1, dots, g_s$ with integer coefficients such that:_
1. _For every $z in {0,1}^n$, $Pr_(P tilde cal(D))[P(z) != C(z)] <= 2^(-ell)$._
2. _Every $P$ in the support of $cal(D)$ satisfies $pi^(k varphi(q) w) P in LL^((n))$._

_Proof._ For a single fan-in-$K$ $OR$ gate ($K <= S <= 2^ell$) on inputs $y_1, dots, y_K in {0,1}$ and each dyadic scale $j in {0, 1, dots, ceil(log_2 K)}$, sample $L = 6 ell$ independent random subsets $S_(j,1), dots, S_(j,L) subset.eq [K]$ by including each $i in [K]$ independently with probability $2^(-j)$, and set $s_(j,r)(y) := sum_(i in S_(j,r)) y_i in bb(Z)$. Define the integer polynomial
$ Q_("OR")(y) := 1 - product_(j=0)^(ceil(log_2 K)) product_(r=1)^L (1 - s_(j,r)(y)). $
No parity compression is used: if $y = 0$, every $s_(j,r)(y) = 0$ and $Q_("OR")(0) = 0$ identically. If $abs(y) >= 1$, pick $j$ with $2^j <= abs(y) < 2^(j+1)$; then each $s_(j,r)(y)$ equals $1$ independently with probability $abs(y) 2^(-j) (1 - 2^(-j))^(abs(y)-1) >= 1\/4$ (for $j >= 1$, and $1$ for $j = 0$). Whenever *at least one* $r$ satisfies $s_(j,r)(y) = 1$, the factor $(1 - s_(j,r)(y))$ vanishes identically regardless of the values of the remaining sums, forcing $Q_("OR")(y) = 1$. Thus $Pr[Q_("OR")(y) != OR(y)] <= (3\/4)^(6 ell) < 2^(-2 ell)$. Its degree is $L (ceil(log_2 K) + 1) <= 6 ell (ell + 1) <= 8 ell^2$ (for $ell >= 3$). Negating gives $AND$ gates ($1 - Q_("OR")(1 - y)$). Composing across $h$ layers yields total degree $w <= (8 ell^2)^h$ and union-bound error $<= S dot 2^(-2 ell) <= 2^(-ell)$ on every input. Finally, since $pi^(k varphi(q)) g_i in LL^((n))$ (Lemma 2) and $LL^((n))$ is closed under multiplication, every monomial of degree $<= w$ in the $g_i$ satisfies $pi^(k varphi(q) w) product g_(i_alpha) in LL^((n))$, so $pi^(k varphi(q) w) P in LL^((n))$. $qed$

= Proof of Theorem 1: Two-Basis SNF and $IP_(m,q) in.not AC^0_h compose MOD_q^S$

The core algebraic engine for arbitrary prime powers $q = p^k$ is a two-basis Smith Normal Form (SNF) over $RR$ for the $2$-variable phase kernel $j(x,y) = zeta_q^(x y)$ on ${0,1}^2$.

== Two-Basis Smith Normal Form over $RR$

*Lemma 4 (Two-basis SNF for $j(x,y) = zeta_q^(x y)$).* _On ${0,1}^2$, with standard $pi$-scaled monomial basis $B_("mono") = (1, pi x, pi y, pi^2 x y)$ of $LL^((2))$, define source elements $U = (u_1, u_2, u_3, u_4)$ and target elements $V = (v_1, v_2, v_3, v_4)$ by_
$ u_1 = 1, quad u_2 = pi + zeta_q^(-1) pi^2 x y, quad u_3 = pi(1 - x), quad u_4 = pi(1 - y), $
$ v_1 = pi - pi^2 x y, quad v_2 = 1, quad v_3 = pi(1 - x), quad v_4 = pi(1 - y). $
_Then:_
1. _Both $U$ and $V$ are $RR$-bases of $LL^((2))$, with change-of-basis matrices from $B_("mono")$ having determinants $zeta_q^(-1) in RR^times$ and $1 in RR^times$, respectively (Lean: `snf_u_basis_repr`, `snf_u_basis_det`, `snf_u_basis_isUnit`, `snf_v_basis_repr`, `snf_v_basis_det`)._
2. _Multiplication by $j(x,y) = zeta_q^(x y)$ is diagonal from $U$ to $V$ (Lean: `snf_ju1`–`snf_ju4`):_
   $ pi (j dot u_1) = v_1, quad j dot u_2 = pi v_2, quad j dot u_3 = v_3, quad j dot u_4 = v_4. $

_Proof._ Direct evaluation on $(x,y) in {0,1}^2$ verifies all four identities: for instance, when $x = y = 1$, $j dot u_2 = zeta_q (pi + zeta_q^(-1) pi^2) = zeta_q pi + pi^2 = pi(zeta_q + 1 - zeta_q) = pi = pi v_2$, while for $x y = 0$, $j dot u_2 = 1 dot pi = pi v_2$. Similarly, $pi(j dot u_1) = pi(1 - pi x y) = pi - pi^2 x y = v_1$, and $u_3, u_4$ vanish whenever $x y = 1$. The change-of-basis matrices from $B_("mono")$ to $U$ and $V$ are
$ M_U = mat(1, 0, 0, 0; pi, 0, 0, zeta_q^(-1); pi, -1, 0, 0; pi, 0, -1, 0), quad M_V = mat(pi, 0, 0, -1; 1, 0, 0, 0; pi, -1, 0, 0; pi, 0, -1, 0), $
with $det(M_U) = zeta_q^(-1) in RR^times$ and $det(M_V) = 1 in RR^times$. $qed$

== Tensorization and the Rank/Mask Bound

*Lemma 5 (Rank/mask agreement bound).* _Let $J(x,y) := zeta_q^(chevron.l x, y chevron.r_q) = product_(i=1)^m j(x_i, y_i)$ on ${0,1}^(2m)$. For every $F in cal(F)_(2m)$ satisfying $pi^kappa F in LL^((2m))$ (with integer $kappa >= 0$),_
$ Pr_(x,y in {0,1}^m)[F(x,y) = zeta_q^(chevron.l x, y chevron.r_q)] <= 1/2 + (kappa + 1\/2) / sqrt(2m + 1). $

_Proof._ Tensoring Lemma 4 across $m$ independent pairs gives $RR$-bases $U^(times.o m) = {u_alpha : alpha in {1,2,3,4}^m}$ and $V^(times.o m) = {v_alpha : alpha in {1,2,3,4}^m}$ of $LL^((2m))$. For each $alpha in {1,2,3,4}^m$, let $a(alpha) := abs({i : alpha_i = 1})$ and $b(alpha) := abs({i : alpha_i = 2})$. By Lemma 4,
$ J dot u_alpha = pi^(b(alpha) - a(alpha)) v_alpha. $
Let $E := {(x,y) in {0,1}^(2m) : F(x,y) = J(x,y)}$ and let $K := {h in LL^((2m)) : h|_E = 0}$. Because $RR$ is a DVR (hence an integral domain and PID), $K$ is a saturated $RR$-submodule of the free module $LL^((2m))$: if $pi h in K$ with $h in LL^((2m))$, then $pi h(z) = 0$ on $E$ implies $h(z) = 0$ on $E$, so $h in K$. Thus $LL^((2m)) \/ K$ is torsion-free and $K$ is a direct summand of $LL^((2m))$ of rank $rank_RR(K) = 4^m - abs(E)$ (computed over $Frac(RR)$ where $LL^((2m)) times.o Frac(RR) = Frac(RR)^({0,1}^(2m))$). Consequently, the reduction modulo $pi$ embeds $K \/ pi K arrow.r.hook LL^((2m)) \/ pi LL^((2m)) tilde.equiv bb(F)_p^(4^m)$ as an $bb(F)_p$-subspace of dimension $4^m - abs(E)$.

Now, for every $alpha$ with $a(alpha) - b(alpha) >= kappa + 1$, consider the element
$ h_alpha := pi^(a(alpha) - b(alpha)) (J - F) u_alpha = v_alpha - pi^(a(alpha) - b(alpha) - kappa) (pi^kappa F dot u_alpha). $
Since $pi^kappa F in LL^((2m))$ and $u_alpha in LL^((2m))$, we have $pi^kappa F dot u_alpha in LL^((2m))$ and $a(alpha) - b(alpha) - kappa >= 1$, so $h_alpha in LL^((2m))$ and $h_alpha equiv v_alpha (mod pi LL^((2m)))$. Moreover, $J - F$ vanishes on $E$, so $h_alpha in K$. The images $overline(v)_alpha$ in $LL^((2m)) \/ pi LL^((2m))$ are linearly independent over $bb(F)_p$ because $V^(times.o m)$ is an $RR$-basis of $LL^((2m))$. Hence
$ abs({alpha : a(alpha) - b(alpha) >= kappa + 1}) <= dim_(bb(F)_p)(K \/ pi K) = 4^m - abs(E), $
which rearranges to $abs(E) \/ 4^m <= Pr_alpha [a(alpha) - b(alpha) <= kappa]$. Under uniform $alpha in {1,2,3,4}^m$, each coordinate contributes $+1$ w.p. $1\/4$, $-1$ w.p. $1\/4$, and $0$ w.p. $1\/2$, which has the exact distribution of $Bin(2, 1\/2) - 1$. Therefore $a(alpha) - b(alpha) tilde Bin(2m, 1\/2) - m$, and by symmetry of the binomial distribution,
$ Pr_alpha [a(alpha) - b(alpha) <= kappa] = 1/2 + 1/2 binom(2m, m) 2^(-2m) + sum_(r=1)^kappa binom(2m, m+r) 2^(-2m) <= 1/2 + (kappa + 1\/2) binom(2m, m) 2^(-2m). $
Induction on $m >= 0$ gives $binom(2m, m) 2^(-2m) <= 1 \/ sqrt(2m + 1)$ (since $(2m-1)\/(2m) <= sqrt((2m-1)\/(2m+1))$ is equivalent to $4m^2 - 1 <= 4m^2$), completing the proof. $qed$

== Completing Theorem 1 via Residue Padding

_Proof of Theorem 1._ Suppose $C in AC^0_h compose MOD_q^S$ of size $S <= 2^ell$ ($ell >= max(3, log_2(4q))$) computes $IP_(m+q-1, q)$ on ${0,1}^(2(m+q-1))$ with error $epsilon$. For each residue $r in {0, 1, dots, q-1}$, define the padded input $(x'_r, y'_r) in {0,1}^(2(m+q-1))$ from $(x,y) in {0,1}^(2m)$ by appending $(q - r) mod q$ pairs of $(1,1)$ and the remaining pairs of $(0,0)$. Then $chevron.l x'_r, y'_r chevron.r_q = chevron.l x, y chevron.r_q - r mod q$, so $IP_(m+q-1, q)(x'_r, y'_r) = bold(1)[chevron.l x, y chevron.r_q = r]$. Because fixing $q - 1$ pairs restricts to a subcube of density $4^(-(q-1))$, the circuit $C_r(x,y) := C(x'_r, y'_r)$ errs on at most a $4^(q-1) epsilon$ fraction of $(x,y) in {0,1}^(2m)$.

Applying Lemma 3 to each $C_r$ yields probabilistic polynomials $P_r$ of degree $w <= (8 ell^2)^h$ with $pi^(k varphi(q) w) P_r in LL^((2m))$ and pointwise error $<= 2^(-ell)$. Form the phase approximation $F(x,y) := sum_(r=0)^(q-1) zeta_q^r P_r(x,y)$. Since $zeta_q^r in RR$, we have $pi^(k varphi(q) w) F in LL^((2m))$. By a union bound over $r in {0, dots, q-1}$ and averaging over the randomness of $P_0, dots, P_(q-1)$, there exists a deterministic $F$ with $pi^(k varphi(q) w) F in LL^((2m))$ such that
$ Pr_(x,y)[F(x,y) = zeta_q^(chevron.l x, y chevron.r_q)] >= 1 - q dot 4^(q-1) epsilon - q dot 2^(-ell). $
Combining with Lemma 5 ($kappa = k varphi(q) w <= k varphi(q) (8 ell^2)^h$) gives
$ (k varphi(q) (8 ell^2)^h + 1\/2) / sqrt(2m + 1) >= 1/2 - q dot 4^(q-1) epsilon - q dot 2^(-ell). $
- When $epsilon = 0$ and $ell >= log_2(4q)$, the right-hand side is at least $1\/4$, forcing $k varphi(q) (8 ell^2)^h = Omega(sqrt(m))$ and thus $S = 2^(Omega((m \/ (k varphi(q))^2)^(1\/(4h))))$.
- When $epsilon < 1\/(2 q dot 4^(q-1)) - eta$ (for any $eta > 0$, or $o(1)$), Lean's `padding_error_budget` ensures $1\/2 - q dot 4^(q-1) epsilon > 0$, and taking $ell >= log_2(4q\/eta)$ yields the same exponential size lower bound.

Finally, for any prime $p$, $IP_(m,p)(x,y) = bold(1)[sum_(i=1)^m (x_i and y_i) equiv 0 (mod p)]$ is computed by a linear-size $MOD_p compose AND_2$ circuit, establishing $AC^0 compose MOD_p^S subset.neq AC^0[p]$. $qed$

= Proof of Theorem 2: Composed-Gadget Lifting (1 Arbitrary-Position vs. 2 $MOD_p$ Layers)

== Part A: Ramified Uniformizer $varpi = pi^(1\/D)$ and $GIP_(m, D+1, p)$

Let $p$ be a prime and $D >= 1$. Adjoin a $D$-th root of $pi = 1 - zeta_p$ to form the totally ramified DVR extension $RR_D := RR[varpi]$ with $varpi^D = pi$. Then $v_varpi (pi) = D$ and $v_varpi (p) = D(p-1)$, with residue field $RR_D \/ varpi RR_D tilde.equiv bb(F)_p$. Define the $varpi$-scaled monomial lattice $Lambda_varpi^((n)) := span_(RR_D) { varpi^(abs(T)) z_T : T subset.eq [n] }$.

*Lemma 6 (Degree-$D$ polynomials inside $MOD_p^S$).* _If $g(z) = psi(Q(z) mod p)$ is a $MOD_p^S$ gate applied to a degree-$<= D$ polynomial $Q in bb(F)_p[z_1, dots, z_n]$, then $varpi^(D(p-1)) g in Lambda_varpi^((n))$._

_Proof._ Lift $Q(z)$ to a multilinear integer polynomial $sum_(abs(S) <= D) c_S z_S$ ($c_S in {0, dots, p-1}$). For every $t in {0, dots, p-1}$,
$ zeta_p^(t Q(z)) = product_(abs(S) <= D) (1 - (1 - zeta_p^(t c_S)) z_S). $
Since $1 - zeta_p^(t c_S) in pi RR = varpi^D RR_D$ and $abs(S) <= D$, each factor satisfies $(1 - zeta_p^(t c_S)) z_S = ((1 - zeta_p^(t c_S)) \/ varpi^(abs(S))) dot varpi^(abs(S)) z_S in Lambda_varpi^((n))$. By Fourier inversion over $bb(Z)\/p bb(Z)$ and $v_varpi (p) = D(p-1)$, we get $varpi^(D(p-1)) g in Lambda_varpi^((n))$. $qed$

*Lemma 7 (Two-basis SNF on ${0,1}^(D+1)$).* _Let $M := z_1 dots z_(D+1)$ and $j_(D+1)(z) := zeta_p^M = 1 - varpi^D M$ on ${0,1}^(D+1)$. Define $U$ and $V$ in $Lambda_varpi^((D+1))$ by_
$ u_1 = 1, quad u_2 = varpi + zeta_p^(-1) varpi^(D+1) M, quad u_T = varpi^(abs(T))(1 - z_T) quad (emptyset != T subset.neq [D+1]), $
$ v_1 = varpi - varpi^(D+1) M, quad v_2 = 1, quad v_T = varpi^(abs(T))(1 - z_T) quad (emptyset != T subset.neq [D+1]). $
_Then $U$ and $V$ are $RR_D$-bases of $Lambda_varpi^((D+1))$ (change-of-basis determinants $zeta_p^(-1)$ and $1$ in $RR_D^times$) and:_
$ varpi(j_(D+1) u_1) = v_1, quad j_(D+1) u_2 = varpi v_2, quad j_(D+1) u_T = v_T quad (emptyset != T subset.neq [D+1]). $

_Proof._ When $M = 1$, $j_(D+1) u_2 = zeta_p (varpi + zeta_p^(-1) varpi^(D+1)) = varpi(zeta_p + varpi^D) = varpi(zeta_p + pi) = varpi = varpi v_2$; when $M = 0$, $j_(D+1) u_2 = varpi = varpi v_2$. Also $varpi(j_(D+1) u_1) = varpi(1 - varpi^D M) = v_1$. For every proper nonempty $T subset.neq [D+1]$, $M = 1$ implies $z_T = 1$ so $u_T = 0$, giving $j_(D+1) u_T = u_T = v_T$. Relative to $(1, varpi^(D+1) M, {varpi^(abs(T)) z_T}_T)$, the change-of-basis matrices are block lower-triangular with top-left $2 times 2$ blocks $mat(1, 0; varpi, zeta_p^(-1))$ (det $zeta_p^(-1)$) and $mat(varpi, -1; 1, 0)$ (det $1$) and bottom-right block $-I_(2^(D+1)-2)$ (det $1$). $qed$

_Proof of Theorem 2, Part A._ Tensoring Lemma 7 across $m$ blocks of $D+1$ variables gives diagonal $varpi$-valuation shifts $b(alpha) - a(alpha)$ where each block independently takes value $+1$ w.p. $2^(-(D+1))$, $-1$ w.p. $2^(-(D+1))$, and $0$ w.p. $1 - 2^(-D)$ (step density $2^(-D)$). Letting $N := a(alpha) + b(alpha) tilde Bin(m, 2^(-D))$, conditioned on $N$ we have $a(alpha) tilde Bin(N, 1\/2)$ and $a(alpha) - b(alpha) = 2 a(alpha) - N$, so
$ Pr[a(alpha) - b(alpha) <= kappa | N] <= 1/2 + (kappa + 1) / sqrt(N + 1). $
By a Chernoff bound, $Pr[N < 1/2 m dot 2^(-D)] <= e^(-m dot 2^(-D) \/ 8)$. Running the exact same saturated-submodule rank/mask proof as Lemma 5 over $RR_D$, any $F$ with $varpi^kappa F in Lambda_varpi^(m(D+1))$ satisfies
$ Pr_z [F(z) = zeta_p^(GIP_(m,D+1,p)(z))] <= 1/2 + (kappa + 1) / sqrt(1/2 m dot 2^(-D) + 1) + e^(-m dot 2^(-D) \/ 8). $
By Lemma 3 and Lemma 6, a size-$S <= 2^ell$ circuit in $AC^0_h compose MOD_p^S compose poly_(bb(F)_p, D)$ yields $kappa = D(p-1) w <= D(p-1)(8 ell^2)^h$. Padding $p - 1$ dummy blocks of $(1, dots, 1)$ and $(0, dots, 0)$ (with $ell >= log_2(4p)$) forces $D(p-1)(8 ell^2)^h = Omega(sqrt(m dot 2^(-D)))$, giving $S = 2^(Omega((m dot 2^(-D) \/ (D(p-1))^2)^(1\/(4h))))$. $qed$

== Part B: Composed Witness and Arbitrary-Position Layer Separation

_Proof of Theorem 2, Part B._ Recall $r = floor(1/2 log_p m)$ and $f_(m,p)(x) = bold(1)[sum_(i=1)^m product_(j=1)^r (sum_(t=1)^m x_(i,j,t)) equiv 0 (mod p)]$ on $N = m^2 r$ variables.

- *Upper bound (2 $MOD_p$ layers, depth 3, size $O(m^(3\/2))$):* Let $s_(i,j) := sum_(t=1)^m x_(i,j,t) mod p$. Layer 1 computes the $m r (p-1)$ residue indicators $y_(i,j,c) := bold(1)[s_(i,j) equiv c (mod p)]$ for $c in bb(F)_p^times$ using $MOD_p$ gates. Layer 2 computes, for each $i in [m]$ and each nonzero tuple $arrow(c) = (c_1, dots, c_r) in (bb(F)_p^times)^r$, the fan-in-$r$ conjunction $A_(i, arrow(c)) := and.big_(j=1)^r y_(i,j,c_j)$. Because
  $ product_(j=1)^r s_(i,j) equiv sum_(arrow(c) in (bb(F)_p^times)^r) (product_(j=1)^r c_j) A_(i, arrow(c)) (mod p), $
  a single top $MOD_p$ gate (Layer 3) with integer wire multiplicities $product_(j=1)^r c_j mod p in {1, dots, p-1}$ computes $f_(m,p)$. Total size is $1 + m (p-1)^r + m r (p-1) = O(m dot p^r) = O(m^(3\/2))$.

- *Lower bound (1 arbitrary-position $MOD_p^S$ layer):* Let $C in AC^0_(h_("top")) compose MOD_p^S compose AC^0_(h_("bot"))$ have size $S$ and depth $h = h_("top") + h_("bot")$. Suppose for contradiction that $S <= 2^(c_0 (log_2 m)^2 \/ h)$ for a sufficiently small constant $c_0 = c_0(p) > 0$. Apply a random restriction $rho$ keeping each input variable $x_(i,j,t)$ alive independently with probability
  $ p_("res") = Theta(m^(-1\/4) (C log S)^(-h_("bot"))) $
  (for a sufficiently large universal constant $C$), and setting dead variables uniformly in ${0,1}$. Notice that since $log S = O((log m)^2)$, we have $m dot p_("res") = Omega(m^(3\/4) \/ polylog(m)) = Omega(sqrt(m))$.

  1. *Bottom collapse via Håstad's switching lemma \[4\]:* Iterating Håstad's switching lemma across the $h_("bot")$ bottom layers (first trimming layer-1 gates of width $> 4 ln(8S)$ and then applying the switching lemma with per-layer survival factor $m^(-1\/(4 h_("bot"))) (C log S)^(-1)$), every gate entering the $MOD_p^S$ layer collapses to a decision tree of depth $<= D$ with failure probability at most $S dot (m^(-1\/(4 h_("bot"))))^D$. Choosing
     $ D := ceil((4 h_("bot") log_2(8S)) / (log_2 m)) = O((h_("bot") log S) / (log m)) <= r - 1 $
     (which holds for $c_0$ sufficiently small, since $r = floor(1\/2 log_p m)$), the union bound over all $<= S$ gates succeeds with probability at least $3\/4$. Every decision tree of depth $<= D$ is computed exactly by a multilinear polynomial of degree $<= D$ over $bb(F)_p$ (summing the indicator monomials of its accepting root-to-leaf paths), so $C|_rho in AC^0_(h_("top")) compose MOD_p^S compose poly_(bb(F)_p, D)$.

  2. *Surviving variables and offset zeroing:* In each inner sum $(i,j) in [m] times [r]$, the number of surviving variables is $Bin(m, p_("res"))$ with mean $Omega(sqrt(m))$. By a Chernoff bound and union bound over all $m r$ inner sums, every inner sum retains at least $p$ surviving variables with probability at least $1 - m r e^(-Omega(sqrt(m))) >= 3\/4$.

  3. *Reduction to $GIP_(m, D+1, p)$:* Fix a restriction $rho$ satisfying both events. In each inner sum $(i,j)$, let $c_(i,j) in bb(Z)\/p bb(Z)$ be the sum of the fixed variables. Designate one surviving variable as $z_(i,j)$. By Lean's `offset_zeroing_p_vars`, there exists $k_(i,j) in {0, 1, dots, p-1}$ such that $c_(i,j) + k_(i,j) equiv 0 (mod p)$. Set $k_(i,j)$ of the remaining $>= p - 1$ surviving variables in $(i,j)$ to $1$ and all other surviving variables in $(i,j)$ to $0$. Then each inner sum reduces identically to $z_(i,j) mod p$, so $f_(m,p)|_rho$ becomes $GIP_(m, r, p)(z)$. Finally, setting $z_(i, D+2) = dots = z_(i, r) = 1$ (if $r > D + 1$) reduces $f_(m,p)|_rho$ to $GIP_(m, D+1, p)$, computed by an $AC^0_(h_("top")) compose MOD_p^S compose poly_(bb(F)_p, D)$ circuit of size $<= S$.

  Since $D <= r - 1 < 1\/2 log_p m$, we have $m dot 2^(-D) >= m^(1 - 1\/(2 log_2 p)) >= sqrt(m)$ (as $p >= 2$). Part A therefore requires
  $ S = 2^(Omega((sqrt(m) \/ (D(p-1))^2)^(1\/(4 h_("top"))))) = 2^(Omega(m^(1\/(8h)) \/ polylog(m))), $
  contradicting $S <= 2^(c_0 (log_2 m)^2 \/ h)$. Hence $S = 2^(Omega((log m)^2 \/ h))$. $qed$

= Proof of Theorem 3: Characteristic-Free Künneth Conjugation and Exponentially Small Correlation

Theorem 1 bounds agreement away from $1$ by $Omega(1\/(q dot 4^(q-1)))$, which is insufficient to rule out a top $MAJ$ gate. To obtain exponentially small correlation—and hence $MAJ compose AC^0 compose MOD_q^S$ lower bounds via the discriminator lemma \[5\]—we lift the Künneth conjugation algebra of \[3\] into a characteristic-free form valid over $RR \/ pi RR tilde.equiv bb(F)_p$ for every prime $p$.

== Characteristic-Free Künneth Conjugation Algebra

*Lemma 8 (Characteristic-free Künneth conjugation).* _Let $A$ be any associative ring with unity, and let $d, c, f, P, sigma in A$ satisfy $(d c)^2 = 0$, $d^2 = 0$, $d f = (1 - f) d$, $c f = f c$, and $d sigma + sigma d = 1$. Set $G := 1 + d c$ and $J := 1 - 2 f$. Then:_
1. _$G$ is invertible with $G^(-1) = 1 - d c$ (Lean: `kunneth_G_inv`)._
2. _$G f G^(-1) = f + J d c$ (Lean: `kunneth_conj_f`)._
3. _$G P G^(-1) = P + (d c P - P d c) + d c (d c P - P d c)$ (Lean: `kunneth_conj_p`)._
4. _Exactness holds in every characteristic: $ker(d) = im(d)$ (Lean: `kunneth_comm_homotopy`)._

_Proof._ All four identities are purely ring-theoretic (requiring no division by $2$) and are machine-verified in `Ac0ModqPadic.lean`. For (2), using $(d c)^2 = 0$ and $d c f = d f c = (1 - f) d c$, we have $d c f d c = (1 - f)(d c)^2 = 0$ and $(1 + d c) f (1 - d c) = f + d c f - f d c = f + (1 - 2f) d c$. For (4), $d x = 0$ implies $x = (d sigma + sigma d) x = d(sigma x) in im(d)$. $qed$

Now let $M$ be a free $RR$-module of functions on ${0,1}^n$ (such as $LL^((n))$), let $f : {0,1}^n -> {0,1}$ be a Boolean target with sign $J = 1 - 2f$, and let $P in cal(F)_n$ satisfy $pi^kappa P in M$. Suppose we have a differential $partial in End_RR(M)$ and a scalar/diagonal scaling $c$ such that $partial^2 = 0$, $partial J = -J partial$ (equivalently $partial f = (1 - f) partial$), $partial$ has a contracting homotopy $sigma$ on a direct summand $M_("ex") subset.eq M$ of codimension $rho dot rank_RR(M)$, and the valuation shift of $partial$ dominates $2 kappa + 1$ so that $c(f - P)$ preserves $M$ while $c P, c(partial c P - P partial c) in pi M$. Then Lemma 8 yields the fundamental congruence modulo $pi M$:
$ c G (f - P) G^(-1) equiv J partial (mod pi M). $
Because $partial$ is exact on $M_("ex") \/ pi M_("ex")$ over $bb(F)_p$ (Lemma 8(4)) and $J$ is an involution anticommuting with $partial$, the $bb(F)_p$-rank of $J partial$ on $M \/ pi M$ is at least $(1 - rho)\/2 dot rank_RR(M)$. Since conjugation by $G$ preserves rank and $f - P$ vanishes on $E_+ := {z : P(z) = f(z)}$, the saturated-submodule argument of Lemma 5 gives $abs(E_+) \/ 2^n <= (1 + rho)\/2$. Applying the same argument to $(1 - f) - P$ (which vanishes on $E_- := {z : P(z) = 1 - f(z)}$ and negates $J$) gives $abs(E_-) \/ 2^n <= (1 + rho)\/2$. Therefore, for any Boolean circuit $C$ differing from $P$ on at most a $2^(-ell)$ fraction of inputs,
$ abs(bb(E)[(-1)^(f(z) xor C(z))]) <= rho + 2 dot 2^(-ell). $

== Odd Prime Powers $q = p^k$ ($p >= 3$)

For odd $p$, $2 in RR^times$ (Lemma 1). This yields a *single* $RR$-basis for the sign kernel $j_("sign")(x,y) = (-1)^(x y) = 1 - 2 x y$ (Lean: `odd_p_j_sign_eq`, `odd_p_j_sign_sq`).

*Lemma 9 (Odd-prime single-basis sign algebra).* _On ${0,1}^2$, define $u_+ = 1$, $u_- = pi^2 j_("sign")(x,y)$, $u_x = pi(1-x)$, and $u_y = pi(1-y)$. Then:_
1. _$U_("sign") = (u_+, u_-, u_x, u_y)$ is an $RR$-basis of $LL^((2))$, with change-of-basis determinant $-2 in RR^times$ (Lean: `odd_p_basis_det`, `odd_p_basis_isUnit`)._
2. _$j_("sign")$ acts by (Lean: `odd_p_j_sign_action`):_
   $ pi^2 (j_("sign") u_+) = u_-, quad j_("sign") u_- = pi^2 u_+, quad j_("sign") u_x = u_x, quad j_("sign") u_y = u_y. $
_Analogously, for $1$-variable $PARITY$, the basis $(1, pi(1 - 2x))$ of $LL^((1))$ has change-of-basis determinant $-2 in RR^times$ and satisfies $pi((-1)^x dot 1) = pi(1 - 2x)$ and $(-1)^x dot pi(1 - 2x) = pi dot 1$._

_Proof of Theorem 3 (odd $q = p^k$)._ We give the argument for $IP_(m,2)$ (the $PARITY_m$ case is identical using the $1$-variable basis). Let $C in AC^0_h compose MOD_q^S$ have size $S = 2^(m^(o(1)))$ and fix an error parameter $ell >= 1$. By the Harsha–Srinivasan / Kopparty–Srinivasan probabilistic polynomial theorem for $AC^0_h$ over $bb(Z)$ \[6, 7\] (which replaces the naive $(8 ell^2)^h$ bound of Lemma 3 with linear dependence on $ell$), $C$ is approximated with pointwise error $<= 2^(-ell)$ by a distribution over integer polynomials $P$ of degree $w = O(ell (log S)^(h-1))$ in the bottom $MOD_q^S$ gates. (Using elementary Lemma 3 instead gives the same bound with exponent $1\/(4h+1)$ in place of $1\/3 - o(1)$.) By Lemma 2, every $P$ satisfies $pi^kappa P in LL^((2m))$ with $kappa = k varphi(q) w = O(k varphi(q) ell (log S)^(h-1))$.

Set $delta := 2 kappa + 2$ and partition the $m$ coordinate pairs into $B := floor(m \/ s)$ disjoint blocks of size $s := C_0 delta^2$ (for a sufficiently large universal constant $C_0$). On each block $b in [B]$, tensoring Lemma 9 gives basis elements $u_alpha$ with $J_b u_alpha = pi^(2(b(alpha) - a(alpha))) u_(overline(alpha))$ (where $overline(alpha)$ swaps $u_+$ and $u_-$). Because $a(alpha) - b(alpha) tilde Bin(2s, 1\/2) - s$ has standard deviation $sqrt(s\/2) = Omega(delta)$, at least a $1\/4$ fraction of basis elements have $a(alpha) - b(alpha) >= delta$ and symmetrically $1\/4$ have $b(alpha) - a(alpha) >= delta$. Pairing these two sets defines a local differential $partial_b$ on the block lattice $M_b$ satisfying $partial_b^2 = 0$, $partial_b J_b = -J_b partial_b$, $pi$-valuation shift $>= 2 delta > 2 kappa + 1$, and exactness (with explicit contracting homotopy $sigma_b$) on a direct summand of codimension $rho_0 <= 3\/4$.

Forming the Künneth tensor-product differential $partial := sum_(b=1)^B J_1 dots J_(b-1) times.o partial_b times.o I$ across all $B$ blocks, the Künneth theorem over $bb(F)_p$ (via the tensor-product contracting homotopy from Lemma 8(4)) shows that $partial$ is exact on a direct summand of codimension at most $rho = rho_0^B = (3\/4)^(Omega(m \/ kappa^2)) = 2^(-Omega(m \/ kappa^2))$. Applying the Künneth conjugation congruence $c G (f - P) G^(-1) equiv J partial (mod pi M)$ yields
$ abs(bb(E)[(-1)^(IP_(m,2) xor C)]) <= 2^(-Omega(m \/ kappa^2)) + 2^(1 - ell). $
Balancing $m \/ kappa^2 = Theta(ell)$ with $kappa = O(k varphi(q) ell (log S)^(h-1))$ gives
$ ell^3 = Theta(m / ((k varphi(q))^2 (log S)^(2h - 2))) ==> ell = (m / (k varphi(q))^2)^(1\/3 - o(1)) $
since $S = 2^(m^(o(1)))$ implies $(log S)^(2h-2) = m^(o(1))$. By the Hajnal–Maass–Pudlák–Szegedy–Turán discriminator lemma \[5\], any $MAJ compose AC^0 compose MOD_q^S$ circuit of size $S'$ computing $f$ must contain a child $AC^0 compose MOD_q^S$ gate with correlation at least $1\/S'$ with $f$, forcing $S' >= 2^((m \/ (k varphi(q))^2)^(1\/3 - o(1)))$. $qed$

== Even Prime Powers $q = 2^k$ ($k >= 2$)

For $q = 2^k$ ($k >= 2$), $2$ is no longer a unit in $RR$: by Lemma 1, $v_pi (2) = varphi(2^k) = 2^(k-1)$, so $2 = u dot pi^(varphi(q))$ for a unit $u in RR^times$. To restore a valuation gap of $1$ against the top monomial of $LL$, we evaluate the sign kernel on $D + 1 = varphi(q) + 1 = 2^(k-1) + 1$ variables:
$ j_("sign")^((D+1))(z_1, dots, z_(D+1)) := (-1)^(z_1 dots z_(D+1)) = 1 - 2 M = 1 - u pi^(varphi(q)) M, $
where $M := z_1 dots z_(D+1)$. In $LL^((D+1))$ (whose top monomial is $pi^(varphi(q)+1) M$), define the single basis $U_("even")$:
$ u_+ = 1, quad u_- = pi j_("sign")^((D+1)) = pi - u pi^(varphi(q)+1) M, quad u_T = pi^(abs(T))(1 - z_T) quad (emptyset != T subset.neq [D+1]). $
Relative to $(1, pi^(varphi(q)+1) M, {pi^(abs(T)) z_T}_T)$, the change-of-basis matrix is block lower-triangular with top-left $2 times 2$ block $mat(1, 0; pi, -u)$ (determinant $-u in RR^times$) and bottom-right block $-I_(2^(varphi(q)+1)-2)$ (determinant $1$). Moreover, $pi(j_("sign")^((D+1)) u_+) = u_-$, $j_("sign")^((D+1)) u_- = pi u_+$, and $j_("sign")^((D+1)) u_T = u_T$ for all proper nonempty $T$.

_Proof of Theorem 3 (even $q = 2^k$, $k >= 2$)._ On each $(2^(k-1)+1)$-variable block, $u_+$ and $u_-$ carry $pi$-valuation shifts $-1$ and $+1$ with density $2^(-varphi(q))$ (out of $2^(varphi(q)+1)$ basis elements). Consequently, in the Künneth block construction on $m$ blocks, achieving standard deviation $Omega(delta)$ requires block size $s = C_0 dot 2^(varphi(q)) delta^2$, leaving $B = floor(m \/ s) = Omega(m \/ (2^(varphi(q)) kappa^2))$ disjoint blocks. Balancing $m \/ (2^(varphi(q)) kappa^2) = Theta(ell)$ with $kappa = O(k varphi(q) ell (log S)^(h-1))$ yields
$ ell = (m / (2^(varphi(q)) (k varphi(q))^2))^(1\/3 - o(1)), $
proving the correlation bound and ruling out $MAJ compose AC^0 compose MOD_(2^k)^S$ for $GIP_(m, 2^(k-1)+1, 2)$. $qed$

= Proof of Theorem 4: Arbitrary $g(x)$ + $bb(Z)\/q bb(Z)$-Affine $g'(y)$ for Odd $q = p^k$

To handle bottom gates $g_j (x,y) = psi_j (p_j (x) + a_j dot y mod q)$ where $p_j : {0,1}^m -> bb(Z)\/q bb(Z)$ is *arbitrary and possibly uncomputable*, we pass to the ramified DVR extension $RR' := RR[varpi]$ with $varpi := pi^(1\/m)$ (so $v_varpi (pi) = m$, $v_varpi (q) = k varphi(q) m$, and $2 in (RR')^times$ since $p$ is odd).

Assign asymmetric coordinate weights $omega(x_i) := 1$ and $omega(y_i) := m$ for $i = 1, dots, m$, and define the weighted monomial lattice
$ Lambda_omega := span_(RR') { varpi^(abs(A) + m abs(B)) x_A y_B : A, B subset.eq [m] } subset.eq RR'[{0,1}^(2m)]. $

*Lemma 10 (Unbounded $p(x)$ absorption).* _For any arbitrary function $p : {0,1}^m -> bb(Z)\/q bb(Z)$, any $a in (bb(Z)\/q bb(Z))^m$, and any accepting set $S subset.eq bb(Z)\/q bb(Z)$, the gate $g(x,y) = bold(1)_S (p(x) + a dot y mod q)$ satisfies $varpi^((k varphi(q) + 1) m) g in Lambda_omega$._

_Proof._ Every function $h : {0,1}^m -> RR$ has multilinear expansion $h(x) = sum_(A subset.eq [m]) c_A x_A$ ($c_A in RR$). Because $abs(A) <= m$, multiplying by $pi = varpi^m$ gives $varpi^m h(x) = sum_A (varpi^(m - abs(A)) c_A) (varpi^(abs(A)) x_A) in Lambda_omega$. In particular, $varpi^m zeta_q^(t p(x)) in Lambda_omega$ for every $t$. Meanwhile, $zeta_q^(t a dot y) = product_(i=1)^m (1 - (1 - zeta_q^(t a_i)) y_i)$, and since $1 - zeta_q^(t a_i) in pi RR = varpi^m RR'$, each factor lies in $Lambda_omega$. By Fourier inversion on $bb(Z)\/q bb(Z)$ and $v_varpi (q) = k varphi(q) m$, we conclude $varpi^((k varphi(q) + 1) m) g in Lambda_omega$. $qed$

*Lemma 11 (Weighted single-basis action and exact $m$-cancellation).* _On a single pair $(x,y) in {0,1}^2$ with weighted monomial basis $(1, varpi x, varpi^m y, varpi^(m+1) x y)$ of $Lambda_omega^((2))$, define_
$ u_+ = 1, quad u_- = varpi^(m+1) j_("sign")(x,y), quad u_x = varpi(1 - x), quad u_y = varpi^m (1 - y). $
_Then:_
1. _The change-of-basis determinant is $-2 in (RR')^times$, independent of $m$ (Lean: `unbounded_gx_basis_det`)._
2. _$j_("sign")$ acts by $varpi^(m+1)(j_("sign") u_+) = u_-$, $j_("sign") u_- = varpi^(m+1) u_+$, $j_("sign") u_x = u_x$, $j_("sign") u_y = u_y$ (Lean: `unbounded_gx_action`)._
3. _Exact $m$-cancellation (Lean: `unbounded_gx_m_cancellation`): for any $m >= 1$, $kappa_("factor") >= 1$, and $delta >= 2 kappa_("factor") + 2$, we have $(m + 1) delta >= 2 (kappa_("factor") m) + 2$._

_Proof of Theorem 4._ By Lemma 10 and the Harsha–Srinivasan probabilistic polynomial theorem, a depth-$h$ size-$S = 2^(m^(o(1)))$ circuit $C in AC^0_h compose MOD_q^S (p(x) + a dot y)$ is approximated with error $<= 2^(-ell)$ by integer polynomials $P$ of degree $w = O(ell (log S)^(h-1))$ satisfying $varpi^kappa P in Lambda_omega$ with $kappa = kappa_("factor") dot m$, where $kappa_("factor") = (k varphi(q) + 1) w$.

In the Künneth block construction of Theorem 3, Lemma 11(2) ensures that each unit step in $a(alpha) - b(alpha)$ shifts $varpi$-valuation by $m + 1$. Therefore, setting $delta := 2 kappa_("factor") + 2$, Lemma 11(3) guarantees that a block differential $partial_b$ of step shift $delta$ achieves total $varpi$-valuation shift $(m + 1) delta >= 2 kappa + 2 > 2 kappa + 1$, cancelling the factor of $m$ *exactly*! The block size $s = C_0 delta^2 = O(((k varphi(q) + 1) w)^2)$ is therefore completely independent of the $m$-factor in $kappa$, leaving $B = floor(m \/ s) = Omega(m \/ ((k varphi(q) + 1) w)^2)$ disjoint blocks. Balancing $m \/ ((k varphi(q) + 1)^2 ell^2 (log S)^(2h-2)) = Theta(ell)$ yields
$ abs(bb(E)_(x,y)[(-1)^(IP_(m,2)(x,y) xor C(x,y))]) <= 2^(-(m \/ (k varphi(q) + 1)^2)^(1\/3 - o(1))), $
and the discriminator lemma rules out $MAJ compose AC^0 compose MOD_q^S (p(x) + a dot y)$. $qed$

= Structural Barriers

We highlight four natural boundaries of the $p$-adic Fourier denominator framework:

1. *Composite moduli $m$ (at least two distinct prime factors):* When $m$ is composite with distinct prime factors, the cyclotomic polynomial satisfies $Phi_m (1) = 1$ \[10\], so $pi_m = 1 - zeta_m in bb(Z)[zeta_m]^times$ is a *unit*! Consequently, there is no prime ideal above $(1 - zeta_m)$ and no discrete valuation ring in which $1 - zeta_m^a$ lies in the maximal ideal for all $a$ while $m$ has finite positive valuation. Localizing at a prime above $p | m$ collapses the coprime factor of $m$ to units, preventing Fourier cancellation of mixed-residue gates.

2. *Mayer $p$-complexes ($partial^p = 0$):* Proving exponentially small correlation for a $MOD_p$ target (e.g. $IP_(m,p)$ against $MAJ compose AC^0 compose MOD_p^S$ for odd $p$) cannot directly replace the chain differential $partial^2 = 0$ by a Mayer $p$-complex $partial^p = 0$ (with $partial J = zeta_p J partial$). For $p >= 3$, the conjugation operator $G = 1 + partial c$ no longer satisfies $G^(-1) = 1 - partial c$; inverting $G$ requires the degree-$(p-1)$ truncated geometric series $sum_(r=0)^(p-1) (-partial c)^r$, which mixes higher-order commutators of $P$ with $partial c$ and destroys the linear isolation of $f - P$ in $c G (f - P) G^(-1) equiv J partial (mod pi M)$.

3. *Unrestricted-weight $THR$ gates:* Replacing $MAJ$ (polynomial integer weights) by arbitrary-weight $THR$ breaks both the discriminator lemma (whose correlation requirement scales with weight sum) and the $pi$-adic lattice membership (an arbitrary-weight $THR$ gate has unbounded $pi$-adic Fourier denominator and $Omega(n)$ multilinear degree).

4. *The tight $m^(1\/3)$ correlation barrier:* In Theorems 3 and 4, balancing the Künneth block count $B = Theta(m \/ kappa^2)$ against the probabilistic polynomial error $2^(-ell)$ with linear-in-$ell$ degree $w = Omega(ell)$ yields $m \/ ell^2 = Theta(ell) <==> ell = Theta(m^(1\/3))$. Even for a single depth-$1$ $OR$ gate, error $2^(-ell)$ requires degree $w = Omega(ell)$, so breaking $m^(1\/3)$ requires bypassing the pointwise probabilistic polynomial bottleneck or replacing block-disjoint Künneth complexes with a global non-block differential.

= Formal Verification in Lean 4.36

All twenty-four core algebraic, determinantal, Künneth conjugation, cancellation, padding-budget, offset-zeroing, and prime-power valuation theorems underlying Theorems 1–4 are formally verified in Lean 4.36 (with Mathlib) in `E:/sources/papersandlean/ac0-modq-padic/Ac0ModqPadic.lean` (`namespace Ac0ModqPadic`). The file compiles cleanly in 13 seconds under `lake build --wfail` with *zero warnings*, *zero `sorry`*, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*Partial formalization scope.* The Lean 4.36 development formally verifies the exact algebraic and combinatorial core (Table 2), while the probabilistic polynomial constructions (Valiant–Vazirani and Harsha–Srinivasan), Håstad's switching lemma, Chernoff bounds, discriminator lemma, and end-to-end circuit lower bounds remain paper proofs.

#block(breakable: false)[
#align(center)[
#set text(size: 9.2pt)
#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 3.2pt,
  [*Theorem in `Ac0ModqPadic`*], [*Paper role*], [*Verified mathematical statement*],
  [`snf_ju1`, `snf_ju2`, `snf_ju3`, `snf_ju4`], [Lemma 4 (Thm. 1)], [Exact $j(x,y) = zeta^(x y)$ SNF action: $pi j u_1 = v_1$, $j u_2 = pi v_2$, $j u_3 = v_3$, $j u_4 = v_4$],
  [`snf_u_basis_repr`, `snf_u_basis_det`, `snf_u_basis_isUnit`], [Lemma 4 (Thm. 1)], [$M_U dot B_("mono") = U$, $det(M_U) = zeta^(-1)$, and $"IsUnit"(det(M_U))$],
  [`snf_v_basis_repr`, `snf_v_basis_det`], [Lemma 4 (Thm. 1)], [$M_V dot B_("mono") = V$ and $det(M_V) = 1$],
  [`odd_p_j_sign_eq`, `odd_p_j_sign_sq`, `odd_p_j_sign_action`], [Lemma 9 (Thm. 3)], [$j_("sign") = 1 - 2 x y$, $j_("sign")^2 = 1$, and exact action on $(u_+, u_-, u_x, u_y)$],
  [`odd_p_basis_det`, `odd_p_basis_isUnit`], [Lemma 9 (Thm. 3)], [$det(M_("odd")) = -2$ and $"IsUnit"(det(M_("odd")))$ whenever $"IsUnit"(2)$],
  [`kunneth_G_inv`, `kunneth_conj_f`, `kunneth_conj_p`], [Lemma 8 (Thm. 3)], [$(1+d c)^(-1) = 1-d c$, $G f G^(-1) = f + (1-2f) d c$, and $G P G^(-1)$ expansion],
  [`kunneth_comm_homotopy`], [Lemma 8 (Thm. 3)], [$d sigma + sigma d = 1 and d^2 = 0 ==> ker(d) = im(d)$ in any ring $A$],
  [`unbounded_gx_action`, `unbounded_gx_basis_det`], [Lemma 11 (Thm. 4)], [Weighted action with $varpi^(m+1)$ shift and $m$-independent $det = -2$],
  [`unbounded_gx_m_cancellation`], [Lemma 11 (Thm. 4)], [$delta >= 2 kappa_("factor") + 2 ==> (m+1) delta >= 2(kappa_("factor") m) + 2$],
  [`padding_error_budget`], [Thm. 1 (avg-case)], [$epsilon < 1\/(2 q dot 4^(q-1)) ==> q dot 4^(q-1) epsilon < 1\/2$],
  [`offset_zeroing_p_vars`], [Thm. 2B (lifting)], [$forall c in bb(Z)\/p bb(Z), exists k <= p-1, c + k = 0$],
  [`prime_power_valuation`], [Lemma 1 (all)], [$varphi(p^k) = p^(k-1)(p-1)$ for prime $p$ and $k >= 1$],
)
#text(size: 9.5pt)[*Table 2.* Complete inventory of the 24 Lean 4.36 theorems verified in `Ac0ModqPadic.lean` (zero warnings, zero `sorry`).]
]
]

= References

#set par(hanging-indent: 1.8em, first-line-indent: 0em)

\[1\] A. A. Razborov. Lower bounds on the size of bounded depth circuits over a complete basis with logical addition. _Mathematical Notes of the Academy of Sciences of the USSR_, 41(4):333–338, 1987.

\[2\] R. Smolensky. Algebraic methods in the theory of lower bounds for Boolean circuit complexity. In _Proc. 19th Annual ACM Symposium on Theory of Computing (STOC)_, pp. 77–82, 1987.

\[3\] Anthropic Crypto-Notes. `000149-inner-product-not-in-ac0-parity`: Inner product is not in $AC^0 compose PARITY$ via $2$-adic Fourier denominators and Künneth conjugation. `anthropics/crypto-notes`, 2025.

\[4\] J. Håstad. Almost optimal lower bounds for small depth circuits. In _Proc. 18th Annual ACM Symposium on Theory of Computing (STOC)_, pp. 6–20, 1986.

\[5\] A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, and G. Turán. Threshold circuits of bounded depth. _Journal of Computer and System Sciences_, 46(2):129–154, 1993.

\[6\] S. Kopparty and S. Srinivasan. Certifying polynomials for $AC^0(oplus)$ circuits, with applications to lower bounds and pseudorandom generators. _Theory of Computing_, 14(1):1–24, 2018 (prelim. FSTTCS 2012).

\[7\] P. Harsha and S. Srinivasan. On polynomial approximations to $AC^0$. _Random Structures & Algorithms_, 54(2):289–303, 2019.

\[8\] L. G. Valiant and V. V. Vazirani. NP is as easy as detecting unique solutions. _Theoretical Computer Science_, 47:85–93, 1986.

\[9\] J. Tarui. Probabilistic polynomials, $AC^0$ functions and the polynomial-time hierarchy. _Theoretical Computer Science_, 113(1):167–183, 1993.

\[10\] L. C. Washington. _Introduction to Cyclotomic Fields_, 2nd ed., Graduate Texts in Mathematics 83, Springer, 1997.
