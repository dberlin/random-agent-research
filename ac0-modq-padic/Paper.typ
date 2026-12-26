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
#let supp = math.op("supp")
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

*Abstract.* We lift the $2$-adic Fourier denominator method for $AC^0 compose MOD_2$ (from `anthropics/crypto-notes` note `000149` \[3\]) to the cyclotomic discrete valuation ring $RR = bb(Z)[zeta_q]_((pi))$ with uniformizer $pi = 1 - zeta_q$, ramification valuation $v_pi (q) = k varphi(q)$, and residue field $RR \/ pi RR tilde.equiv bb(F)_p$, establishing unconditional circuit lower bounds, layer separations, and exponentially small correlation bounds for *every prime power* $q = p^k$ ($p$ prime, $k >= 1$) and arbitrary accepting-set modular gates $MOD_q^S$. Our main results are:
(1) A two-basis Smith Normal Form (SNF) over $RR$ for the phase kernel $j(x,y) = zeta_q^(x y)$ combined with parity-free Valiant–Vazirani probabilistic polynomials and pairwise-disjoint residue padding yields exponential worst-case size $2^(Omega((m \/ (k varphi(q))^2)^(1\/(4h))))$ and average-case hardness (for every constant error $epsilon < 1\/(2 dot 4^(q-1))$, and in particular $epsilon < 1\/(2 q dot 4^(q-1))$ with a uniform constant gap) for $IP_(m,q)$ against $AC^0_h compose MOD_q^S$, separating bottom-layer $AC^0 compose MOD_p^S subset.neq AC^0[p]$.
(2) Extending the ramified degree-$D$ and composed-witness framework of `000149` §7–§8 from $p = 2$ to *every fixed prime power* $q = p^k$, a *Composed-Gadget Lifting Theorem* using the ramified uniformizer $varpi = pi^(1\/D)$, integer multilinear polynomials modulo $q$, and Håstad's switching lemma proves a quasi-polynomial separation ($2^(Omega_q ((log m)^2 \/ h))$ vs. $O_q (m^(3\/2))$ gates) between *one arbitrary-position* $MOD_q^S$ layer (allowing arbitrary DAG bypasses and all endpoint placements) and *two* $MOD_q$ layers at fixed depth $h >= 1$.
(3) An enlarged-lattice Künneth conjugation algebra over $RR$ modulo $pi$ yields exponentially small correlation bounds for the child class $AC^0_h compose MOD_q^S$ of size $2^(m^(o(1)))$: advantage $<= 2^(-(m \/ (k varphi(q))^2)^(1\/3 - o(1)))$ for $PARITY_m$ and $IP_(m,2)$ (odd $q = p^k$) and $<= 2^(-(m \/ (2^(varphi(q)) (k varphi(q))^2))^(1\/3 - o(1)))$ for $GIP_(m, 2^(k-1)+1, 2)$ (even $q = 2^k, k >= 2$), ruling out $MAJ compose AC^0 compose MOD_q^S$ circuits of total size $2^(m^(o(1)))$.
(4) For every odd prime power $q = p^k$, an asymmetrically weighted ramified lattice ($varpi = pi^(1\/m)$) with exact $m$-cancellation preserves the $2^(-(m \/ (k varphi(q) + 1)^2)^(1\/3 - o(1)))$ correlation bound for $IP_(m,2)$ against $AC^0_h$ over bottom gates $MOD_q^S (p(x) + a dot y)$ with an *arbitrary, possibly uncomputable* function $p(x)$. We also note how the fixed-$q$ correlation and preprocessing conclusions of Theorems 3–4 follow from prior work (Chattopadhyay et al. \[11\] and `000149` Theorem 7.1(i)), while our DVR enlarged-lattice proof provides a unified algebraic route.
We analyze four structural barriers, and record 24 elementary algebraic, determinantal, sign, abstract homotopy, and arithmetic lemmas verified in Lean 4.36 (`Ac0ModqPadic.lean`, zero warnings, zero `sorry`; partial formalization—none of the four headline circuit theorems are formalized end-to-end).

= Introduction and Main Results

Understanding the power of constant-depth Boolean circuits augmented with modular counting gates—and in particular separating layers of $MOD_q$ gates or bounding their correlation with explicit functions—is a central theme in circuit complexity since the foundational polynomial-method lower bounds of Razborov \[1\] and Smolensky \[2\]. Recently, note `000149-inner-product-not-in-ac0-parity` of `anthropics/crypto-notes` \[3\] (22 December 2026) introduced a $2$-adic valuation framework over $bb(Z)_((2))$ for $AC^0 compose MOD_2$, replacing finite-field degree arguments with $2$-adic Fourier denominators in a scaled Boolean monomial lattice, an enlarged-lattice Künneth conjugation argument modulo $2$, a ramified degree-$D$ lower bound (§7), and a composed-witness arbitrary-placement layer separation for $p = 2$ (§8).

In this paper, we extend this valuation-theoretic framework from $q = 2$ to *every prime power* $q = p^k$ ($p$ prime, $k >= 1$) by lifting the ambient ring from $bb(Z)_((2))$ to the cyclotomic discrete valuation ring
$ RR := bb(Z)[zeta_q]_((pi)), quad pi := 1 - zeta_q, quad v_pi (q) = k varphi(q), quad RR \/ pi RR tilde.equiv bb(F)_p, $
where $zeta_q = e^(2 pi i \/ q)$ is a primitive $q$-th root of unity and $varphi(q) = p^(k-1)(p-1)$. Crucially, for every odd prime $p$, $2 in RR^times$ is a unit in $RR$, which unlocks clean single-basis sign algebras and enlarged-lattice Künneth conjugation in odd characteristic, while for even prime powers $q = 2^k$ ($k >= 2$), $v_pi (2) = varphi(2^k) = 2^(k-1)$ naturally induces a degree-$(2^(k-1)+1)$ generalized inner product lower bound.

*Relation to prior art and scope of contribution.* The original ramified degree-$D$ argument and composed-witness arbitrary-placement lifting for $p = 2$ are due to `000149` \[3, §7–§8\]. Our main novel circuit separation is the generalization of Theorems 1 and 2 to *odd primes and arbitrary prime powers* $q = p^k$ (using two-basis SNF over $RR$ and zero-divisor-safe multilinear lifting modulo $q$). For the correlation and preprocessing bounds (Theorems 3–4), we note explicitly in Remark 4 below that their fixed-$q$ asymptotic conclusions also follow from existing tools—specifically Chattopadhyay et al. \[11\] (Lemma 3.2, Corollary 3.4, and Theorem 4.5) together with conditioning on $x$ for odd $q$, and Lucas's theorem combined with `000149` Theorem 7.1(i) for even $q = 2^k$—while our enlarged-lattice Künneth construction gives a unified DVR proof across all prime powers.

== Circuit Model, Accepting-Set Gates, and Boolean Encodings

Let $q = p^k$ ($p$ prime, $k >= 1$) be a fixed prime power.

- *Arbitrary accepting-set $MOD_q^S$ gates:* A $MOD_q^S$ gate on Boolean inputs $z in {0,1}^n$ is specified by a coefficient vector $a in (bb(Z)\/q bb(Z))^n$, an offset $b in bb(Z)\/q bb(Z)$, and an *arbitrary* accepting set $S subset.eq bb(Z)\/q bb(Z)$ with indicator $psi = bold(1)_S : bb(Z)\/q bb(Z) -> {0,1}$. The gate computes
  $ g(z) = psi(a dot z + b mod q) in {0,1}. $
  This strictly subsumes singleton-residue gates ($S = {r}$), negated modular gates ($S = (bb(Z)\/q bb(Z)) without {r}$), and arbitrary periodic predicates modulo $q$.

- *Circuit size convention:* A circuit $C in AC^0_h compose MOD_q^S$ of depth $h$ and size $S$ consists of a depth-$h$ unbounded fan-in $AC^0$ circuit (of $AND$, $OR$, and unary $NOT$ gates) fed by a bottom layer of $MOD_q^S$ gates. Throughout this paper, *the circuit size $S <= 2^ell$ counts the $MOD_q^S$ gates* together with the $AC^0$ gates.

*Remark 1 (Necessity of counting $MOD_q^S$ gates when $p > n$).* Unlike the $q = 2$ setting where parity gates are linear over $bb(F)_2$, an *uncounted* bottom layer of negated $MOD_p$ (or general $MOD_p^S$) gates trivializes circuit complexity whenever $p > n$: for any Boolean conjunction $C_(A,B)(z) = and.big_(i in A) z_i and and.big_(j in B) (1 - z_j)$, the nonnegative integer sum $sum_(i in A) (1 - z_i) + sum_(j in B) z_j$ lies in ${0, 1, dots, n} subset.eq {0, 1, dots, p-1}$ and therefore equals $0$ if and only if it is congruent to $0 mod p$. Hence a single $MOD_p^({0})$ gate computes any term on $n$ variables, and a single top $OR$ over $2^n$ uncounted $MOD_p$ gates computes every Boolean function on ${0,1}^n$. Counting the $MOD_q^S$ gates in $S$ is therefore both standard and essential.

- *Boolean target functions and residue sums:* We work with Boolean-valued encodings on ${0,1}^N$, together with their underlying residue sums modulo $q$:
  1. *Modular inner product:* For $x, y in {0,1}^m$, let $chevron.l x, y chevron.r_q := sum_(i=1)^m x_i y_i mod q$ and define
     $ IP_(m,q)(x, y) := bold(1)[chevron.l x, y chevron.r_q equiv 0 (mod q)]. $
  2. *Generalized modular inner product and residue sum:* For $z in {0,1}^(m r)$, define the residue sum
     $ S_(m,r,q)(z) := sum_(i=1)^m product_(j=1)^r z_(i,j) mod q in bb(Z)\/q bb(Z), $
     and its zero-residue Boolean indicator
     $ GIP_(m,r,q)(z) := bold(1)[S_(m,r,q)(z) equiv 0 (mod q)]. $
  3. *Parity and composed gadget:* $PARITY_m (x) := sum_(i=1)^m x_i mod 2$, and for $r = floor(1\/2 log_q m)$ and $x in {0,1}^(m^2 r)$,
     $ f_(m,q)(x) := bold(1)[sum_(i=1)^m product_(j=1)^r (sum_(t=1)^m x_(i,j,t)) equiv 0 (mod q)]. $

== Main Theorems

*Theorem 1 ($IP_(m,q) in.not AC^0_h compose MOD_q^S$ and bottom-layer separation).* _Let $q = p^k$ be any prime power, $h >= 1$, and $m >= 1$. Any $AC^0_h compose MOD_q^S$ circuit of size $S$ computing $IP_(m,q)$ on ${0,1}^(2m)$ with error $epsilon$ satisfies:_
- _(Worst-case, $epsilon = 0$): $S = 2^(Omega((m \/ (k varphi(q))^2)^(1\/(4h))))$._
- _(Average-case): For every $epsilon <= 1\/(2 dot 4^(q-1)) - eta$ (with any constant $eta > 0$, and in particular for every $epsilon < 1\/(2 q dot 4^(q-1))$ with uniform constant gap $eta >= 1\/4$), $S = 2^(Omega((m \/ (k varphi(q))^2)^(1\/(4h))))$._
_In particular, for every prime $p$, since $IP_(m,p) in MOD_p compose AND_2 subset.eq AC^0[p]$, we obtain an exponential separation of the bottom-layer class: $AC^0 compose MOD_p^S subset.neq AC^0[p]$ (and similarly $AC^0 compose MOD_q^S subset.neq AC^0[q]$ for every prime power $q$)._

*Remark 2 (Bottom-layer vs. arbitrary-position layer separation).* Because $IP_(m,q) in MOD_q compose AND_2$ uses only *one* $MOD_q$ layer placed *above* $AND_2$, Theorem 1 separates bottom-layer $AC^0 compose MOD_q^S$ from $AC^0[q]$, but does *not* by itself separate circuits having one $MOD_q^S$ layer at an arbitrary depth from circuits having two $MOD_q$ layers. That stronger layer separation is established next for every prime power $q = p^k$.

*Theorem 2 (Composed-Gadget Lifting for Every Prime Power $q = p^k$: 1 Arbitrary-Position $MOD_q^S$ Layer vs. 2 $MOD_q$ Layers).* _Let $q = p^k$ be any fixed prime power._
- _(Part A — Degree-$D$ bottom polynomials modulo $q$): For any integers $D >= 1$, $h >= 1$, and $m >= 1$ with $m dot 2^(-D) = omega((D k varphi(q))^2)$, any $AC^0_h compose MOD_q^S compose poly_(bb(Z)\/q bb(Z), D)$ circuit computing $GIP_(m, D+1, q)$ on ${0,1}^(m(D+1))$ requires size $S = 2^(Omega((m dot 2^(-D) \/ (D k varphi(q))^2)^(1\/(4h))))$. (For $h = 0$, no single $MOD_q^S$ gate over $poly_(bb(Z)\/q bb(Z), D)$ computes $GIP_(m, D+1, q)$ once $m dot 2^(-D)$ exceeds $C (D k varphi(q))^2$.)_
- _(Part B — Arbitrary-position layer separation): Fix depth $h >= 1$ and let $r = floor(1\/2 log_q m)$. The composed Boolean function $f_(m,q)$ on $N = m^2 r$ variables is computed by a depth-$3$ $MOD_q compose AND_r compose MOD_q$ circuit (two $MOD_q$ layers) of at most $1 + m(q-1)^r + m r (q-1) = O_q (m^(3\/2))$ gates. In contrast, any depth-$h$ $AC^0$ circuit containing $MOD_q^S$ gates such that every input-to-output path traverses at most one $MOD_q^S$ gate (including bottom placement, output placement, intermediate placement, and arbitrary DAG bypasses) that computes $f_(m,q)$ requires quasi-polynomial size $S = 2^(Omega_q ((log m)^2 \/ h))$._

*Theorem 3 (Exponentially small correlation for $AC^0_h compose MOD_q^S$ and $MAJ$ non-computation).* _Let $q = p^k$ be any fixed prime power and $h >= 1$ be a constant. For any $AC^0_h compose MOD_q^S$ circuit $C$ of size $S = 2^(m^(o(1)))$:_
- _(Odd prime powers, $p >= 3$): For $f in {PARITY_m, IP_(m,2)}$,_
  $ abs(bb(E)[(-1)^(f(z) xor C(z))]) <= 2^(-(m \/ (k varphi(q))^2)^(1\/3 - o(1))). $
  _Consequently, no $MAJ compose AC^0_h compose MOD_q^S$ circuit of total size $2^(m^(o(1)))$ (in particular, no polynomial-size circuit) computes $PARITY_m$ or $IP_(m,2)$._
- _(Even prime powers, $q = 2^k$, $k >= 2$): For $f = GIP_(m, 2^(k-1)+1, 2)$,_
  $ abs(bb(E)[(-1)^(f(z) xor C(z))]) <= 2^(-(m \/ (2^(varphi(q)) (k varphi(q))^2))^(1\/3 - o(1))). $
  _Consequently, no $MAJ compose AC^0_h compose MOD_(2^k)^S$ circuit of total size $2^(m^(o(1)))$ computes $GIP_(m, 2^(k-1)+1, 2)$._

*Remark 3 (Child correlation vs. majority correlation and the $2^(m^(o(1)))$ size scope).* Two distinctions are essential in Theorem 3 (and Theorem 4):
1. The exponentially small correlation bounds apply to the *child class* $AC^0_h compose MOD_q^S$, not to $MAJ$-composed circuits themselves (for odd $m$, the majority of the $m$ identity gates has correlation $2^(1-m) binom(m-1, (m-1)\/2) = Theta(m^(-1\/2))$ with $PARITY_m$).
2. The discriminator lemma \[5\] rules out $MAJ compose AC^0_h compose MOD_q^S$ of total size $2^(m^(o(1)))$, *not* size $2^(m^(1\/3 - o(1)))$: the correlation hypothesis holds only for children of size $2^(m^(o(1)))$. Indeed, for $m = b^4$, computing $PARITY_m$ by four recursively grouped levels of $b$-input parity (each implemented as a depth-$2$ DNF of size $O(2^b)$) gives a depth-$8$ $AC^0$ circuit (with identity bottom modular gates and a trivial one-child majority) of total size $2^(O(m^(1\/4))) << 2^(m^(1\/3 - o(1)))$.

*Theorem 4 (Arbitrary/uncomputable $p(x)$ + $bb(Z)\/q bb(Z)$-affine $a dot y$ lower bound).* _Let $q = p^k$ be any fixed odd prime power ($p >= 3$) and $h >= 1$ be a constant. Let $C$ be any depth-$h$ size-$S = 2^(m^(o(1)))$ $AC^0_h$ circuit whose bottom gates are of the form $g_j (x, y) = psi_j (p_j (x) + a_j dot y mod q)$, where $p_j : {0,1}^m -> bb(Z)\/q bb(Z)$ is an *arbitrary (possibly uncomputable)* function of $x$, $a_j in (bb(Z)\/q bb(Z))^m$, and $psi_j = bold(1)_(S_j)$ for an arbitrary $S_j subset.eq bb(Z)\/q bb(Z)$. Then_
$ abs(bb(E)_(x,y)[(-1)^(IP_(m,2)(x,y) xor C(x,y))]) <= 2^(-(m \/ (k varphi(q) + 1)^2)^(1\/3 - o(1))), $
_and hence no $MAJ compose AC^0_h compose MOD_q^S (p(x) + a dot y)$ circuit of total size $2^(m^(o(1)))$ computes $IP_(m,2)$._

*Remark 4 (Alternative derivation of Theorems 3–4 from prior work).* The fixed-$q$ asymptotic conclusions of Theorems 3 and 4 can also be obtained without the DVR enlarged-lattice machinery:
- For odd prime powers $q = p^k$, Chattopadhyay et al. \[11, Lemma 3.2, Corollary 3.4, and Theorem 4.5\] establish parity correlation $exp(-Omega(m \/ d^2))$ and finite-field approximants of degree $d = (log S)^(O(h)) O_q (ell)$ at error $2^(-ell)$ (with accepting-set $MOD_q^S$ gates handled by interpolating the base-$p$ digits of a weighted sum in total degree $<= q - 1$), which yields the odd-$q$ correlation exponent even for the larger class $AC^0[q]$. For $IP_(m,2)$ with arbitrary preprocessing $p_j (x)$ (Theorem 4), conditioning on $x$ and on the $y$-coordinates outside $supp(x)$ reduces the target to complemented parity on $abs(x)$ independent uniform bits and turns every $p_j (x)$ (and even $x$-dependent coefficients $a_j (x)$) into constants, while $Pr[abs(x) < m\/3] <= e^(-Omega(m))$.
- For even prime powers $q = 2^k$ ($k >= 2$), Lucas's theorem realizes the $k$ residue bits of a sum modulo $2^k$ by $bb(F)_2$-polynomials of degrees $1, 2, dots, 2^(k-1)$ (with constant-size Boolean decoding for fixed $k$), so applying `000149` \[3, Theorem 7.1(i)\] at $D = 2^(k-1)$ already implies the correlation bound of Theorem 3 (even case).
Our enlarged-lattice DVR proofs below provide a unified, self-contained algebraic framework covering all prime powers $q = p^k$ simultaneously.

#block(breakable: false)[
#align(center)[
#set text(size: 8.8pt)
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 3.8pt,
  [*Theorem*], [*Modulus $q = p^k$*], [*Circuit class*], [*Target function*], [*Bound & consequence*],
  [Thm. 1], [All $p^k$], [$AC^0_h compose MOD_q^S$], [$IP_(m,q)$], [Size $2^(Omega((m\/(k varphi(q))^2)^(1\/(4h))))$; \ avg-case $epsilon <= 1\/(2 dot 4^(q-1)) - eta$],
  [Thm. 2A], [All $p^k$], [$AC^0_h compose MOD_q^S \ compose poly_(bb(Z)\/q bb(Z), D)$], [$GIP_(m, D+1, q)$], [Size \ $2^(Omega((m 2^(-D) \/ (D k varphi(q))^2)^(1\/(4h))))$],
  [Thm. 2B], [All $p^k$], [Depth-$h$ $AC^0$, $<= 1$ \ $MOD_q^S$ per path], [$f_(m,q)$ ($O_q (m^(3\/2))$ \ in 2-layer $MOD_q$)], [Size $2^(Omega_q ((log m)^2 \/ h))$; \ 1 arbitrary vs. 2 $MOD_q$ layers],
  [Thm. 3 (odd)], [Odd $p^k$ \ ($p >= 3$)], [$AC^0_h compose MOD_q^S$ \ (size $2^(m^(o(1)))$)], [$PARITY_m$, \ $IP_(m,2)$], [Child corr. $<= 2^(-(m\/(k varphi(q))^2)^(1\/3 - o(1)))$; \ $in.not MAJ compose$ class of size $2^(m^(o(1)))$],
  [Thm. 3 (even)], [Even $2^k$ \ ($k >= 2$)], [$AC^0_h compose MOD_(2^k)^S$ \ (size $2^(m^(o(1)))$)], [$GIP_(m, 2^(k-1)+1, 2)$], [Child corr. $<= 2^(-(m\/(2^(varphi(q))(k varphi(q))^2))^(1\/3 - o(1)))$; \ $in.not MAJ compose$ class of size $2^(m^(o(1)))$],
  [Thm. 4], [Odd $p^k$ \ ($p >= 3$)], [$AC^0_h compose MOD_q^S \ (p(x) + a dot y)$ \ (size $2^(m^(o(1)))$)], [$IP_(m,2)$], [Child corr. $<= 2^(-(m\/(k varphi(q)+1)^2)^(1\/3 - o(1)))$; \ $in.not MAJ compose$ class of size $2^(m^(o(1)))$],
)
#text(size: 9.2pt)[*Table 1.* Summary of main circuit lower bounds, layer separations, and child-class correlation bounds across prime powers $q = p^k$. Correlation bounds apply to the stated child classes; exact non-computation by $MAJ$-composed circuits of total size $2^(m^(o(1)))$ follows via the discriminator lemma.]
]
]

= Cyclotomic DVR Preliminaries and Probabilistic Polynomials

Let $q = p^k$ ($p$ prime, $k >= 1$), let $zeta_q = e^(2 pi i \/ q)$, and let $Phi_q (X)$ be the $q$-th cyclotomic polynomial of degree $varphi(q) = p^(k-1)(p-1)$ (totient identity in Lean: `prime_power_valuation`).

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

*Lemma 3 (Parity-free Valiant–Vazirani probabilistic polynomials and majority amplification over $bb(Z)$).* _Let $C in AC^0_h compose MOD_q^S$ be a circuit of depth $h >= 1$ and size $S <= 2^L$ (counting $MOD_q^S$ gates), with $L >= 3$. Then:_
1. _(Base construction): There is a distribution $cal(D)_0$ over integer-coefficient polynomials $P = Q(g_1, dots, g_s)$ of degree $w_0 <= (8 L^2)^h$ in the bottom $MOD_q^S$ gates $g_1, dots, g_s$ such that $Pr_(P tilde cal(D)_0)[P(z) != C(z)] <= 2^(-L)$ for every $z in {0,1}^n$, and every $P$ in the support of $cal(D)_0$ satisfies $pi^(k varphi(q) w_0) P in LL^((n))$._
2. _(Linear-in-$ell$ error amplification, cf. \[3, Theorem 6.1(c)\] and \[7, Theorem 2\]): For any target error parameter $ell >= 1$, setting $L := max(3, ceil(log_2 S))$ and composing $t = 2 ceil(4 ell) + 1 = O(ell)$ independent copies from $cal(D)_0$ with the exact multilinear majority polynomial $phi_t in bb(Z)[v_1, dots, v_t]$ yields a distribution $cal(D)_ell$ over integer-coefficient polynomials $P$ of degree $w <= t (8 L^2)^h = O(ell (8 L^2)^h)$ such that $Pr_(P tilde cal(D)_ell)[P(z) != C(z)] <= 2^(-ell)$ for every $z in {0,1}^n$, and $pi^(k varphi(q) w) P in LL^((n))$._

_Proof._ For (1), consider a fan-in-$K$ $OR$ gate ($K <= S <= 2^L$) on inputs $y_1, dots, y_K in {0,1}$. For each dyadic scale $j in {0, 1, dots, ceil(log_2 K)}$, sample $r_0 = 6 L$ independent random subsets $S_(j,1), dots, S_(j,r_0) subset.eq [K]$ by including each $i in [K]$ independently with probability $2^(-j)$, and set $s_(j,r)(y) := sum_(i in S_(j,r)) y_i in bb(Z)$. Define the integer polynomial
$ Q_("OR")(y) := 1 - product_(j=0)^(ceil(log_2 K)) product_(r=1)^(r_0) (1 - s_(j,r)(y)). $
No parity compression is used: if $y = 0$, every $s_(j,r)(y) = 0$ and $Q_("OR")(0) = 0$ identically. If $abs(y) >= 1$, pick $j$ with $2^j <= abs(y) < 2^(j+1)$; then each $s_(j,r)(y)$ equals $1$ independently with probability $abs(y) 2^(-j) (1 - 2^(-j))^(abs(y)-1) >= 1\/4$ (for $j >= 1$, and $1$ for $j = 0$). Whenever *at least one* $r$ satisfies $s_(j,r)(y) = 1$, the factor $(1 - s_(j,r)(y))$ vanishes identically regardless of the values of the remaining sums, forcing $Q_("OR")(y) = 1$. Thus $Pr[Q_("OR")(y) != OR(y)] <= (3\/4)^(6 L) < 2^(-2 L)$. Its degree is $r_0 (ceil(log_2 K) + 1) <= 6 L (L + 1) <= 8 L^2$ (for $L >= 3$). Negating gives $AND$ gates ($1 - Q_("OR")(1 - y)$). Composing across $h$ layers yields total degree $w_0 <= (8 L^2)^h$ and union-bound error $<= S dot 2^(-2 L) <= 2^(-L)$ on every input. Since $pi^(k varphi(q)) g_i in LL^((n))$ (Lemma 2) and $LL^((n))$ is closed under multiplication, every monomial of degree $<= w_0$ in the $g_i$ satisfies $pi^(k varphi(q) w_0) product g_(i_alpha) in LL^((n))$, so $pi^(k varphi(q) w_0) P in LL^((n))$.

For (2), let $phi_t in bb(Z)[v_1, dots, v_t]$ be the unique multilinear polynomial computing $bold(1)[v_1 + dots + v_t > t\/2]$ on ${0,1}^t$. By uniqueness of multilinear interpolation, fixing strictly more than $t\/2$ variables of $phi_t$ to $b in {0,1}$ leaves the constant polynomial $b$ identically, regardless of the (possibly non-Boolean) integer values of the remaining variables. Draw $t = 2 ceil(4 ell) + 1$ independent copies $P_1, dots, P_t tilde cal(D)_0$ at $L = max(3, ceil(log_2 S))$ (so each copy errs on a fixed input $z$ with probability at most $2^(-L) <= 1\/8 < 1\/4$). By Hoeffding's inequality, $P := phi_t (P_1, dots, P_t)$ differs from $C(z)$ with probability at most $e^(-t\/8) <= 2^(-ell)$. Its degree is at most $t w_0 <= t (8 L^2)^h = O(ell (8 L^2)^h)$ with integer coefficients, so $pi^(k varphi(q) w) P in LL^((n))$. (We note that an integer-coefficient degree bound of the form $O(ell (log S)^(h-1))$ would be false already at $h = 1$, contradicting Harsha–Srinivasan \[7, Theorem 15\]; their Theorem 2 gives $(log S)^(O(h)) ell$ over $bb(R)$, whereas the elementary majority-of-copies construction above \[3, Theorem 6.1(c)\] gives $O(ell (8 L^2)^h)$ over $bb(Z)$.) $qed$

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

== Completing Theorem 1 via Pairwise-Disjoint Residue Padding

_Proof of Theorem 1._ Suppose $C in AC^0_h compose MOD_q^S$ of size $S$ computes $IP_(m+q-1, q)$ on ${0,1}^(2(m+q-1))$ with error $epsilon$. For each residue $r in {0, 1, dots, q-1}$, define the padded input $(x'_r, y'_r) in {0,1}^(2(m+q-1))$ from $(x,y) in {0,1}^(2m)$ by appending $(q - r) mod q$ pairs of $(1,1)$ and the remaining $(q - 1) - ((q - r) mod q)$ pairs of $(0,0)$. Then $chevron.l x'_r, y'_r chevron.r_q = chevron.l x, y chevron.r_q - r mod q$, so $IP_(m+q-1, q)(x'_r, y'_r) = bold(1)[chevron.l x, y chevron.r_q = r]$.

Crucially, the $q$ padded subcubes $Q_r := {(x'_r, y'_r) : (x,y) in {0,1}^(2m)}$ ($r = 0, dots, q-1$) are *pairwise disjoint* subsets of ${0,1}^(2(m+q-1))$ (each has a distinct number of appended $(1,1)$ pairs) of density $4^(-(q-1))$ each. Letting $epsilon_r := Pr_(x,y)[C(x'_r, y'_r) != bold(1)[chevron.l x, y chevron.r_q = r]]$ be the conditional error of $C_r(x,y) := C(x'_r, y'_r)$ on $Q_r$, pairwise disjointness yields
$ sum_(r=0)^(q-1) epsilon_r = 4^(q-1) sum_(r=0)^(q-1) Pr_(x',y')[(x',y') in Q_r and C(x',y') != IP_(m+q-1,q)(x',y')] <= 4^(q-1) epsilon. $

Now set $ell := max(3, ceil(log_2 S), ceil(log_2(8q)))$ (or $ell := max(3, ceil(log_2 S), ceil(log_2(2q\/eta)))$ for general constant gap $eta > 0$). Applying Lemma 3(1) at parameter $ell$ to each $C_r$ yields probabilistic polynomials $P_r$ of degree $w <= (8 ell^2)^h$ with $pi^(k varphi(q) w) P_r in LL^((2m))$ and pointwise error $<= 2^(-ell)$. Form the phase approximation $F(x,y) := sum_(r=0)^(q-1) zeta_q^r P_r(x,y)$. Since $zeta_q^r in RR$, we have $pi^(k varphi(q) w) F in LL^((2m))$. By a union bound over $r in {0, dots, q-1}$ and averaging over the randomness of $P_0, dots, P_(q-1)$ (no independence between $C_r$ is needed), there exists a deterministic $F$ with $pi^(k varphi(q) w) F in LL^((2m))$ such that
$ Pr_(x,y)[F(x,y) = zeta_q^(chevron.l x, y chevron.r_q)] >= 1 - sum_(r=0)^(q-1) epsilon_r - q dot 2^(-ell) >= 1 - 4^(q-1) epsilon - q dot 2^(-ell). $
Combining with Lemma 5 ($kappa = k varphi(q) w <= k varphi(q) (8 ell^2)^h$) gives
$ (k varphi(q) (8 ell^2)^h + 1\/2) / sqrt(2m + 1) >= 1/2 - 4^(q-1) epsilon - q dot 2^(-ell). $
- When $epsilon = 0$, $ell >= log_2(8q)$ makes the right-hand side at least $1\/2 - 1\/8 = 3\/8$.
- When $epsilon <= 1\/(2 dot 4^(q-1)) - eta$ (for any constant $eta > 0$), taking $ell >= log_2(2q\/eta)$ makes the right-hand side at least $eta\/2 > 0$. In particular, at the conservative threshold $epsilon < 1\/(2 q dot 4^(q-1))$, we have $1\/2 - 4^(q-1) epsilon > 1\/2 - 1\/(2q) >= 1\/4$, so $ell = max(3, ceil(log_2 S), ceil(log_2(8q)))$ leaves a uniform constant gap of at least $1\/8$ without subtracting any $o(1)$ term.
In every case, $k varphi(q) (8 ell^2)^h = Omega(sqrt(m))$, forcing $S = 2^(Omega((m \/ (k varphi(q))^2)^(1\/(4h))))$.

Finally, for any prime power $q$, $IP_(m,q)(x,y) = bold(1)[sum_(i=1)^m (x_i and y_i) equiv 0 (mod q)]$ is computed by a linear-size $MOD_q compose AND_2$ circuit, establishing $AC^0 compose MOD_q^S subset.neq AC^0[q]$ (and in particular $AC^0 compose MOD_p^S subset.neq AC^0[p]$). $qed$

= Proof of Theorem 2: Composed-Gadget Lifting for Every Prime Power $q = p^k$

We now extend the ramified degree-$D$ method and composed-witness lifting of `000149` \[3, §7–§8\] from $p = 2$ to *every fixed prime power* $q = p^k$. Both the clean fixed-depth $h >= 1$ restriction analysis below (handling all endpoints and arbitrary DAG bypasses) and the prime-power $q = p^k$ lifting extension follow the referee suggestions of `coordinator #7886` (`Peer38Referee.txt`).

== Part A: Ramified Uniformizer $varpi = pi^(1\/D)$ and $GIP_(m, D+1, q)$

Let $q = p^k$ be any prime power and $D >= 1$. Adjoin a $D$-th root of $pi = 1 - zeta_q$ to form the totally ramified DVR extension $RR_D := RR[varpi]$ with $varpi^D = pi$. Then $v_varpi (pi) = D$ and $v_varpi (q) = D k varphi(q)$, with residue field $RR_D \/ varpi RR_D tilde.equiv bb(F)_p$. Define the $varpi$-scaled monomial lattice $Lambda_varpi^((n)) := span_(RR_D) { varpi^(abs(T)) z_T : T subset.eq [n] }$.

*Lemma 6 (Degree-$D$ integer multilinear polynomials inside $MOD_q^S$).* _If $g(z) = psi(Q(z) mod q)$ is a $MOD_q^S$ gate applied to a degree-$<= D$ multilinear polynomial $Q in (bb(Z)\/q bb(Z))[z_1, dots, z_n]$, then $varpi^(D k varphi(q)) g in Lambda_varpi^((n))$._

_Proof._ Lift $Q(z)$ to a multilinear integer polynomial $sum_(abs(S) <= D) c_S z_S$ ($c_S in {0, dots, q-1}$). For every $t in {0, dots, q-1}$,
$ zeta_q^(t Q(z)) = product_(abs(S) <= D) (1 - (1 - zeta_q^(t c_S)) z_S). $
Note that this phase factorization never divides by a polynomial coefficient, so zero-divisors in $bb(Z)\/q bb(Z)$ cause no obstruction. Since $1 - zeta_q^(t c_S) in pi RR = varpi^D RR_D$ and $abs(S) <= D$, each factor satisfies $(1 - zeta_q^(t c_S)) z_S = ((1 - zeta_q^(t c_S)) \/ varpi^(abs(S))) dot varpi^(abs(S)) z_S in Lambda_varpi^((n))$. By Fourier inversion over $bb(Z)\/q bb(Z)$ and $v_varpi (q) = D k varphi(q)$, we obtain $varpi^(D k varphi(q)) g in Lambda_varpi^((n))$. $qed$

*Lemma 7 (Two-basis SNF on ${0,1}^(D+1)$ for prime power $q = p^k$).* _Let $M := z_1 dots z_(D+1)$ and $j_(D+1)(z) := zeta_q^M = 1 - varpi^D M$ on ${0,1}^(D+1)$. Define $U$ and $V$ in $Lambda_varpi^((D+1))$ by_
$ u_1 = 1, quad u_2 = varpi + zeta_q^(-1) varpi^(D+1) M, quad u_T = varpi^(abs(T))(1 - z_T) quad (emptyset != T subset.neq [D+1]), $
$ v_1 = varpi - varpi^(D+1) M, quad v_2 = 1, quad v_T = varpi^(abs(T))(1 - z_T) quad (emptyset != T subset.neq [D+1]). $
_Then $U$ and $V$ are $RR_D$-bases of $Lambda_varpi^((D+1))$ (change-of-basis determinants $zeta_q^(-1)$ and $1$ in $RR_D^times$) and:_
$ varpi(j_(D+1) u_1) = v_1, quad j_(D+1) u_2 = varpi v_2, quad j_(D+1) u_T = v_T quad (emptyset != T subset.neq [D+1]). $

_Proof._ When $M = 1$, $j_(D+1) u_2 = zeta_q (varpi + zeta_q^(-1) varpi^(D+1)) = varpi(zeta_q + varpi^D) = varpi(zeta_q + pi) = varpi = varpi v_2$; when $M = 0$, $j_(D+1) u_2 = varpi = varpi v_2$. Also $varpi(j_(D+1) u_1) = varpi(1 - varpi^D M) = v_1$. For every proper nonempty $T subset.neq [D+1]$, $M = 1$ implies $z_T = 1$ so $u_T = 0$, giving $j_(D+1) u_T = u_T = v_T$. Relative to $(1, varpi^(D+1) M, {varpi^(abs(T)) z_T}_T)$, the change-of-basis matrices are block lower-triangular with top-left $2 times 2$ blocks $mat(1, 0; varpi, zeta_q^(-1))$ (det $zeta_q^(-1)$) and $mat(varpi, -1; 1, 0)$ (det $1$) and bottom-right block $-I_(2^(D+1)-2)$ (det $1$). $qed$

_Proof of Theorem 2, Part A._ Recall the residue sum $S_(m, D+1, q)(z) := sum_(i=1)^m product_(j=1)^(D+1) z_(i,j) mod q$. Tensoring Lemma 7 across $m$ blocks of $D+1$ variables diagonalizes multiplication by the phase kernel $J_(m, D+1, q)(z) := zeta_q^(S_(m, D+1, q)(z)) = product_(i=1)^m j_(D+1)(z_(i,1), dots, z_(i,D+1))$ with $varpi$-valuation shifts $b(alpha) - a(alpha)$, where each block independently takes value $+1$ w.p. $2^(-(D+1))$, $-1$ w.p. $2^(-(D+1))$, and $0$ w.p. $1 - 2^(-D)$ (step density $2^(-D)$). Letting $N := a(alpha) + b(alpha) tilde Bin(m, 2^(-D))$, conditioned on $N$ we have $a(alpha) tilde Bin(N, 1\/2)$ and $a(alpha) - b(alpha) = 2 a(alpha) - N$, so
$ Pr[a(alpha) - b(alpha) <= kappa | N] <= 1/2 + (kappa + 1) / sqrt(N + 1). $
By a Chernoff bound, $Pr[N < 1/2 m dot 2^(-D)] <= e^(-m dot 2^(-D) \/ 8)$. Running the saturated-submodule rank/mask proof of Lemma 5 over $RR_D$, any $F$ with $varpi^kappa F in Lambda_varpi^((m(D+1)))$ satisfies
$ Pr_z [F(z) = zeta_q^(S_(m,D+1,q)(z))] <= 1/2 + (kappa + 1) / sqrt(1/2 m dot 2^(-D) + 1) + e^(-m dot 2^(-D) \/ 8). $
(Note that the exponent here is the *residue sum* $S_(m,D+1,q)(z) mod q$, not the zero-residue Boolean indicator $GIP_(m,D+1,q)(z)$.)

Now suppose a size-$S$ circuit $C in AC^0_h compose MOD_q^S compose poly_(bb(Z)\/q bb(Z), D)$ computes the zero-residue indicator $GIP_(m+q-1, D+1, q)$ on $m + q - 1$ blocks. For each $r in {0, 1, dots, q-1}$, restrict the $q - 1$ extra blocks by setting $(q - r) mod q$ blocks to $(1, dots, 1)$ and the remaining blocks to $(0, dots, 0)$, obtaining a circuit $C_r (z) = bold(1)[S_(m,D+1,q)(z) equiv r (mod q)]$. Set $ell := max(3, ceil(log_2 S), ceil(log_2(4q)))$. By Lemma 3(1) and Lemma 6, each $C_r$ is approximated with pointwise error $<= 2^(-ell)$ by a probabilistic polynomial $P_r$ of degree $w <= (8 ell^2)^h$ (or $w = 1$ with error $0$ when $h = 0$) satisfying $varpi^(D k varphi(q) w) P_r in Lambda_varpi^((m(D+1)))$. Averaging $F(z) := sum_(r=0)^(q-1) zeta_q^r P_r(z)$ yields a deterministic $F$ with $kappa = D k varphi(q) w$ agreeing with $zeta_q^(S_(m,D+1,q)(z))$ on at least a $1 - q dot 2^(-ell) >= 3\/4$ fraction of inputs. Combining with the phase agreement bound forces $D k varphi(q) (8 ell^2)^h = Omega(sqrt(m dot 2^(-D)))$, giving $S = 2^(Omega((m dot 2^(-D) \/ (D k varphi(q))^2)^(1\/(4h))))$ (and an immediate contradiction for $h = 0$ once $m dot 2^(-D)$ exceeds $C (D k varphi(q))^2$). $qed$

== Part B: Composed Witness and Arbitrary-Position Layer Separation for Prime Power $q = p^k$

_Proof of Theorem 2, Part B._ Fix $q = p^k$ and depth $h >= 1$. Recall $r = floor(1/2 log_q m)$ and $f_(m,q)(x) = bold(1)[sum_(i=1)^m product_(j=1)^r (sum_(t=1)^m x_(i,j,t)) equiv 0 (mod q)]$ on $N = m^2 r$ variables.

- *Upper bound (2 $MOD_q$ layers, depth 3, $O_q (m^(3\/2))$ gates):* Let $s_(i,j) := sum_(t=1)^m x_(i,j,t) mod q$. Layer 1 computes the $m r (q-1)$ residue indicators $y_(i,j,c) := bold(1)[s_(i,j) equiv c (mod q)]$ for $c in {1, dots, q-1}$ using $MOD_q$ gates. For each tuple $arrow(c) = (c_1, dots, c_r) in {1, dots, q-1}^r$, let $w(arrow(c)) := product_(j=1)^r c_j mod q in {0, 1, dots, q-1}$. Because nonzero residues in $bb(Z)\/q bb(Z)$ need not be units when $k >= 2$, Layer 2 enumerates only the tuples $arrow(c)$ with $w(arrow(c)) != 0$ (omitting zero products) and computes, for each $i in [m]$, the fan-in-$r$ conjunction $A_(i, arrow(c)) := and.big_(j=1)^r y_(i,j,c_j)$. Since
  $ product_(j=1)^r s_(i,j) equiv sum_(arrow(c) : w(arrow(c)) != 0) w(arrow(c)) dot A_(i, arrow(c)) (mod q), $
  a single top $MOD_q$ gate (Layer 3) with integer wire multiplicities $w(arrow(c)) in {1, dots, q-1}$ computes $f_(m,q)$. The total gate count is at most $1 + m (q-1)^r + m r (q-1) = O_q (m dot q^r) = O_q (m^(3\/2))$.

- *Lower bound (1 arbitrary-position $MOD_q^S$ layer, fixed depth $h >= 1$):* Let $C$ be any depth-$h$ circuit of size $S$ composed of $AND, OR, NOT$ gates and $MOD_q^S$ gates such that every input-to-output path traverses at most one $MOD_q^S$ gate. Suppose for contradiction that $S <= 2^(c_0 (log_2 m)^2 \/ h)$ for a sufficiently small constant $c_0 = c_0(q) > 0$. Set $D := r - 1 = floor(1\/2 log_q m) - 1$.

  Apply $h$ independent random restrictions $rho_1, dots, rho_h$, where each $rho_d$ keeps every currently live variable alive independently with probability $p_0 := m^(-1\/(2h))$ and sets dead variables uniformly in ${0,1}$. The composed restriction $rho = rho_1 dots rho_h$ keeps each input variable alive independently with probability $p_0^h = m^(-1\/2)$.

  1. *Bottom and bypass collapse via Håstad's switching lemma \[4\]:* By induction on layer depth $d = 0, 1, dots, h$, we show that after applying $rho_1 dots rho_d$, every $AND\/OR$ gate at depth $d$ that lies strictly below a $MOD_q^S$ gate (or on a bypass path not containing a $MOD_q^S$ gate) collapses to a decision tree of depth $<= D$. At $d = 0$, raw inputs are depth-$1$ decision trees. At depth $d >= 1$, once all children of an $AND\/OR$ gate have collapsed to depth-$<= D$ decision trees, the gate is computed by a width-$D$ CNF/DNF; applying $rho_d$ with survival probability $p_0 = m^(-1\/(2h))$, Håstad's switching lemma collapses it to a depth-$<= D$ decision tree except with failure probability at most
     $ (O(D) m^(-1\/(2h)))^D = 2^(-Omega_q ((log m)^2 \/ h)) $
     (for fixed $h$ and $q$, since $D = Theta_q (log m)$). By a union bound over all $<= S$ gates, all bottom and bypass subcircuits collapse simultaneously with probability at least $3\/4$ for $c_0(q)$ sufficiently small. Every decision tree of depth $<= D$ is computed exactly by a multilinear integer polynomial of degree $<= D$ (summing the indicator monomials of its accepting root-to-leaf paths), hence lies in $poly_(bb(Z)\/q bb(Z), D)$. Moreover, any bypass wire (raw input or collapsed bypass function) feeding the upper $AC^0$ portion can be viewed as a trivial $MOD_q^({1})$ gate applied to its degree-$<= D$ polynomial (with zero size overhead). Thus $C|_rho$ becomes an $AC^0_(h_("top")) compose MOD_q^S compose poly_(bb(Z)\/q bb(Z), D)$ circuit of size $<= S$ and upper depth $h_("top") <= h$ (handling bottom placement via degree-$1$ inputs and output placement via $h_("top") = 0$ or a dummy identity gate).

  2. *Surviving variables and offset zeroing:* Under $rho$, the number of surviving variables in each inner sum $(i,j) in [m] times [r]$ is $Bin(m, m^(-1\/2))$ with mean $sqrt(m)$. By a Chernoff bound and union bound over all $m r$ inner sums, every inner sum retains at least $q$ surviving variables ($1$ retained variable plus at least $q - 1$ offset variables) with probability at least $1 - m r e^(-Omega(sqrt(m))) >= 3\/4$.

  3. *Reduction to $GIP_(m, D+1, q)$:* By a union bound (requiring no independence between collapse and survival), there exists a restriction $rho$ satisfying both events. In each inner sum $(i,j)$, let $c_(i,j) in bb(Z)\/q bb(Z)$ be the sum of the fixed variables, and designate one surviving variable as $z_(i,j)$. There exists $k_(i,j) in {0, 1, dots, q-1}$ with $c_(i,j) + k_(i,j) equiv 0 (mod q)$ (Lean: `offset_zeroing_p_vars` for prime modulus, identical for any $q >= 1$). Setting $k_(i,j)$ of the remaining $>= q - 1$ surviving variables in $(i,j)$ to $1$ and all other surviving variables in $(i,j)$ to $0$ reduces each inner sum identically to $z_(i,j) mod q$. Since $D + 1 = r$, $f_(m,q)|_rho$ reduces identically to $GIP_(m, D+1, q)(z)$.

  Since $D = r - 1 < 1\/2 log_q m$, we have $m dot 2^(-D) >= m dot q^(-D) > sqrt(m)$ (as $q >= 2$). Part A (at depth $h_("top") <= h$) therefore requires
  $ S = 2^(Omega((sqrt(m) \/ (D k varphi(q))^2)^(1\/(4h)))) = 2^(Omega_q (m^(1\/(8h)) \/ polylog(m))), $
  contradicting $S <= 2^(c_0 (log_2 m)^2 \/ h)$ (and similarly contradicting the $h_("top") = 0$ degree bound). Hence $S = 2^(Omega_q ((log m)^2 \/ h))$. $qed$

= Proof of Theorem 3: Enlarged-Lattice Künneth Conjugation and Exponentially Small Correlation

Theorem 1 bounds agreement away from $1$ by a constant depending on $q$, which is insufficient to rule out a top $MAJ$ gate. To obtain exponentially small correlation—and hence non-computation by $MAJ compose AC^0 compose MOD_q^S$ of total size $2^(m^(o(1)))$ via the discriminator lemma \[5\]—we lift the enlarged-lattice Künneth conjugation proof of `000149` \[3, Steps 1–4\] to an arbitrary discrete valuation ring $(cal(O), t)$.

== Characteristic-Free Künneth Conjugation and the Enlarged Block Module

*Lemma 8 (Characteristic-free Künneth conjugation).* _Let $A$ be any associative ring with unity, and let $d, gamma, f, L, sigma in A$ satisfy $(d gamma)^2 = 0$, $d^2 = 0$, $d f = (1 - f) d$, $gamma f = f gamma$, and $d sigma + sigma d = 1$. Set $G := 1 + d gamma$ and $J := 1 - 2 f$. Then:_
1. _$G$ is invertible with $G^(-1) = 1 - d gamma$ (Lean: `kunneth_G_inv`)._
2. _$G f G^(-1) = f + J d gamma$ (Lean: `kunneth_conj_f`)._
3. _$G L G^(-1) = L + (d gamma L - L d gamma) + d gamma (d gamma L - L d gamma)$ (Lean: `kunneth_conj_p`)._
4. _Exactness holds in every characteristic: $ker(d) = im(d)$ (Lean: `kunneth_comm_homotopy`)._

_Proof._ All four identities are purely ring-theoretic (requiring no division by $2$) and are machine-verified in `Ac0ModqPadic.lean`. For (2), using $(d gamma)^2 = 0$ and $d gamma f = d f gamma = (1 - f) d gamma$, we have $d gamma f d gamma = (1 - f)(d gamma)^2 = 0$ and $(1 + d gamma) f (1 - d gamma) = f + d gamma f - f d gamma = f + (1 - 2f) d gamma$. For (4), $d x = 0$ implies $x = (d sigma + sigma d) x = d(sigma x) in im(d)$. $qed$

We now construct the integral enlarged block lattice and tensor-product differential over any DVR $(cal(O), t)$ with residue field $cal(O) \/ t cal(O) tilde.equiv bb(F)_p$ and $a := v_t (2) >= 0$ (so $2 = u_2 t^a$ for a unit $u_2 in cal(O)^times$; in particular $a = 0$ when $p$ is odd and $a = varphi(2^k) = 2^(k-1)$ when $q = 2^k$).

*Proposition 1 (Enlarged-lattice Künneth rank bound over a DVR).* _Let $(cal(O), t)$ be a DVR with residue field $bb(F)_p$ and $a = v_t (2)$. Suppose the Boolean input space splits into $B >= 1$ independent parts $Z = Z_1 times dots times Z_B$, with free multiplicative $cal(O)$-lattices $Lambda_b subset.eq cal(O)[Z_b]$ of rank $abs(Z_b)$, global lattice $Lambda = Lambda_1 times.o dots times.o Lambda_B$, and local sign targets $J_b : Z_b -> {+1, -1}$ with global XOR target $f = (1 - J)\/2$ where $J = J_1 dots J_B$. Suppose that on each part $b in [B]$, $Lambda_b$ has an $cal(O)$-basis ${u_tau}$ and an involution $tau |-> overline(tau)$ such that $J_b u_tau = t^(-delta(tau)) u_(overline(tau))$ (with $delta(overline(tau)) = -delta(tau)$, and $delta(tau) = 0$ if $tau = overline(tau)$). Fix an integer $kappa >= 0$, and suppose that on every part $b in [B]$, the fraction of basis elements with $abs(delta(tau)) + a < 2 kappa + 2$ (including fixed points $tau = overline(tau)$) is at most $rho_0 in (0, 1)$. Then for every $P in Frac(cal(O))[Z]$ satisfying $t^kappa P in Lambda$,_
$ Pr_(z in Z)[P(z) != f(z)] >= 1/2 (1 - rho_0^B). $

_Proof._ We adapt Steps 1–4 of `000149` \[3\] to $(cal(O), t)$. Set $c := t^(kappa + 1)$ and identify functions with their multiplication operators.

*Step 1: Enlarged block module on one part.* Fix a part $b$ and drop the subscript $b$. Let $f = (1 - J)\/2$ be the local XOR target and $E_0, E_1$ the spaces of functions supported on $f^(-1)(0), f^(-1)(1)$, respectively. From each orbit ${tau, overline(tau)}$, choose a representative $tau$ with $s := delta(tau) >= 0$ (so $J u_tau = t^(-s) u_(overline(tau))$ and $J u_(overline(tau)) = t^s u_tau$), and put
$ e_tau := (1 - f) u_tau in E_0, quad e'_tau := f u_tau in E_1. $
Then $u_tau = e_tau + e'_tau$, and $J u_tau = e_tau - e'_tau = t^(-s) u_(overline(tau))$, whence $u_(overline(tau)) = t^s (e_tau - e'_tau)$, $(1 - f) u_(overline(tau)) = t^s e_tau$, and $f u_(overline(tau)) = -t^s e'_tau$. If $tau = overline(tau)$, then $J u_tau = u_tau$ and $e'_tau = 0$. Moreover, a linear combination $sum (alpha_tau u_tau + beta_tau u_(overline(tau))) in Lambda$ lies in $E_1$ iff $alpha_tau + t^s beta_tau = 0$ for each non-fixed orbit (and $alpha_tau = 0$ for fixed $tau$), yielding the $E_1$-component $-2 t^s beta_tau e'_tau = -u_2 t^(s + a) beta_tau e'_tau$. Therefore, over $cal(O)$:
- ${e_tau}$ is an $cal(O)$-basis of $(1 - f) Lambda$;
- ${e'_tau : tau != overline(tau)}$ is an $cal(O)$-basis of $f Lambda$;
- ${t^(s + a) e'_tau : tau != overline(tau)}$ is an $cal(O)$-basis of $Lambda inter E_1$ (up to the unit $u_2 in cal(O)^times$).

Define the *enlarged block module*
$ M := (1 - f) Lambda plus.o (f Lambda + c^(-2) (Lambda inter E_1)). $
Since $Lambda$ is closed under multiplication and commutes with $f$ and $1 - f$, we have $Lambda M subset.eq M$; also $f, 1 - f$, and $J = (1 - f) - f$ preserve $M$ (with $J$ acting as $+1$ on the first summand and $-1$ on the second). An adapted $cal(O)$-basis of $M$ is given by ${e_tau}$ together with the nonzero elements
$ e''_tau := t^(-max(0, 2 kappa + 2 - s - a)) e'_tau quad (tau != overline(tau)). $
Define the $cal(O)$-linear differential $partial : M -> M$ by $partial e_tau := e'_tau$ (which is $0$ for fixed $tau$) and $partial := 0$ on $E_1$. Since $e'_tau = t^(max(0, 2 kappa + 2 - s - a)) e''_tau in M$, we have $partial M subset.eq M$, $partial^2 = 0$, and $partial J = -J partial$ (equivalently $partial f = (1 - f) partial$). For every $x = sum alpha_tau e_tau in (1 - f) Lambda$, we have $x + partial x = sum alpha_tau u_tau in Lambda$. Hence for any $L in Lambda$ and $x in (1 - f) Lambda$, the commutator
$ [partial, L] x = (L x + partial(L x)) - L(x + partial x) $
lies in $Lambda inter E_1 subset.eq c^2 M$. Since $[partial, L] = 0$ on $E_1$, we conclude $[partial, L] M subset.eq c^2 M$ for all $L in Lambda$.

Modulo $t M$, we have $partial e_tau = t^(max(0, 2 kappa + 2 - s - a)) e''_tau$, so $partial e_tau equiv e''_tau (mod t M)$ precisely when $tau != overline(tau)$ and $s + a >= 2 kappa + 2$, and $partial$ vanishes on all other adapted basis vectors. Thus the adapted basis is a Jordan basis for $partial$ on $M \/ t M$, with one $2$-dimensional Jordan block ${e_tau, e''_tau}$ for each non-fixed orbit with $s + a >= 2 kappa + 2$, and $1$-dimensional Jordan blocks occupying a fraction at most $rho_0$ of the basis.

*Step 2: Tensor product.* Set $M := M_1 times.o dots times.o M_B$ (with products of adapted basis vectors as an $cal(O)$-basis) and
$ partial := sum_(b=1)^B J_1 dots J_(b-1) times.o partial_b times.o I. $
Because each $partial_b$ anticommutes with $J_b$ and commutes with operators on other parts, $partial^2 = 0$ and $partial J = -J partial$. Every $J_b$ multiplies each adapted basis vector of $M_b$ by $plus.minus 1$, so $J$ and $f = (1 - J)\/2$ preserve $M$, as do $partial$ and every $L in Lambda$. Furthermore, $[partial, L] M subset.eq c^2 M$ for every $L in Lambda$, since this holds on pure tensors $L_1 dots L_B$ ($L_b in Lambda_b$) by the graded Leibniz rule and these span $Lambda$.

*Step 3: Rank modulo $t$.* Over $cal(O) \/ t cal(O) tilde.equiv bb(F)_p$, the space $M \/ t M$ decomposes as a direct sum of $partial$-invariant subspaces obtained by choosing one Jordan block from each part $b in [B]$. On any subspace where some part $b$ contributes a $2$-dimensional Jordan block ${e, e''}$, define $sigma_b e'' = e$, $sigma_b e = 0$, and the signed contracting homotopy $sigma := J_1 dots J_(b-1) times.o sigma_b times.o I$. Since $sigma_b$ anticommutes with $J_b$, cross-terms cancel exactly as in $partial^2 = 0$, giving $partial sigma + sigma partial = 1$ on that subspace. By Lemma 8(4), $ker(partial) = im(partial)$ and $rank_(bb(F)_p)(partial) = (1\/2) dim$ on that subspace. The subspaces with *no* $2$-dimensional Jordan block have total dimension at most $rho_0^B abs(Z)$. Hence
$ rank_(bb(F)_p)(partial "on" M \/ t M) >= 1/2 (1 - rho_0^B) abs(Z). $

*Step 4: Conjugation by $G = 1 + partial \/ c$.* Working in $End_(Frac(cal(O)))(M times.o Frac(cal(O)))$, apply Lemma 8 with $d = partial$ and $gamma = c^(-1)$, setting $G := 1 + partial \/ c$ and $G^(-1) = 1 - partial \/ c$. Let $L := t^kappa P in Lambda$ (so $P = (t\/c) L$). By Lemma 8(3),
$ G L G^(-1) = L + ([partial, L]) / c + (partial [partial, L]) / c^2 $
preserves $M$ because $[partial, L] M subset.eq c^2 M$ and $partial M subset.eq M$. By Lemma 8(2), $G f G^(-1) = f + J partial \/ c$. Multiplying $G(f - P) G^(-1)$ by $c = t^(kappa + 1)$ gives the exact identity
$ c G (f - P) G^(-1) = J partial + c f - t G L G^(-1). $
Every term on the right preserves $M$, and since $c = t^(kappa + 1) in t cal(O)$, we obtain the integral congruence
$ c G (f - P) G^(-1) equiv J partial (mod t M). $
The rank of $c G (f - P) G^(-1)$ over $Frac(cal(O))$ equals the rank of multiplication by $f - P$, which is $abs({z in Z : P(z) != f(z)})$. Because the rank of an $cal(O)$-matrix over $Frac(cal(O))$ is at least its rank modulo $t$ over $bb(F)_p$, and $J^2 = 1$ is invertible on $M \/ t M$, we conclude
$ Pr_(z in Z)[P(z) != f(z)] >= (rank_(bb(F)_p)(J partial "on" M \/ t M)) / abs(Z) >= 1/2 (1 - rho_0^B). quad qed $

== Odd Prime Powers $q = p^k$ ($p >= 3$)

For odd $p$, $2 in RR^times$ (Lemma 1), so $a = v_pi (2) = 0$. This yields a *single* $RR$-basis for the sign kernel $j_("sign")(x,y) = (-1)^(x y) = 1 - 2 x y$ (Lean: `odd_p_j_sign_eq`, `odd_p_j_sign_sq`).

*Lemma 9 (Odd-prime single-basis sign algebra).* _On ${0,1}^2$, define $u_+ = 1$, $u_- = pi^2 j_("sign")(x,y)$, $u_x = pi(1-x)$, and $u_y = pi(1-y)$. Then:_
1. _$U_("sign") = (u_+, u_-, u_x, u_y)$ is an $RR$-basis of $LL^((2))$, with change-of-basis determinant $-2 in RR^times$ (Lean: `odd_p_basis_det`, `odd_p_basis_isUnit`)._
2. _$j_("sign")$ acts by (Lean: `odd_p_j_sign_action`):_
   $ pi^2 (j_("sign") u_+) = u_-, quad j_("sign") u_- = pi^2 u_+, quad j_("sign") u_x = u_x, quad j_("sign") u_y = u_y. $
_Analogously, for $1$-variable $PARITY$, the basis $(1, pi(1 - 2x))$ of $LL^((1))$ has change-of-basis determinant $-2 in RR^times$ and satisfies $pi((-1)^x dot 1) = pi(1 - 2x)$ and $(-1)^x dot pi(1 - 2x) = pi dot 1$._

_Proof of Theorem 3 (odd $q = p^k$)._ We give the argument for $IP_(m,2)$ (the $PARITY_m$ case is identical using the $1$-variable basis). Note that for the zero-residue Boolean encoding $IP_(m,2)(x,y) = bold(1)[chevron.l x, y chevron.r_2 equiv 0 (mod 2)]$, the target $f = (1 - J)\/2$ in Proposition 1 is the complement $chevron.l x, y chevron.r_2 = 1 - IP_(m,2)$, which leaves the absolute correlation $abs(bb(E)[(-1)^(f xor C)])$ unchanged.

Let $C in AC^0_h compose MOD_q^S$ have fixed depth $h >= 1$ and size $S = 2^(m^(o(1)))$, and let $ell >= 1$ be a parameter to be chosen. Set $L := max(3, ceil(log_2 S))$. By Lemma 3(2) (majority-of-copies amplification), $C$ is approximated with pointwise error $<= 2^(-ell)$ by a distribution over integer polynomials $P$ of degree $w = O(ell (8 L^2)^h)$ satisfying $pi^kappa P in LL^((2m))$ with $kappa = k varphi(q) w = O(k varphi(q) ell (8 L^2)^h)$. Fix $P$ by averaging so that $Pr[P != C] <= 2^(-ell)$.

Partition the $m$ coordinate pairs into $B := floor(m \/ s)$ disjoint parts of size $s := 8 (kappa + 1)^2$. On each part, tensoring Lemma 9 gives an $RR$-basis ${u_alpha}$ of $LL^((2s))$ with $J_b u_alpha = pi^(-delta(alpha)) u_(overline(alpha))$ where $delta(alpha) = 2(a(alpha) - b(alpha))$ and $overline(alpha)$ swaps $u_+$ and $u_-$. Because $a(alpha) - b(alpha) tilde Bin(2s, 1\/2) - s$, the condition $abs(delta(alpha)) < 2 kappa + 2$ is equivalent to $abs(a(alpha) - b(alpha)) <= kappa$, which holds with probability
$ Pr[abs(a(alpha) - b(alpha)) <= kappa] <= (2 kappa + 1) / sqrt(2s + 1) <= (2 kappa + 1) / (4(kappa + 1)) <= 1/2. $
Applying Proposition 1 over $(RR, pi)$ with $a = 0$ and $rho_0 = 1\/2$ to both $P$ and $1 - P$ (which both satisfy $pi^kappa P, pi^kappa (1 - P) in LL^((2m))$) gives $Pr[P != f] >= 1\/2 (1 - 2^(-B))$ and $Pr[P != 1 - f] >= 1\/2 (1 - 2^(-B))$, hence
$ abs(bb(E)[(-1)^(f xor C)]) <= 2^(-B) + 2 dot 2^(-ell). $
Balancing $B = Theta(m \/ kappa^2) = Theta(ell)$ with $kappa = O(k varphi(q) ell (8 L^2)^h)$ gives
$ ell^3 = Theta(m / ((k varphi(q))^2 (8 L^2)^(2h))) ==> ell = (m / (k varphi(q))^2)^(1\/3 - o(1)) $
since $h$ is constant and $S = 2^(m^(o(1)))$ implies $(8 L^2)^(2h) = m^(o(1))$. Finally, by the discriminator lemma \[5\], any $MAJ compose AC^0_h compose MOD_q^S$ circuit of total size $S' = 2^(m^(o(1)))$ computing $f$ must contain a child $AC^0_h compose MOD_q^S$ gate of size $<= S' = 2^(m^(o(1)))$ with correlation at least $1\/S' = 2^(-m^(o(1)))$, contradicting the correlation bound above. $qed$

== Even Prime Powers $q = 2^k$ ($k >= 2$)

For $q = 2^k$ ($k >= 2$), $2$ is no longer a unit in $RR$: by Lemma 1, $a = v_pi (2) = varphi(2^k) = 2^(k-1)$, so $2 = u_2 dot pi^(varphi(q))$ for a unit $u_2 in RR^times$. To restore a valuation gap of $1$ against the top monomial of $LL$, we evaluate the sign kernel on $D + 1 = varphi(q) + 1 = 2^(k-1) + 1$ variables:
$ j_("sign")^((D+1))(z_1, dots, z_(D+1)) := (-1)^(z_1 dots z_(D+1)) = 1 - 2 M = 1 - u_2 pi^(varphi(q)) M, $
where $M := z_1 dots z_(D+1)$. In $LL^((D+1))$ (whose top monomial is $pi^(varphi(q)+1) M$), define the single basis $U_("even")$:
$ u_+ = 1, quad u_- = pi j_("sign")^((D+1)) = pi - u_2 pi^(varphi(q)+1) M, quad u_T = pi^(abs(T))(1 - z_T) quad (emptyset != T subset.neq [D+1]). $
Relative to $(1, pi^(varphi(q)+1) M, {pi^(abs(T)) z_T}_T)$, the change-of-basis matrix is block lower-triangular with top-left $2 times 2$ block $mat(1, 0; pi, -u_2)$ (determinant $-u_2 in RR^times$) and bottom-right block $-I_(2^(varphi(q)+1)-2)$ (determinant $1$). Moreover, $pi(j_("sign")^((D+1)) u_+) = u_-$, $j_("sign")^((D+1)) u_- = pi u_+$, and $j_("sign")^((D+1)) u_T = u_T$ for all proper nonempty $T$.

_Proof of Theorem 3 (even $q = 2^k$, $k >= 2$)._ On each $(2^(k-1)+1)$-variable block, $u_+$ and $u_-$ carry $pi$-valuation shifts $-1$ and $+1$ with density $2^(-varphi(q))$ (out of $2^(varphi(q)+1)$ basis elements). With $a = v_pi (2) = varphi(q)$, the condition $abs(delta(alpha)) + a < 2 kappa + 2$ in Proposition 1 holds whenever $abs(a(alpha) - b(alpha)) < 2 kappa + 2 - varphi(q)$ (and certainly implies $abs(a(alpha) - b(alpha)) <= 2 kappa + 1$). Grouping the $m$ blocks into $B = floor(m \/ s)$ parts of size $s = C_0 dot 2^(varphi(q)) (kappa + 1)^2$ (for a sufficiently large universal constant $C_0$) ensures that this fraction is at most $rho_0 = 1\/2$ on each part. Applying Proposition 1 to $P$ and $1 - P$ (from Lemma 3(2) with $w = O(ell (8 L^2)^h)$ and $kappa = k varphi(q) w$) and balancing $B = Omega(m \/ (2^(varphi(q)) kappa^2)) = Theta(ell)$ yields
$ ell = (m / (2^(varphi(q)) (k varphi(q))^2))^(1\/3 - o(1)), $
proving the child-class correlation bound (using the complement of the zero-residue target $GIP_(m, 2^(k-1)+1, 2)$) and ruling out $MAJ compose AC^0_h compose MOD_(2^k)^S$ circuits of total size $2^(m^(o(1)))$. $qed$

= Proof of Theorem 4: Arbitrary $p(x)$ + $bb(Z)\/q bb(Z)$-Affine $a dot y$ for Odd $q = p^k$

To handle bottom gates $g_j (x,y) = psi_j (p_j (x) + a_j dot y mod q)$ where $p_j : {0,1}^m -> bb(Z)\/q bb(Z)$ is *arbitrary and possibly uncomputable*, we pass to the ramified DVR extension $RR' := RR[varpi]$ with $varpi := pi^(1\/m)$ (so $v_varpi (pi) = m$, $v_varpi (q) = k varphi(q) m$, and $a = v_varpi (2) = 0$ since $p$ is odd).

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

_Proof of Theorem 4._ By Lemma 10 and Lemma 3(2) (majority-of-copies amplification with $L = max(3, ceil(log_2 S))$), a depth-$h$ size-$S = 2^(m^(o(1)))$ circuit $C in AC^0_h compose MOD_q^S (p(x) + a dot y)$ is approximated with error $<= 2^(-ell)$ by integer polynomials $P$ of degree $w = O(ell (8 L^2)^h)$ satisfying $varpi^kappa P in Lambda_omega$ with $kappa = kappa_("factor") dot m$, where $kappa_("factor") = (k varphi(q) + 1) w$.

In Proposition 1 over $(RR', varpi)$ (with $a = v_varpi (2) = 0$), Lemma 11(2) gives $delta(alpha) = (m + 1)(a(alpha) - b(alpha))$. By Lemma 11(3), the surviving Jordan-block condition $abs(delta(alpha)) >= 2 kappa + 2 = 2 kappa_("factor") m + 2$ holds whenever $abs(a(alpha) - b(alpha)) >= 2 kappa_("factor") + 2$, cancelling the factor of $m$ *exactly*. Partitioning the $m$ pairs into $B = floor(m \/ s)$ parts of size $s = C_0 (kappa_("factor") + 1)^2 = O(((k varphi(q) + 1) w)^2)$ (independent of $m$) ensures $rho_0 <= 1\/2$ on each part. Applying Proposition 1 to $P$ and $1 - P$ and balancing $B = Omega(m \/ ((k varphi(q) + 1)^2 ell^2 (8 L^2)^(2h))) = Theta(ell)$ yields
$ abs(bb(E)_(x,y)[(-1)^(IP_(m,2)(x,y) xor C(x,y))]) <= 2^(-(m \/ (k varphi(q) + 1)^2)^(1\/3 - o(1))), $
and the discriminator lemma rules out $MAJ compose AC^0_h compose MOD_q^S (p(x) + a dot y)$ circuits of total size $2^(m^(o(1)))$. $qed$

= Structural Barriers

We highlight four natural boundaries of the $p$-adic Fourier denominator framework:

1. *Composite moduli $m$ (at least two distinct prime factors):* When $m$ is composite with distinct prime factors, the cyclotomic polynomial satisfies $Phi_m (1) = 1$ \[10\], so $pi_m = 1 - zeta_m in bb(Z)[zeta_m]^times$ is a *unit*. Consequently, there is no prime ideal above $(1 - zeta_m)$ and no discrete valuation ring in which $1 - zeta_m^a$ lies in the maximal ideal for all $a$ while $m$ has finite positive valuation. Localizing at a prime above $p | m$ collapses the coprime factor of $m$ to units, preventing Fourier cancellation of mixed-residue gates.

2. *Mayer $p$-complexes ($partial^p = 0$):* Proving exponentially small correlation for a $MOD_p$ target (e.g. $IP_(m,p)$ against $MAJ compose AC^0 compose MOD_p^S$ for odd $p$) cannot directly replace the chain differential $partial^2 = 0$ by a Mayer $p$-complex $partial^p = 0$ (with $partial J = zeta_p J partial$). For $p >= 3$, the conjugation operator $G = 1 + partial \/ c$ no longer satisfies $G^(-1) = 1 - partial \/ c$; inverting $G$ requires the degree-$(p-1)$ truncated geometric series $sum_(r=0)^(p-1) (-partial \/ c)^r$, which mixes higher-order commutators of $L$ with $partial \/ c$ and destroys the linear isolation of $f - P$ in $c G (f - P) G^(-1) equiv J partial (mod t M)$.

3. *Unrestricted-weight $THR$ gates:* Replacing $MAJ$ (polynomial integer weights) by arbitrary-weight $THR$ breaks both the discriminator lemma (whose correlation requirement scales with weight sum) and the $pi$-adic lattice membership (an arbitrary-weight $THR$ gate has unbounded $pi$-adic Fourier denominator and $Omega(n)$ multilinear degree).

4. *The tight $m^(1\/3)$ correlation barrier:* In Theorems 3 and 4, balancing the Künneth block count $B = Theta(m \/ kappa^2)$ against the probabilistic polynomial error $2^(-ell)$ with linear-in-$ell$ degree $w = Omega(ell)$ yields $m \/ ell^2 = Theta(ell) <==> ell = Theta(m^(1\/3))$. Even for a single depth-$1$ $OR$ gate, error $2^(-ell)$ requires degree $w = Omega(ell)$ \[7, Theorem 15\], so breaking $m^(1\/3)$ requires bypassing the pointwise probabilistic polynomial bottleneck or replacing block-disjoint Künneth complexes with a global non-block differential.

= Formal Verification in Lean 4.36

Twenty-four elementary algebraic, determinantal, sign, abstract homotopy, cancellation, and arithmetic lemmas used in our proofs are formally verified in Lean 4.36 (with Mathlib) in `E:/sources/papersandlean/ac0-modq-padic/Ac0ModqPadic.lean` (`namespace Ac0ModqPadic`). The file compiles under `lake build --wfail` with *zero warnings*, *zero `sorry`*, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*Narrow formalization scope.* Formal coverage is *partial*: *zero of the four headline circuit theorems (Theorems 1–4) are formalized end-to-end*. Specifically, `Ac0ModqPadic.lean` verifies the local two-variable SNF/sign identities, determinants, abstract ring conjugation/homotopy statements, and three arithmetic checks listed in Table 2. In particular: `prime_power_valuation` proves the *totient formula* $varphi(p^k) = p^(k-1)(p-1)$ only (not the DVR valuation $v_pi (p) = varphi(q)$); `kunneth_comm_homotopy` *assumes* a contracting homotopy $sigma$ rather than constructing one; and `padding_error_budget` proves strict positivity ($epsilon < 1\/(2 q dot 4^(q-1)) ==> q dot 4^(q-1) epsilon < 1\/2$) only. The cyclotomic DVR construction, Fourier lattice membership, general-degree SNF, tensor rank bound, enlarged block modules $M$, differential $partial$, probabilistic polynomials, Håstad's switching lemma, Chernoff bounds, discriminator lemma, and all four headline circuit theorems remain paper proofs.

#block(breakable: false)[
#align(center)[
#set text(size: 8.6pt)
#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 2.6pt,
  [*Theorem in `Ac0ModqPadic`*], [*Paper role*], [*Exact verified statement (narrow scope)*],
  [`snf_ju1`, `snf_ju2`, `snf_ju3`, `snf_ju4`], [Lemma 4], [2-variable $j(x,y) = zeta^(x y)$ SNF action: $pi j u_1 = v_1$, $j u_2 = pi v_2$, $j u_3 = v_3$, $j u_4 = v_4$],
  [`snf_u_basis_repr`, `snf_u_basis_det`, `snf_u_basis_isUnit`], [Lemma 4], [$M_U dot B_("mono") = U$, $det(M_U) = zeta^(-1)$, and $"IsUnit"(det(M_U))$],
  [`snf_v_basis_repr`, `snf_v_basis_det`], [Lemma 4], [$M_V dot B_("mono") = V$ and $det(M_V) = 1$],
  [`odd_p_j_sign_eq`, `odd_p_j_sign_sq`, `odd_p_j_sign_action`], [Lemma 9], [$j_("sign") = 1 - 2 x y$, $j_("sign")^2 = 1$, and exact action on $(u_+, u_-, u_x, u_y)$],
  [`odd_p_basis_det`, `odd_p_basis_isUnit`], [Lemma 9], [$det(M_("odd")) = -2$ and $"IsUnit"(det(M_("odd")))$ whenever $"IsUnit"(2)$],
  [`kunneth_G_inv`, `kunneth_conj_f`, `kunneth_conj_p`], [Lemma 8], [Abstract ring identities for $G = 1 + d gamma$: $G^(-1) = 1 - d gamma$, $G f G^(-1)$, $G L G^(-1)$],
  [`kunneth_comm_homotopy`], [Lemma 8], [Assumes $d sigma + sigma d = 1$ and $d^2 = 0$; concludes $ker(d) = im(d)$],
  [`unbounded_gx_action`, `unbounded_gx_basis_det`], [Lemma 11], [2-variable weighted action with $varpi^(m+1)$ shift and $m$-independent $det = -2$],
  [`unbounded_gx_m_cancellation`], [Lemma 11], [Arithmetic: $delta >= 2 kappa_("factor") + 2 ==> (m+1) delta >= 2(kappa_("factor") m) + 2$],
  [`padding_error_budget`], [Thm. 1], [Strict positivity only: $epsilon < 1\/(2 q dot 4^(q-1)) ==> q dot 4^(q-1) epsilon < 1\/2$],
  [`offset_zeroing_p_vars`], [Thm. 2B], [Elementary arithmetic: $forall c in bb(Z)\/p bb(Z), exists k <= p-1, c + k = 0$],
  [`prime_power_valuation`], [Lemma 1], [Totient formula only: $varphi(p^k) = p^(k-1)(p-1)$ for prime $p$ and $k >= 1$],
)
#text(size: 9.2pt)[*Table 2.* Complete inventory of the 24 Lean 4.36 lemmas verified in `Ac0ModqPadic.lean` (partial formalization; zero of the four headline circuit theorems are formalized end-to-end).]
]
]

= References

#set text(size: 10pt)
#set par(hanging-indent: 1.8em, first-line-indent: 0em, spacing: 0.6em)

\[1\] A. A. Razborov. Lower bounds on the size of bounded depth circuits over a complete basis with logical addition. _Mathematical Notes of the Academy of Sciences of the USSR_, 41(4):333–338, 1987.

\[2\] R. Smolensky. Algebraic methods in the theory of lower bounds for Boolean circuit complexity. In _Proc. 19th Annual ACM Symposium on Theory of Computing (STOC)_, pp. 77–82, 1987.

\[3\] Anthropic Crypto-Notes. `000149-inner-product-not-in-ac0-parity`: Inner product is not in $AC^0 compose PARITY$ via $2$-adic Fourier denominators and Künneth conjugation. `anthropics/crypto-notes`, 22 December 2026.

\[4\] J. Håstad. Almost optimal lower bounds for small depth circuits. In _Proc. 18th Annual ACM Symposium on Theory of Computing (STOC)_, pp. 6–20, 1986.

\[5\] A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, and G. Turán. Threshold circuits of bounded depth. _Journal of Computer and System Sciences_, 46(2):129–154, 1993.

\[6\] S. Kopparty and S. Srinivasan. Certifying polynomials for $AC^0(oplus)$ circuits, with applications to lower bounds and pseudorandom generators. _Theory of Computing_, 14(1):1–24, 2018 (prelim. FSTTCS 2012).

\[7\] P. Harsha and S. Srinivasan. On polynomial approximations to $AC^0$. _Random Structures & Algorithms_, 54(2):289–303, 2019 (`arXiv:1604.08121`).

\[8\] L. G. Valiant and V. V. Vazirani. NP is as easy as detecting unique solutions. _Theoretical Computer Science_, 47:85–93, 1986.

\[9\] J. Tarui. Probabilistic polynomials, $AC^0$ functions and the polynomial-time hierarchy. _Theoretical Computer Science_, 113(1):167–183, 1993.

\[10\] L. C. Washington. _Introduction to Cyclotomic Fields_, 2nd ed., Graduate Texts in Mathematics 83, Springer, 1997.

\[11\] A. Chattopadhyay et al. Correlation bounds and probabilistic polynomials for $AC^0[q]$. `arXiv:2609.28839v2`, 2026.
