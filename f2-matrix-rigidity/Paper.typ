#let author = "Daniel Berlin"
#let title = "Explicit 𝔽₂-Matrix Rigidity in AC⁰₂[3] ⊆ TC⁰ ⊆ NC¹ ⊆ P and Exponential Lower Bounds for AC⁰[2] and Composite-Modulus Threshold Circuits"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.0in, y: 0.9in), numbering: "1")
#set text(size: 10.8pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let AC = math.sans("AC")
#let ACC = math.sans("ACC")
#let TC = math.sans("TC")
#let NC = math.sans("NC")
#let Pclass = math.sans("P")
#let PH = math.sans("PH")
#let THR = math.sans("THR")
#let SYM = math.sans("SYM")
#let MOD = math.sans("MOD")
#let PTF = math.sans("PTF")
#let MAJ = math.sans("MAJ")
#let AND = math.sans("AND")
#let OR = math.sans("OR")
#let XOR = math.sans("XOR")
#let NOT = math.sans("NOT")
#let IP = math.op("IP")
#let rank = math.op("rank")
#let err = math.op("err")
#let charop = math.op("char")
#let poly = math.op("poly")
#let polylog = math.op("polylog")
#let Swap = math.op("Swap")
#let Bern = math.op("Bern")
#let cc = math.upright("cc")
#let F2 = $bb(F)_2$
#let F3 = $bb(F)_3$
#let F4 = $bb(F)_4$
#let Fp = $bb(F)_p$
#let Z3 = $bb(Z)_3$
#let FF = $bb(F)$
#let CC = $bb(C)$
#let RR = $bb(R)$
#let ZZ = $bb(Z)$
#let QQ = $bb(Q)$
#let calA = $cal(A)$
#let calD = $cal(D)$
#let calF = $cal(F)$
#let calR = $cal(R)$

#align(center)[
  #text(size: 15.5pt, weight: "bold", hyphenate: false)[
    Explicit $F2$-Matrix Rigidity in $AC^0_2[3] subset.eq TC^0 subset.eq NC^1 subset.eq Pclass$ \
    and Exponential Lower Bounds for $AC^0[2] compose (THR union MOD_m union SYM)$ \
    and Composite-Modulus Threshold Circuits
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.4em)

*Abstract.* Recent breakthroughs in arithmetic tensor geometry (`000146` \[1\]) established sub-exponential matrix rigidity of the Walsh–Hadamard matrix $H_n$ over fields of characteristic $!= 2$, Williams (December 13, 2026, `Fourier-matrix-rigidity` \[2\], Theorem 7 and §8 (15)) deduced Boolean rigidity and exponential lower bounds for $AC^0[p] compose (THR union SYM)$ with strong bottom gates for every odd prime $p$, and Cao–Qi–Wang (`arXiv:2612.21418` \[3\], §3 Theorem 3.1) generalized base character-table rigidity to every finite abelian group whose order is invertible in the field—including the ternary Fourier matrix $F_n^((3))$ over $F4$ (rank $> 2^(sqrt(n log_2 3))$ at error $1\/512$, covering all $charop(FF) != 3$). However, transferring characteristic-$2$ character-table rigidity to *explicit Boolean $F2$-matrices* (both at constant error and at full $(1\/2 - alpha)$-error), and proving exponential lower bounds for $AC^0[2]$ and *composite-modulus* circuits augmented with unrestricted arbitrary-real-weight threshold gates, remained open.

We resolve these problems via five main contributions:

1. *Explicit Boolean $F2$-matrix rigidity in $AC^0_2[3] subset.eq TC^0 subset.eq NC^1 subset.eq Pclass$ and all-fields simultaneous rigidity (Theorem 1 & Corollary 1.1).* Using Cao–Qi–Wang \[3\] Theorem 3.1 directly as our primary base rigidity theorem for $F_n^((3))$ over $F4$, for $M_n(x, y) = bold(1)[⟨x, y⟩ ≢ 0 mod 3] in {0, 1}^(3^n times 3^n)$ (uniform depth-$2$ $AC^0_2[3]$), a *zero-density-loss 2-shift trace transfer* ($omega^s = omega^2 M(s) + M(s+1)$ and $omega^s = omega M(s) + M(s+2)$ over $F4$) proves $calR_(M_n)^(F2)(r) >= frac(N - 1, 2 N) calR_(F_n^((3)))^(F4)(4 r)$ ($N = 3^n$), yielding $calR_(M_n)^(F2)(frac(1, 4) 2^(sqrt(n log_2 3))) > N^2 \/ 2048$; an *exact 3-block disjoint transfer* on $M_(n+1)$ independently gives $calR_(M_(n+1))^(F2)(r) >= calR_(F_n^((3)))^(F4)(3 r)$. Zero-padding to $N = 2^m$ gives binary $2^m times 2^m$ $F2$-rigidity in uniform $TC^0$, and the comparable-dimension block-diagonal matrix $H_m^("bool") plus.o tilde(M)_m in TC^0$ is simultaneously rigid over *every* field (characteristic $0$ and every prime $p >= 2$).

2. *Alternative derivation from `000146` and characteristic-$2$ amplification (Remark/Theorem 2 & Theorem 2b).* For completeness (independently of Theorem 1's direct use of Cao–Qi–Wang \[3\] Theorem 3.1), we give an alternative derivation of base $F_n^((3))$ rigidity from the `000146` network inequality `thm:short` by constructing a $sqrt(3)$-free ternary unitary swap certificate $Phi^((3))$ and lifting via a degree-$40$ CRT polynomial $q in ZZ[1\/3][u]$ in the free $ZZ[1\/3]$-module $calA = ZZ[1\/3, omega][theta_0]$ ($2^(7 N) calA inter ZZ = 128^N ZZ$), and amplify to $1\/2 + alpha$ agreement via the characteristic-$2$ majority polynomial $P_3(z_1, z_2, z_3) = (z_1 z_2 + z_2 z_3 + z_3 z_1)^2$.

3. *Exponential lower bounds for $AC^0_h[2] compose (THR union MOD_m union SYM)$ with arbitrary real weights (Theorem 3 & Corollaries 3.1–3.2).* We prove the *1-Bucket Staircase Approximation Lemma*: any arbitrary-real-weight linear threshold matrix $bold(1)[A(x) + B(y) >= theta]$ on $Q times Q$ is approximated to error $<= 1\/K + 1\/Q$ by a Boolean matrix of rank $<= K$ over *every* field (including $F2$). Combining with Razborov–Smolensky over $F2$ and Theorem 1 gives $s >= 2^(Omega(n^(1\/(2 h + 2))))$ for $AC^0_h[2] compose (THR union MOD_m union SYM)$, separates $MOD_3 Pclass^cc subset.not AC^0[2]text("-")PH^cc$, and yields $2^(Omega(n^((1\/2 - alpha)\/(h+1))))$ lower bounds for $AC^0_h[2] compose PTF_2^("cross-rank" <= n^alpha)$ ($alpha < 1\/2$).

4. *Full $(1\/2 - alpha)$-error explicit Boolean $F2$-rigidity in $AC^0[6] subset.eq TC^0 subset.eq NC^1$ (Theorem 4).* Combining an Impagliazzo Hardcore Lemma for low-$F2$-rank matrices (via von Neumann minimax and multilinear majority rank bounds) with a Yao XOR Lemma proves that $B_(k, m)(x, y) := xor.big_(j=1)^k M_m(x^((j)), y^((j))) in AC^0[6]$ cannot be $(1\/2 + alpha)$-approximated by any matrix of $F2$-rank $< 2^(Omega(alpha^2 sqrt(m)))$ (for $k >= ln(1\/alpha)\/delta'$).

5. *Exponential $2^(Omega_m(sqrt(n)))$ lower bounds for composite-modulus threshold circuits (Theorem 5).* Using the near-balanced simultaneous-rigidity function $F^*((x_1, x_2), (y_1, y_2)) := IP_n(x_1, y_1) xor B_(k, n)(x_2, y_2) in AC^0[6]$, we establish: (a) extending Tomar's exact 44-eliminable-set classification of $ZZ\/6 ZZ$ (v7 \[13\], Remark 3.4, Theorem 7.1, Corollary 7.2) to *constant-error (99% agreement)*, *unrestricted arbitrary-real-weight bottom $THR$ gates*, and *exact same-target $O_k(n^(2 k))$ polynomial upper bounds* on $F^*$ for all 18 XOR-containing sets (Orbits 2c and 3c), an exact 44/62 vs. 18/62 CRT dichotomy on $F^*$ for $MOD_6^((A)) compose (THR union MOD_(m') union SYM)$ (including Orbit 3b via a 3-way disjoint-error bound achieving $>= 2\/3$ agreement); and (b) $s >= 2^(Omega_m(sqrt(n)))$ for depth-$3$ $AND compose MOD_m^((a_i)) compose (THR union MOD_(m') union SYM)$ (and dual $OR compose MOD_m^((!= a_i)) compose dots$) for *every* constant composite modulus $m = product_(q=1)^ell p_q^(e_q) >= 2$, via CRT, Lucas's theorem, an $ell$-way $AND$-pigeonhole bound, and Razborov–Smolensky over $bb(F)_(p_q)$.

We provide *partial* machine-checked Lean 4.36 coverage (`F2Rigidity.lean`, 19 verified theorems, zero `sorry`, zero warnings) verifying the core algebraic and combinatorial pillars (3-block and 2-shift identities, char-$2$ majority and Frobenius rank, unitary swap, 1-bucket staircase, CRT divisibility, $ell$-way $AND$-pigeonhole, Orbit 3b disjoint error); external/analytic theorems (`000146`, Cao–Qi–Wang, Razborov–Smolensky, minimax/Hoeffding) are proved on paper rather than end-to-end in Lean.

= Introduction and main results

Matrix rigidity, introduced by Valiant \[4\] in 1977, asks for an explicit $N times N$ matrix $M$ over a field $FF$ such that every matrix $L$ of $FF$-rank at most $r$ differs from $M$ in at least $s$ entries; we write $calR_M^FF (r)$ for this minimum Hamming distance. While classical structured matrices such as the Walsh–Hadamard matrix $H_n$ and the DFT are not Valiant-rigid in the super-linear-error regime $r = N^(1-epsilon), s = N^(1+epsilon)$ \[5, 6\], in the *constant-fraction error* regime $s = Omega(N^2)$ and sub-exponential rank $r = 2^(Omega(sqrt(log N)))$, a recent breakthrough in arithmetic tensor geometry (`000146` \[1\]) established rigidity of $H_n$ over every field of characteristic $!= 2$. Building on this, Williams (December 13, 2026, `Fourier-matrix-rigidity` \[2\], Theorem 7 and §8 (15)) established Boolean rigidity of $H_n^("bool")$ over $charop(FF) != 2$ and exponential lower bounds for $AC^0[p] compose (THR union SYM)$ with strong bottom gates for every *odd* prime $p$. Subsequently, Cao, Qi, and Wang (`arXiv:2612.21418` \[3\], §3 Theorem 3.1) generalized base character-table rigidity to every finite abelian group $G$ whose order $|G|$ is invertible in the field $FF$ (provided $FF$ contains the relevant roots of unity)—in particular establishing rigidity of the ternary Fourier matrix $F_n^((3))(x, y) = omega^(⟨x, y⟩ mod 3)$ over $F4$ (and every field with $charop(FF) != 3$) with rank $> 2^(sqrt(n log_2 3))$ at error fraction $1\/512$.

To unlock *explicit Boolean $F2$-matrix rigidity* (both at constant error and at full $(1\/2 - alpha)$-error) and exponential lower bounds for $AC^0[2]$ and *composite-modulus* circuits augmented with unrestricted real-weight threshold gates, three technical bridges are required:
1. Transferring $F4$-rigidity of the non-Boolean ternary character table $F_n^((3))$ to an *explicit Boolean $0$-$1$ matrix* $M_n in AC^0_2[3]$ over $F2$ without losing constant error density, and amplifying Boolean $F2$-rigidity to $(1\/2 - alpha)$ error via a hardcore + XOR lemma in $AC^0[6]$;
2. Approximating *arbitrary-real-weight* linear threshold gates ($THR$)—with zero weight or margin restriction—by low-rank Boolean matrices simultaneously over *every* field; and
3. Breaking composite-modulus barriers ($MOD_6^((A))$ and $AND compose MOD_m^((a_i))$) via CRT, Lucas's theorem, an $ell$-way $AND$-pigeonhole lemma, and simultaneous $(1\/2 + alpha)$-rigidity over $F2$ and every odd prime field $Fp$.

== Main theorems

Let $Q = 3^n$, $n' = n log_2 3$, and let $omega$ be a primitive cube root of unity ($omega^2 + omega + 1 = 0$). Define $F_n^((3))(x, y) := omega^(⟨x, y⟩ mod 3)$ and the explicit Boolean $Q times Q$ matrix
$ M_n(x, y) := bold(1)[⟨x, y⟩ ≢ 0 mod 3] in {0, 1}, quad x, y in Z3^n. $
Given binary encodings of $x, y in Z3^n$ (two bits per trit), each coordinate product $x_i y_i mod 3$ is a constant-size function of four bits, and testing $sum_i x_i y_i ≢ 0 mod 3$ is a single $MOD_3$ gate. Hence $M_n in AC^0_2[3] subset.eq TC^0 subset.eq NC^1 subset.eq Pclass$.

*Remark (Density of ones in $M_n$ vs. balanced XOR amplification).* Since $M_n$ takes the value $1$ on a $frac(2, 3)(1 - 3^(-n)) approx 2\/3$ fraction of entries, the rank-$1$ all-ones matrix $J$ already agrees with $M_n$ on $approx 2\/3$ of entries. Thus constant-error rigidity of $M_n$ (Theorem 1) operates at error $delta < 1\/3$, whereas full $(1\/2 - alpha)$-error Boolean $F2$-rigidity is achieved by XOR-amplifying $M_n$ in Theorem 4 ($B_(k, m) in AC^0[6]$), and $1\/2 + alpha$ Fourier-phase amplification on $F_n^((3))$ is given in Theorem 2b.

*Theorem 1 (Explicit Boolean $F2$-matrix rigidity in $AC^0_2[3]$).* _Let $N = 3^n$. The Boolean matrix $M_n in AC^0_2[3] subset.eq TC^0 subset.eq NC^1 subset.eq Pclass$ satisfies:_
1. _(Zero-density-loss 2-shift trace transfer)_ _For every $n >= 1$ and $r >= 1$,_
   $ calR_(M_n)^(F2)(r) >= frac(N - 1, 2 N) dot calR_(F_n^((3)))^(F4)(4 r) >= frac(1, 4) calR_(F_n^((3)))^(F4)(4 r). $
   _Plugging in Cao–Qi–Wang \[3\] Theorem 3.1 ($calR_(F_n^((3)))^(F4)(2^(sqrt(n log_2 3))) > N^2 \/ 512$) yields, for all sufficiently large $n$,_
   $ calR_(M_n)^(F2)(frac(1, 4) 2^(sqrt(n log_2 3))) > delta_1 dot N^2, quad delta_1 := frac(1, 1024) dot frac(N - 1, N) >= frac(1, 2048). $
2. _(Exact 3-block disjoint transfer on $M_(n+1)$)_ _For every $n >= 1$ and $r >= 1$, $calR_(M_(n+1))^(F2)(r) >= calR_(F_n^((3)))^(F4)(3 r)$. Instantiating directly with Cao–Qi–Wang \[3\] Theorem 3.1 yields $calR_(M_(n+1))^(F2)(frac(1, 3) 2^(sqrt(n log_2 3))) > N^2 \/ 512 = (3^(n+1))^2 \/ 4608$ (and instantiating with the alternative `000146` derivation in Remark/Theorem 2 gives rank $> frac(1, 3)(2^(sqrt(n log_2 3)\/120) - 1)$ at error fraction $delta_2 = 2^(-256)\/27$ for $n >= 2600$)._

*Corollary 1.1 (Binary $2^m times 2^m$ padding & comparable-dimension all-fields rigidity in uniform $TC^0$).* _There exists an explicit constant $c > 0$ such that:_
1. _Zero-padding $M_n$ into $N = 2^m$ ($3^n <= N < 3^(n+1)$) yields an explicit Boolean matrix family $tilde(M)_m in {0, 1}^(2^m times 2^m)$ in uniform $TC^0 subset.eq NC^1 subset.eq Pclass$ with $calR_(tilde(M)_m)^(F2)(2^(c sqrt(log_2 N))) = Omega(N^2)$._
2. _Let $H_m^("bool")(x, y) = bold(1)[⟨x, y⟩ equiv 1 mod 2] in {0, 1}^(N times N)$ ($N = 2^m$). The $2 N times 2 N$ block-diagonal Boolean matrix $H_m^("bool") plus.o tilde(M)_m in TC^0$ has both blocks at constant non-vanishing density ($1\/4$ and $> 1\/36$) and is simultaneously rigid—requiring rank $2^(Omega(sqrt(log_2 N)))$ at constant Hamming error—over *every* field $FF$ (characteristic $0$ and every prime $p >= 2$)._

*Theorem 2 (Alternative characteristic-$2$ derivation of $F_n^((3))$ rigidity from `000146`).* _While Theorem 1 relies directly on Cao–Qi–Wang \[3\] §3 Theorem 3.1 (which is stronger and covers all $charop(FF) != 3$), combining the binary tensor-network inequality `thm:short` (and `thm:poly` / `lem:transfer`) of `000146` \[1\] with our $sqrt(3)$-free ternary unitary swap certificate $Phi^((3))$ and CRT lifting in the free $ZZ[1\/3]$-module $calA = ZZ[1\/3, omega][theta_0]$ independently yields: for $n >= 2600$ ($n' = n log_2 3 > 4120$), $Q = 3^n$, $epsilon_0 := 2^(-256)\/3$, and every field $FF supset.eq F4$ of characteristic $2$, every $L in FF^(Q times Q)$ disagreeing with $F_n^((3))$ on $<= epsilon_0$ of entries has $rank_FF (L) >= 2^(sqrt(n log_2 3)\/120) - 1$._

*Theorem 2b (Characteristic-$2$ amplification to $1\/2 + alpha$ agreement).* _Let $Q = 3^n$ and $FF supset.eq F4$ have $charop(FF) = 2$. For every $alpha in (0, 1\/2)$, any $L in FF^(Q times Q)$ agreeing with $F_n^((3))$ on $>= 1\/2 + alpha$ of entries satisfies $rank_FF (L) >= 2^(Omega(alpha^(log_(3\/2) 2) sqrt(n)))$._

*Theorem 3 (Exponential lower bounds for $AC^0_h[2] compose (THR union MOD_m union SYM)$).* _Fix any constant integer $h >= 1$ and let $delta := delta_1 >= 1\/2048$. Let $C$ be any depth-$h$ $AC^0_h[2]$ circuit of size $s$ over at most $s$ bottom gates, each an arbitrary-real-weight $THR$ gate, a $SYM$ gate of fan-in $<= s$, or a $MOD_m$ gate of fan-in $<= s$ (or arbitrary integer weights when $m <= s$). If $C$ computes $M_n$ on $>= 1 - delta\/4$ of inputs, then $s >= 2^(Omega(n^(1\/(2 h + 2))))$._

*Corollary 3.1 ($MOD_3 Pclass^cc subset.not AC^0[2]text("-")PH^cc$).* _Any depth-$h$ $AC^0[2]$ circuit of size $s$ over arbitrary combinatorial rectangles computing $M_n$ on $1 - delta\/4$ of inputs requires $s >= 2^(Omega(n^(1\/(2 h + 2))))$. Since $M_n$ lies in the counting nondeterministic communication class $MOD_3 Pclass^cc$ (distinct from deterministic $Pclass^cc$), $MOD_3 Pclass^cc subset.not AC^0[2]text("-")PH^cc$._

*Corollary 3.2 (Polynomial-cross-rank $AC^0_h[2] compose PTF_2$).* _For every constant $h >= 1$ and $alpha in [0, 1\/2)$, any depth-$h$ $AC^0_h[2]$ circuit of size $s$ over arbitrary-real-weight bottom $PTF_2$ gates of cross-rank $<= n^alpha$ computing $M_n$ on $1 - delta\/4$ of inputs requires $s >= 2^(Omega(n^((1\/2 - alpha)\/(h + 1))))$._

*Theorem 4 (Full $(1\/2 - alpha)$-error explicit Boolean $F2$-rigidity in $AC^0[6] subset.eq TC^0 subset.eq NC^1$).* _For integers $k, m >= 1$, define $B_(k, m) : (Z3^m)^k times (Z3^m)^k -> {0, 1}$ by_
$ B_(k, m)((x^((1)), dots, x^((k))), (y^((1)), dots, y^((k)))) := xor.big_(j=1)^k M_m(x^((j)), y^((j))) in AC^0[6] subset.eq TC^0 subset.eq NC^1. $
_Let $delta = delta_1 >= 1\/2048$ (Theorem 1) and $delta' = delta\/2$. For every $alpha in (0, 1\/4)$ and $k >= ceil(ln(1\/alpha) \/ delta')$, every matrix $L in F2^(3^(k m) times 3^(k m))$ agreeing with $B_(k, m)$ on at least a $1\/2 + alpha$ fraction of entries satisfies_
$ rank_(F2)(L) >= 2^(Omega(alpha^2 sqrt(m))). $
_In particular, for constant $alpha > 0$ and $k = Theta(1)$, $B_(k, m)$ has input length $n = Theta(m)$ and $(1\/2 - alpha)$-error $F2$-rigidity $2^(Omega(sqrt(n)))$._

*Theorem 5 (Exponential $2^(Omega_m(sqrt(n)))$ lower bounds for composite-modulus threshold circuits).* _Define the near-balanced explicit Boolean function_
$ F^*((x_1, x_2), (y_1, y_2)) := IP_n(x_1, y_1) xor B_(k, n)(x_2, y_2) in AC^0[6] subset.eq TC^0 subset.eq NC^1 $
_(with constant $k = Theta(1)$ chosen for Theorem 4 at $alpha = 1\/(100 m)$, so $Pr[F^* = 0] = 1\/2 plus.minus 2^(-(n+1))$). In both parts below, consider circuits of size $s$ whose bottom gates are arbitrary-real-weight $THR$ gates, $SYM$ gates of fan-in $<= s$, or $MOD_(m')$ gates of unweighted fan-in $<= s$ (or arbitrary integer weights when $m' <= s$). Then:_
1. _(Exact 44/62 vs. 18/62 CRT dichotomy on $F^*$ for $MOD_6^((A)) compose (THR union MOD_(m') union SYM)$)_ _Among the $62$ non-trivial accepting sets $A subset.eq ZZ\/6 ZZ$, for all *44 XOR-free* accepting sets $A$ (including $MOD_6^((0))$, $MOD_6^((!= 0))$, and Orbit 3b such as ${0, 3, 4}$), any $MOD_6^((A)) compose (THR union MOD_(m') union SYM)$ circuit computing $F^*$ (even on $1 - 1\/100$ of inputs) requires size $s >= 2^(Omega(sqrt(n)))$. Conversely, for all *18 XOR-containing* accepting sets (both Orbit 2c and Orbit 3c), there is a $MOD_6^((A)) compose THR$ circuit of polynomial size $O_k(n^(2 k))$ computing the exact same target $F^*$ on every input._
2. _(Depth-$3$ $AND compose MOD_m^((a_i)) compose (THR union MOD_(m') union SYM)$ for EVERY composite $m >= 2$)_ _Fix any constant integer $m = product_(q=1)^ell p_q^(e_q) >= 2$. Any depth-$3$ $AND compose MOD_m^((a_i)) compose (THR union MOD_(m') union SYM)$ circuit (or dual $OR compose MOD_m^((!= a_i)) compose (THR union MOD_(m') union SYM)$ circuit) computing $F^*$ (even on $1 - 1\/(10 ell)$ of inputs) requires size_
   $ s >= 2^(Omega_m(sqrt(n))). $

*Remark (Prior art and sharp scope of Theorem 5(a)).* Tomar (v7 \[13\], Remark 3.4, Theorem 7.1, and Corollary 7.2) already identified and handled the 44 eliminable accepting sets of $ZZ\/6 ZZ$ for *exact* computation. Our contribution in Theorem 5(a) extends this classification along three axes simultaneously: (i) *constant-error (99% agreement)* lower bounds rather than exact computation; (ii) *unrestricted arbitrary-real-weight bottom $THR$ gates* (alongside $MOD_(m') union SYM$); and (iii) *exact same-target $O_k(n^(2 k))$ polynomial-size upper bounds* for all 18 XOR-containing sets (Orbits 2c and 3c) on the *same* explicit target function $F^*$.

#align(center)[
#table(
  columns: (auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Result*], [*Function / Class*], [*Target Model / Field*], [*Bound*],
  [`000146` \[1\], Williams \[2\] (Thm. 7, §8 (15))], [$H_n$, $H_n^("bool")$], [$charop(FF) != 2$; $AC^0[p] compose (THR union SYM)$ ($p$ odd)], [$r >= 2^(Omega(sqrt(n)))$; $s >= 2^(Omega(n^(1\/(2h+2))))$],
  [Cao–Qi–Wang \[3\] Thm. 3.1], [Abelian char. tables (incl. $F_n^((3))$)], [$|G|$ invertible in $FF$ (incl. $F4$)], [$r > 2^(sqrt(n log_2 3))$ at err $1\/512$],
  [*Theorem 1 & Cor. 1.1*], [*$M_n in AC^0_2[3]$; $H_m^("bool") plus.o tilde(M)_m in TC^0$*], [*Boolean $F2$-rigidity; ALL fields simultaneously*], [*$calR^(F2)(frac(1, 4) 2^(sqrt(n log_2 3))) > N^2\/2048$*],
  [*Remark/Thm. 2 & Thm. 2b*], [$F_n^((3))$ ($3^n times 3^n$)], [Alt. `000146` + $Phi^((3))$ ($charop = 2$); $1\/2 + alpha$ amp.], [$r >= 2^(Omega(alpha^(log_(3\/2) 2) sqrt(n)))$],
  [*Theorem 3 & Cors. 3.1–3.2*], [*$M_n in AC^0_2[3] inter MOD_3 Pclass^cc$*], [*$AC^0_h[2] compose (THR union MOD_m union SYM)$; $PTF_2$*], [*$2^(Omega(n^(1\/(2h+2))))$; $2^(Omega(n^((1\/2-alpha)\/(h+1))))$*],
  [*Theorem 4*], [*$B_(k, m) in AC^0[6] subset.eq TC^0$*], [*Full $(1\/2 - alpha)$-error Boolean $F2$-rigidity*], [*$rank_(F2)(L) >= 2^(Omega(alpha^2 sqrt(m)))$*],
  [*Theorem 5*], [*$F^* = IP_n xor B_(k, n) in AC^0[6]$*], [*44/62 $MOD_6^((A))$ (99%, arb. $THR$, same $F^*$); $AND compose MOD_m^((a_i)) compose THR$*], [*$s >= 2^(Omega_m(sqrt(n)))$ (exact dichotomy)*],
)
]

= Proof of Theorem 1 and Corollary 1.1: Explicit Boolean $F2$-rigidity in $AC^0_2[3]$

== Part 1: Zero-density-loss 2-shift trace transfer ($M_n -> F_n^((3))$)

Let $M(s) := bold(1)[s ≢ 0 mod 3]$ for $s in Z3$. Over $F4$ ($charop(F4) = 2$, $1 + omega + omega^2 = 0$), we have the exact $2 times 2$ trace inverse identities (`f4_two_shift_trace_identity`):
$ omega^2 M(s) + M(s + 1) = omega^s, quad omega M(s) + M(s + 2) = omega^s, quad forall s in Z3. $
Let $N = 3^n$, and suppose $L in F2^(Z3^n times Z3^n)$ has $rank_(F2)(L) <= r$ and disagrees with $M_n$ on $E$ entries. Fix any nonzero $b in Z3^n without {0}$ and any $a in Z3^n$ with $⟨a, b⟩ = 1$. Viewing $L$ over $F4 supset.eq F2$, define $hat(F)_(b, a) in F4^(Z3^n times Z3^n)$ by:
1. For $⟨x, b⟩ = 1$: $hat(F)_(b, a)(x, y) := omega^2 L(x, y) + L(x, y + b)$;
2. For $⟨x, b⟩ = 2$: $hat(F)_(b, a)(x, y) := omega L(x, y) + L(x, y + b)$;
3. For $⟨x, b⟩ = 0$ (so $⟨x + a, b⟩ = 1$): $hat(F)_(b, a)(x, y) := omega^(-⟨a, y⟩) (omega^2 L(x + a, y) + L(x + a, y + b))$.

When $L = M_n$, the trace inverse identities give $hat(F)_(b, a)(x, y) = omega^(⟨x, y⟩) = F_n^((3))(x, y)$ for all $x, y in Z3^n$. Writing diagonal row-selectors $D_1(x) = omega^2 bold(1)[⟨x, b⟩ = 1] + omega bold(1)[⟨x, b⟩ = 2]$, $D_2(x) = bold(1)[⟨x, b⟩ != 0]$, $D_0(x) = bold(1)[⟨x, b⟩ = 0]$, diagonal column scaling $C_a(y) = omega^(-⟨a, y⟩)$, and shift permutations $S_a$ ($x mapsto x + a$) and $T_b$ ($y mapsto y + b$), we have
$ hat(F)_(b, a) = D_1 L + D_2 L T_b + omega^2 D_0 S_a L C_a + D_0 S_a L T_b C_a, $
so $rank_(F4)(hat(F)_(b, a)) <= 4 r$.

For every fixed $(b, a)$, each entry $(x', y')$ of $L$ is queried at most $4$ times, giving $err(hat(F)_(b, a), F_n^((3))) <= 4 E$. Averaging over uniform random $b in Z3^n without {0}$ and uniform $a$ with $⟨a, b⟩ = 1$: any error entry $(0, y')$ is queried $0$ times, while any error entry $(x', y')$ with $x' != 0$ has $⟨x', b⟩ != 0$ with probability $frac(2 N \/ 3, N - 1)$ (2 queries) and $⟨x', b⟩ = 1$ with probability $frac(N \/ 3, N - 1)$ (2 queries), yielding expected query count $2 dot (frac(2 N \/ 3, N - 1) + frac(N \/ 3, N - 1)) = frac(2 N, N - 1)$. By linearity of expectation, some deterministic $(b, a)$ satisfies $err(hat(F)_(b, a), F_n^((3))) <= frac(2 N, N - 1) E$, proving
$ calR_(M_n)^(F2)(r) >= frac(N - 1, 2 N) calR_(F_n^((3)))^(F4)(4 r). $
Instantiating with Cao–Qi–Wang \[3\] Theorem 3.1 ($calR_(F_n^((3)))^(F4)(2^(sqrt(n log_2 3))) > N^2 \/ 512$) yields Part 1 of Theorem 1. $square$

== Part 2: Exact 3-block disjoint transfer on $M_(n+1)$ & Corollary 1.1

Writing $X = (x, a)$ and $Y = (y, b)$ in $Z3^(n+1)$, the three $3^n times 3^n$ blocks $B_0(x, y) = M_(n+1)((x, 0), (y, 0))$, $B_1(x, y) = M_(n+1)((x, 1), (y, 2))$, and $B_2(x, y) = M_(n+1)((x, 1), (y, 1))$ occupy pairwise disjoint subsets of $Z3^(n+1) times Z3^(n+1)$ and satisfy $B_0 + omega B_1 + omega^2 B_2 = F_n^((3))$ over $F4$ (`f4_three_block_reconstruction`, `three_block_disjoint_and_eval`). Applying this to any $L in F2^(3^(n+1) times 3^(n+1))$ gives $rank_(F4)(L_0 + omega L_1 + omega^2 L_2) <= 3 rank_(F2)(L)$ (`three_block_rank_transfer`) and $err(L_0 + omega L_1 + omega^2 L_2, F_n^((3))) <= err(L, M_(n+1))$ (`three_block_error_transfer`), proving Part 2 of Theorem 1.

_Proof of Corollary 1.1._ For $m$, choose $n$ with $3^n <= N := 2^m < 3^(n+1)$ and zero-pad $M_n$ into $N times N$ using base-$3$ conversion in uniform $TC^0$ \[7\]; $M_n$ occupies $>= 1\/9$ of entries of $tilde(M)_m$, preserving $calR_(tilde(M)_m)^(F2)(2^(c sqrt(log_2 N))) = Omega(N^2)$. Taking the $2 N times 2 N$ block-diagonal direct sum $H_m^("bool") plus.o tilde(M)_m in TC^0$ places $H_m^("bool")$ (rigid over all $charop(FF) != 2$ by \[1, 3\]) and $M_n$ (rigid over all $charop(FF) = 2$ by Theorem 1) at comparable dimension and constant non-vanishing densities ($1\/4$ and $> 1\/36$), yielding simultaneous all-fields rigidity in uniform $TC^0$. $square$

= Alternative derivation from `000146` (Remark / Theorem 2) and characteristic-$2$ amplification (Theorem 2b)

Theorem 1 depends *directly* on Cao–Qi–Wang \[3\], §3 Theorem 3.1, which supplies base character-table rigidity for $F_n^((3))$ over $F4$ (and every field with $charop(FF) != 3$) at error $1\/512$ and rank $> 2^(sqrt(n log_2 3))$. For completeness, we include here a self-contained alternative characteristic-$2$ derivation (Theorem 2) combining the `000146` \[1\] binary tensor-network inequality `thm:short` with our explicit ternary unitary swap certificate $Phi^((3))$, followed by characteristic-$2$ majority amplification (Theorem 2b).

*Remark on `000146` `thm:short` vs. the ternary swap certificate $Phi^((3))$ and the free module $calA$.* Note that `000146` Theorem `thm:short` is a *binary tensor-network inequality* (not a ternary certificate): for $m >= 4120$, rational $theta <= 1\/(5 ceil(m\/N))$, $N >= 1$, $Gamma = 2^(5 m)$, and $delta = 2^(-5 N)$, it yields an integer-coefficient polynomial $F_"bin"$ on $(CC^(2^m))^(times.o 2)$ such that $v := F_"bin"(Swap_(2^m)) in ZZ$ satisfies $1 <= |v| <= 64^N$, while `thm:poly` / `lem:transfer` control evaluations of $F_"bin"$ on low-rank binary networks. To apply this to $F_n^((3))$ ($Q = 3^n$, $n >= 2600$, $n' = n log_2 3 > 4120$, $m = floor(N n')$), we pull back $F_"bin"$ along a $0$-$1$ isometry $P : CC^(2^m) -> CC^(Q^N)$ to $F(X) := F_"bin"((P times.o P)^* X (P times.o P))$ and compose with our own $sqrt(3)$-free *ternary unitary swap certificate* $Phi^((3))$ (Step 2 below), obtaining $G^((3))(M) := F(Phi^((3))(M)^(times.o N)) in ZZ[1\/3, omega][M]$ with $G^((3))(chi^((3))) = v in ZZ$. Crucially, the lifting ring in Step 3 is restricted specifically to the *free $ZZ[1\/3]$-module* $calA = ZZ[1\/3, omega][theta_0]$ (for a monic integral lift $theta_0$ of a generator of $bb(F)_(2^e)\/F4$)—strictly ruling out rings such as $calA = CC$ where $2$ is invertible—so that $2^(7 N) calA inter ZZ = 128^N ZZ$.

_Proof of Theorem 2._
1. *Isometry pullback:* For $n >= 2600$, $n' = n log_2 3 > 2600 dot (84\/53) > 4120$ (`param_n_log2_3_gt_4120`). Set $m = floor(N n')$ ($2^m <= Q^N < 2^(m+1)$) and let $P : CC^(2^m) -> CC^(Q^N)$ be a $0$-$1$ isometry from any injection ${0, 1}^m arrow.r.hook (Z3^n)^N$; then $(P times.o P)^* Swap_Q^(times.o N) (P times.o P) = Swap_(2^m)$. Invoking `000146` `thm:short` with rational $theta = 1\/(5 ceil(n'))$, $Gamma = 2^(5 n' N)$, $delta = 2^(-5 N)$ gives $v = F(Swap_Q^(times.o N)) in ZZ$ with $1 <= |v| <= 64^N$.
2. *$sqrt(3)$-free ternary unitary swap certificate $Phi^((3))$:* With $K_(x, y) = 3^(-n\/2) omega^(⟨x, y⟩)$, $K_1 = K times.o I_Q$, $K_2 = I_Q times.o K$, $P_1 |x, y⟩ = |-x, y⟩$, define $Phi^((3))(M) := P_1 (K_2^* D_M K_2)(K_1 D_M K_1^*)(K_2^* D_M K_2)$. By ternary character orthogonality (`ternary_character_sum`), $Phi^((3))(chi^((3))) |x, y⟩ = |y, x⟩$, so $Phi^((3))(chi^((3))) = Swap_Q$ (`unitary_swap_identity`). The six factors of $3^(-n\/2)$ give $(3^(-n\/2))^6 = 3^(-3 n) in ZZ[1\/3]$ (`swap_circuit_no_sqrt3`), so $G^((3))(M) = F(Phi^((3))(M)^(times.o N)) in ZZ[1\/3, omega][M]$ has zero $sqrt(3)$ factors.
3. *Lifting in the free $ZZ[1\/3]$-module $calA$ and degree-$40$ CRT polynomial:* Given $L = U V$ over any characteristic-$2$ field $FF supset.eq F4$ of rank $r <= 2^(sqrt(n')\/120) - 1$ and error $<= epsilon_0$, reducing the finitely generated $F4$-subalgebra of $FF$ spanned by the entries of $U, V$ modulo a maximal ideal yields a rank-$<= r$ approximation over a finite field $bb(F)_(2^e) supset.eq F4$ with no greater error against $F_n^((3))$ (whose entries lie in $F4$). Lift $U, V$ to the free $ZZ[1\/3]$-module $calA = ZZ[1\/3, omega][theta_0]$ ($calA\/2 calA tilde.equiv bb(F)_(2^e)$, $2^(7 N) calA inter ZZ = 128^N ZZ$) and apply $q(u) := u sum_(j=0)^13 (-1)^j binom(-1\/3, j)(1 - u^3)^j in ZZ[1\/3][u]$ ($deg(q) = 40$, $q(u) equiv zeta mod (u - zeta)^14$ for $zeta in {1, omega, omega^2}$). Then $tilde(M) := q(tilde(L)) in calA^(Q times Q)$ agrees with $F_n^((3))$ mod $2^14 calA$ on $>= 1 - epsilon_0$ of entries and has $rank(tilde(M)) <= binom(r + 40, 40) <= (r + 1)^40 <= (2^(sqrt(n')\/120))^40 = 2^(sqrt(n')\/3)$ (`param_rank_power_40`).
4. *Contradiction:* Applying `000146` `thm:poly` / `lem:transfer` to the composed polynomial $G^((3))(tilde(M)) in calA$ gives $v = G^((3))(chi^((3))) in 2^(7 N) calA inter ZZ = 128^N ZZ$, i.e., $128^N divides v$ in $ZZ$, contradicting $1 <= |v| <= 64^N$ (`crt_divisibility_contradiction`). $square$

_Proof of Theorem 2b._ Let $P_3(z_1, z_2, z_3) := (z_1 z_2 + z_2 z_3 + z_3 z_1)^2$. In any `CharP R 2` ring, $b^3 = 1 arrow.r.double P_3(b, b, z) = P_3(b, z, b) = P_3(z, b, b) = b$ (`char2_majority_P3`), and over any characteristic-$2$ field, Frobenius squaring satisfies $rank(A^(compose 2)) <= rank(A)$ (`char2_frobenius_rank_le`), whence $rank(P_3(L_1, L_2, L_3)) <= 3 r^2$ (`hadamard_rank_le`, `char2_P3_matrix_rank_le`). Applying a depth-$t$ ternary tree of $P_3$ gates to $3^t$ independent random diagonal-scaled shifts $L^((a, b))(x, y) = omega^(-⟨x, b⟩ - ⟨a, y⟩ - ⟨a, b⟩) L(x + a, y + b)$ reduces error $1\/2 - alpha$ to $<= 1\/512$ in $t = log_(3\/2)(1\/alpha) + O(1)$ rounds, yielding a deterministic matrix of rank $<= (3 r)^(2^t)$ ($2^t = O((1\/alpha)^(log_(3\/2) 2))$). Comparing with base $F_n^((3))$ rigidity yields $r >= 2^(Omega(alpha^(log_(3\/2) 2) sqrt(n)))$. $square$

= Proof of Theorem 3 and Corollaries 3.1–3.2

*Lemma 4.1 (1-Bucket Staircase Approximation Lemma).* _Let $Q, K >= 1$, $A, B : {0, dots, Q-1} -> RR$, and $theta in RR$. There exists a Boolean matrix $tilde(T) in {0, 1}^(Q times Q)$ such that: (1) $tilde(T)$ has $<= K$ distinct rows, hence $rank_FF (tilde(T)) <= K$ over *every* field $FF$ (`staircase_rank_le`); (2) in every column $y$, $tilde(T)(dot, y)$ disagrees with $T(x, y) := bold(1)[A(x) + B(y) >= theta]$ on $<= ceil(Q\/K)$ rows; and (3) total error is $<= Q ceil(Q\/K)$ (fraction $<= 1\/K + 1\/Q$) (`one_bucket_staircase_approx`)._

_Proof._ Sort rows by $A(pi(0)) <= dots <= A(pi(Q-1))$, set $s = ceil(Q\/K)$, assign row $x$ to bucket $b(x) = floor(pi^(-1)(x)\/s) in {0, dots, K-1}$ with representative $a_b = A(pi(min(b s, Q - 1)))$, and set $tilde(T)(x, y) = bold(1)[a_(b(x)) + B(y) >= theta]$. In any column $y$, an error occurs at $x$ iff $a_(b(x)) < theta - B(y) <= A(x)$. If two buckets $b_1 < b_2$ both erred, then $theta - B(y) <= A(x_1) <= a_(b_2) < theta - B(y)$ for some $x_1$ in bucket $b_1$, a contradiction. Thus at most one bucket errs per column. $square$

_Proof of Theorem 3._ Let $Q = 3^n$ and assume $s <= Q delta\/16$. Replace each bottom $THR$ gate by its Lemma 4.1 approximation with $K = ceil(16 s \/ delta)$ (error $<= delta\/(8 s)$, rank $<= K$); keep each bottom $SYM$ or $MOD_m$ gate exact (rank $<= s + 1$). Setting $R_0 = max(K, s + 1) = O(s)$, the modified circuit $C'$ disagrees with $C$ on $<= delta\/8$ of inputs. Applying Razborov–Smolensky over $F2$ \[8, 9\] (error $delta\/8$, degree $D = O((log s)^h)$) and averaging yields a single $F2$-polynomial $P$ of degree $<= D$ whose matrix $L = P(tilde(g)_1, dots, tilde(g)_t)$ disagrees with $M_n$ on $<= delta\/2 < delta$ of inputs and has $rank_(F2)(L) <= (1 + s R_0)^D = 2^(O((log s)^(h + 1)))$. Theorem 1 forces $(log s)^(h + 1) >= Omega(sqrt(n))$, i.e., $s >= 2^(Omega(n^(1\/(2 h + 2))))$. $square$

_Proofs of Corollaries 3.1 & 3.2._ For Corollary 3.1, combinatorial rectangles have exact $F2$-rank $<= 1$, so $s >= 2^(Omega(n^(1\/(2 h + 2))))$, while $M_n in MOD_3 Pclass^cc$. For Corollary 3.2, a $PTF_2$ gate of cross-rank $r <= n^alpha$ lifts to a homogeneous halfspace $bold(1)[⟨u(x), v(y)⟩ >= 0]$ in $RR^d$ ($d = r + 1$, VC-dimension $d$). The family of symmetric differences of two halfspaces in $RR^d$ has VC-dimension $O(d)$, so by the Haussler–Welzl $epsilon$-net theorem \[12\] with $epsilon = delta\/(8 s)$, there exists a set $S$ of $m = O((d\/epsilon) log(1\/epsilon))$ columns separating every pair of rows $(x, x')$ whose disagreement rate exceeds $epsilon$. Picking one representative row per equivalence class induced by $S$ gives a Boolean approximator with per-row error $<= delta\/(8 s)$, and by the exact *Sauer–Shelah lemma* \[10, 11\], the number of equivalence classes (hence its $F2$-rank) is at most $t <= sum_(i=0)^d binom(m, i) <= (e m \/ d)^d = (O((s\/delta) log(s\/delta)))^d$. Thus Razborov–Smolensky yields $rank_(F2)(L) <= (1 + s t)^D = 2^(O(n^alpha (log s)^(h + 1)))$, forcing $s >= 2^(Omega(n^((1\/2 - alpha)\/(h + 1))))$ for $alpha < 1\/2$. $square$

= Proof of Theorem 4: Full $(1\/2 - alpha)$-error explicit Boolean $F2$-rigidity in $AC^0[6]$

We prove Theorem 4 in two self-contained steps—an Impagliazzo Hardcore Lemma for low-$F2$-rank matrices followed by a Yao XOR Lemma for $F2$-rank. Let $X = Y = Z3^m$, $U$ be the uniform distribution on $X times Y$, and $calF_r := {L in F2^(X times Y) : rank_(F2)(L) <= r}$. By Theorem 1, $M_m$ has $calR_(M_m)^(F2)(R(m)) > delta |X times Y|$ where $R(m) = frac(1, 4) 2^(sqrt(m log_2 3))$ and $delta = delta_1 >= 1\/2048$.

== Step 1: Impagliazzo Hardcore Lemma for $calF_r$

*Lemma 5.1 (Hardcore Lemma for low-$F2$-rank matrices).* _Set $delta' := delta\/2$. For any $gamma in (0, 1\/2)$ and $r >= 1$, let $t := 2 ceil(ln(2\/delta) \/ (4 gamma^2)) + 1$. Whenever $(r + 1)^t <= R(m)$, there exists a $delta'$-dense distribution $mu$ on $X times Y$ (i.e., $mu(x, y) <= frac(1, delta' |X times Y|)$ for all $(x, y)$) such that_
$ max_(L in calF_r) Pr_((x, y) tilde mu)[L(x, y) = M_m(x, y)] <= frac(1, 2) + gamma. $

_Proof._ Let $calD_(delta')$ be the compact convex set of all $delta'$-dense distributions on $X times Y$, and $Delta(calF_r)$ be the simplex of distributions over $calF_r$. Suppose for contradiction that for every $mu in calD_(delta')$ there exists $L in calF_r$ with $Pr_mu[L = M_m] > 1\/2 + gamma$. By von Neumann's minimax theorem, there exists a single distribution $D in Delta(calF_r)$ such that for *every* $mu in calD_(delta')$,
$ Pr_(L tilde D, (x, y) tilde mu)[L(x, y) = M_m(x, y)] > frac(1, 2) + gamma. $
Define the bad set $B := {(x, y) in X times Y : Pr_(L tilde D)[L(x, y) = M_m(x, y)] <= 1\/2 + gamma}$. We claim $|B| < delta' |X times Y|$: otherwise, $|B| >= delta' |X times Y|$, so the uniform distribution $mu_B$ directly on $B$ satisfies $mu_B(x, y) <= 1\/|B| <= 1\/(delta' |X times Y|)$ for all $(x, y)$—hence $mu_B in calD_(delta')$ with no fractional rounding—while $Pr_(D, mu_B)[L = M_m] <= 1\/2 + gamma$, a contradiction.

Now draw $L_1, dots, L_t tilde D^t$ independently and define $H(x, y) := MAJ_t(L_1(x, y), dots, L_t(x, y))$. For every $(x, y) in.not B$, Hoeffding's inequality gives
$ Pr_(L_1, dots, L_t)[H(x, y) != M_m(x, y)] <= exp(-2 gamma^2 t) <= exp(-ln(2\/delta)) = delta \/ 2. $
Summing over $(x, y) in B$ (fraction $< delta\/2$) and $(x, y) in.not B$ (expected error $<= delta\/2$), there exists a deterministic choice of $L_1, dots, L_t in calF_r$ such that $H$ disagrees with $M_m$ on strictly less than $delta\/2 + delta\/2 = delta$ fraction of $X times Y$.

On the other hand, $MAJ_t(z_1, dots, z_t)$ has a unique multilinear $F2$-polynomial representation $sum_(S subset.eq [t]) c_S product_(i in S) z_i$. By subadditivity and Hadamard-product submultiplicativity (`hadamard_rank_le`),
$ rank_(F2)(H) <= sum_(S subset.eq [t]) rank_(F2)(product_(i in S) L_i) <= sum_(S subset.eq [t]) r^(|S|) = (r + 1)^t <= R(m), $
contradicting Theorem 1. $square$

== Step 2: Yao XOR Lemma for $F2$-rank

_Proof of Theorem 4._ Given $alpha in (0, 1\/4)$, set $gamma := alpha\/2$, $delta' := delta\/2$, and $k >= ceil(ln(1\/alpha)\/delta')$. Let $t = 2 ceil(ln(2\/delta)\/(4 gamma^2)) + 1 = O(1\/alpha^2)$, and choose the largest admissible integer $r := floor(R(m)^(1\/t)) - 2$ satisfying $(r + 2)^t <= R(m)$ (for $m$ large enough that $R(m)^(1\/t) >= 3$, else the bound is vacuous); then $r + 3 > R(m)^(1\/t)$, so $log_2(r + 3) > frac(1, t) log_2 R(m) = Omega(alpha^2 sqrt(m))$. By Lemma 5.1 (applied with rank parameter $r + 1$), there exists a $delta'$-dense distribution $mu$ on $X times Y$ such that $max_(L' in calF_(r+1)) Pr_mu[L' = M_m] <= 1\/2 + gamma$.

Decompose the uniform distribution $U = delta' mu + (1 - delta') nu$ (where $nu$ is a valid probability distribution because $mu$ is $delta'$-dense). Sampling $((x^((1)), y^((1))), dots, (x^((k)), y^((k)))) tilde U^k$ is equivalent to: (i) sampling a random subset $I subset.eq [k]$ by including each $j in [k]$ independently with probability $delta'$ ($I tilde Bern(delta')^k$); (ii) drawing $(x^((j)), y^((j))) tilde mu$ for $j in I$ and $(x^((j)), y^((j))) tilde nu$ for $j in.not I$.

Let $L in F2^(X^k times Y^k)$ have $rank_(F2)(L) <= r$. Condition on any realization of $I$:
- If $I = emptyset$ (which occurs with probability $(1 - delta')^k <= exp(-delta' k) <= alpha$), the agreement is at most $1$ (contributing at most $frac(1, 2)(1 - delta')^k$ above $1\/2$).
- If $I != emptyset$, let $j^* := min(I)$, and condition further on arbitrary fixed values of $(x^((j)), y^((j)))$ for all $j != j^*$. Let $b := xor.big_(j != j^*) M_m(x^((j)), y^((j))) in {0, 1}$ be the fixed parity of the other $k - 1$ coordinates. Restricted to the slice $j^*$, $L$ becomes a submatrix $tilde(L)(x, y)$ of $F2$-rank $<= r$, and $B_(k, m)$ becomes $M_m(x, y) xor b$. Thus $tilde(L)(x, y) = M_m(x, y) xor b$ iff $(tilde(L) + b dot J)(x, y) = M_m(x, y)$. Since $rank_(F2)(tilde(L) + b dot J) <= r + 1$, Lemma 5.1 gives
  $ Pr_((x, y) tilde mu)[tilde(L)(x, y) = M_m(x, y) xor b] <= frac(1, 2) + gamma. $

Averaging over $I$ and the non-$j^*$ coordinates yields
$ Pr_(U^k)[L = B_(k, m)] <= (1 - (1 - delta')^k)(frac(1, 2) + gamma) + (1 - delta')^k dot 1 = frac(1, 2) + gamma + (frac(1, 2) - gamma)(1 - delta')^k <= frac(1, 2) + frac(alpha, 2) + (frac(1, 2) - frac(alpha, 2)) alpha = frac(1, 2) + alpha - frac(alpha^2, 2) < frac(1, 2) + alpha. $
Hence any $L$ agreeing with $B_(k, m)$ on $>= 1\/2 + alpha$ of inputs (including the endpoint) must have $rank_(F2)(L) > r = 2^(Omega(alpha^2 sqrt(m)))$. $square$

*Remark (Sharpening to $log(r\/alpha) = Omega(alpha sqrt(m))$ via Alman–Williams \[5\]).* We can sharpen the dependence on $alpha$ from $alpha^2$ to $alpha$ (crediting `logrank` `#6798` and Alman–Williams \[5\]): split the error budget into three equal thirds $delta = delta\/3 + delta\/3 + delta\/3$ (setting $delta' := delta\/3$ for the bad set $B$, choosing $t := 2 ceil(ln(3\/delta)\/(4 gamma^2)) + 1 = O(gamma^(-2) log(1\/delta))$ for Hoeffding sampling error $<= delta\/3$, and replacing exact $MAJ_t$ with Alman–Williams's \[5\] probabilistic $F2$-polynomial $P$ of degree $d = O(sqrt(t log(3\/delta))) = O(gamma^(-1) log(1\/delta))$ that computes $MAJ_t$ pointwise with error $<= delta\/3$). Averaging over $(L_1, dots, L_t)$ and $P$ yields a deterministic matrix with total error $< delta$ and $F2$-rank at most $sum_(j=0)^d binom(t, j) (r + 1)^j <= (e t (r + 1) \/ d)^d$. Since $t\/d = O(gamma^(-1)) = O(1\/alpha)$ for constant $delta$, comparing with $R(m) = 2^(Omega(sqrt(m)))$ sharpens the rank lower bound to $log(r\/alpha) = Omega(alpha sqrt(m))$ for constant $delta$.

= Proof of Theorem 5: Composite-modulus threshold circuit lower bounds

First note that $F^*((x_1, x_2), (y_1, y_2)) := IP_n(x_1, y_1) xor B_(k, n)(x_2, y_2) in AC^0[6] subset.eq TC^0 subset.eq NC^1$ is simultaneously near-balanced ($Pr[F^* = 0] = 1\/2 plus.minus 2^(-(n+1))$, since for every fixed $(x_2, y_2)$ it is a shift of $IP_n$, which has $Pr[IP_n = 0] = 1\/2 + 2^(-(n+1))$) and $(1\/2 + alpha)$-rigid over *every* prime field $Fp$ ($p >= 2$):
- Over $F2$: fixing any $(x_1, y_1)$ restricts $F^*$ to $B_(k, n) xor c$, which by Theorem 4 cannot be $(1\/2 + alpha)$-approximated in $F2$-rank $< 2^(Omega(alpha^2 sqrt(n)))$.
- Over any odd prime $p >= 3$: fixing any $(x_2, y_2)$ restricts $F^*$ to $IP_n xor c$, which by `000146` \[1\] (and Williams \[2\], Theorem 1b-style amplification for $H_n$) cannot be $(1\/2 + alpha)$-approximated in $Fp$-rank $< 2^(Omega(poly(alpha) sqrt(n)))$.

== Part (a): Exact 44/62 vs. 18/62 CRT dichotomy for $MOD_6^((A)) compose (THR union MOD_(m') union SYM)$

Identify $ZZ\/6 ZZ tilde.equiv ZZ\/2 ZZ times ZZ\/3 ZZ$ as a $2 times 3$ grid. There are $2^6 - 2 = 62$ non-trivial subsets $A subset.eq ZZ\/6 ZZ$, partitioned by grid symmetries (translations, negation, complementation) into two disjoint classes:

*Class I (18 XOR-containing subsets: Orbits 2c and 3c — exact $O_k(n^(2 k))$ upper bound on $F^*$).*
- *Orbit 2c (12 subsets):* size-$2$ subsets in distinct rows and distinct columns (e.g., ${0, 1}$), and their size-$4$ complements ($6 + 6 = 12$).
- *Orbit 3c (6 subsets):* size-$3$ subsets picking one element from each of the three columns, not all in the same row (e.g., ${0, 1, 2}$).

Every one of these $18$ subsets $A$ contains a $2 times 2$ checkerboard subgrid ${r_0, r_1} times {c_0, c_1} subset.eq ZZ\/2 ZZ times ZZ\/3 ZZ$ on which $A$ is a diagonal or anti-diagonal (computing exact XOR or XNOR). We construct an exact $O_k(n^(2 k))$-size $MOD_6^((A)) compose THR$ circuit for the *same* target function $F^* = IP_n xor B_(k, n)$ (crediting `pnp` `#6789`). Over $F3$, each inner product $S_j := ⟨x^((j)), y^((j))⟩ mod 3$ satisfies $1 - 2 S_j^2 equiv 1 + S_j^2 equiv (-1)^(M_n(x^((j)), y^((j)))) mod 3$ (equal to $+1$ when $S_j = 0$ and $-1 equiv 2$ when $S_j in {1, 2}$). Hence
$ B_(k, n) equiv frac(1 - product_(j=1)^k (1 - 2 S_j^2), 2) equiv 2 (1 - product_(j=1)^k (1 + S_j^2)) mod 3. $
For fixed constant $k$, each coordinate product $x_i^((j)) y_i^((j)) mod 3$ is a constant-size sum of Boolean conjunctions over the $4$ encoding bits of the two trits, so $S_j$ is a sum of $O(n)$ conjunctions and expanding $product_(j=1)^k (1 + S_j^2)$ yields $O_k(n^(2 k))$ Boolean conjunctions (each a single $AND subset.eq THR$ gate), with $F3$-coefficients implemented by wire multiplicities in ${1, 2}$. Thus a single mod-$3$ sum $V$ of $O_k(n^(2 k))$ $AND$ gates computes the exact bit $B_(k, n) in {0, 1} mod 3$, while a single mod-$2$ sum $U = sum_(i=1)^n x_(1, i) y_(1, i)$ of $n$ $AND$ gates computes $IP_n in {0, 1} mod 2$. Affine-mapping $U$ to the two checkerboard rows ${r_0, r_1}$ (swapping $r_0 arrow.l.r r_1$ if needed so $A$ accepts iff $U xor V = 1$) and $V$ to the two columns ${c_0, c_1}$ via $c_0 + (c_1 - c_0) V mod 3$, and combining by CRT as $3 dot "row" + 4 dot "col" equiv 3 U + 4 (c_1 - c_0) V + c mod 6$ (with wire multiplicities in ${0, dots, 5}$ and constant offset $c in {0, dots, 5}$), yields a single $MOD_6^((A)) compose THR$ circuit of size $O_k(n^(2 k))$ computing $F^*$ *exactly* for every one of the $18$ XOR-containing sets.

*Class II (44 XOR-free subsets).* Extending Tomar's exact classification of the 44 eliminable sets of $ZZ\/6 ZZ$ (v7 \[13\], Remark 3.4, Theorem 7.1, Corollary 7.2) to 99% agreement and unrestricted arbitrary-real-weight bottom $THR$ gates, all remaining $62 - 18 = 44$ subsets fall into *five* symmetry orbits:
- *Pure mod-$2$ (Orbit 3a, 2 sets)* and *pure mod-$3$ (Orbit 2a + complements, 6 sets):* the top $MOD_6^((A))$ gate reduces identically to a $MOD_2$ or $MOD_3$ gate.
- *Singletons / co-singletons (12 sets)* and *same-row pairs / complements (Orbit 2b, 12 sets):* after replacing each bottom $THR$ gate by its Lemma 4.1 staircase approximation (with $K = max(ceil(2 s \/ eta), s + 1)$, simultaneous rank $<= K$ over *both* $F2$ and $F3$ and total error $<= eta$, assuming $s <= Q eta \/ 2$ else trivial), $MOD_6^((A))$ is an $AND$ (or $OR$) of one pure mod-$2$ predicate $A_2$ and one pure mod-$3$ predicate $A_3$, so 2-way $AND$-pigeonhole (`ell_way_and_pigeonhole` with $ell = 2$) yields either $A_2$ or $A_3$ agreeing with $F^*$ on $>= 3\/4 - (epsilon + eta + 2^(-(n+1)))$. (Moreover, every one of the 44 XOR-free subsets *unconditionally* admits three pure-modulus predicates with pairwise-disjoint error sets—giving $>= 2\/3$ agreement without even invoking near-balance of $F^*$!)
- *Orbit 3b (12 sets, e.g., $A = {0, 3, 4}$):* compare $f(z) = bold(1)[z in {0, 3, 4}]$ against three pure-modulus predicates: $g_1(z) = bold(1)[z in {0, 3}]$ (mod $3$, errs only on ${4}$), $g_2(z) = bold(1)[z in {0, 2, 4}]$ (mod $2$, errs only on ${2, 3}$), and $g_3(z) = bold(1)[z in {0, 1, 3, 4}]$ (mod $3$, errs only on ${1}$). Because ${4}$, ${2, 3}$, and ${1}$ are *pairwise disjoint*, for *any* distribution of the $MOD_6$ sum $S(x, y)$,
  $ err(g_1 compose S, f compose S) + err(g_2 compose S, f compose S) + err(g_3 compose S, f compose S) <= 1 $
  (`orbit3b_three_way_disjoint_error`), so at least one $g_i$ agrees with $f compose S$ on $>= 2\/3$, hence with $F^*$ on $>= 2\/3 - 1\/50 > 1\/2 + 1\/7$!

In every XOR-free case, we obtain a pure $MOD_p$ gate ($p in {2, 3}$) over $s$ approximated bottom gates (each of $Fp$-rank $<= O(s)$) agreeing with $F^*$ on $>= 1\/2 + 1\/10$. Over $Fp$, any predicate of a mod-$p$ sum $sum_(j=1)^s w_j tilde(g)_j$ is a degree-$(p - 1)$ polynomial in $sum w_j tilde(g)_j$, hence has $Fp$-rank $<= (1 + s dot O(s))^(p-1) = O(s^(2(p-1)))$. Comparing with the $2^(Omega(sqrt(n)))$ simultaneous $(1\/2 + 1\/10)$-rigidity of $F^*$ over $F2$ and $F3$ forces $s >= 2^(Omega(sqrt(n)))$. $square$

== Part (b): Depth-$3$ $AND compose MOD_m^((a_i)) compose (THR union MOD_(m') union SYM)$ for every composite $m >= 2$

Let $m = product_(q=1)^ell p_q^(e_q) >= 2$ be any fixed composite modulus, and let $C = and.big_(i=1)^w MOD_m^((a_i))(S_i)$ ($w <= s$) be a size-$s$ circuit computing $F^*$ on $>= 1 - epsilon$ of inputs ($epsilon = 1\/(10 ell)$). (The dual $OR compose MOD_m^((!= a_i))$ follows identically by De Morgan's law on $not F^*$.)

1. *Wire reduction mod $m$ and staircase approximation:* In each $MOD_m^((a_i))$ gate, reduce duplicate wire multiplicities modulo $m$ and add a constant offset $m - a_i$, obtaining a sum $S'_i$ of at most $(m - 1) s + m$ terms (each a constant $1$ or one of the $<= s$ shared bottom gates in $THR union MOD_(m') union SYM$) such that $MOD_m^((a_i))(S_i) = bold(1)[S'_i equiv 0 mod m]$. Fix $epsilon = 1\/(10 ell)$ and $eta := 1\/(40 ell)$, and set $K := max(ceil(2 s \/ eta), s + 1) = O(ell s)$ (assuming $s <= Q eta \/ 2$, else the lower bound is trivial). Approximate all $<= s$ bottom $THR$ gates simultaneously by Lemma 4.1 with $K$ buckets (total error $<= s\/K + s\/Q <= eta$, rank $<= K$ over *every* field $Fp$), while every bottom $SYM$ gate (fan-in $<= s$) and $MOD_(m')$ gate (unweighted fan-in $<= s$, or $m' <= s$) has exact rank $<= s + 1 <= K$ over *every* field. Denote the resulting $<= s$ shared approximated bottom-gate matrices by $tilde(g)_1, dots, tilde(g)_s$, and let $tilde(C) = and.big_(i=1)^w bold(1)[tilde(S)'_i equiv 0 mod m]$; then $Pr[tilde(C) = F^*] >= 1 - epsilon - eta$.

2. *CRT + Lucas's theorem decomposition:* By the Chinese Remainder Theorem, $tilde(S)'_i equiv 0 mod m$ iff $tilde(S)'_i equiv 0 mod p_q^(e_q)$ for every $q in {1, dots, ell}$. By Lucas's theorem, for a non-negative integer $S$, $p_q^(e_q) divides S$ iff $binom(S, p_q^j) equiv 0 mod p_q$ for every $0 <= j < e_q$. Hence
   $ tilde(C) = and.big_(q=1)^ell A_(p_q), quad "where" A_(p_q) := and.big_(i=1)^w and.big_(j=0)^(e_q - 1) bold(1)[binom(tilde(S)'_i, p_q^j) equiv 0 mod p_q]. $

3. *Direct $ell$-way $AND$-pigeonhole over primes $p_q divides m$:* On every input where $F^* = 1$ and $tilde(C) = 1$, all $ell$ factors satisfy $A_(p_q) = 1 = F^*$; on every input where $F^* = 0$ and $tilde(C) = 0$, at least one $q$ satisfies $A_(p_q) = 0 = F^*$ (cf. `ell_way_and_pigeonhole`). Averaging over $q in {1, dots, ell}$ and using $Pr[F^* = 0] = 1\/2 plus.minus 2^(-(n+1))$ and $Pr[tilde(C) != F^*] <= epsilon + eta$ gives
   $ frac(1, ell) sum_(q=1)^ell Pr[A_(p_q) = F^*] >= Pr[F^* = 1, tilde(C) = 1] + frac(1, ell) Pr[F^* = 0, tilde(C) = 0] >= Pr[F^* = 1] + frac(1, ell) Pr[F^* = 0] - Pr[tilde(C) != F^*] >= frac(1, 2) + frac(1, 2 ell) - 2^(-(n+1)) - epsilon - eta. $
   Hence there exists $q in {1, dots, ell}$ with $Pr[A_(p_q) = F^*] >= 1\/2 + 0.375\/ell - 2^(-(n+1))$.

4. *Razborov–Smolensky over $bb(F)_(p_q)$ and direct rank expansion:* For this prime $p := p_q$, each elementary symmetric polynomial $binom(tilde(S)'_i, p^j)$ over $Fp$ is a polynomial of total degree $<= p^j <= p^(e_q - 1)$ in the $s$ shared bottom-gate matrices $tilde(g)_1, dots, tilde(g)_s$. Taking $d := ceil(log_2(10 ell))$ independent random $Fp$-linear combinations $R_1, dots, R_d$ of the $w e_q$ polynomials $binom(tilde(S)'_i, p^j)$ yields the Razborov–Smolensky $AND$-approximator $P_p := product_(t=1)^d (1 - R_t^(p - 1))$, which agrees with $A_p$ with probability $>= 1 - 2^(-d) >= 1 - 1\/(10 ell)$ on every input. By averaging, there is a deterministic $P_p$ whose matrix $L := P_p(tilde(g)_1, dots, tilde(g)_s)$ over $Fp$ agrees with $F^*$ on at least
   $ frac(1, 2) + frac(0.375, ell) - frac(1, 10 ell) - 2^(-(n+1)) = frac(1, 2) + frac(0.275, ell) - 2^(-(n+1)) > frac(1, 2) + frac(1, 4 ell) $
   of inputs (for $n >= log_2(20 ell)$). Viewing $P_p$ directly as a polynomial of total degree $D := d (p - 1) p^(e_q - 1)$ in the $s$ shared variables $tilde(g)_1, dots, tilde(g)_s$ (each of $Fp$-rank $<= K$), expanding into monomials of degree $j <= D$ and applying `hadamard_rank_le` gives (with no dependence on the top fan-in $w$)
   $ rank_(Fp)(L) <= sum_(j=0)^D binom(s + j - 1, j) K^j <= (s K + 1)^D = O_m(s^(2 D)). $
   Comparing with the $2^(Omega_m(sqrt(n)))$ $(1\/2 + 1\/(4 ell))$-rigidity of $F^*$ over $Fp$ (Theorem 4 if $p = 2$, or `000146` \[1\] if $p >= 3$) forces $s >= 2^(Omega_m(sqrt(n)))$. $square$

= Partial machine-checked formalization in Lean 4.36

Our Lean 4.36 formalization (`F2Rigidity.lean`, 19 verified theorems, built with `lake build --wfail`, zero `sorry`, zero `admit`, zero `native_decide`, zero warnings) provides *partial* coverage of the paper: it machine-checks the core algebraic and combinatorial pillars (3-block and 2-shift identities, characteristic-$2$ majority and Frobenius rank, unitary swap, 1-bucket staircase approximation, CRT divisibility, $ell$-way $AND$-pigeonhole, and Orbit 3b disjoint error), whereas the external rigidity foundations (`000146` \[1\], Cao–Qi–Wang \[3\]), Razborov–Smolensky, Sauer–Shelah/$epsilon$-net, and the minimax/Hoeffding probability arguments are proved on paper rather than end-to-end in Lean. Every formalized theorem depends solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, verified by `#print axioms`.

#align(center)[
#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Lean Theorem (`F2Rigidity.lean`)*], [*Paper Reference*], [*Verified Statement*],
  [`f4_two_shift_trace_identity`], [Theorem 1 (Part 1)], [$omega^2 M(s) + M(s+1) = omega^s$ & $omega M(s) + M(s+2) = omega^s$ in `CharP R 2`],
  [`f4_three_block_reconstruction`], [Theorem 1 (Part 2)], [$bold(1)[r!=0] + omega bold(1)[r!=1] + omega^2 bold(1)[r!=2] = omega^r$ in `CharP R 2`],
  [`three_block_disjoint_and_eval`], [Theorem 1 (Part 2)], [Pairwise disjointness & exact $F_n^((3))$ reconstruction from $M_(n+1)$],
  [`three_block_error_transfer`], [Theorem 1 (Part 2)], [$err(L_0 + omega L_1 + omega^2 L_2, F_n^((3))) <= err(L, M_(n+1))$],
  [`three_block_rank_transfer`], [Theorem 1 (Part 2)], [$rank(L_0 + omega L_1 + omega^2 L_2) <= 3 dot rank(L)$],
  [`char2_majority_P3`], [Theorem 2b], [$P_3(b, b, z) = P_3(b, z, b) = P_3(z, b, b) = b$ for $b^3 = 1$ in `CharP R 2`],
  [`char2_frobenius_rank_le`], [Theorem 2b], [$rank(A^(compose 2)) <= rank(A)$ over any `CharP F 2` field],
  [`hadamard_rank_le`], [Theorems 2b, 3, 4], [$rank(A dot.o B) <= rank(A) dot rank(B)$ over any field],
  [`char2_P3_matrix_rank_le`], [Theorem 2b], [$rank(P_3(L_1, L_2, L_3)) <= 3 r^2$ in characteristic $2$],
  [`ternary_character_sum`], [Theorem 2 (Step 2)], [$sum_(z in Z3^n) omega^(⟨u, z⟩) = 3^n dot bold(1)[u = 0]$],
  [`unitary_swap_identity`], [Theorem 2 (Step 2)], [$Phi^((3))(chi^((3))) = P_1(K_2^* D_chi K_2)(K_1 D_chi K_1^*)(K_2^* D_chi K_2) = Swap_Q$],
  [`swap_circuit_no_sqrt3`], [Theorem 2 (Step 2)], [$(3^(-n\/2))^6 = 3^(-3 n)$ (zero $sqrt(3)$ factors)],
  [`staircase_rank_le`], [Lemma 4.1 (Thms. 3, 5)], [Any $K$-bucket matrix has $rank_FF <= K$ over *every* field],
  [`one_bucket_staircase_approx`], [Lemma 4.1 (Thms. 3, 5)], [Per-column error $<= ceil(Q\/K)$ and total error $<= Q ceil(Q\/K)$],
  [`crt_divisibility_contradiction`], [Theorem 2 (Step 4)], [$1 <= |v| <= 64^N$ and $128^N divides v$ implies `False` ($N >= 1$)],
  [`param_n_log2_3_gt_4120`], [Theorem 2 (Step 1)], [$n >= 2600 arrow.r n log_2 3 > 4120$ (via $2^84 < 3^53$)],
  [`param_rank_power_40`], [Theorem 2 (Step 4)], [$(2^(sqrt(x)\/120))^40 <= 2^(sqrt(x)\/3)$],
  [`ell_way_and_pigeonhole`], [Theorem 5 (Part b)], [$exists q, ell dot err(A_q, and.big A_j) <= (ell - 1) dot \#{C = "false"}$],
  [`orbit3b_three_way_disjoint_error`], [Theorem 5 (Part a)], [$err(g_1, f) + err(g_2, f) + err(g_3, f) <= |Omega|$ ($>= 2\/3$ agreement)],
)
]

= References

#set par(hanging-indent: 1.8em)

\[1\] Arithmetic Tensor Geometry Research Note `000146`, _Sub-exponential rigidity of Walsh–Hadamard matrices over fields of characteristic $!= 2$_ (Theorems `thm:short`, `thm:poly`, Lemma `lem:transfer`), December 2026.

\[2\] R. Williams, _Communication and Circuit Complexity Consequences of Fourier Matrix Rigidity_ (`Fourier-matrix-rigidity`, Theorem 7 and §8 (15)), Manuscript, MIT, December 13, 2026.

\[3\] S. Cao, Z. Qi, and Y. Wang, _Rigidity of finite abelian character tables_ (`arXiv:2612.21418`, §3 Theorem 3.1), December 2026.

\[4\] L. G. Valiant, _Graph-theoretic arguments in low-level complexity_, in Proc. 6th MFCS, LNCS 53, Springer, 1977, pp. 162–176.

\[5\] J. Alman and R. Williams, _Probabilistic rank and matrix rigidity_, in Proc. 49th STOC, 2017, pp. 641–652.

\[6\] Z. Dvir and A. Liu, _Fourier and circulant matrices are not rigid_, Theory of Computing, 16 (2020), pp. 1–48.

\[7\] W. Hesse, E. Allender, and D. A. M. Barrington, _Uniform constant-depth threshold circuits for division and iterated multiplication_, J. Comput. Syst. Sci., 65 (2002), pp. 695–716.

\[8\] A. A. Razborov, _Lower bounds on the size of bounded depth circuits over a complete basis with logical addition_, Math. Notes Acad. Sci. USSR, 41 (1987), pp. 333–338.

\[9\] R. Smolensky, _Algebraic methods in the theory of lower bounds for Boolean circuit complexity_, in Proc. 19th STOC, 1987, pp. 77–82.

\[10\] N. Sauer, _On the density of families of sets_, J. Combinatorial Theory, Ser. A, 13 (1972), pp. 145–147.

\[11\] S. Shelah, _A combinatorial problem; stability and order for models and theories in infinitary languages_, Pacific J. Math., 41 (1972), pp. 247–261.

\[12\] D. Haussler and E. Welzl, _$epsilon$-nets and simplex range queries_, Discrete & Computational Geometry, 2 (1987), pp. 127–151.

\[13\] A. Tomar, _Composite-modulus circuit lower bounds and eliminable accepting sets of $ZZ\/6 ZZ$_ (v7, Remark 3.4, Theorem 7.1, Corollary 7.2), Manuscript, 2026.
