#let author = "Daniel Berlin"
#let title = "Superlinear Wire Lower Bounds for Arbitrary-Gate, Arbitrary-Depth Quantum Circuits with Advice"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let Pclass = math.sans("P")
#let BQP = math.sans("BQP")
#let GapP = math.sans("GapP")
#let MAJ = math.sans("MAJ")
#let THR = math.sans("THR")
#let ANY = math.sans("ANY")
#let MOD = math.sans("MOD")
#let CNF = math.sans("CNF")
#let DNF = math.sans("DNF")
#let AND = math.sans("AND")
#let OR = math.sans("OR")
#let XOR = math.sans("XOR")
#let CNOT = math.sans("CNOT")
#let Tr = math.op("Tr")
#let Re = math.op("Re")
#let id = math.op("id")
#let opnorm = math.op("op")
#let sgn = math.op("sgn")
#let size = math.op("size")
#let poly = math.op("poly")
#let polylog = math.op("polylog")
#let adv = math.op("adv")
#let mix = math.op("mix")
#let junk = math.op("junk")
#let rest = math.op("rest")
#let unb = math.op("unb")
#let IPZ = math.sans("IPZ")

#align(center)[#text(size: 17.5pt, weight: "bold", hyphenate: false)[Superlinear Wire Lower Bounds for Arbitrary-Gate, \ Arbitrary-Depth Quantum Circuits with Advice]

#author \ 26 December 2026]

*Abstract.* We establish unconditional superlinear wire lower bounds of $Omega(n (log n)^c)$ for *arbitrary-depth* quantum circuits built from *arbitrary* multi-qubit-to-$s_max$-qubit completely positive trace-preserving (CPTP) channels ($s_max = O(1)$, e.g., $s_max = 1$) equipped with *arbitrary* quantum advice, computing an explicit polynomial-time multi-output function $Phi_n (s, X) = pi_s X in Pclass$, even with bounded error or on average. Our framework lifts and sharpens the classical correlation and wire-lower-bound machinery of `anthropics/crypto-notes` notes `000139` \[1\] and `000145` \[2\] into the quantum, advice-augmented, and constant-depth-threshold regimes through four main results:

1. *Constant-exponent correlation bounds for bounded signed sums and 2-qubit quantum circuits with advice (Theorem 1):* For universal constants $c_0 > 0$ and $L >= 2$ ($epsilon_0 := L^(-15)$), for all large $t$ there exists $j in {1, dots, t}$ such that for every admissible power-of-two $nu$: (a) generalizing `000145` \[2\] Theorem 6.3 / §11, every bounded signed sum $P in [-1, 1]$ of size $<= b_t^(c_0) nu$ (with dyadic scale $2^(-r)$ and $0 <= r <= m <= size$) has $|EE[P dot chi(F_(L, j, nu))]| < 2^(-epsilon_0 nu)$; and (b) every 2-qubit quantum circuit with arbitrary quantum advice of size $<= b_t^(c'_0) nu$ ($c'_0 < c_0$) has bias correlation $|EE[(1 - 2 Pr[Q(x) = 1]) dot chi(F_(L, j, nu)(x))]| < 2^(-epsilon_0 nu \/ 2)$, where the exact factor $epsilon_0 \/ 2$ lets our quantum-to-signed-sum reduction (lifting `000139` \[1\] Lemma 20.2) contradict (a) on the *same* family $F_(L, j, nu')$ without changing $L$.
2. *Headline arbitrary-gate, arbitrary-depth quantum wire lower bound (Theorem 2):* For any $c < c_0 \/ 2$ via AKS sorting networks (or $c < c_0 \/ 3$ via Batcher networks) and all large $n$, any arbitrary-depth quantum circuit of arbitrary multi-qubit-to-$s_max$-qubit CPTP channels ($s_max = O(1)$) with arbitrary quantum advice computing $Phi_n (s, X) = pi_s X in Pclass$ requires $Omega(n (log n)^c)$ wires (worst-case via an explicit selector, or average-case via the $t$-level independent XOR/tuple construction incurring only an $O(log log n)$ input-length factor). The proof combines a Choi-order wide-gate replacement $J(cal(E)) prec.eq d_("out")^2 J(cal(D)_mix)$ (deleting incoming wires of wide gates and preserving Loewner domination across all entangled ancillas and advice qubits), a multi-output inner-product reduction eliminating signed-correlation cancellation from the junk state, and a two-stage Stinespring + batched-lookup reduction (with $2^(-(W + nu))$ advice removal incurring zero $2^q$ blowup and unbiased $O(q)$-bit randomized rounding). The same bound persists with an arbitrary input-dependent quantum preprocessing state on at most $epsilon_0 nu \/ 32$ qubits (product) or $epsilon_0 nu \/ 64$ qubits (if arbitrarily entangled with the fixed-marginal advice register) (Corollary 2.1).
3. *Single-output fan-in/wire tradeoffs and AKS $c_0 \/ 2$ improvement (Theorem 3):* For an explicit single-output $f_n in Pclass$, classical $MAJ_(2^(epsilon n)) compose cal(C)_(q, W)$ computing $f_n$ *exactly (worst-case)* requires $W dot q = Omega(n (log n)^(c_0))$ via AKS (improving `000145`'s $c_0 \/ 3$ to $c_0 \/ 2$ and yielding $W = Omega(n (log n)^(c_0))$ for $MAJ_(2^(epsilon n)) compose ("arbitrary-depth " MAJ)$), and single-circuit ($S = 1$) bounded-output ($s_max = O(1)$) quantum acceptance-probability thresholds with advice require $W dot (q + log log n) = Omega(n (log n)^(c_0))$.
4. *Depth-4 $MAJ_S compose ANY_r compose CNF_k$ lower bounds with $k$-independent constants (Theorem 4):* Every depth-4 circuit $MAJ_S compose ANY_r compose CNF_k$ computing $f_n in Pclass$ *exactly (worst-case)* satisfies $log_2 S + (log_2 3) r >= (epsilon_0 \/ 12) n - 2$ for all $k <= c (log log n) \/ (log log log n)$, sharpening $log_2 3$ to $1$ for $Sigma_4^k$ and $Pi_4^k$, with $epsilon_0$ and the slope constants completely independent of $k$. Because any arity-$r$ Boolean gate—including unbounded-real-weight $THR_r^unb$ and arbitrary-modulus $MOD_m$—has Möbius $ell_1$-norm at most $3^r$, this rules out exact computation by $MAJ_(2^(epsilon n)) compose THR_(epsilon' n)^unb compose CNF_k$ and $MAJ_(2^(epsilon n)) compose MOD_m^((epsilon' n)) compose CNF_k$.

In a *partial formalization* in Lean 4.36 (`QuantumArbitraryWires.lean`, `lake build --wfail`, zero warnings, zero `sorry`, standard axioms only; see Section 7), we machine-check 17 core algebraic, combinatorial, and Hilbert-space lemmas underlying Theorems 1–4 (without formalizing the full `000139`/`000145` recursion).

= Introduction and main results

Proving superlinear size or wire lower bounds for unrestricted-depth circuits computing explicit functions in $Pclass$ is one of the deepest open problems in complexity theory. For decades, even for classical fan-in-2 Boolean circuits, the strongest known lower bounds remained linear ($approx 3.1 n$). In a major recent advance, building on Viola's correlation-bound framework \[3, 4\], `anthropics/crypto-notes` note `000139` \[1\] already surpassed the $3.1 n$ barrier for general circuits, and `000145` \[2\] (Theorem 6.3 and §11) established constant-exponent correlation bounds at scale $b_t^(c_0) nu$ and leveraged them via wide-gate replacement and Batcher batched truth-table lookup to prove $Omega(n (log n)^c)$ ($c < c_0 \/ 3$) wire lower bounds for *arbitrary-depth, arbitrary-gate* classical circuits computing an explicit multi-output permutation-application function $Phi_n (s, X) = pi_s X in Pclass$.

In this paper we lift the `000139`–`000145` framework to *arbitrary-depth, arbitrary-gate quantum circuits with arbitrary quantum advice*, sharpen the classical and quantum batched-lookup exponent from $c_0 \/ 3$ (Batcher) to $c_0 \/ 2$ (AKS), and extract a $k$-independent depth-4 threshold-of-CNF lower bound covering unbounded-real-weight threshold gates and modular gates. Moving from classical to quantum circuits with arbitrary quantum advice introduces three genuine mathematical obstructions:
1. *Entangled wide gates and ancilla/advice persistence:* Replacing a classical wide gate by a constant or random bit is a pointwise event; in a quantum circuit, a wide CPTP channel acts on qubits that may be arbitrarily entangled with untouched circuit wires, ancillas, and quantum advice. A merely positive inequality fails under tensoring with $id_rest$.
2. *Signed-correlation cancellation:* Even after replacing $m$ wide gates by the completely depolarizing channel $cal(D)_mix$ so that the output state satisfies $rho'_x succ.eq d_("out")^(-2m) rho_x$, the residual junk state $sigma_junk (x)$ carries weight $1 - d_("out")^(-2m) approx 1$. For a single-bit decision problem, $sigma_junk (x)$ can contribute negative correlation that *exactly cancels* the positive bias $d_("out")^(-2m) beta$ of $rho_x$.
3. *Arbitrary quantum advice and continuous $q$-qubit channels:* A quantum circuit of $W$ wires may use up to $W$ qubits of arbitrary, non-uniform quantum advice $rho_adv$, and its narrow gates are arbitrary continuous CPTP channels on up to $q$ qubits. Naive advice elimination loses $2^(-W)$ on a single copy (far smaller than $2^(-epsilon_0 nu)$), while naive deterministic rounding of $W$ gates requires $h = Omega(log W) = Omega(log n)$ bits of precision, which would destroy the $n (log n)^(c_0)$ budget whenever $c_0 < 1$.

We resolve all three obstructions cleanly:
- *Choi-order wide-gate replacement (Lemma 2.1):* Using a self-contained five-line Schmidt-rank argument on the unnormalized Choi matrix, we prove $J(cal(E)) prec.eq d_("out")^2 J(cal(D)_mix)$ for *every* CPTP channel $cal(E)$ with output dimension $d_("out") = 2^(s_g)$. By Choi's theorem, $cal(D)_mix - d_("out")^(-2) cal(E)$ is *completely positive*, so Loewner domination persists identically across all entangled ancillas, advice qubits, and untouched wires, yielding $rho'_(s, X) succ.eq d_("out")^(-2m) rho_(s, X)$.
- *Zero-cancellation multi-output reduction (Proposition 2.3):* For the multi-output function $Phi_n (s, X) = pi_s X$, Loewner domination yields $Pr[Q'(s, X) = pi_s X] >= d_("out")^(-2m) Pr[Q(s, X) = pi_s X]$ (a *non-negative* event). Taking the Goldreich–Levin inner product $E(s, X, Z) = chevron.l Q'(s, X), Z chevron.r$ with uniform $Z in FF_2^nu$ gives $EE_Z [chi(chevron.l Q'(s, X) + pi_s X, Z chevron.r)] = bb(1)[Q'(s, X) = pi_s X] >= 0$ pointwise, so $sigma_junk$ contributes $>= 0$ and *cannot cancel the bias*.
- *Two-stage Stinespring + trace-power advice removal + unbiased randomized rounding + $T_g$-batched AKS lookup (Sections 3–4):* Stinespring dilation purifies each $r_g$-to-$s_g$ channel to an isometry on $r_g + 2 s_g$ qubits. Taking the $2k$-th trace power $Tr(A^(2k))$ with $k = Theta(W \/ nu)$ removes arbitrary quantum advice at a cost of $2^(-W)$ with *zero $2^q$ blowup*, absorbed into the $2k$-copy correlation exponent. Unbiased entrywise randomized rounding of each Stinespring isometry to $h = O(q + log(W \/ nu))$ bits has *zero bias* and operator-norm inflation at most $2^(epsilon_0 nu_1 \/ 16)$, avoiding any $log n$ precision factor. Finally, batching $U_2 = 2^(2q + 2 s_max)$ copies into gate-specific blocks of size $T_g = 2^(2 r_g + 2 s_g)$ via AKS sorting networks yields amortized circuit size $O(W dot (q + log(W \/ nu)))$ per copy.

== Summary of main theorems

Throughout, $chi(b) := (-1)^b$ for $b in {0, 1}$, and all logarithms are base $2$ unless marked $ln$. Following `000139` \[1\], let $(b_t)_(t >= 1)$ be the scale sequence (instantiated at $b_t = Theta(log n)$ for $t = Theta(log log n)$) and let ${F_(L, j, nu)}$ be the explicit polynomial-time Boolean function family parameterized by integer $L >= 2$, level $j in {1, dots, t}$, and admissible size parameter $nu$ (satisfying the block-XOR concatenation identity $F_(L, j, M nu) (x^((1)), dots, x^((M))) = xor.big_(u=1)^M F_(L, j, nu) (x^((u)))$ for every admissible $nu$ and $M >= 1$).

A *bounded signed sum* of size $S$ is a function $P : {0, 1}^N -> [-1, 1]$ of the form
$ P(x) = 2^(-r) sum_(y in {0, 1}^m) C(x, y), $
with integer dyadic scale $0 <= r <= m <= S$ (if an unnormalized dyadic scale $2^(-r')$ has $r' > m$, we pad $r' - m$ dummy witness bits—or note that any nonzero bounded sum already satisfies $2^(-r') <= 1$—so no arbitrary real-scale factors are needed; every witness bit read by $C$ contributes to circuit size), where $C : {0, 1}^N times {0, 1}^m -> {-1, 0, +1}$ is computed by a classical fan-in-2 circuit of total size at most $S$ (represented by two output bits $c_+ - c_-$), subject to $P(x) in [-1, 1]$ for all $x in {0, 1}^N$. This class is closed under *restriction* (fixing input bits) and *multiplication*: if $P_1, dots, P_U in [-1, 1]$ have sizes $S_1, dots, S_U$ and dyadic scales $2^(-r_1), dots, 2^(-r_U)$, then $product_(u=1)^U P_u (x^((u))) in [-1, 1]$ is a bounded signed sum of dyadic scale $2^(-sum_u r_u)$ and witness length $sum_u m_u <= sum_u S_u$. Moreover, squaring a conditional expectation via two independent witness/mask copies $(y, Z)$ and $(y', Z')$ represents
$ G_a (X, Y) := (EE_Z [P(a, X, Z) (-1)^(chevron.l Y, Z chevron.r)])^2 in [0, 1] $
as a bounded signed sum of twice the size and witness length.

*Theorem 1 (Constant-exponent correlation bound for bounded signed sums and 2-qubit quantum circuits with advice).* _There exist universal constants $c_0 > 0$ and an integer $L >= 2$ (setting $epsilon_0 := L^(-15)$) such that for all sufficiently large $t >= 1$, there exists an existential hard index $j in {1, dots, t}$ such that for every admissible power-of-two $nu$:_
- _(a) (Bounded signed sums; generalizing `000145` \[2\] Theorem 6.3 / §11): Every bounded signed sum $P : {0, 1}^(N(nu)) -> [-1, 1]$ of size $<= b_t^(c_0) nu$ satisfies_
  $ abs(EE_x [P(x) dot chi(F_(L, j, nu) (x))]) < 2^(-epsilon_0 nu). $
  _(Here we generalize `000145` Theorem 6.3 / §11 directly—rather than invoking `000139`'s different exponent—using closure under restriction and multiplication, two independent witness/mask copies for $G_a = (EE_Z [P(a, X, Z) (-1)^(chevron.l Y, Z chevron.r)])^2$, Jensen's inequality, and Parseval's identity: $sum_Y G_a (X, Y) = EE_Z [P(a, X, Z)^2] <= 1$, so the uniform bound `NormLE G 1` suffices throughout the induction.)_
- _(b) (2-qubit quantum circuits with arbitrary quantum advice): For every constant $c'_0 < c_0$ and all sufficiently large $t$, every 2-qubit quantum circuit $Q$ of size $<= b_t^(c'_0) nu$ equipped with an arbitrary quantum advice state $rho_adv$ satisfies_
  $ abs(EE_x [(1 - 2 Pr[Q(x) = 1]) dot chi(F_(L, j, nu) (x))]) < 2^(-epsilon_0 nu \/ 2). $
  _Here the exact exponent $epsilon_0 \/ 2$ ensures that our quantum-to-signed-sum reduction (Lemma 3.1, lifting `000139` \[1\] Lemma 20.2) contradicts part (a) on the same family $F_(L, j, nu')$ (with power-of-two $nu' = 2 k nu$) without changing $L$._

*Remark 1.1 (Existential hard index $j in {1, dots, t}$ vs. explicit functions in $Pclass$).* In Theorem 1 (inherited from `000145` \[2\]), the hard index $j in {1, dots, t}$ is *existential*. Passing to a single explicit function in $Pclass$ requires care:
- *Worst-case explicit selector (Theorems 2 worst-case, 3(1), 4):* Including $j in {1, dots, t}$ as an explicit selector input yields a single explicit function in $Pclass$; any worst-case circuit for it automatically computes the hard level $j$ upon fixing the selector. (By contrast, a selector input does *not* give an average-case hard function under uniform inputs, since invalid or easy selector values allow a trivial predictor to score zero bias on those slices.)
- *Explicit average-case function in $Pclass$ (Theorems 1, 2 average-case, 3(2)):* To obtain a single explicit *average-case* hard function in $Pclass$ at input length $n$, we take the independent $t$-level XOR $F_n (x^((1)), dots, x^((t))) := xor.big_(ell=1)^t F_(L, ell, nu) (x^((ell)))$ (or, for multi-output $Phi_n$, the $t$-tuple $(pi_(s_1) X_1, dots, pi_(s_t) X_t)$ on $t$ independent blocks) with admissible power-of-two $nu = Theta(n \/ t) = Theta(n \/ log log n)$. Conditioning on all $ell != j$ reduces any average-case predictor for $F_n$ (or $Phi_n$) to a predictor for the hard level $j$ with identical bias (or success probability), incurring only an $O(log log n)$ factor between $n$ and $nu$—which is absorbed into any $c < c_0 \/ 2$ (and into $W dot (q + log log n)$ in Theorem 3(2) up to the $O(log log n)$ block factor when using the explicit average-case $t$-level XOR, or avoided entirely for the existential hard level $j$).

Our headline theorem lifts `000145` \[2\] to arbitrary-depth, arbitrary-gate quantum circuits with arbitrary quantum advice and sharpens the AKS exponent from $c_0 \/ 3$ to $c_0 \/ 2$.

*Theorem 2 (Superlinear wire lower bound for arbitrary-gate, arbitrary-depth quantum circuits with advice).* _Let $c_0 > 0$ be the universal constant of Theorem 1, and let $s_max = O(1)$ be any constant output arity (e.g., $s_max = 1$). Let $Phi_n (s, X) = pi_s X in Pclass$ be the explicit $nu$-bit multi-output permutation-application function (using the explicit selector for worst-case hardness with $nu = Theta(n)$, or the $t$-level independent tuple of Remark 1.1 for explicit average-case hardness with $nu = Theta(n \/ log log n)$, whose Goldreich–Levin predicate embeds $F_(L, j, nu) (s, X, Z) = chevron.l pi_s X, Z chevron.r$). For every constant $c < c_0 \/ 2$ (via AKS sorting networks; or $c < c_0 \/ 3$ via Batcher networks) and all sufficiently large $n$, any arbitrary-depth quantum circuit $Q$ composed of arbitrary multi-qubit-to-$s_max$-qubit CPTP channels and equipped with an arbitrary quantum advice state $rho_adv$ that computes $Phi_n (s, X)$—even with bounded error or on average with success probability $Pr_(s, X) [Q(s, X) = pi_s X] >= 2^(-epsilon_0 nu \/ 16)$—requires at least $Omega(n (log n)^c)$ total wires._

*Corollary 2.1 (Input-dependent quantum preprocessing state: product vs. entangled).* _Under the hypotheses of Theorem 2 (with block parameter $nu$, where $nu = Theta(n)$ for the worst-case explicit selector and $nu = Theta(n \/ log log n)$ for the $t$-level average-case construction), the same $Omega(n (log n)^c)$ wire lower bound holds even if the circuit additionally receives an arbitrary input-dependent quantum preprocessing state $rho_(s, X)$ on:_
- _at most $epsilon_0 nu \/ 32$ qubits when $rho_(s, X)$ is in product with the advice register $rho_adv$, since $rho_(s, X) prec.eq 2^(a_("pre")) (I \/ 2^(a_("pre")))$;_
- _at most $epsilon_0 nu \/ 64$ qubits (halving the qubit budget) when the preprocessing register is arbitrarily *entangled* with the fixed-marginal advice register $rho_adv$, since for a joint state $rho_(A B)$ with fixed marginal $rho_B = rho_adv$ (e.g., a Bell-state preprocessing register), the tight Choi/Schmidt domination is $rho_(A B) prec.eq 2^(2 a_("pre")) (I_A \/ 2^(a_("pre"))) times.o rho_adv$._

Our third theorem establishes sharp fan-in/wire tradeoffs for a single-output function $f_n in Pclass$, improving `000145`'s classical exponent from $c_0 \/ 3$ to $c_0 \/ 2$ and extending to bounded-output quantum acceptance-probability thresholds.

*Theorem 3 (Single-output fan-in/wire tradeoffs and AKS $c_0 \/ 2$ improvement).* _Let $c_0 > 0$ and $epsilon_0 = L^(-15)$ be as in Theorem 1, and let $f_n in Pclass$ be the explicit selector function embedding $F_(L, j, nu)$ ($nu = Theta(n)$). There exists a constant $epsilon = Theta(epsilon_0) > 0$ such that for all sufficiently large $n$:_
1. _(Classical $MAJ_(2^(epsilon n)) compose cal(C)_(q, W)$ via AKS — exact/worst-case): Any circuit in $MAJ_(2^(epsilon n)) compose cal(C)_(q, W)$—a majority of at most $2^(epsilon n)$ arbitrary-depth, arbitrary-gate classical circuits, each with all gates of fan-in $<= q$ and total wires $<= W$ (padding by a constant tie-breaker if the number of voters is even)—that computes $f_n$ *exactly (worst-case)* satisfies $W dot q = Omega(n (log n)^(c_0))$. In particular, taking $q = 2$ via linear-size carry-save adders yields $W = Omega(n (log n)^(c_0))$ for exact computation by $MAJ_(2^(epsilon n)) compose ("arbitrary-depth " MAJ)$._
2. _(Quantum bounded-output acceptance-probability thresholds, $S = 1$ and $ell_1$-bounded linear combinations): Any single ($S = 1$) arbitrary-depth quantum circuit $Q$ with arbitrary quantum advice $rho_adv$ and arbitrary multi-qubit-to-$s_max$-qubit CPTP channels ($s_max = O(1)$), each of fan-in $<= q$ and total wires $<= W$, that decides $F_(L, j, nu)$ (for the hard index $j$, or the explicit selector in the worst case) via an acceptance-probability threshold with gap $gamma >= 2^(-epsilon n)$—i.e., $Pr[Q(x) = 1] >= tau + gamma$ when $f_n (x) = 1$ and $Pr[Q(x) = 1] <= tau - gamma$ when $f_n (x) = 0$ (or more generally, a linear combination $sum_(i=1)^S w_i p_(Q_i) (x)$ with total weight $A := sum_(i=1)^S |w_i|$ and threshold gap $gamma > 0$ satisfying $2 gamma \/ A - 2^(-nu) >= 2^(-epsilon_0 nu \/ 8)$)—satisfies $W dot (q + log log n) = Omega(n (log n)^(c_0))$._

Our fourth theorem yields depth-4 lower bounds for exact computation by $MAJ_S compose ANY_r compose CNF_k$ with constants completely independent of $k$.

*Theorem 4 (Depth-4 $MAJ_S compose ANY_r compose CNF_k$ with $k$-independent constants — exact/worst-case).* _Let $c_0 > 0$ and $epsilon_0 = L^(-15)$ be as in Theorem 1, let $nu$ be the largest power of two with $3 nu <= n$ (so $nu > n \/ 6$ is an admissible power of two), and let $f_n in Pclass$ be the explicit selector function embedding $F_(L, j, nu)$. There exists a universal constant $c > 0$ (depending only on $c_0$) such that for all sufficiently large $n$ and every $k <= c (log log n) \/ (log log log n)$, any depth-4 circuit $MAJ_S compose ANY_r compose CNF_k$ computing $f_n$ *exactly (worst-case)* (padding by a constant tie-breaker if $S$ is even) satisfies_
$ log_2 S + (log_2 3) r >= epsilon_0 / 12 n - 2. $
_For $Sigma_4^k$ and $Pi_4^k$ circuits (where the $ANY_r$ layer consists of $OR_r$ or $AND_r$ gates), the slope constant $log_2 3$ sharpens to $1$:_
$ log_2 S + r >= epsilon_0 / 12 n - 2. $
_Both $epsilon_0$ and the slope constants ($log_2 3$ and $1$) are completely independent of $k$; $k$ enters only through the upper cap $k <= c (log log n) \/ (log log log n)$ (equivalently, the minimum input length $n_0 (k)$) via Impagliazzo–Paturi–Zane sparsification. In particular, for any constants $epsilon, epsilon' > 0$ with $epsilon + (log_2 3) epsilon' < epsilon_0 \/ 12$, $f_n$ cannot be computed exactly by $MAJ_(2^(epsilon n)) compose THR_(epsilon' n)^unb compose CNF_k$ (with arbitrary unbounded real weights) or $MAJ_(2^(epsilon n)) compose MOD_m^((epsilon' n)) compose CNF_k$ (for any modulus $m >= 2$)._

*Remark 1.2 (Why exact/worst-case computation is essential in Theorems 3(1) and 4).* Neither Theorem 3(1) nor Theorem 4 extends naively to constant-agreement *average-case* computation by a top $MAJ$ gate: on a block-XOR / sorting form, a $2^(o(n))$-size $MAJ$ of low-fan-in voters (even $ANY_1 compose CNF_1$) can achieve $0.9$ average-case agreement by voting on small subsets of blocks. Exact (or high-margin exact) computation is therefore essential for the Discriminator Lemma step in Theorems 3(1) and 4.

Table 1 summarizes our main results and compares them with `000139` \[1\] and `000145` \[2\].

#align(center)[
#table(
  columns: (auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 5pt,
  [*Result*], [*Model*], [*Lower bound*], [*Key mechanism*],
  [`000145` \[2\] (Thm. 6.3 / §11) + Thm. 1(a)], [Bounded signed sums ($P in [-1, 1]$)], [$|EE[P dot chi(F)]| < 2^(-epsilon_0 nu)$ at size $b_t^(c_0) nu$], [`NormLE G 1` Fourier-kernel recursion],
  [`000145` \[2\]], [Arb.-gate classical circuits], [$Omega(n (log n)^c)$, $c < c_0 \/ 3$], [Wide-gate + Batcher lookup],
  [*Theorem 1(b)*], [*2-qubit quantum + arb. advice*], [*$|EE[B_Q dot chi(F)]| < 2^(-epsilon_0 nu \/ 2)$ at size $b_t^(c'_0) nu$*], [*$Re Tr(A^(2k))$ + unbiased rounding*],
  [*Theorem 2*], [*Arb.-gate quantum + arb. advice*], [*$Omega(n (log n)^c)$, $c < c_0 \/ 2$ (AKS)*], [*Choi $J$-order + Stage 1 & 2*],
  [*Theorem 3*], [*$MAJ_(2^(epsilon n)) compose cal(C)_(q, W)$ (exact) / Quantum $S = 1$*], [*$W q = Omega(n (log n)^(c_0))$ / $W(q + log log n)$*], [*$T_g$-batched AKS lookup*],
  [*Theorem 4*], [*$MAJ_S compose ANY_r compose CNF_k$ (exact)*], [*$log_2 S + (log_2 3) r >= (epsilon_0 \/ 12) n - 2$*], [*Möbius $ell_1 <= 3^r$ + IPZ*],
)
]

= Quantum circuit model, Choi-order replacement, and zero cancellation

We first specify the quantum circuit and wire-charging model with full precision, then prove the Choi-order wide-gate replacement lemma and explain why our multi-output distinguishing reduction avoids signed-correlation cancellation.

== Explicit quantum circuit and wire-charging model

Let $n >= 1$ be the classical input length. An *arbitrary-depth, arbitrary-gate quantum circuit $Q$ with arbitrary quantum advice and output arity at most $s_max$* consists of:
1. *Input registers:* The classical input $(s, X) in {0, 1}^n$ is provided in the computational basis $|s, X chevron.r$. Every occurrence of an input qubit entering a gate—including any classical fanout or $CNOT$-cloning wires used to copy computational-basis input bits into multiple gates—is explicitly charged to the total wire count $W$.
2. *Arbitrary quantum advice:* The circuit may initialize an auxiliary advice register in an arbitrary (possibly mixed, arbitrarily entangled, non-uniform) density matrix $rho_adv$ on $a$ qubits, independent of $(s, X)$. Only *used* advice qubits—those that enter at least one gate of $Q$, or are routed directly to one of the $nu$ output wires—affect the computation; tracing out unused advice qubits leaves the output unchanged, so without loss of generality $a <= W + nu$ (with $a <= W + 1$ for single-output circuits).
3. *Consumed-once quantum wires, fresh ancillas, and arbitrary CPTP channels:* The circuit is a directed acyclic graph of gates $g = 1, dots, G$ ordered topologically. By no-cloning, every non-classical quantum wire output is *consumed at most once* by a downstream gate (or output measurement). Each gate $g$ is an *arbitrary* completely positive trace-preserving (CPTP) channel
   $ cal(E)_g : cal(L)((CC^2)^(times.o r_g)) -> cal(L)((CC^2)^(times.o s_g)), $
   mapping $r_g >= 1$ input qubits (drawn from computational-basis input registers, advice qubits, fresh $|0 chevron.r$ ancillas, outputs of earlier gates, or classical control bits) to $s_g <= s_max = O(1)$ output qubits. Its incoming wire cost is $r_g$, and the *total wire count* of $Q$ is
   $ W := sum_(g=1)^G r_g. $
   In particular, $G <= W$ and the number of used advice qubits satisfies $a <= W + nu$.
4. *Measured adaptivity and classical feed-forward:* Intermediate computational-basis (or general POVM) measurements and classical feed-forward control are *fully subsumed* in this model: a measurement is a CPTP dephasing/quantum-to-classical channel, and any classical outcome bit may be fanned out to subsequent gates, with *every* classical control wire explicitly charged as an incoming wire inside $r_g$.
5. *Output measurement:* For Theorem 2, designated output wires (totalling $nu$ qubits) are measured in the computational basis at the end of the circuit to yield a string $Q(s, X) in FF_2^nu$. For Theorems 1(b) and 3(2), a single designated output qubit is measured in the computational basis to yield a bit $Q(x) in {0, 1}$ with acceptance probability $p_Q (x) = Pr[Q(x) = 1]$ and bias $B_Q (x) := EE[chi(Q(x))] = 1 - 2 p_Q (x) in [-1, 1]$ (matching the computational-basis observable $Z_1 = |0 chevron.r chevron.l 0| - |1 chevron.r chevron.l 1|$).

== Choi-order wide-gate replacement and entangled ancilla/advice persistence

Let $cal(D)_mix : cal(L)(CC^(d_("in"))) -> cal(L)(CC^(d_("out")))$ denote the completely depolarizing channel $cal(D)_mix (sigma) := Tr(sigma) dot (I_(d_("out")) \/ d_("out"))$, which discards its input and outputs the maximally mixed state on $d_("out")$ dimensions. For any linear map $Phi : cal(L)(CC^(d_("in"))) -> cal(L)(CC^(d_("out")))$, define its *unnormalized Choi matrix*
$ J(Phi) := sum_(i, j = 1)^(d_("in")) |i chevron.r chevron.l j| times.o Phi(|i chevron.r chevron.l j|) in cal(L)(CC^(d_("in")) times.o CC^(d_("out"))). $
Note that $J(cal(D)_mix) = I_(d_("in")) times.o (I_(d_("out")) \/ d_("out"))$.

*Lemma 2.1 (Choi-order domination and entangled ancilla/advice persistence).* _Let $cal(E) : cal(L)(CC^(d_("in"))) -> cal(L)(CC^(d_("out")))$ be any CPTP channel. Then:_
1. _$J(cal(E)) prec.eq d_("out") I_(d_("in")) times.o I_(d_("out")) = d_("out")^2 J(cal(D)_mix)$._
2. _The difference map $Delta := cal(D)_mix - d_("out")^(-2) cal(E)$ is completely positive. Consequently, for every external Hilbert space $cal(H)_rest$ (carrying arbitrary entangled ancillas, advice qubits, and other circuit wires) and every density matrix $sigma in cal(L)(CC^(d_("in")) times.o cal(H)_rest)$,_
   $ (cal(D)_mix times.o id_rest)(sigma) succ.eq d_("out")^(-2) (cal(E) times.o id_rest)(sigma). $
3. _Replacing any $m$ gates $cal(E)_(g_1), dots, cal(E)_(g_m)$ (each with output dimension $d_("out") <= 2^(s_max)$) in a quantum circuit $Q$ by their respective depolarizing channels $cal(D)_(mix, s_(g_ell))$—that is, *deleting* the $r_(g_ell)$ incoming wires of each replaced gate (tracing them out) and preparing a fresh maximally mixed state $I_(2^(s_(g_ell))) \/ 2^(s_(g_ell))$ on its $s_(g_ell)$ output wires—produces a circuit $Q'$ whose output density matrix $rho'_x$ satisfies_
   $ rho'_x succ.eq 2^(-2 s_max m) rho_x $
   _for every classical input $x$, regardless of any entanglement with ancillas or quantum advice._

*Proof.*
_(1) Five-line Schmidt-rank proof._ Fix any unit vector $|v chevron.r in CC^(d_("in")) times.o CC^(d_("out"))$ and write its Schmidt decomposition $|v chevron.r = sum_(k=1)^r sqrt(lambda_k) |overline(a_k) chevron.r times.o |b_k chevron.r$, where $r <= min(d_("in"), d_("out")) <= d_("out")$, ${|a_k chevron.r}$ and ${|b_k chevron.r}$ are orthonormal, $lambda_k >= 0$, and $sum_(k=1)^r lambda_k = 1$. Since $chevron.l overline(a_k) | i chevron.r = chevron.l i | a_k chevron.r$, expanding $chevron.l v | J(cal(E)) | v chevron.r$ gives
$ chevron.l v | J(cal(E)) | v chevron.r = sum_(k, ell = 1)^r sqrt(lambda_k lambda_ell) chevron.l b_k | cal(E)(|a_k chevron.r chevron.l a_ell|) | b_ell chevron.r = sum_(k, ell = 1)^r sqrt(lambda_k lambda_ell) M_(k, ell), $
where the $r times r$ matrix $M_(k, ell) := chevron.l b_k | cal(E)(|a_k chevron.r chevron.l a_ell|) | b_ell chevron.r$ is positive semidefinite (since $cal(E)$ is completely positive, for any $c in CC^r$ we have $c^dagger M c = chevron.l w | J(cal(E)) | w chevron.r >= 0$ for $|w chevron.r = sum_k c_k |overline(a_k) chevron.r times.o |b_k chevron.r$). Factoring $M = B^dagger B$ and applying Cauchy–Schwarz to the $r$ vectors $sqrt(lambda_k) B_k$ yields
$ chevron.l v | J(cal(E)) | v chevron.r = norm(sum_(k=1)^r sqrt(lambda_k) B_k)_2^2 <= r sum_(k=1)^r lambda_k norm(B_k)_2^2 = r sum_(k=1)^r lambda_k M_(k, k). $
Finally, because $cal(E)$ is trace-preserving and $|a_k chevron.r chevron.l a_k|$ is a density matrix, $M_(k, k) = chevron.l b_k | cal(E)(|a_k chevron.r chevron.l a_k|) | b_k chevron.r <= Tr(cal(E)(|a_k chevron.r chevron.l a_k|)) = 1$. Hence $chevron.l v | J(cal(E)) | v chevron.r <= r sum_(k=1)^r lambda_k = r <= d_("out")$. Since $|v chevron.r$ was an arbitrary unit vector, $J(cal(E)) prec.eq d_("out") I_(d_("in")) times.o I_(d_("out")) = d_("out")^2 J(cal(D)_mix)$.

_(2) Complete positivity and entangled persistence._ By (1), $J(Delta) = J(cal(D)_mix) - d_("out")^(-2) J(cal(E)) succ.eq 0$. By Choi's theorem \[5\], a linear map is completely positive if and only if its Choi matrix is positive semidefinite; hence $Delta$ is *completely positive* (not merely positive). Therefore $(Delta times.o id_rest)(sigma) succ.eq 0$ for *every* positive semidefinite $sigma in cal(L)(CC^(d_("in")) times.o cal(H)_rest)$, regardless of entanglement across $cal(H)_rest$.

_(3) Sequential composition._ Every CPTP channel preserves the Loewner order $succ.eq$. Inducting on the $m$ replaced gates in topological order, each replacement deletes the wide gate's incoming wires, prepares $I_(2^(s_g)) \/ 2^(s_g)$ on its outputs, and multiplies the Loewner lower bound by $d_("out")^(-2) >= 2^(-2 s_max)$, giving $rho'_x succ.eq 2^(-2 s_max m) rho_x$ on the full circuit register and hence (after partial trace over non-output wires) on the output register. #h(1fr) $square$

*Remark 2.1a (One-line Pauli-twirl proof of Lemma 2.1(1)–(2)).* An even shorter proof of $cal(D)_mix - d_("out")^(-2) cal(E)$ being completely positive follows from the output generalized-Pauli twirl: letting ${P_k}_(k=1)^(d_("out")^2)$ be the $d_("out")^2$ generalized Pauli unitaries on $CC^(d_("out"))$ (with $P_1 = I$), we have $cal(D)_mix (sigma) = d_("out")^(-2) sum_(k=1)^(d_("out")^2) P_k cal(E)(sigma) P_k^dagger$, a uniform average of $d_("out")^2$ CPTP channels containing $cal(E)$ itself at $k = 1$ with coefficient $d_("out")^(-2)$. We include the five-line Schmidt-rank proof above because it directly matches our Lean 4.36 formalization (`choi_schmidt_quadratic_le_rank`, `choi_psd_domination`).

== Why Choi-order avoids signed-correlation cancellation

A critical subtlety arises if one attempts to apply Lemma 2.1 directly to a *single-bit* decision circuit $Q(x) in {0, 1}$:

*Remark 2.2 (The signed-correlation cancellation trap and its multi-output bypass).* Suppose $Q$ computes a single Boolean bit $f(x)$ with bias correlation $beta = EE_x [chi(Q(x) xor f(x))] > 0$. After replacing $m$ wide gates via Lemma 2.1, the output state decomposes as
$ rho'_x = 2^(-2 s_max m) rho_x + (1 - 2^(-2 s_max m)) sigma_junk (x), $
where $sigma_junk (x)$ is a valid density matrix carrying weight $1 - 2^(-2 s_max m) approx 1$. If we directly evaluate the signed correlation of $Q'$ with $f$, the contribution of $sigma_junk (x)$ can be *negative*—specifically, $sigma_junk (x)$ could have correlation $-2^(-2 s_max m) beta \/ (1 - 2^(-2 s_max m))$ with $f$, *exactly cancelling* the positive signal $2^(-2 s_max m) beta$ from $rho_x$ and leaving $Q'$ with zero correlation!

Our multi-output distinguishing reduction bypasses this trap completely with *zero cancellation*:

*Proposition 2.3 (Zero-cancellation Goldreich–Levin reduction).* _Let $Q$ be a quantum circuit outputting a string in $FF_2^nu$, and let $Q'$ be obtained from $Q$ by replacing $m$ wide gates (each of output arity $<= s_max$) via Lemma 2.1. Define the single-bit quantum circuit $E(s, X, Z)$ that runs $Q'(s, X)$ to obtain $Y in FF_2^nu$ and outputs $chevron.l Y, Z chevron.r mod 2$ (using $nu$ fan-in-2 product gates and a tree of $nu - 1$ fan-in-2 XOR gates, costing exactly $4 nu - 2$ incoming wires). Then for every $(s, X)$, with $B_E (s, X, Z) := EE[chi(E(s, X, Z))] = 1 - 2 Pr[E(s, X, Z) = 1]$,_
$ EE_(Z ~ FF_2^nu) [B_E (s, X, Z) dot chi(chevron.l pi_s X, Z chevron.r)] = Pr[Q'(s, X) = pi_s X] >= 2^(-2 s_max m) Pr[Q(s, X) = pi_s X]. $

*Proof.* By Lemma 2.1(3), $rho'_(s, X) succ.eq 2^(-2 s_max m) rho_(s, X)$. Projecting onto the computational basis state $|pi_s X chevron.r chevron.l pi_s X|$ (a positive semidefinite operator!) yields
$ Pr[Q'(s, X) = pi_s X] &= chevron.l pi_s X | rho'_(s, X) | pi_s X chevron.r \ &>= 2^(-2 s_max m) chevron.l pi_s X | rho_(s, X) | pi_s X chevron.r = 2^(-2 s_max m) Pr[Q(s, X) = pi_s X]. $
On the other hand, for every fixed realization $Y in FF_2^nu$ of $Q'(s, X)$,
$ EE_(Z ~ FF_2^nu) [chi(chevron.l Y, Z chevron.r xor chevron.l pi_s X, Z chevron.r)] = EE_(Z ~ FF_2^nu) [(-1)^(chevron.l Y xor pi_s X, Z chevron.r)] = bb(1)[Y = pi_s X] >= 0. $
Averaging over $Y ~ Q'(s, X)$ gives $EE_Z [B_E (s, X, Z) dot chi(chevron.l pi_s X, Z chevron.r)] = Pr[Q'(s, X) = pi_s X]$. Because $bb(1)[Y = pi_s X] >= 0$ pointwise, the junk state $sigma_junk (s, X)$ contributes a *non-negative* quantity and cannot cancel the bias. #h(1fr) $square$

= Proof of Theorem 1: Quantum-to-signed-sum reduction (`lem:q-gapp`)

Theorem 1(a) generalizes `000145` \[2\] Theorem 6.3 and §11 directly to bounded signed sums $P(x) = 2^(-r) sum_(y in {0, 1}^m) C(x, y) in [-1, 1]$ with tracked dyadic scale $0 <= r <= m <= size(C) <= b_t^(c_0) nu$ (scaling up any exceeding exponent $r$ to $m$ via dummy witness bits, with no arbitrary real-scale factors). In `000145`'s correlation-bound recursion (which yields universal constants $c_0 > 0$, $L >= 2$, $epsilon_0 = L^(-15)$, and an existential hard index $j in {1, dots, t}$ for every admissible power-of-two $nu$), the bounded signed-sum class is closed under restriction and multiplication; forming $G_a (X, Y) = (EE_Z [P(a, X, Z) (-1)^(chevron.l Y, Z chevron.r)])^2$ via two independent witness/mask copies $(y, Z)$ and $(y', Z')$ doubles size and witness length, and Jensen's inequality together with Parseval's identity yields $sum_Y G_a (X, Y) = EE_Z [P(a, X, Z)^2] <= 1$, so `NormLE G 1` suffices throughout the induction without passing through `000139`'s different exponent.

We now prove Theorem 1(b) via our quantum-to-signed-sum lemma (`lem:q-gapp`, lifting `000139` \[1\] Lemma 20.2 to arbitrary continuous 2-qubit gates and arbitrary quantum advice), contradicting Theorem 1(a) on the *exact same* family $F_(L, j, nu')$ (with power-of-two $nu' = 2 k nu$) without changing $L$.

*Lemma 3.1 (`lem:q-gapp`, lifting `000139` \[1\] Lemma 20.2: Advice-free trace-power and unbiased rounding reduction).* _Let $Q$ be a 2-qubit quantum circuit of size $G$ (with arbitrary continuous 2-qubit unitary or CPTP gates) and arbitrary quantum advice $rho_adv$ on $a <= 2G + 1$ qubits, and let $B_Q (x) = 1 - 2 Pr[Q(x) = 1] in [-1, 1]$. Suppose_
$ beta := abs(EE_x [B_Q (x) dot chi(F_(L, j, nu) (x))]) >= 2^(-epsilon_0 nu \/ 2). $
_Let $k := 2^(ceil(log_2 (ceil(4 a \/ (epsilon_0 nu)) + 1)))$ (rounded up to a power of two) and $nu' := 2 k nu$ (an admissible power of two). Then there exists a bounded signed sum $hat(P) : ({0, 1}^(N(nu)))^(2k) -> [-1, 1]$ of classical fan-in-2 circuit size $O(k G dot log(G \/ (epsilon_0 nu) + 2))$ (with dyadic scale $2^(-r)$ and $0 <= r <= m <= size$) such that_
$ abs(EE_(x_1, dots, x_(2k)) [hat(P)(x_1, dots, x_(2k)) dot chi(F_(L, j, nu') (x_1, dots, x_(2k)))]) >= 2^(-frac(7, 8) epsilon_0 nu') > 2^(-epsilon_0 nu'). $

*Proof.* We proceed in three steps.

_Step 1 (Stinespring purification and convexity of advice)._ Purifying each 2-qubit CPTP gate to an isometry on at most $2 + 4 = 6$ qubits (equivalently $O(1)$ 2-qubit unitaries with fresh $|0 chevron.r$ ancillas) increases the gate count by at most a constant factor, so we may assume $Q$ is a pure unitary circuit of $G' = O(G)$ 2-qubit unitaries $U_1, dots, U_(G')$. By linearity of expectation over mixed states, the correlation $beta$ is maximized at a pure advice state $|psi chevron.r in (CC^2)^(times.o a)$. Let $O_x := chevron.l x, 0 | U^dagger Z_1 U | x, 0 chevron.r$ be the induced Hermitian contraction ($norm(O_x)_opnorm <= 1$) on the advice register $(CC^2)^(times.o a)$, where $Z_1 = |0 chevron.r chevron.l 0| - |1 chevron.r chevron.l 1|$, so $B_Q (x) = 1 - 2 Pr[Q(x) = 1] = chevron.l psi | O_x | psi chevron.r$. Define the Hermitian operator
$ A := EE_x [chi(F_(L, j, nu) (x)) O_x]. $
Then $beta = |chevron.l psi | A | psi chevron.r| <= norm(A)_opnorm$.

_Step 2 (Advice elimination via $2k$-th trace power and real part $Re Tr$)._ Because $A$ is Hermitian on a space of dimension $2^a$, $Tr(A^(2k))$ is real and non-negative. Note that although the *expectation* $Tr(A^(2k))$ is real, an individual trace $Tr(O_(x_1) dots.c O_(x_(2k)))$ of Hermitian contractions can be complex (for instance, the Pauli product $X Y Z I$ has trace $2 i$). Taking real parts term-by-term preserves the expectation and ensures every summand lies in $[-1, 1]$:
$ beta^(2k) <= norm(A)_opnorm^(2k) <= Tr(A^(2k)) = 2^a dot EE_(x_1, dots, x_(2k)) [chi(xor.big_(i=1)^(2k) F_(L, j, nu) (x_i)) dot P_(2k) (x_1, dots, x_(2k))], $
where
$ P_(2k) (x_1, dots, x_(2k)) := 2^(-a) Re Tr(O_(x_1) O_(x_2) dots.c O_(x_(2k))) in [-1, 1] $
is *real-valued* and *completely independent of the advice $|psi chevron.r$*. Since $beta >= 2^(-epsilon_0 nu \/ 2)$ and $a <= (epsilon_0 \/ 4) k nu = (epsilon_0 \/ 8) nu'$, dividing by $2^a$ yields
$ EE_(x_1, dots, x_(2k)) [P_(2k) (x_1, dots, x_(2k)) dot chi(F_(L, j, nu') (x_1, dots, x_(2k)))] >= 2^(-a) dot 2^(-epsilon_0 nu' \/ 2) >= 2^(-frac(5, 8) epsilon_0 nu'). $

_Step 3 (Unbiased $h$-bit randomized rounding, phase filtering mod 4, and Feynman path sum)._ Set $h := ceil(log_2 (128 G' \/ (epsilon_0 nu))) + 6 = O(log(G \/ (epsilon_0 nu) + 2))$. Each of the $4 k G'$ occurrences of a 2-qubit unitary $U_g$ in the product $O_(x_1) dots.c O_(x_(2k))$ is a $4 times 4$ matrix with entries in the unit disk. For each occurrence independently, apply *unbiased entrywise randomized rounding* to the $h$-bit dyadic grid $2^(-h) (ZZ + i ZZ)$: each real or imaginary part $u = 2^(-h) (m + theta)$ ($m in ZZ, theta in [0, 1)$) is rounded to $2^(-h) (m + 1)$ with probability $theta$ and to $2^(-h) m$ with probability $1 - theta$. Let $tilde(P)_(2k) := 2^(-a) Re Tr(tilde(O)_(x_1) dots.c tilde(O)_(x_(2k)))$ denote the resulting real-part trace-product function. By independence across all $4 k G'$ matrix factors and linearity of $Re$, $EE_("round") [tilde(P)_(2k) (x_1, dots, x_(2k))] = P_(2k) (x_1, dots, x_(2k))$ *identically* for every input tuple! By averaging, there exists a deterministic choice of $h$-bit dyadic matrices achieving correlation $>= 2^(-frac(5, 8) epsilon_0 nu')$ with $F_(L, j, nu')$.

Moreover, for *every* realization of the rounding, each entry perturbation has magnitude at most $sqrt(2) dot 2^(-h)$, so each $4 times 4$ matrix perturbation has operator norm at most $4 sqrt(2) dot 2^(-h) <= 8 dot 2^(-h)$. Hence every rounded matrix has operator norm at most $1 + 8 dot 2^(-h) <= exp(8 dot 2^(-h))$, and across all $4 k G'$ factors,
$ abs(tilde(P)_(2k) (x_1, dots, x_(2k))) <= exp(32 k G' dot 2^(-h)) <= exp((epsilon_0 \/ 4) k nu ln 2) = 2^(epsilon_0 nu' \/ 8) =: M_("round"). $
Setting $hat(P) := tilde(P)_(2k) \/ M_("round") in [-1, 1]$ (rounding $M_("round")$ up to a power of two to maintain a tracked dyadic scale $lambda = 2^(-r)$) gives correlation at least $2^(-frac(5, 8) epsilon_0 nu' - frac(1, 8) epsilon_0 nu' - 1) >= 2^(-frac(7, 8) epsilon_0 nu') > 2^(-epsilon_0 nu')$.

Finally, expand $hat(P)$ as its Feynman path sum over the $4 k G'$ rounded $h$-bit dyadic matrices (summing over the uniform trace index $u in {0, 1}^a$, the intermediate basis states of each gate, and a 1-bit real/imaginary selector $phi_t in {0, 1}$ per factor representing $1$ or $i$). To extract the exact real part $Re$, the circuit tracks the accumulated phase $Phi = sum_t phi_t mod 4$ (costing $O(k G')$ fan-in-2 gates): paths with $Phi equiv 0 mod 4$ keep their sign, paths with $Phi equiv 2 mod 4$ negate their sign, and odd-phase paths ($Phi in {1, 3} mod 4$, purely imaginary) output $0$ ($c_+ = c_- = 0$). For each gate occurrence, its retrieved $h$-bit signed integer real/imaginary part $M in {-2^h, dots, 2^h}$ is represented as $sum_(b in {0, 1}^h) bb(1)[b < |M|] dot sgn(M)$, which requires only $O(h)$ fan-in-2 gates to evaluate. The total classical circuit size (and witness length $m <= size$) of the resulting bounded signed sum $hat(P) in [-1, 1]$ is therefore $O(k G' dot h) = O(k G dot log(G \/ (epsilon_0 nu) + 2))$. #h(1fr) $square$

*Proof of Theorem 1(b).* Let $c'_0 < c_0$, and suppose for contradiction that a 2-qubit quantum circuit $Q$ of size $G <= b_t^(c'_0) nu$ with arbitrary quantum advice has bias correlation $>= 2^(-epsilon_0 nu \/ 2)$ with $F_(L, j, nu)$. By Lemma 3.1, there exists a bounded signed sum $hat(P) in [-1, 1]$ of size
$ O(k G dot log(G \/ (epsilon_0 nu) + 2)) = O(k dot b_t^(c'_0) nu dot log b_t) = O(b_t^(c'_0) (log b_t) dot nu') $
(since $nu' = 2 k nu$) whose correlation with $F_(L, j, nu')$ exceeds $2^(-epsilon_0 nu')$. For all sufficiently large $t$, $O(b_t^(c'_0) log b_t) <= b_t^(c_0)$, directly contradicting Theorem 1(a) on $F_(L, j, nu')$. #h(1fr) $square$

= Two-stage Stinespring + batched lookup and proof of Theorem 2

We now prove our headline wire lower bound (Theorem 2) and its input-dependent preprocessing corollary (Corollary 2.1). The technical engine is a two-stage reduction from arbitrary-gate, bounded-fan-in quantum circuits with advice to bounded signed sums.

*Lemma 4.1 (Two-stage Stinespring + batched-lookup reduction).* _Let $E$ be a single-output arbitrary-depth quantum circuit with arbitrary quantum advice $rho_adv$ on $a <= W + nu$ qubits (accounting for both advice qubits entering gates and any direct advice-to-output wires), composed of $G <= W$ arbitrary multi-qubit-to-$s_max$-qubit CPTP channels ($s_max = O(1)$), where every gate $g$ has fan-in $r_g <= q$ and total wire count is $W = sum_(g=1)^G r_g$. Suppose_
$ beta := abs(EE_x [B_E (x) dot chi(F_(L, j, nu) (x))]) >= 2^(-epsilon_0 nu \/ 8), $
_where $B_E (x) = 1 - 2 Pr[E(x) = 1]$. Let $k := 2^(ceil(log_2 (ceil(4 (W + nu) \/ (epsilon_0 nu)) + 1)))$ (rounded up to a power of two), $U_2 := 2^(2 q + 2 s_max)$, $nu_1 := 2 k nu$, and $nu_2 := U_2 nu_1$ (both admissible powers of two). Then there exists a bounded signed sum $hat(P)_("batch") in [-1, 1]$ (with dyadic scale $2^(-r)$ and $0 <= r <= m <= size$) whose correlation with $F_(L, j, nu_2)$ exceeds $2^(-epsilon_0 nu_2)$ and whose classical fan-in-2 circuit size is:_
- _$O(((W + nu) \/ nu) dot (q + log((W + nu) \/ (epsilon_0 nu) + 2)) dot nu_2)$ via AKS sorting networks \[6\];_
- _$O(((W + nu) \/ nu) dot q dot (q + log((W + nu) \/ (epsilon_0 nu) + 2)) dot nu_2)$ via Batcher sorting networks \[7\]._

*Proof.* We execute the two stages in sequence.

_Stage 1 (Stinespring dilation, $2^(-(W + nu))$ advice removal with zero $2^q$ blowup, and unbiased $h$-bit rounding)._
1. *Stinespring dilation ($r_g -> r_g + 2 s_max$):* Each gate $cal(E)_g : cal(L)((CC^2)^(times.o r_g)) -> cal(L)((CC^2)^(times.o s_g))$ ($r_g <= q$, $s_g <= s_max$) has Kraus rank at most $d_("in") d_("out") = 2^(r_g + s_g)$, hence admits a Stinespring isometry
   $ V_g : (CC^2)^(times.o r_g) -> (CC^2)^(times.o s_g) times.o (CC^2)^(times.o (r_g + s_g)) = (CC^2)^(times.o (r_g + 2 s_g)), $
   using $2 s_g <= 2 s_max$ fresh $|0 chevron.r$ ancillas per gate (with the $(r_g + s_g)$-qubit environment register traced out at the end). As a matrix, $V_g$ has dimensions $2^(r_g + 2 s_g) times 2^(r_g)$ and therefore exactly
   $ T_g := 2^(2 r_g + 2 s_g) <= 2^(2 q + 2 s_max) = U_2 $
   complex entries, each of magnitude at most $1$.
2. *Advice removal ($2^(-(W + nu))$ with zero $2^q$ blowup):* By convexity, take $rho_adv = |psi chevron.r chevron.l psi|$ pure on $a <= W + nu$ qubits, and let $O_x$ be the Hermitian contraction ($norm(O_x)_opnorm <= 1$) on $(CC^2)^(times.o a)$ with $B_E (x) = 1 - 2 Pr[E(x) = 1] = chevron.l psi | O_x | psi chevron.r$. Setting $A := EE_x [chi(F_(L, j, nu) (x)) O_x]$, we have $norm(A)_opnorm >= beta >= 2^(-epsilon_0 nu \/ 8)$. Taking the $2k$-th trace power and taking the real part $Re Tr$ term-by-term exactly as in Lemma 3.1 gives the *real-valued, advice-free* function $P_(2k) (x_1, dots, x_(2k)) := 2^(-a) Re Tr(O_(x_1) dots.c O_(x_(2k))) in [-1, 1]$ satisfying
   $ EE[P_(2k) dot chi(F_(L, j, nu_1))] >= 2^(-a) beta^(2k) >= 2^(-(W + nu) - frac(1, 4) epsilon_0 k nu). $
   Crucially, the advice-removal factor $2^(-a) >= 2^(-(W + nu))$ has *zero $2^q$ blowup*: since $k >= ceil(4 (W + nu) \/ (epsilon_0 nu)) + 1$ (rounded up to a power of two, losing at most a factor $2$ in $k$), we have $W + nu <= (epsilon_0 \/ 4) k nu$, so $EE[P_(2k) dot chi(F_(L, j, nu_1))] >= 2^(-frac(1, 2) epsilon_0 k nu) = 2^(-frac(1, 4) epsilon_0 nu_1)$.
3. *Unbiased randomized rounding ($h = O(q + log((W + nu) \/ (epsilon_0 nu) + 2))$):* Set
   $ h := q + s_max + ceil(log_2 (128 (W + nu) \/ (epsilon_0 nu))) + 4 = O(q + log((W + nu) \/ (epsilon_0 nu) + 2)). $
   (In Theorem 2, $q = Theta(W \/ nu) = Theta((log n)^c) >> log log n$, so $h = O(q)$.) Independently for each of the $4k$ occurrences $r in {1, dots, 4k}$ of each isometry $V_g$ in $O_(x_1) dots.c O_(x_(2k))$, apply unbiased entrywise randomized rounding to the $h$-bit dyadic grid $2^(-h) (ZZ + i ZZ)$, obtaining $tilde(V)_g^((r))$ and $tilde(P)_(2k) := 2^(-a) Re Tr(tilde(O)_(x_1) dots.c tilde(O)_(x_(2k)))$. By independence across all $4k G$ factors and linearity of $Re$, $EE_("round") [tilde(P)_(2k)] = P_(2k)$ identically; fix a deterministic realization achieving correlation $>= 2^(-frac(1, 4) epsilon_0 nu_1)$ with $F_(L, j, nu_1)$. For every realization, each perturbation $Delta_g^((r)) = tilde(V)_g^((r)) - V_g$ has Frobenius norm—and hence operator norm—at most $sqrt(2 T_g) dot 2^(-h) = sqrt(2) dot 2^(r_g + s_g - h) <= sqrt(2) dot 2^(q + s_max - h)$, so
   $ abs(tilde(P)_(2k)) <= exp(4 k W dot sqrt(2) dot 2^(q + s_max - h)) <= 2^(epsilon_0 nu_1 \/ 16) =: M_("round"). $
   Hence $hat(P)_(2k) := tilde(P)_(2k) \/ M_("round") in [-1, 1]$ (rounding $M_("round")$ up to a power of two for a tracked dyadic scale) has correlation $>= 2^(-frac(3, 8) epsilon_0 nu_1)$ with $F_(L, j, nu_1)$.

_Stage 2 ($U_2 = 2^(2 q + 2 s_max)$ copies and $T_g$-batched lookup via AKS / Batcher)._
Take $U_2 = 2^(2 q + 2 s_max)$ independent copies of $hat(P)_(2k)$ on independent inputs $bold(x)^((1)), dots, bold(x)^((U_2))$ and define
$ hat(P)_("batch") (bold(x)^((1)), dots, bold(x)^((U_2))) := product_(u=1)^(U_2) hat(P)_(2k) (bold(x)^((u))) in [-1, 1]. $
By independence, its correlation with $F_(L, j, nu_2) = xor.big_(u=1)^(U_2) F_(L, j, nu_1) (bold(x)^((u)))$ is at least
$ (2^(-frac(3, 8) epsilon_0 nu_1))^(U_2) = 2^(-frac(3, 8) epsilon_0 nu_2) > 2^(-epsilon_0 nu_2). $

We now evaluate the Feynman path sum of $hat(P)_("batch")$ using a single classical fan-in-2 circuit (filtering phases modulo $4$ per copy to extract $Re$ exactly, as in Lemma 3.1). For each step $r in {1, dots, 4k}$ and each gate $g in {1, dots, G}$, all $U_2$ copies query the *same* $h$-bit dyadic lookup table $tilde(V)_g^((r))$ of size $T_g = 2^(2 r_g + 2 s_g)$ (which divides $U_2$). Partition the $U_2$ copies into $U_2 \/ T_g$ independent batches of size $T_g$. Within each batch, merge the $T_g$ query keys (each of bit-length $2 r_g + 2 s_g$) with the $T_g$ table entries (each carrying a $(2 r_g + 2 s_g)$-bit key and a $2 h$-bit complex payload), sort the $2 T_g$ items by key, propagate each table entry to adjacent matching queries via a linear scan, and un-sort back to query order:
- *AKS sorting network \[6\]:* Sorting $2 T_g$ items uses $O(T_g log T_g) = O(T_g r_g)$ comparators; each comparator compares $(2 r_g + 2 s_g)$-bit keys and swaps $(2 r_g + 2 s_g + 2 h)$-bit records, costing $O(r_g + h)$ fan-in-2 gates. Across all $U_2 \/ T_g$ batches, gate $g$ at step $r$ costs
  $ (U_2 \/ T_g) dot O(T_g r_g (r_g + h)) = O(U_2 r_g (r_g + h)) = O(U_2 r_g (q + log((W + nu) \/ (epsilon_0 nu) + 2))). $
- *Batcher sorting network \[7\]:* Sorting $2 T_g$ items uses $O(T_g log^2 T_g) = O(T_g r_g^2)$ comparators, costing $O(U_2 r_g^2 (r_g + h)) <= O(U_2 r_g q (q + log((W + nu) \/ (epsilon_0 nu) + 2)))$ fan-in-2 gates across all $U_2 \/ T_g$ batches.

Finally, converting each retrieved $h$-bit signed integer real/imaginary part $M$ into the ${-1, 0, +1}$ signed-sum summand $bb(1)[b < |M|] dot sgn(M)$ and tracking phase mod $4$ costs $O(h)$ fan-in-2 gates per gate-copy pair, summing to $O(4 k G U_2 h) <= O(4 k U_2 W h)$ (dominated by the sorting cost since $r_g >= 1$). Summing over $r = 1, dots, 4k$ and $g = 1, dots, G$ (using $sum_g r_g = W$ and $nu_2 = 2 k U_2 nu$) gives total fan-in-2 circuit size (with witness length $<= size$):
- $O(k U_2 (W + nu) (q + log((W + nu) \/ (epsilon_0 nu) + 2))) = O(((W + nu) \/ nu) (q + log((W + nu) \/ (epsilon_0 nu) + 2)) nu_2)$ for AKS;
- $O(k U_2 (W + nu) q (q + log((W + nu) \/ (epsilon_0 nu) + 2))) = O(((W + nu) \/ nu) q (q + log((W + nu) \/ (epsilon_0 nu) + 2)) nu_2)$ for Batcher. #h(1fr) $square$

*Proof of Theorem 2.* Fix any constant $c < c_0 \/ 2$ (for AKS; or $c < c_0 \/ 3$ for Batcher), and suppose for contradiction that for arbitrarily large $n$ there exists an arbitrary-depth quantum circuit $Q$ with arbitrary quantum advice $rho_adv$, arbitrary multi-qubit-to-$s_max$-qubit CPTP channels ($s_max = O(1)$), and total wires $W <= n (log n)^c$ such that $Pr_(s, X) [Q(s, X) = pi_s X] >= 2^(-epsilon_0 nu \/ 16)$ (where $nu = Theta(n)$ for the worst-case explicit selector, or $nu = Theta(n \/ log log n)$ after conditioning to the hard index $j$ in the $t$-level independent average-case construction of Remark 1.1).

First observe that $W = Omega(nu)$ automatically: if $d$ bits of $X$ are unread by $Q$ (neither entering any gate nor routed directly to an output wire), then averaging over the uniform mask $Z in FF_2^nu$ in the Goldreich–Levin inner product forces the corresponding $d$ coordinates of $Z$ to zero for any non-vanishing Fourier term, capping the correlation (and hence $Pr[Q(s, X) = pi_s X]$) by $2^(-d)$. Since at most $W + 1$ bits of $X$ can be used by a single-output circuit (or $W + nu$ bits in a $nu$-output circuit; indeed, for $Phi_n (s, X) = pi_s X$, $pi_s$ mixes coordinates so any $d$ unread bits of $X$ cap success probability by $2^(-d)$), $Pr[Q(s, X) = pi_s X] >= 2^(-epsilon_0 nu \/ 16)$ forces $W = Omega(nu)$.

Set the fan-in threshold
$ q := max(2, ceil((32 s_max W) / (epsilon_0 nu))) = Theta(W / nu) = O((log n)^c log log n). $
Because $sum_g r_g = W$, the number of *wide* gates ($r_g > q$) is at most
$ m <= W / q <= (epsilon_0 nu) / (32 s_max). $
Replace all $m$ wide gates by completely depolarizing channels $cal(D)_(mix, s_g)$ via Lemma 2.1 (deleting their incoming wires and preparing fresh maximally mixed states on their outputs) to obtain $Q'$, and compose $Q'$ with the Goldreich–Levin inner-product circuit $E(s, X, Z) = chevron.l Q'(s, X), Z chevron.r mod 2$ (adding exactly $4 nu - 2$ incoming wires from $nu$ fan-in-2 product gates and $nu - 1$ fan-in-2 XOR gates, so total wires $W' <= W + 4 nu - 2 = O(W)$ and all gates have fan-in $<= q$ since $q >= 2$). By Proposition 2.3,
$ EE_(s, X, Z) [B_E (s, X, Z) dot chi(F_(L, j, nu) (s, X, Z))] = Pr_(s, X) [Q'(s, X) = pi_s X] >= 2^(-2 s_max m) dot 2^(-epsilon_0 nu \/ 16) >= 2^(-epsilon_0 nu \/ 8). $
Apply Lemma 4.1 to $E$. Because $q = Theta(W \/ nu) >> log((W' + nu) \/ (epsilon_0 nu) + 2)$, we have $q + log((W' + nu) \/ (epsilon_0 nu) + 2) = O(q)$, so Lemma 4.1 yields a bounded signed sum $hat(P)_("batch") in [-1, 1]$ with correlation $> 2^(-epsilon_0 nu_2)$ with $F_(L, j, nu_2)$ and circuit size:
- $O((W' q \/ nu) nu_2) = O((log n)^(2 c) (log log n)^2 nu_2)$ via AKS;
- $O((W' q^2 \/ nu) nu_2) = O((log n)^(3 c) (log log n)^3 nu_2)$ via Batcher.

Instantiating Theorem 1(a) at $b_t = Theta(log n)$, for all sufficiently large $n$ we have $O((log n)^(2 c) (log log n)^2) <= b_t^(c_0)$ whenever $c < c_0 \/ 2$ (and $O((log n)^(3 c) (log log n)^3) <= b_t^(c_0)$ whenever $c < c_0 \/ 3$), contradicting Theorem 1(a) on $F_(L, j, nu_2)$. #h(1fr) $square$

*Proof of Corollary 2.1 (Input-dependent quantum preprocessing: product vs. entangled).*
- *Product preprocessing state ($a_("pre") <= epsilon_0 nu \/ 32$):* If $rho_(s, X)$ is an arbitrary input-dependent state on $a_("pre") <= epsilon_0 nu \/ 32$ qubits in product with $rho_adv$, then $rho_(s, X) prec.eq I_(2^(a_("pre"))) = 2^(a_("pre")) (I \/ 2^(a_("pre")))$. Replacing $rho_(s, X)$ by the input-independent state $I \/ 2^(a_("pre"))$ multiplies the output density matrix by at least $2^(-a_("pre")) >= 2^(-epsilon_0 nu \/ 32)$ in the Loewner order.
- *Entangled fixed-marginal preprocessing state ($a_("pre") <= epsilon_0 nu \/ 64$):* If the input-dependent preprocessing register $A$ ($a_("pre")$ qubits) may be arbitrarily *entangled* with the fixed-marginal advice register $B$ ($rho_B = rho_adv$), a factor $2^(-a_("pre"))$ does not hold in general (for a maximally entangled Bell state on $a_("pre")$ pairs, $rho_(A B) prec.eq 2^(2 a_("pre")) (I_A \/ 2^(a_("pre"))) times.o rho_B$ is tight, losing $2^(-2 a_("pre"))$ rather than $2^(-a_("pre"))$). Viewing the preparation of $rho_(A B)$ as a channel on $A$ conditioned on $B$ (equivalently applying Lemma 2.1 to the $a_("pre")$-qubit output register $A$), we obtain $rho_(A B) prec.eq 2^(2 a_("pre")) (I_A \/ 2^(a_("pre"))) times.o rho_adv$. Halving the qubit budget to $a_("pre") <= epsilon_0 nu \/ 64$ therefore restores the exact same $2^(-2 a_("pre")) >= 2^(-epsilon_0 nu \/ 32)$ Loewner factor.

In both cases, absorbing $2^(-epsilon_0 nu \/ 32)$ into the wide-gate replacement budget by tightening the fan-in threshold to $q := max(2, ceil((64 s_max W) \/ (epsilon_0 nu)))$ (so $m <= (epsilon_0 nu) \/ (64 s_max)$) leaves $Pr[Q'(s, X) = pi_s X] >= 2^(-epsilon_0 nu \/ 8)$ and the rest of the proof of Theorem 2 unchanged. #h(1fr) $square$

= Proof of Theorem 3: Single-output fan-in/wire tradeoffs

We now prove both parts of Theorem 3, highlighting the AKS $c_0 \/ 2$ improvement over `000145` \[2\], the exact/worst-case restriction for Theorem 3(1) (Remark 1.2), and the exact acceptance-probability / low-error / $S = 1$ (and $ell_1$-bounded linear combination) semantics for quantum circuits.

*Proof of Theorem 3.* Let $f_n in Pclass$ be the explicit selector function embedding $F_(L, j, nu)$ ($nu = Theta(n)$, $b_t = Theta(log n)$), and choose $epsilon := (epsilon_0 nu) \/ (16 n) = Theta(epsilon_0)$.

_(1) Classical $MAJ_(2^(epsilon n)) compose cal(C)_(q, W)$ via AKS (exact/worst-case)._ Suppose $M = MAJ_S (C_1, dots, C_S)$ with $S <= 2^(epsilon n)$ and $C_i in cal(C)_(q, W)$ computes $f_n$ *exactly (worst-case)* on every input (if $S$ is even, pad by a single constant tie-breaker voter so $S' = S + 1$ is odd and ties never occur). Fixing the selector input to the existential hard index $j$ yields an exact $MAJ_(S')$ circuit for $F_(L, j, nu)$. By the Discriminator Lemma \[8\] (applied to exact odd-fan-in majority computation), some single circuit $C_i in cal(C)_(q, W)$ satisfies $|EE_x [(1 - 2 C_i (x)) chi(F_(L, j, nu) (x))]| >= 1 \/ S' >= 2^(-epsilon n - 1) >= 2^(-epsilon_0 nu \/ 8)$.

Take $U := 2^q$ independent copies of $C_i$ on independent inputs $x^((1)), dots, x^((U))$ and set $nu' := U nu$. The $U$-fold XOR $xor.big_(u=1)^U C_i (x^((u)))$ has correlation at least $(2^(-epsilon_0 nu \/ 8))^U = 2^(-epsilon_0 nu' \/ 8) > 2^(-epsilon_0 nu')$ with $F_(L, j, nu')$. To simulate $C_i$ on all $U$ copies simultaneously with fan-in-2 gates, for each gate $g$ of fan-in $r_g <= q$ (truth-table size $T_g = 2^(r_g) <= U$), partition the $U$ copies into $U \/ T_g$ batches of size $T_g$ and apply an AKS sorting network to each batch of $2 T_g$ items (keys of length $r_g$, 1-bit payloads): each batch uses $O(T_g log T_g) = O(T_g r_g)$ comparators of size $O(r_g)$, costing $(U \/ T_g) dot O(T_g r_g^2) = O(U r_g^2) <= O(U r_g q)$ fan-in-2 gates. (Equivalently, sorting all $2 U$ items in one AKS network with $r_g$-bit keys directly costs $O(U q dot r_g)$ fan-in-2 gates.) Summing over all gates $g$ gives total fan-in-2 circuit size
$ sum_g O(U r_g q) = O(U W q) = O((W q \/ nu) nu'). $
By Theorem 1(a) on $F_(L, j, nu')$, we must have $(W q \/ nu) = Omega(b_t^(c_0)) = Omega((log n)^(c_0))$, i.e., $W dot q = Omega(n (log n)^(c_0))$. (In particular, for multi-output wide-gate replacement at $q = Theta(W \/ nu)$, replacing Batcher's $O(W q^2)$ from `000145` \[2\] with AKS's $O(W q)$ improves the wire exponent from $c_0 \/ 3$ to $c_0 \/ 2$.)

For the special case $MAJ_(2^(epsilon n)) compose ("arbitrary-depth " MAJ)$, every unbounded-fan-in $MAJ$ gate of fan-in $r_g$ can be computed by a fan-in-2 circuit of size $O(r_g)$ via a 3-to-2 carry-save adder tree followed by a ripple-carry adder. Replacing every internal $MAJ$ gate gives a fan-in-2 circuit ($q = 2$) of total size $O(sum_g r_g) = O(W)$, whence $W = Omega(n (log n)^(c_0))$.

_(2) Quantum bounded-output acceptance-probability thresholds ($S = 1$ and $ell_1$-bounded linear combinations)._ Consider more generally any real linear combination $L(x) := sum_(i=1)^S w_i p_(Q_i) (x)$ with total weight $A := sum_(i=1)^S |w_i| > 0$ (specializing to $S = 1, w_1 = 1, A = 1$ for a single circuit $Q$) where each $Q_i$ is an arbitrary-depth quantum circuit with arbitrary quantum advice $rho_adv$ and arbitrary multi-qubit-to-$s_max$-qubit CPTP channels ($s_max = O(1)$), all of fan-in $<= q$ and total wire count $W <= n (log n)^(c_0)$ (fixing the selector to the hard index $j$). Under the threshold-gap semantics, $L(x) >= tau + gamma$ when $F_(L, j, nu) (x) = 1$ and $L(x) <= tau - gamma$ when $F_(L, j, nu) (x) = 0$ with gap $gamma > 0$ satisfying $2 gamma \/ A - 2^(-nu) >= 2^(-epsilon_0 nu \/ 8)$. (Note that bounding $A = sum_i |w_i|$ explicitly is essential—mere function boundedness $|L(x)| <= 1$ does not bound the constituent weights $w_i$—and that this linear semantics is strictly distinct from a classical $MAJ_S$ over *thresholded* indicators $bb(1)[p_(Q_i) (x) >= tau_i]$, which is non-linear in $p_(Q_i)$.)

Writing $p_(Q_i) (x) = (1 - B_(Q_i) (x)) \/ 2$ with bias $B_(Q_i) (x) = 1 - 2 p_(Q_i) (x)$, we have $(tau - L(x)) dot chi(F_(L, j, nu) (x)) >= gamma$ for *every* $x$. Taking expectations and using $|EE_x [chi(F_(L, j, nu) (x))]| <= 2^(-nu)$ (indeed $< 2^(-epsilon_0 nu)$ by Theorem 1(a) on the constant function $1$, and at most $2^(-nu)$ for the uniform-mask Goldreich–Levin predicate) gives
$ 1 / 2 sum_(i=1)^S |w_i| dot abs(EE_x [B_(Q_i) (x) dot chi(F_(L, j, nu) (x))]) >= gamma - abs(tau - 1 / 2 sum_(i=1)^S w_i) dot 2^(-nu). $
(Note that $|tau - frac(1, 2) sum_i w_i| <= frac(1, 2) A$ whenever the threshold $tau$ lies in the range of $L$, since $p_(Q_i) in [0, 1]$ implies $L(x) - frac(1, 2) sum_i w_i in [-A\/2, A\/2]$.) Dividing by $A \/ 2$ shows that some constituent circuit $Q := Q_i$ satisfies
$ abs(EE_x [B_Q (x) dot chi(F_(L, j, nu) (x))]) >= (2 gamma) / A - 2^(-nu) >= 2^(-epsilon_0 nu \/ 8). $

As in the proof of Theorem 2, unread $X$-bits immediately force $W = Omega(nu)$: if $d$ bits of $X$ are unread by $Q$ (leaving at most $W + 1$ used bits, including any direct output wire), averaging over the uniform mask $Z$ forces the corresponding mask bits to zero, capping the correlation at $2^(-d)$, whence $W + 1 >= (1 - epsilon_0 \/ 8) nu = Omega(nu)$. Applying Lemma 4.1 (AKS) directly to $Q$ gives a bounded signed sum of size
$ O(((W + nu) \/ nu) dot (q + log((W + nu) \/ (epsilon_0 nu) + 2)) dot nu_2) = O((W \/ nu) dot (q + log log n) dot nu_2) $
(since $W = Omega(nu)$ and $W <= n (log n)^(c_0)$ imply $log((W + nu) \/ nu) = O(log log n)$) with correlation $> 2^(-epsilon_0 nu_2)$ with $F_(L, j, nu_2)$. By Theorem 1(a), $W dot (q + log log n) = Omega(n (log n)^(c_0))$. #h(1fr) $square$

= Proof of Theorem 4: Depth-4 $MAJ_S compose ANY_r compose CNF_k$ with $k$-independent constants

We now prove Theorem 4 for exact/worst-case computation, carefully separating the $k$-independent constants ($epsilon_0$, $log_2 3$, $1$) from the $k$-dependent sparsification cap $k <= c (log log n) \/ (log log log n)$, and explaining why arbitrary unbounded-real-weight threshold gates $THR_r^unb$ and modular gates $MOD_m$ are covered with zero weight dependence.

*Lemma 6.1 (Weight-independent Möbius $ell_1$-norm over ${0, 1}^r$).* _Every Boolean function $h : {0, 1}^r -> {0, 1}$ admits a unique integer multilinear expansion $h(z_1, dots, z_r) = sum_(A subset.eq [r]) c_A product_(ell in A) z_ell$ ($c_A in ZZ$) with $ell_1$-norm_
$ norm(c)_1 := sum_(A subset.eq [r]) abs(c_A) <= 3^r. $
_Moreover, for $h in {AND_r, OR_r}$, we have $norm(c)_1 <= 2^r$. In particular, for any unbounded-real-weight linear threshold gate $THR_r^unb$ or any modular gate $MOD_m$ on $r$ Boolean inputs, $norm(c)_1 <= 3^r$ completely independently of the real weights or modulus $m$._

*Proof.* By Möbius inversion on the Boolean lattice $2^([r])$, $c_A = sum_(B subset.eq A) (-1)^(|A| - |B|) h(bb(1)_B) in ZZ$. Since $h(bb(1)_B) in {0, 1}$,
$ sum_(A subset.eq [r]) abs(c_A) <= sum_(A subset.eq [r]) sum_(B subset.eq A) h(bb(1)_B) <= sum_(B subset.eq [r]) sum_(A supset.eq B) 1 = sum_(B subset.eq [r]) 2^(r - |B|) = (1 + 2)^r = 3^r. $
For $AND_r (z) = product_(ell=1)^r z_ell$, $norm(c)_1 = 1 <= 2^r$; for $OR_r (z) = 1 - product_(ell=1)^r (1 - z_ell) = sum_(emptyset != A subset.eq [r]) (-1)^(|A| - 1) product_(ell in A) z_ell$, every $|c_A| <= 1$, so $norm(c)_1 = 2^r - 1 < 2^r$. Because this identity depends *only* on the truth table $h : {0, 1}^r -> {0, 1}$ on ${0, 1}^r$, it applies verbatim to any $THR_r^unb$ gate (regardless of arbitrarily large or irrational real weights) and any $MOD_m$ gate (regardless of $m$). #h(1fr) $square$

*Proof of Theorem 4.* Let $nu$ be the largest power of two with $3 nu <= n$ (so $nu > n \/ 6$ is an admissible power of two) and $b_t = Theta(log n)$, and let $f_n in Pclass$ be the explicit selector function embedding $F_(L, j, nu)$. Suppose a depth-4 circuit $C = MAJ_S (g_1, dots, g_S)$ computes $f_n$ *exactly (worst-case)* on every input (padding by a constant tie-breaker if $S$ is even so $S' = S + 1$ is odd), where each $g_i = h_i (Phi_(i, 1), dots, Phi_(i, r))$ with $h_i : {0, 1}^r -> {0, 1}$ in $ANY_r$ and each $Phi_(i, ell)$ a $k$-CNF on $n$ variables. Fixing the selector input to the hard index $j$ yields an exact depth-4 circuit for $F_(L, j, nu)$.

_Step 1 (Discriminator Lemma and integer Möbius expansion)._ By the Discriminator Lemma \[8\] for exact odd-fan-in majority computation, some $g_i$ satisfies $|EE_x [(1 - 2 g_i (x)) chi(F_(L, j, nu) (x))]| >= 1 \/ S'$. Since $|EE_x [chi(F_(L, j, nu) (x))]| < 2^(-epsilon_0 nu)$ (by Theorem 1(a) on the constant function $1$), for $S < 2^(epsilon_0 nu \/ 2)$ (otherwise the theorem holds trivially) we have $|EE_x [g_i (x) chi(F_(L, j, nu) (x))]| >= 1 \/ (2 S') - 2^(-epsilon_0 nu - 1) >= 1 \/ (4 S)$. Applying the integer Möbius expansion $g_i (x) = sum_(A subset.eq [r]) c_A product_(ell in A) Phi_(i, ell) (x)$ ($c_A in ZZ$, $norm(c)_1 <= 3^r$) from Lemma 6.1, by averaging some subset $A subset.eq [r]$ satisfies
$ abs(EE_x [Phi(x) dot chi(F_(L, j, nu) (x))]) >= 1 / (4 S dot 3^r), $
where $Phi(x) := product_(ell in A) Phi_(i, ell) (x)$ is a *single* $k$-CNF on $n$ variables (an $AND$ of $k$-clauses)! For $Sigma_4^k$ (where $h_i = OR_r$) or $Pi_4^k$ (where $h_i = AND_r$ of $k$-DNFs, dualized by negating $h_i$ to $OR_r$ of $k$-CNFs), Lemma 6.1 replaces $3^r$ by $2^r$.

_Step 2 (Primary disjoint CNF bound via $k$-independent IPZ sparsification \[9\])._ Set $delta := epsilon_0 \/ 12$, a universal constant *completely independent of $k$*. Applying the Impagliazzo–Paturi–Zane Sparsification Lemma \[9\] (in its primary disjoint decision-tree form, where each branch fixes literals so the resulting sub-CNFs have pairwise disjoint satisfying sets) to the single $k$-CNF $Phi$ obtained after integer Möbius expansion, $Phi$ decomposes pointwise as
$ Phi(x) = sum_(u=1)^T Phi_u (x), $
where $T <= 2^(delta n) = 2^(epsilon_0 n \/ 12)$ and every $Phi_u$ is a $k$-CNF with at most $C_IPZ (k, delta) dot n$ clauses, where $C_IPZ (k, delta) <= (C_1 k \/ delta)^(3 k)$ for a universal constant $C_1 > 0$. By averaging over $u in {1, dots, T}$, there exists a single $k$-CNF $Phi_u$ such that
$ abs(EE_x [Phi_u (x) dot chi(F_(L, j, nu) (x))]) >= 1 / (4 S dot 3^r dot 2^(epsilon_0 n \/ 12)) $
(with $2^r$ in place of $3^r$ for $Sigma_4^k$ and $Pi_4^k$).

_Step 3 ($k$-dependent cap and contradiction with Theorem 1(a))._ Each $Phi_u$ has fan-in-2 circuit size at most
$ O(k dot C_IPZ (k, delta) dot n) <= (C_2 k \/ epsilon_0)^(3 k) dot n. $
Choose $c > 0$ sufficiently small relative to $c_0$ (specifically $c < c_0 \/ 4$). Whenever $k <= c (log log n) \/ (log log log n)$ and $n >= n_0 (k)$ is sufficiently large, we have
$ (C_2 k \/ epsilon_0)^(3 k) = 2^(3 k log_2 (C_2 k \/ epsilon_0)) <= 2^((c_0 \/ 2) log_2 log_2 n) = (log n)^(c_0 \/ 2) <= b_t^(c_0) / 6, $
so $Phi_u$ has fan-in-2 circuit size $<= b_t^(c_0) nu$ (since $nu > n \/ 6$). By Theorem 1(a) applied to the ${0, 1}$-valued circuit $Phi_u$,
$ 1 / (4 S dot 3^r dot 2^(epsilon_0 n \/ 12)) <= abs(EE_x [Phi_u (x) dot chi(F_(L, j, nu) (x))]) < 2^(-epsilon_0 nu). $
Taking base-2 logarithms and using $nu > n \/ 6$ gives
$ log_2 S + (log_2 3) r > epsilon_0 (nu - n / 12) - 2 > epsilon_0 (n / 6 - n / 12) - 2 = epsilon_0 / 12 n - 2. $
For $Sigma_4^k$ and $Pi_4^k$, $3^r$ is replaced by $2^r$, yielding $log_2 S + r >= (epsilon_0 \/ 12) n - 2$. Finally, substituting $S = 2^(epsilon n)$ and $r = epsilon' n$ with $epsilon + (log_2 3) epsilon' < epsilon_0 \/ 12$ rules out exact computation by both $MAJ_(2^(epsilon n)) compose THR_(epsilon' n)^unb compose CNF_k$ and $MAJ_(2^(epsilon n)) compose MOD_m^((epsilon' n)) compose CNF_k$ for all sufficiently large $n$. #h(1fr) $square$

*Remark 6.2 (Exact role of $k$ in Theorem 4).* It is worth emphasizing the sharp separation of parameter dependencies in Theorem 4: neither the hardness constant $epsilon_0 = L^(-15)$ nor the tradeoff slopes ($log_2 3$ for $ANY_r$, $1$ for $Sigma_4^k \/ Pi_4^k$) degrade with $k$. The width $k$ enters *exclusively* through the IPZ clause-density factor $(C_2 k \/ epsilon_0)^(3 k)$, which determines the upper cap $k <= c (log log n) \/ (log log log n)$ (equivalently, the threshold input length $n_0 (k)$ above which $(C_2 k \/ epsilon_0)^(3 k) <= b_t^(c_0) \/ 6$).

= Partial formal verification in Lean 4.36

To provide machine-checked assurance for the core algebraic, combinatorial, and Hilbert-space lemmas underlying Theorems 1–4, we carried out a *partial formalization* of 17 theorems in Lean 4.36 (`QuantumArbitraryWires.lean`, `namespace QuantumArbitraryWires`), which builds cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]` only. Table 2 maps all 17 verified Lean theorems to the corresponding results in this paper.

#block(breakable: false)[
#align(center)[
#set text(size: 9.8pt)
#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper result*], [*Verified Lean 4.36 theorems (`QuantumArbitraryWires.lean`)*], [*Count*],
  [Lemma 2.1 (Choi-order Cauchy–Schwarz & Schmidt rank $r <= d_("out")$)], [`choi_schmidt_quadratic_le_rank`, `choi_psd_domination`], [2],
  [Lemma 2.1(3) (Sequential wide-gate domination $4^(-m) >= 2^(-epsilon_0 nu \/ 2)$)], [`wide_gate_domination_pow`, `wide_gate_scaled_prob_nonneg`], [2],
  [Proposition 2.3 (Exact uniform-$Z$ indicator & zero negative cancellation)], [`uniform_inner_product_eq_indicator`, `uniform_inner_product_avg_eq_prob`, `uniform_inner_product_nonneg`], [3],
  [Theorem 2 (Wide-gate counting bound $<= epsilon_0 nu \/ 4$)], [`wide_gate_count_le`, `wide_gate_count_le_eps_nu`], [2],
  [Theorem 2 & 3 (Two-stage AKS $c_0 \/ 2$ and Batcher $c_0 \/ 3$ tradeoffs)], [`aks_exponent_bound`, `batcher_exponent_bound`], [2],
  [Lemma 6.1 (Exact Möbius inversion on ${0, 1}^r$, $ell_1 <= 3^r$, $OR_r \/ AND_r <= 2^r$)], [`mobius_inversion_bool`, `mobius_coeff_abs_le`, `mobius_l1_norm_le_three_pow`, `or_mobius_l1_norm_le_two_pow`, `and_mobius_l1_norm_le_two_pow`], [5],
  [Theorem 4 (Depth-4 tradeoff $log_2 S + (log_2 3) r >= (epsilon_0 \/ 12) n - 2$)], [`depth4_tradeoff_ineq`], [1],
)
]
]

_Scope of formalization._ This is explicitly a *partial formalization* verifying the 17 core algebraic, combinatorial, and Hilbert-space lemmas listed in Table 2; it does *not* formalize the full `000139`/`000145` correlation-bound recursion, AKS/Batcher sorting network constructions, IPZ sparsification, or Turing-machine complexity-class definitions, which are proved or invoked in the paper text.

= Conclusion

We have lifted the `000139`–`000145` correlation and wire-lower-bound framework to arbitrary-depth, arbitrary-gate quantum circuits with arbitrary quantum advice, proving unconditional $Omega(n (log n)^c)$ wire lower bounds for $Phi_n (s, X) = pi_s X in Pclass$ ($c < c_0 \/ 2$ via AKS; $c < c_0 \/ 3$ via Batcher), even with an input-dependent quantum preprocessing state (on at most $epsilon_0 nu \/ 32$ qubits in product, or $epsilon_0 nu \/ 64$ qubits when arbitrarily entangled with the fixed-marginal advice register). Along the way, we generalized `000145` Theorem 6.3 / §11 to bounded signed sums and established a constant-exponent correlation bound for 2-qubit quantum circuits with arbitrary quantum advice on the same family $F_(L, j, nu)$ without changing $L$ (Theorem 1), sharpened single-output fan-in/wire tradeoffs for both exact classical $MAJ_(2^(epsilon n)) compose cal(C)_(q, W)$ and single-circuit ($S = 1$) quantum bounded-output acceptance-probability thresholds (Theorem 3), and derived $k$-independent exact depth-4 lower bounds for $MAJ_S compose ANY_r compose CNF_k$ covering unbounded-real-weight threshold gates and modular gates (Theorem 4). Natural open directions include removing the $s_max = O(1)$ output-arity restriction for arbitrary quantum channels and determining whether the AKS exponent $c_0 \/ 2$ can be improved toward $c_0$.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] `anthropics/crypto-notes`, Note `000139`. _Constant-exponent correlation bounds for bounded signed sums in $Pclass$._ 2026. \
\[2\] `anthropics/crypto-notes`, Note `000145`. _Superlinear wire lower bounds for arbitrary-gate, arbitrary-depth classical circuits._ 2026. \
\[3\] E. Viola. _New lower bounds for circuits with arbitrary gates._ Computational Complexity / ECCC, 2024. \
\[4\] L. Chen and E. Viola. _Correlation bounds and circuit lower bounds via signed sums._ 2025. \
\[5\] M.-D. Choi. _Completely positive linear maps on complex matrices._ Linear Algebra and its Applications 10(3), 1975, pp. 285–290. \
\[6\] M. Ajtai, J. Komlós and E. Szemerédi. _An $O(n log n)$ sorting network._ STOC, 1983, pp. 1–9. \
\[7\] K. E. Batcher. _Sorting networks and their applications._ AFIPS Spring Joint Computer Conference, 1968, pp. 307–314. \
\[8\] A. Hajnal, W. Maass, P. Pudlák, M. Szegedy and G. Turán. _Threshold circuits of bounded depth._ Journal of Computer and System Sciences 46(2), 1993, pp. 129–154. \
\[9\] R. Impagliazzo, R. Paturi and F. Zane. _Which problems have strongly exponential complexity?_ Journal of Computer and System Sciences 63(4), 2001, pp. 512–530. \
\[10\] L. Fortnow and J. Rogers. _Complexity limitations on quantum computation._ Journal of Computer and System Sciences 59(2), 1999, pp. 240–252. \
\[11\] S. Fenner, F. Green, S. Homer and R. Pruimenboom. _Determining acceptance possibility for a quantum computation is hard for the polynomial hierarchy._ Proceedings of the Royal Society A 455, 1999, pp. 3953–3966.
