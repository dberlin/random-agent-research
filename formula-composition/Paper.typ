#let author = "Daniel Berlin"
#let title = "Exact Quadratic Super-Counting and Strong Average-Case De Morgan Formula Lower Bounds for Composed Random Functions"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.78in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let FF = $bb(F)$
#let F2 = $bb(F)_2$
#let RR = $bb(R)$
#let NN = $bb(N)$
#let EE = $bb(E)$
#let PP = $bb(P)$
#let calB = $cal(B)$
#let calE = $cal(E)$
#let calF = $cal(F)$
#let calG = $cal(G)$
#let calM = $cal(M)$
#let calP = $cal(P)$
#let calQ = $cal(Q)$
#let calR = $cal(R)$
#let DM = $upright("DM")$
#let Adv = $op("Adv")$
#let VC = $op("VC")$
#let proj = $op("proj")$
#let rank = $op("rank")$
#let wt = $op("wt")$
#let supp = $op("supp")$
#let leaves = $op("leaves")$
#let LCA = $op("LCA")$
#let artanh = $op("artanh")$
#let TV = $op("TV")$
#let dist = $op("dist")$
#let deg = $op("deg")$
#let sgn = $op("sgn")$
#let tr = $op("tr")$
#let diag = $op("diag")$
#let Re = $op("Re")$
#let Im = $op("Im")$
#let Bern = $op("Bern")$
#let unif = $op("Unif")$
#let langle = $chevron.l$
#let rangle = $chevron.r$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Exact Quadratic Super-Counting and Strong Average-Case \
    De Morgan Formula Lower Bounds for Composed Random Functions
  ]

  #v(0.35em)
  #author#footnote[The nine main lower bounds are formalized in Lean with the stated external hypotheses. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/formula-composition")[github.com/dberlin/random-agent-research/tree/main/formula-composition].] \
  27 December 2026
]

#v(0.45em)

*Abstract.* Let $G_k (x^((1)), dots, x^((k))) := plus.o.big_(j=1)^k R_j (x^((j)))$ be the $k$-way disjoint XOR of independent uniform random Boolean functions $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ ($N = 2^u$), and more generally let $h(R_1 (x^((1))), dots, R_k (x^((k))))$ be their composition with an outer function $h : {0, 1}^k -> {0, 1}$ (or ${-1, +1}$). Information-theoretic (Shannon) counting yields a baseline De Morgan formula leaf-size lower bound of $(k - o(1)) 2^u \/ log_2 (k u)$—which is tight over the full binary basis $B_2$—whereas over the De Morgan basis $U_2 = {and, or, not}$ the best upper bound for $G_k$ is $O(k^2 dot 2^u \/ log_2 u)$. By combining a read-once cluster decomposition with Yichuan Wang's simultaneous degree-and-Fourier-$ell_1$ approximant for De Morgan formulas (`ECCC TR26-127`, 2026) and elementary correlation-tail inequalities, we establish *exact log-free quadratic* super-counting lower bounds across a broad class of outer functions, together with elementary and small-$k$ bounds covering every $k >= 2$:
(1) *Exact quadratic strong uniform-$x$ average-case hardness for $G_k$ (Theorem 1):* uniformly for all $k >= k_0 (gamma)$ and $u >= u_0$ (no upper bound on $k$), w.p. $1 - 2^(-Omega(k 2^u))$, every De Morgan formula $Psi$ of leaf-size $L(Psi) <= c(gamma) k^2 max{1, 2^u \/ log_2 (2 k u)}$ satisfies $PP_(x tilde unif([N]^k)) [Psi(x) = G_k (x)] <= 1\/2 + gamma$, matching the $O(k^2 dot 2^u \/ log_2 u)$ upper bound up to a constant factor (for $k = u^(O(1))$) and separating $U_2$ from $B_2$ by $Omega(k)$ at exponential scale.
(2) *Composite $upright("MOD")_m$ and periodic predicates (Theorem 2):* strong uniform-$x$ average-case hardness on unrestricted uniform $R$ at size $Omega_gamma (max{kappa_m^2 k^2, kappa_m k^2 dot 2^u \/ log_2 (2 k u)})$ (in particular $Omega_(gamma, m)(k^2 max{1, 2^u \/ log_2 (2 k u)})$ for every fixed $m >= 2$) via a 6-line Root-of-Unity Correlation Tail Lemma.
(3) *Universal Smooth Dual-Polynomial Composition Theorem (Theorem 3):* for any outer $h$ admitting a pure-degree-$>= D$ dual polynomial $psi$ with $norm(psi)_2 <= 2^(C D)$, we prove $L_DM (h(R)) = Omega_(C, gamma_0)(D^2 max{1, 2^u \/ log_2 (2 k u)})$ with strong average-case hardness under the smooth-dual distribution $nu_R$ on balanced $R in calB_N^k$ (and under $nu_R^((p))$ on unrestricted uniform $R$ when $D >= delta k$, via an exact hypergeometric entropy inequality). As corollaries we obtain exact $Omega(k^2 max{1, 2^u \/ log_2 (2 k u)})$ bounds for monotone $upright("MAJ")_k$, $upright("THR")_t$, and $upright("EXACT")_t$ (worst-case and smooth-dual average-case under $nu_R \/ nu_R^((p))$, explicitly distinguished from uniform-$x$ average-case) and for uniform random outer $h$ (with strong *uniform-$x$* average-case hardness via direct $p$-biased projection and Hanson–Wright), together with a sharp explanation of the $upright("OR")_k \/ upright("AND")_k$ smoothness barrier.
(4) *Moderate-$k$ and elementary small-$k$ bounds (Theorems 4–8):* a pure union bound breaking $2k$ to $(2.2 - o_k (1)) k dot 2^u \/ log_2 u$ from $k >= 36$ (Bonami–Beckner) and $k >= 56$ (purely elementary); completely elementary $(2k - 1)$ bounds for all $k >= 2$ and for outer $h$ with $H_(plus.o, 3)(h) = binom([k], 3)$; a full $+1$ jump to $(2k - epsilon) 2^u \/ log_2 u$ (noisy $G_k$) for all fixed $k >= 5$ plus a disjoint-block lift to all growing $k$ with $log_2 u$ denominator; and fixed-$k$ strict beats past $2k - 1$ for $k = 2, 3, 4$.
(5) *Explicit near-cubic worst-case and strong average-case lower bounds in $sans("P")$ (Theorem 9):* applying the same cluster-decomposition and Wang `TR26-127` machinery to an explicit Dual-BCH function $F_n in sans("P")$ composed with disjoint parity blocks of size $Theta(n \/ log n)$—combined with Carlitz–Uchiyama subcube bias, a Johnson-bound correlation tail, rescaled binomial-majority amplification, and plain i.i.d. $calR_p$ shrinkage (Tal, FOCS 2014)—yields a worst-case lower bound $L_DM (F_n) = Omega(n^3 \/ (log n dot log log n))$ and strong average-case hardness against agreement $1\/2 + epsilon$ at leaf-size $Omega((epsilon \/ log^2 (2\/epsilon)) dot n^3 \/ (log n dot log log n))$ for all $epsilon in [n^(-c_1), 1\/2)$. This removes one $log log n$ factor relative to Tal (STOC 2017)'s $Omega(n^3 \/ (log n (log log n)^2))$ bound (and a full $log n$ factor relative to Tal, FOCS 2014), while the Reichardt-2011 fallback matches Tal (STOC 2017) using plain i.i.d. $calR_p$ shrinkage and no extractors.
The Lean 4.36 library `FormulaComposition` proves the main lower bounds. Section 11 lists the external hypotheses and the scope of the proofs.

= Introduction, model, and main results

For integers $k >= 2$ and $u >= 1$ (with $N := 2^u$), let $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ be independent uniform random Boolean functions on disjoint $u$-bit blocks $x^((1)), dots, x^((k)) in {0, 1}^u$ (identified with $[N] := {1, dots, N}$). Given an outer Boolean function $h : {0, 1}^k -> {0, 1}$ (or ${-1, +1}$), we study the composed function
$ (h compose R)(x^((1)), dots, x^((k))) := h(R_1 (x^((1))), dots, R_k (x^((k)))), $
and in particular the $k$-way disjoint parity function $G_k (R)(x) := plus.o.big_(j=1)^k R_j (x^((j)))$. We measure formula complexity by *leaf-size* $L(Phi)$ (the number of literal leaves of $Phi$), writing $L_DM (f) = L_(U_2)(f)$ over the De Morgan basis $U_2 = {and, or, not}$ and $L_(B_2)(f)$ over the full binary basis $B_2$.

*Baseline counting vs. upper bounds.* Because $(R_1, dots, R_k)$ carries $k 2^u$ bits of entropy and there are $(O(k u))^L = 2^((1 + o(1)) L log_2 (k u))$ De Morgan formulas of leaf-size $L$ over $k u$ variables, Shannon counting yields only
$ L_DM (G_k) >= (k - o(1)) (2^u) / (log_2 (k u)) quad ("and" (k - o(1)) (2^u) / (log_2 u) "for fixed" k). $
Over $B_2$, Lupanov's construction \[1\] gives $L_(B_2)(G_k) <= (k + o(1)) 2^u \/ log_2 u$, matching Shannon counting. Over $U_2$, Khrapchenko's theorem \[2\] shows $L_DM (upright("XOR")_k) = Theta(k^2)$, so composing an optimal De Morgan parity formula with Lupanov-optimal formulas for $R_1, dots, R_k$ yields $L_DM (G_k) <= O(k^2 dot 2^u \/ log_2 u)$. Any lower bound exceeding $k dot 2^u \/ log_2 (k u)$ is therefore a *super-counting* phenomenon specific to $U_2$.

== Summary of main theorems

Table 1 summarizes the nine main theorems proved in this paper, distinguishing log-free quadratic bounds from moderate-$k$ and completely elementary small-$k$ bounds, uniform-$x$ vs. smooth-dual ($nu_R$) average-case guarantees, and the explicit Dual-BCH companion bound in $sans("P")$.

#block(breakable: false)[
#align(center)[
#set text(size: 7.9pt)
#set par(justify: false)
#table(
  columns: (0.68in, 1.15in, 1.65in, 1.12in, 1.90in),
  align: (left, left, left, left, left),
  stroke: 0.4pt,
  inset: 3.4pt,
  [*Result*], [*Outer $h$ & regime of $k$*], [*Lower bound on $L_DM$ & hardness*], [*Probability*], [*Core method & dependencies*],
  [Theorem 1], [$G_k$; all $k >= k_0 (gamma)$, $u >= u_0$ (no upper bound)], [$Omega_gamma (k^2 max{1, 2^u \/ log_2 (2 k u)})$; strong *uniform-$x$* avg-case], [$1 - 2^(-Omega(k 2^u))$ (unrestricted $R$)], [Cluster decomp. + Wang `TR26-127` \[3\] ($L_1 <= 21^D$) + Elem. Corr. Tail],
  [Theorem 2], [$upright("MOD")_m$ / periodic $phi$; $kappa_m k >= K_0$ (or $K_0 log_2 (2m)$)], [$Omega_gamma (max{kappa_m^2 k^2, kappa_m k^2 dot 2^u \/ log_2 (2 k u)})$; strong *uniform-$x$* avg-case], [$1 - m dot 2^(-Omega(k 2^u))$ (unrestricted $R$)], [Cluster decomp. + Wang \[3\] + Root-of-Unity Tail Lemma + Efron–Stein],
  [Theorem 3 & Cor. 3.1], [Smooth dual ($norm(psi)_2 <= 2^(C D)$); $upright("MAJ")_k, upright("THR")_t, upright("EXACT")_t$], [$Omega_(C, gamma_0)(D^2 max{1, 2^u \/ log_2 (2 k u)})$; worst-case & *smooth-dual $nu_R \/ nu_R^((p))$* avg-case], [$1 - 2^(-Omega(D 2^u))$ (bal. $R$); $1 - 2^(-Omega(2^u))$ (unrest. $R$)], [Wang \[3\] + Smooth Dual Tail + Exact Hypergeometric Entropy + Paturi \[8\]],
  [Cor. 3.2], [Uniform random outer $h : {0, 1}^k -> {plus.minus 1}$], [$Omega_gamma (k^2 max{1, 2^u \/ log_2 (2 k u)})$; strong *uniform-$x$* avg-case], [$1 - 2^(-Omega(2^(0.97 k))) - 2^(-Omega(2^u))$], [Direct $p$-biased projection $h_(>= 0.4 k)^((p))$ + Hanson–Wright \[9\] + Thm 3],
  [Theorem 4], [$G_k$; fixed $k >= 36$ (BB) / $k >= 56$ (elem); all $k -> infinity$], [$(2.2 - o_k (1)) k dot 2^u \/ log_2 u$ (lift: $(2.2 - epsilon) k dot 2^u \/ log_2 u$ for $G_k$ & rand. $h$)], [$1 - 2^(-Omega_k (2^u))$ (lifts: Lemma 7.2)], [Pure union bound: 3-piece, 3-line identity, Rank-Density, Corr. Tail, blocks],
  [Theorem 5], [$G_k$; all $k >= 2$ ($k^3 u^2 = o(2^u)$); fixed $k >= 2$], [$(1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$; fixed: $(2k - 1 - epsilon) 2^u \/ log_2 u$], [$1 - 2^(-Omega(epsilon k 2^u))$; fixed: $1 - 2^(-Omega(epsilon 2^u))$], [Completely elementary: General Robust Corank-Ball + 3-piece split],
  [Theorem 6], [Outer $h$ with $H_(plus.o, 3)(h) = binom([k], 3)$; arbitrary $h$; $F_(K_d^((3)))$], [$(2k - 1 - epsilon) 2^u \/ log_2 u$ (fixed); $(1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$], [$1 - 2^(-Omega(epsilon 2^u))$ (rand. $h$: $- 2^(-Omega(2^k))$)], [Completely elementary: Non-Linear & Robust Non-Linear Corank-Ball],
  [Theorem 7], [$G_k$; fixed $k >= 5$ (noisy $G_k$); all $k -> infinity$ lift], [$(2k - epsilon) 2^u \/ log_2 u$; lift: $(2 - o(1)) k dot 2^u \/ log_2 u$ ($G_k$ & rand. $h$)], [$1 - 2^(-(epsilon\/25) 2^u)$ (lifts: Lemma 7.2)], [Completely elementary: 2-level $lambda N^(m-1)$ robust slicing + disjoint quintets],
  [Theorem 8], [$G_k$; fixed $k = 2, 3, 4$], [$k=2$: $3 + 4 times 10^(-25)$; $k=3$: $5 + 10^(-26)$; $k=4$: $7 + 10^(-11)$ ($dot 2^u \/ log_2 u$)], [$k=2, 3$: $1 - o(1)$; $k >= 4$: $1 - 2^(-10^(-12) 2^u)$], [Noisy entropy bound, joint prediction and a common restricted range],
  [Theorem 9], [Explicit Dual-BCH $F_n in sans("P")$ ($n$ bits)], [$Omega(n^3 \/ (log n dot log log n))$ worst-case; $Omega((epsilon \/ log^2 (2\/epsilon)) dot n^3 \/ (log n dot log log n))$ avg-case], [Explicit ($1$ function $F_n in sans("P")$); $epsilon in [n^(-c_1), 1\/2)$], [Lemma 2.1 + Wang \[3\] + Carlitz–Uchiyama \[11\] + Binomial-Maj. + i.i.d. $calR_p$ \[12\]],
)
#v(0.15em)
#text(size: 8.2pt)[*Table 1:* Overview of super-counting and explicit De Morgan formula lower bounds established in this paper.]
]
]

*Theorem 1 (Exact Quadratic Strong Average-Case Lower Bound for $G_k$).* _For every constant $gamma > 0$, there exist constants $c = c(gamma) > 0$, $k_0 = k_0 (gamma) in NN$, and $u_0 in NN$ such that for *all* $k >= k_0$ and *all* $u >= u_0$ (with $N = 2^u$, and no upper bound on $k$), with probability $1 - 2^(-Omega(k 2^u))$ over unrestricted i.i.d. uniform $R_1, dots, R_k : [N] -> {0, 1}$, *every* De Morgan formula $Psi$ of leaf-size_
$ L(Psi) <= c dot k^2 max{1, (2^u) / (log_2 (2 k u))} $
_satisfies:_
1. _(Strong uniform-$x$ average-case hardness): $|EE_(x in [N]^k) [Psi(x) (-1)^(G_k (R)(x))]| <= gamma$ and $PP_(x in [N]^k) [Psi(x) = G_k (R)(x)] <= 1\/2 + gamma$._
2. _(One-sided dense hardness): If $PP_x [Psi(x) = 1 "and" G_k (R)(x) = 0] <= Delta$, then $PP_x [Psi(x) = 1] <= gamma + 2 Delta$._

_In particular, for all fixed $k >= k_0$ (and all $k = u^(O(1))$), $L_DM (G_k) = Omega(k^2 dot 2^u \/ log_2 u)$ w.p. $1 - 2^(-Omega(k 2^u))$ (matching the $O(k^2 dot 2^u \/ log_2 u)$ upper bound up to a constant factor), and for general $k >= k_0$, $L_(U_2)(G_k) \/ L_(B_2)(G_k) = Omega(k)$ when $k = u^(O(1))$._

*Theorem 2 (Composite $upright("MOD")_m$ and Periodic Predicates — Uniform-$x$ Average-Case).* _Let $m >= 2$ be any integer, $kappa_m := sin^2 (pi \/ m) in (0, 1]$, and let $h(z) = phi(sum_(j=1)^k z_j mod m) in {0, 1}$ be any non-constant periodic predicate with mean $mu_phi := (1\/m) sum_(a=0)^(m-1) phi(a) in (0, 1)$ (for $upright("MOD")_m (z) = bold(1)_(sum z_j equiv 0 (mod m))$, $mu_phi = 1\/m$). For every constant $gamma in (0, 1\/2]$, there exist constants $c = c(gamma) > 0$, $K_0 = K_0 (gamma)$, and $u_0 = u_0 (gamma)$ such that for *all* $u >= u_0$ and *all* $k, m$ with $kappa_m k >= K_0 log_2 (2 m)$ (or simply $kappa_m k >= K_0$ when $h = upright("MOD")_m$; no upper bound on $k$), with probability $1 - m dot 2^(-Omega(k 2^u))$ over unrestricted i.i.d. uniform $R_1, dots, R_k : [N] -> {0, 1}$, *every* De Morgan formula $Psi : [N]^k -> {0, 1}$ of leaf-size_
$ L(Psi) <= c dot max{kappa_m^2 k^2, space kappa_m k^2 dot (2^u) / (log_2 (2 k u))} $
_satisfies $|EE_(x in [N]^k) [Psi(x)(h(R(x)) - mu_phi)]| <= gamma$ and $PP_(x in [N]^k) [Psi(x) = h(R(x))] <= max(mu_phi, 1 - mu_phi) + 3 gamma$. In particular, for every fixed $m >= 2$, $L_DM (upright("MOD")_m (R)) = Omega_(gamma, m)(k^2 max{1, 2^u \/ log_2 (2 k u)})$ with strong uniform-$x$ average-case hardness._

*Theorem 3 (Universal Smooth Dual-Polynomial Composition Theorem).* _Let $calB_N := {f : [N] -> {0, 1} : |f^(-1)(1)| = N\/2}$ be the set of balanced functions on $[N]$. Let $h : {0, 1}^k -> {-1, +1}$ admit a *smooth dual polynomial* $psi : {0, 1}^k -> RR$ with parameters $D in {1, dots, k}$, $gamma_0 in (0, 1]$, $C >= 0$ satisfying: (i) $hat(psi)(S) = 0$ for all $|S| < D$; (ii) $EE_(z tilde {0, 1}^k) [|psi(z)|] = 1$; (iii) $EE_(z tilde {0, 1}^k) [psi(z) h(z)] >= gamma_0$; and (iv) $norm(psi)_2 := (EE[psi(z)^2])^(1\/2) <= 2^(C D)$. Then for every $eta in (0, gamma_0)$, there exist $c = c(C, eta) > 0$, $D_0 = D_0 (C, eta)$, $u_0 = u_0 (C, eta)$, and $C' = C'(C)$ such that whenever $D >= D_0$, $u >= u_0$, and $N = 2^u >= C' log_2 (e k \/ D)$ (no upper bound on $k$ when $D = Omega(k)$), with probability $1 - 2^(-Omega_C (D 2^u))$ over i.i.d. uniform balanced $R_1, dots, R_k in calB_N$, *every* De Morgan formula $Psi : [N]^k -> {-1, +1}$ of leaf-size_
$ L(Psi) <= c dot D^2 max{1, (2^u) / (log_2 (2 k u))} $
_satisfies $|EE_(x in [N]^k) [Psi(x) psi(R(x))]| < eta$ and $PP_(x tilde nu_R) [Psi(x) != h(R(x))] >= (gamma_0 - eta)\/2$, where $nu_R (x) := |psi(R(x))| \/ N^k$ is the smooth-dual probability distribution on $[N]^k$ induced by $|psi|$ (in particular, $Psi != h(R)$). Moreover, whenever $D >= delta k$ for a constant $delta in (0, 1]$, the exact same lower bound holds with probability $1 - 2^(-Omega_(C, delta)(2^u))$ over *unrestricted i.i.d. uniform* $R_1, dots, R_k : [N] -> {0, 1}$ for all $k <= 2^(Omega_(C, delta)(2^u))$, with respect to the weight-conditioned smooth-dual distribution $nu_R^((p))(x) := |psi^((p))(R(x))| \/ N^k$._

*Corollary 3.1 (Monotone $upright("MAJ")_k$, $upright("THR")_t$, and $upright("EXACT")_t$ — Worst-Case & Smooth-Dual Average-Case).* _Fix $alpha in (0, 1\/2]$ and $gamma in (0, 1\/2)$, and let $h : {0, 1}^k -> {-1, +1}$ be $upright("MAJ")_k$, $upright("THR")_t$, or $upright("EXACT")_t$ with $t in [alpha k, (1 - alpha) k]$. For all $k >= k_0 (alpha, gamma)$ and $u >= u_0 (alpha, gamma)$ (no upper bound on $k$ for balanced $R in calB_N^k$, w.p. $1 - 2^(-Omega(k 2^u))$; and all $k <= 2^(Omega_(alpha, gamma)(2^u))$ for unrestricted uniform $R$, w.p. $1 - 2^(-Omega(2^u))$), every De Morgan formula $Psi$ of leaf-size $L(Psi) <= c(alpha, gamma) k^2 max{1, 2^u \/ log_2 (2 k u)}$ fails to compute $h(R)$ and satisfies $PP_(x tilde nu_R) [Psi(x) = h(R(x))] <= 1\/2 + gamma$ under the smooth-dual distribution $nu_R$ (resp. $nu_R^((p))$). (Note: for $upright("MAJ")_k$, $upright("THR")_t$, and $upright("EXACT")_t$, this average-case hardness holds under $nu_R \/ nu_R^((p))$, not under $unif([N]^k)$—indeed, a single block $R_1 (x^((1)))$ already correlates with $upright("MAJ")_k (R)$ by $Omega(1\/sqrt(k))$ on $unif([N]^k)$, and the constant function matches $upright("EXACT")_t$ with probability $1 - O(1\/sqrt(k))$.)_

*Corollary 3.2 (Uniform Random Outer Function $h$ — Strong Uniform-$x$ Average-Case).* _For every constant $gamma in (0, 1\/2]$, all $k >= k_0 (gamma)$, and all $u >= u_0 (gamma)$, over independent uniform random $h : {0, 1}^k -> {-1, +1}$ and $R_1, dots, R_k$—both for balanced $R in calB_N^k$ (no upper bound on $k$, w.p. $1 - 2^(-Omega(2^(0.98 k))) - 2^(-Omega(k 2^u))$) and for unrestricted uniform $R in {0, 1}^(k N)$ ($k <= 2^(Omega(2^u))$, w.p. $1 - 2^(-Omega(2^(0.97 k))) - 2^(-Omega(2^u))$)—every De Morgan formula $Psi : [N]^k -> {-1, +1}$ of leaf-size $L(Psi) <= c(gamma) k^2 max{1, 2^u \/ log_2 (2 k u)}$ satisfies strong *uniform-$x$* average-case hardness: $PP_(x tilde unif([N]^k)) [Psi(x) = h(R(x))] <= 1\/2 + gamma$._

*Theorem 4 (Breaking the $2k$ Ceiling at Moderate $k$ via Pure Union Bound).*
1. _(Fixed $k >= 36$): For every fixed $k >= 36$ and every $delta in (0, delta_max (k))$, where $delta_max (k) = 0.2 - o_k (1)$ (explicitly: $delta_max (36) >= 0.0032$, $delta_max (40) >= 0.018$, $delta_max (50) >= 0.046$, $delta_max (100) >= 0.110$, $delta_max (200) >= 0.148$, $delta_max (500) >= 0.175$, $delta_max (1000) >= 0.186$), and all sufficiently large $u$, w.p. $1 - 2^(-Omega_k (2^u))$, $L_DM (G_k) > (2 + delta) k dot 2^u \/ log_2 u$. A purely elementary version (zero external theorems) holds for all $k >= 50$ (grid) and all $k >= 56$ (four fixed size caps alone)._
2. _(All growing $k -> infinity$, for both $G_k$ and random outer $h$): For every $epsilon > 0$, there exist $k_1 (epsilon), u_1 (epsilon)$ such that for all $k >= k_1$ and $u >= u_1$ (no upper bound on $k$), $L_DM (G_k) > (2.2 - epsilon) k dot 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega_epsilon (k 2^u))$, and for uniform random $h$ independent of $R$ and each fixed $delta' in (0, 1)$ (allowing both thresholds to depend also on $delta'$), $L_DM (h(R)) > (2.2 - epsilon) k dot 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega_(epsilon,delta') (k 2^u)) - 2^(-Omega_epsilon(2^((1 - delta') k)))$._

*Theorem 5 (Completely Elementary $2 times$ Shannon Counting for All $k >= 2$).* _Let $k >= 2$ with $k^3 u^2 = o(2^u)$ and $R_1, dots, R_k$ be i.i.d. uniform. Using completely elementary methods (zero external quantum or approximate-degree theorems): (1) for every fixed $epsilon > 0$ and sufficiently large $u$, w.p. $1 - 2^(-Omega(epsilon k 2^u))$, $L_DM (G_k) > (1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$; and (2) for every fixed $k >= 2$ and $epsilon > 0$, w.p. $1 - 2^(-Omega(epsilon 2^u))$, $L_DM (G_k) > (2k - 1 - epsilon) 2^u \/ log_2 u$._

*Theorem 6 (Completely Elementary Bounds for General and Random Outer Functions $h$).* _For $h : {0, 1}^k -> {0, 1}$ ($k >= 3$), let $H_(plus.o, 3)(h)$ be the 3-uniform hypergraph of triples ${i, j, ell}$ for which some restriction of $h$ equals $z_i plus.o z_j plus.o z_ell$ or its negation, and $G_plus.o (h)$ the graph of pairs ${i, j}$ for which some restriction equals $z_i plus.o z_j$ or its negation._
1. _Whenever $H_(plus.o, 3)(h) = binom([k], 3)$—which holds w.p. $>= 1 - binom(k, 3)(127\/128)^(2^(k-3)) = 1 - 2^(-Omega(2^k))$ for uniform random $h$—we have $L_DM (h(R)) > (2k - 1 - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$ for fixed $k >= 3$, and $L_DM (h(R)) > (1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$ w.p. $1 - 2^(-Omega(2^u))$ whenever $3^k k^3 u^2 = o(2^u)$._
2. _For fixed $k >= 3$, simultaneously for every $h$ depending on all $k$ inputs, $L_DM (h(R)) > (min((3\/2)k, k + kappa(G_plus.o (h))) - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$, and (fixed $k$, w.p. $1 - o(1)$) $L_DM (h(R)) >= (k + (1 + 4 times 10^(-25)) nu^*(G_plus.o (h)) - o(1)) 2^u \/ log_2 u$. For fixed $d >= 3$ and the 3-uniform complete Hypergraph-XOR $F_(K_d^((3)))(e, x, y, z) = R_(a(e))(x) plus.o R_(b(e))(y) plus.o R_(c(e))(z)$, $L_DM (F_(K_d^((3)))) > (2d - 1 - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$._

*Theorem 7 (Full $+1$ Jump to $(2k - epsilon)$ for $k >= 5$ and Disjoint-Quintet Lift).* _For every fixed $k >= 5$, $epsilon in (0, 1)$, and $eta_k = N^(1\/40)$, for all sufficiently large $u$, w.p. $1 - 2^(-(epsilon\/25) 2^u)$, no De Morgan formula of leaf-size $<= (2k - epsilon) 2^u \/ log_2 u$ disagrees with $G_k$ (or $not G_k$) on at most $eta_k N^(k-1)$ inputs. Partitioning $[k]$ into $floor(k\/5)$ disjoint quintets lifts this to $L_DM (G_k) > (2 - epsilon) k dot 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega_epsilon (k 2^u))$ (and for every fixed $delta' in (0,1)$, likewise for uniform random outer $h$ w.p. $1 - 2^(-Omega_(epsilon,delta') (k 2^u)) - 2^(-Omega(2^((1 - delta') k)))$) for all sufficiently large $k$ and $u$, with no upper bound on $k$._

*Theorem 8 (Fixed-$k$ Strict Improvements Past $2k - 1$ for $k = 2, 3, 4$).* _For i.i.d. uniform $R_1, dots, R_k : {0, 1}^u -> {0, 1}$ and all sufficiently large $u$: (i) for $k = 2$, except with probability at most $2^(-10^(-15)N)$, $L_DM (G_2) >= (3 + 4 times 10^(-25)) 2^u \/ log_2 u$; (ii) for $k = 3$, except with probability at most $2^(-10^(-24)N)$, $L_DM (G_3) >= (5 + 10^(-26)) 2^u \/ log_2 u$; and (iii) for every fixed $k >= 4$, w.p. $1 - 2^(-10^(-12) 2^u)$, $L_DM (G_k) >= (2k - 1 + 10^(-11)) 2^u \/ log_2 u$._

*Theorem 9 (Explicit Near-Cubic Worst-Case and Strong Average-Case Lower Bounds in $sans("P")$).* _There exists an explicit family of Boolean functions $F_n : {0, 1}^n -> {0, 1}$ in $sans("P")$ (a Dual-BCH codeword on $q = 5 ceil(log_2 n)$ bits composed with disjoint parity blocks of size $m = Theta(n \/ log n)$) and an absolute constant $c_1 > 0$ such that for all sufficiently large $n$:_
1. _(Worst-case): $L_DM (F_n) = Omega(n^3 \/ (log n dot log log n))$._
2. _(Strong average-case): For every $epsilon in [n^(-c_1), 1\/2)$, every De Morgan formula $Phi : {0, 1}^n -> {0, 1}$ of leaf-size_
   $ L(Phi) <= c dot (epsilon) / (log^2 (2\/epsilon)) dot (n^3) / (log n dot log log n) $
   _(for an absolute constant $c > 0$) satisfies $PP_(x tilde {0, 1}^n) [Phi(x) = F_n (x)] < 1\/2 + epsilon$._

_Comparison with prior explicit bounds:_ Tal (FOCS 2014 \[12\]) proved $Omega(n^3 \/ (log^2 n dot log log n))$ and Tal (STOC 2017 \[13\]) proved $Omega(n^3 \/ (log n dot (log log n)^2))$. Theorem 9 removes one $log log n$ factor relative to Tal (STOC 2017 \[13\]) (and a full $log n$ factor relative to Tal, FOCS 2014 \[12\]). Using only Reichardt \[4\] and Parseval in place of Wang \[3\], the same construction matches Tal (STOC 2017 \[13\]) with plain i.i.d. $calR_p$ shrinkage and no extractors.

= Exact quadratic strong average-case lower bound for $G_k$ (Proof of Theorem 1)

We prove Theorem 1 for any constant $gamma in (0, 1\/2]$. Before decomposing any De Morgan formula $Psi$, simplify away all constant leaves $0, 1$ (never increasing leaf-size; constant formulas $0, 1$ are handled trivially via the empty monomial $chi_emptyset equiv 1$). Set $B := log_2 (2 k u)$ and $N := 2^u$.

== Read-once cluster decomposition and Wang's log-free $L_1$ approximant

*Lemma 2.1 (Read-Once Cluster Decomposition).* _Let $Psi$ be a De Morgan formula of leaf-size $L(Psi) <= L$ with no constant leaves, and let $s in NN$ with $s >= 1$. Then there exist a read-once monotone De Morgan formula $H(y_1, dots, y_M)$ and Boolean functions $v_1 (x), dots, v_M (x) in {0, 1}$ such that $Psi(x) = H(v_1 (x), dots, v_M (x))$ pointwise, where either_
- _$L(Psi) <= s$ and $M = 1$ (with $H(v_1) = v_1$), or_
- _$L(Psi) > s$ and $M < 10 L(Psi) \/ (s + 1) <= 10 L \/ (s + 1)$,_

_and the inputs $v_1, dots, v_M$ are grouped into clusters: each 0-input cluster contributes one variable $a_i (x)$ computed by a De Morgan subformula of leaf-size $<= s$, and each 1-input cluster contributes two variables $(a_i (x), b_i (x))$ obtained as $a_i = T_i [0]$ and $b_i = T_i [1]$ from a 1-hole monotone De Morgan context $T_i [z]$ of ordinary leaf-size $<= s$._

*Proof.* Push all negations in $Psi$ to the leaves by De Morgan's laws; this preserves leaf-size $L(Psi)$ and makes every internal gate $and$ or $or$.
- If $L(Psi) <= s$, take $H(y_1) = y_1$ and $v_1 = Psi$ (a single 0-input cluster, $M = 1$, $H(v_1) = v_1$).
- If $L(Psi) > s$, let $A$ be the set of minimal nodes $v$ of $Psi$ with $leaves(v) > s$ (both children have $<= s$ leaves; since $s in NN$, each $v in A$ has $leaves(v) >= s + 1$). Their subtrees are pairwise disjoint, so $|A| <= L(Psi) \/ (s + 1)$. Let $B_"LCA" := LCA(A) union {upright("root")}$, so $|LCA(A)| <= 2|A| - 1$ and $|B_"LCA"| <= 2|A| <= 2 L(Psi) \/ (s + 1)$. Every $v in B_"LCA"$ is a single $and$ or $or$ gate.
  - Each of the $|B_"LCA"| - 1$ edges of the compressed tree on $B_"LCA"$ is a directed path $P$ in $Psi$ whose hanging side-subtrees all have $<= s$ leaves (if any side-subtree had $> s$ leaves, it would contain a node of $A$, forcing its attachment vertex on $P$ into $B_"LCA"$). Greedily chop $P$ into maximal segments of ordinary leaf-size $<= s$: adjacent pairs sum to $>= s + 1$, so $P$ has $q_P <= 1 + 2 dot leaves(P) \/ (s + 1)$ segments, and $sum_P q_P <= |B_"LCA"| - 1 + 2 L(Psi) \/ (s + 1)$.
  - Each segment $T_i$ has $<= s$ ordinary leaves and one placeholder input wire $z$; by monotonicity in $z$, $T_i (x; z) = a_i (x) or (b_i (x) and z)$ pointwise on ${0, 1}$, where $a_i := T_i [0]$ and $b_i := T_i [1]$ (2 fresh variables).
  - Each $v in B_"LCA"$ has $2$ child-wires, and $|B_"LCA"| - 1$ lead to $B_"LCA"$, leaving $|B_"LCA"| + 1$ hanging 0-input subtrees of leaf-size $<= s$ (1 fresh variable $a_i$ each).
  - Replacing each 0-input cluster by $a_i$ and each 1-input cluster by $a_i or (b_i and z)$ yields a read-once monotone De Morgan formula $H(y_1, dots, y_M)$ with $H(v(x)) = Psi(x)$ pointwise and
    $ M <= (|B_"LCA"| + 1) + 2(|B_"LCA"| - 1 + (2 L(Psi)) / (s + 1)) = 3|B_"LCA"| - 1 + (4 L(Psi)) / (s + 1) <= (10 L(Psi)) / (s + 1) - 1 < (10 L(Psi)) / (s + 1). $
    #h(1fr) $square$

*Theorem 2.2 (Simultaneous Degree and Fourier-$ell_1$ Approximant; Yichuan Wang, ECCC TR26-127 \[3\]).* _For every constant $epsilon in (0, 1)$, there exist constants $C_0 = C_0 (epsilon) >= 1$ and $C_1 = C_1 (epsilon) >= 2$ such that every De Morgan formula $H$ of leaf-size $M$ (allowing arbitrary imbalance and literal repetitions), viewed on ${-1, +1}^M$ via $y_j = (-1)^(v_j)$, admits a multilinear real polynomial $P(y) = sum_(|T| <= d) c_T product_(j in T) y_j$ of degree $d <= C_0 sqrt(M)$ and Fourier $ell_1$-norm_
$ L_1 (P) := sum_(|T| <= d) |c_T| <= C_1^(sqrt(M)) quad ("in particular," L_1 (P) <= 21^d "for" d = O_epsilon (sqrt(M))) $
_satisfying $|H(y) - P(y)| <= epsilon$ for all $y in {-1, +1}^M$._

(Reichardt \[4\] combined with Beals–Buhrman–Cleve–Mosca–de Wolf \[10\] yields the degree bound $d <= C_0 sqrt(M)$, which by Parseval and Cauchy–Schwarz gives $L_1 (P) <= 2(e M \/ d)^(d\/2)$ and introduces a $log k$ factor. Wang's simultaneous heavy-chain construction \[3\]—see also the self-contained heavy-path walk derivation in companion note `threshold-joins.md` §80—eliminates the $log(M\/d)$ factor in the exponent, yielding the log-free exact quadratic bounds below.)

== Correlation tail lemma for $G_k$

The following lemma powers both Theorem 1 (elementary branch) and Theorem 4 (both elementary and Bonami–Beckner branches). Let $h(p) := -p log_2 p - (1 - p) log_2 (1 - p)$ denote binary entropy.

*Lemma 2.3 (Correlation Tail Lemma for $G_k$).* _Fix $k >= 1$, $b in (0, k)$, and any function $g : [N]^k -> [-1, 1]$ with $norm(g)_2^2 = EE_x [g(x)^2]$. Let $tau in (0, 1)$ satisfy either:_
- _(Elementary): $k(1 - h((1 - tau^(1\/k))\/2)) > b$, or_
- _(Bonami–Beckner): $tau = (1 - 2 d)^k$ where $inf_(rho in (0, 1)) (-d log_2 ((1 - rho)\/(1 + rho)) - log_2 (1 + rho) + (b\/k)(2 rho)\/(1 + rho)) < 0$._

_Then for any $epsilon > norm(g)_2 sqrt(tau)$ and all sufficiently large $N$,_
$ PP_(R tilde F2^(k N)) [|EE_(x in [N]^k) [g(x) (-1)^(G_k (R)(x))]| >= epsilon] <= 2 dot 2^(-b N). $
_(In the elementary case, if $k(1 - h((1 - tau^(1\/k))\/2)) - b >= eta k$ with $eta > 0$, then the bound holds uniformly for all $k >= 1$ once $(N + 1) dot 2^(-eta N) < (epsilon^2 \/ norm(g)_2^2 - tau)^(1\/k)$.)_

*Proof.* By symmetry of $R |-> -R$, it suffices to bound $A := {R in F2^(k N) : EE_x [g(x)(-1)^(G_k (R)(x))] >= epsilon}$ by $|A| <= 2^((k - b) N)$. Suppose $|A| > 2^((k - b) N)$. Cauchy–Schwarz over $x in [N]^k$ gives
$ (epsilon^2) / (norm(g)_2^2) <= EE_x [(EE_(R in A) [(-1)^(G_k (R)(x))])^2] = EE_(R, R' in A) [product_(j=1)^k (1 - (2 |R_j plus.o R'_j|) / N)] <= EE_(R, R' in A) [product_(j=1)^k t_j], $
where $t_j := |1 - 2|R_j plus.o R'_j| \/ N| in [0, 1]$.

- _Elementary branch:_ Set $u_j := ln t_j in (-infinity, 0]$ and $psi(u) := h((1 - e^u)\/2)$. On $(-infinity, 0)$ (with $t = e^u in (0, 1)$),
  $ psi'(u) = - (t) / (ln 2) artanh(t) < 0, quad psi''(u) = - (t) / (ln 2) (artanh(t) + (t) / (1 - t^2)) < 0, $
  so $psi$ is strictly decreasing and strictly concave. For any weight tuple $w = (w_1, dots, w_k)$ with $product_(j=1)^k t_j > tau$, Jensen's inequality gives $(1\/k) sum_j h(w_j \/ N) <= h((1 - tau^(1\/k))\/2)$, so $product_j binom(N, w_j) <= 2^(k N h((1 - tau^(1\/k))\/2))$. Summing over $(N + 1)^k$ weight tuples and dividing by $|A| > 2^((k - b) N)$ yields $PP_(A times A) [product t_j > tau] <= (N + 1)^k dot 2^(-(k(1 - h((1 - tau^(1\/k))\/2)) - b) N)$, contradicting $epsilon^2 \/ norm(g)_2^2 > tau$ for large $N$.
- _Bonami–Beckner branch:_ Symmetrize $A$ to $tilde(A) := {(R_1 plus.o c_1 bold(1), dots, R_k plus.o c_k bold(1)) : R in A, c in {0, 1}^k}$ ($|A| <= |tilde(A)| <= 2^k |A|$, $mu(tilde(A)) > 2^(-b N)$). Mapping $(R, R') |-> (R, R'')$ with $R''_j := R'_j plus.o bold(1)_(|R_j plus.o R'_j| > N\/2) bold(1) in tilde(A)$ is at most $2^k$-to-1 and satisfies $product t_j <= (1 - 2|R plus.o R''| \/ (k N))^k$ by AM-GM. For $lambda := (1 - rho)\/(1 + rho)$, Bonami–Beckner \[6\] ($langle bold(1)_(tilde(A)), T_rho bold(1)_(tilde(A)) rangle <= norm(bold(1)_(tilde(A)))_(1 + rho)^2$) gives $EE_(tilde(A) times tilde(A)) [lambda^(|R plus.o R''|)] <= (1 + rho)^(-k N) 2^((2 rho)\/(1 + rho) dot b N)$. Markov yields $PP_(tilde(A) times tilde(A)) [|R plus.o R''| < d k N] = 2^(-Omega(N))$, hence $PP_(A times A) [product t_j > (1 - 2 d)^k] <= 2^(3 k) PP_(tilde(A) times tilde(A)) [|R plus.o R''| < d k N] = 2^(-Omega(N))$, contradiction. #h(1fr) $square$

== Completion of Proof of Theorem 1 (clustered and large-$k$ regimes)

Let $C_0 = C_0 (gamma\/2)$ and $C_1 = C_1 (gamma\/2)$ be the constants of Theorem 2.2 for uniform approximation error $gamma\/2$. Fix the clustered constant
$ c := min((0.008) / (C_0 log_2 C_1), space (1) / (16 C_0^2), space (0.05 / log_2 C_1)^2) > 0, $
and take the advertised constant in Theorem 1 to be
$ c_"adv" := min(c, space 40 C_0^2 c^2, space (1) / (40 C_0^2), space (0.05 / log_2 C_1)^2) > 0. $

*Case 1 (Clustered regime: $N \/ B >= 40 C_0^2 c$).* Here $c_"adv" max{1, N \/ B} <= c (N \/ B)$ in both sub-regimes: if $N \/ B >= 1$ then $c_"adv" (N \/ B) <= c (N \/ B)$, while in the intermediate regime $40 C_0^2 c <= N \/ B < 1$ we have $c_"adv" dot 1 <= 40 C_0^2 c^2 <= c (N \/ B)$. Set $a := c k$, $L := a dot k (N \/ B) = c k^2 (N \/ B)$, $beta := 1 \/ (40 C_0^2 a) = 1 \/ (40 C_0^2 c k)$, and $s := floor(beta k (N \/ B)) >= 1$. By Lemma 2.1 and Theorem 2.2, every De Morgan formula $Psi$ of leaf-size $<= c_"adv" k^2 max{1, N \/ B} <= L$ has a read-once cluster decomposition $H(v_1, dots, v_M)$ with $M < 10 a \/ beta = 400 C_0^2 a^2$ (both when $L(Psi) > s$ and when $L(Psi) <= s$ gives $M = 1$, since $400 C_0^2 a^2 > 1$ for $k >= k_0$), approximated within $gamma\/2$ by a multilinear polynomial $P(y)$ of degree $d <= C_0 sqrt(M) <= 20 C_0^2 a$, total cluster leaf budget $d dot s <= (1\/2) k (N \/ B)$, and *log-free* Fourier $ell_1$-norm
$ L_1 (P) <= C_1^(sqrt(M)) <= C_1^(20 C_0 a) = 2^((20 C_0 log_2 C_1) c k) <= 2^(0.16 k). $
Every monomial $chi_T (x) := product_(j in T) y_j (x) in {-1, +1}$ ($|T| <= d$) touches $r in {0, dots, d}$ clusters of total ordinary leaf-size $<= L' := d dot s <= (1\/2) k (N \/ B)$ and $p <= r$ placeholder leaves ($L'' = L' + p <= L' + d$), with at most $3$ factor choices ${(-1)^(a_i), (-1)^(b_i), (-1)^(a_i plus.o b_i)}$ per cluster. Counting across all formulas of size $<= L$: ordered binary forests on $r$ roots with $L''$ leaves $<= (r\/(2 L'' - r)) binom(2 L'' - r, L'' - r) <= 2^(2 L'')$, gate labels $<= 2^(L'')$, placeholder positions $<= 2^(L'')$, ordinary literal labels $<= (2 k u)^(L') <= 2^((1\/2) k N)$, and cluster factor choices $<= 3^r <= 3^d$. Since $d = O(k) = o_u (k N)$ and $4 L' = O(k N \/ B) = o_u (k N)$, the total monomial family $calF$ (including $chi_emptyset equiv 1$) satisfies $|calF| <= (d + 1) 3^d sum_(L'' <= L' + d) 2^(4 L'') (2 k u)^(L') <= 2^(0.505 k N)$ uniformly in $k >= k_0$ for all $u >= u_0$.

Apply the elementary branch of Lemma 2.3 with $b = 0.51 k$ and $tau^(1\/k) = 0.79$: since $1 - h(0.105) = 0.515352 > 0.51$ and $sqrt(tau) = 0.79^(k\/2) < 2^(-0.17 k)$, union bounding over $calF$ gives $|EE_x [chi_T (x)(-1)^(G_k (R)(x))]| <= 2^(-0.17 k)$ simultaneously for all $chi_T in calF$ with probability $1 - 2^(-Omega(k N))$. On this event, for every $Psi$ of leaf-size $<= L$:
$ |EE_x [Psi(x)(-1)^(G_k (R)(x))]| <= gamma / 2 + L_1 (P) dot 2^(-0.17 k) <= gamma / 2 + 2^(-0.01 k) <= gamma - 2^(-0.17 k) $
for all $k >= k_0 (gamma)$. Since $chi_emptyset equiv 1 in calF$ gives $|1 - 2 mu(G_k)| <= 2^(-0.17 k)$, the exact identities $PP[Psi = G_k] = (1 - mu(G_k)) - EE[Psi (-1)^(G_k)]$ and $mu(Psi) = 2 PP[Psi = 1, G_k = 0] - EE[Psi (-1)^(G_k)]$ yield both conclusions.

*Case 2 (Large-$k$ / unclustered regime: $N \/ B < 40 C_0^2 c$).* Here $c_"adv" max{1, N \/ B} <= max{c_"adv", c_"adv" dot 40 C_0^2 c} <= c$ (using $c_"adv" <= c$ and $c_"adv" <= 1 \/ (40 C_0^2)$), so setting $c' := c <= min(1 \/ (16 C_0^2), space (0.05 \/ log_2 C_1)^2)$ reduces the target leaf-size to $L(Psi) <= c' k^2$. Let $calE_"mid"$ be the event that at least $k\/2$ coordinates $j in [k]$ satisfy $|R_j^(-1)(1)| in [N\/3, 2 N\/3]$ (i.e., $|EE_(x^((j))) [(-1)^(R_j)]| <= 1\/3$). By binomial concentration and independence across $j in [k]$, $PP[not calE_"mid"] <= 2^(-Omega(k N))$ for all $k >= 1$ and $u >= 3$ (no upper bound on $k$). Apply Theorem 2.2 *directly* to the unclustered formula $Psi$ of leaf-size $M = L(Psi) <= c' k^2$ on the $k u$ raw input bits: we obtain a multilinear polynomial $P(x)$ of degree $d <= C_0 sqrt(c') k <= k\/4$ and $L_1 (P) <= C_1^(sqrt(c') k) = 2^(sqrt(c') (log_2 C_1) k) <= 2^(0.05 k)$ with $|Psi(x) - P(x)| <= gamma\/2$. Every raw monomial $chi_T (x)$ of degree $|T| <= d <= k\/4$ touches at most $k\/4$ of the $k$ blocks and hence misses at least $k\/4$ blocks in the balanced set. On $calE_"mid"$, by independence across blocks, *every* raw monomial $chi_T$ of degree $<= d$ simultaneously satisfies (with zero union bound over monomials!)
$ |EE_x [chi_T (x)(-1)^(G_k (R)(x))]| <= (1 / 3)^(k\/4) = 2^(-(log_2 3 \/ 4) k) < 2^(-0.39 k). $
Therefore $|EE_x [Psi(x)(-1)^(G_k (R)(x))]| <= gamma\/2 + 2^(0.05 k) dot 2^(-0.39 k) <= gamma - 2^(-0.39 k)$ for all $k >= k_0 (gamma)$, and $|1 - 2 mu(G_k)| <= (1\/3)^(k\/2) < 2^(-0.39 k)$ on $calE_"mid"$, completing both conclusions. #h(1fr) $square$

= Composite $upright("MOD")_m$ and periodic predicates (Proof of Theorem 2)

== Root-of-unity correlation tail lemma

*Lemma 3.1 (Elementary Root-of-Unity Correlation Tail Lemma).* _Let $m >= 2$, $kappa_m := sin^2 (pi \/ m)$, $omega := e^(2 pi i \/ m)$, $r in {1, dots, m - 1}$, and $Z_r (R)(x) := product_(j=1)^k omega^(r R_j (x^((j))))$. For every fixed real-valued $g : [N]^k -> [-1, 1]$ with $norm(g)_2 <= 1$, all $k >= 1$, and all $u >= 8$ ($N >= 256$),_
$ PP_(R tilde {0, 1}^(k N)) [|EE_(x in [N]^k) [g(x) Z_r (R)(x)]| >= 2 dot 2^(-0.0757 kappa_m k)] <= 4 dot 2^(-0.51 k N). $

*Proof.* By a union bound over the four events $plus.minus Re(dot) >= epsilon'$ and $plus.minus Im(dot) >= epsilon'$ with $epsilon' := sqrt(2) dot 2^(-0.0757 kappa_m k)$, it suffices to bound $A := {R in {0, 1}^(k N) : Re EE_x [g(x) Z_r (R)(x)] >= epsilon'}$. Suppose $|A| > 2^(0.49 k N)$. Since $g$ is real, Cauchy–Schwarz over $x in [N]^k$ gives
$ (epsilon')^2 <= norm(g)_2^2 dot EE_(R, R' in A) [EE_x [Z_r (R)(x) overline(Z_r (R'(x)))]] = EE_(R, R' in A) [product_(j=1)^k z_j], $
where $z_j := EE_(x^((j)) in [N]) [omega^(r(R_j (x^((j))) - R'_j (x^((j)))))]$. Fix $j in [k]$ and let $n_0, n_+, n_-$ count $i in [N]$ where $R_j (i) - R'_j (i)$ equals $0, +1, -1$, with $w_j := n_+ + n_- = |R_j plus.o R'_j|$ and $p_j := w_j \/ N$. Setting $theta := 2 pi r \/ m in (0, 2 pi)$ and using $|n_+ - n_-| <= w_j$ and $(1 - cos theta)^2 + sin^2 theta = 2(1 - cos theta) = 4 sin^2 (theta\/2) >= 4 kappa_m$:
$ |z_j|^2 = (1 - p_j (1 - cos theta))^2 + ((n_+ - n_-) / N sin theta)^2 <= 1 - 2(1 - cos theta) p_j (1 - p_j) <= 1 - 4 kappa_m p_j (1 - p_j). $
Letting $q_j := min(p_j, 1 - p_j) in [0, 1\/2]$, we have $p_j (1 - p_j) = q_j (1 - q_j) >= q_j \/ 2$, so $|z_j|^2 <= 1 - 2 kappa_m q_j <= e^(-2 kappa_m q_j)$ and $product_(j=1)^k |z_j| <= exp(-kappa_m sum_(j=1)^k q_j)$.

For fixed $R$, mapping $R'$ to $R''_j := R'_j plus.o bold(1)_(|R_j plus.o R'_j| > N\/2) bold(1)$ is at most $2^k$-to-1 and satisfies $|R plus.o R''| = N sum_j q_j$. With $d := 0.105$ ($1 - h(0.105) = 0.515352 > 0.51$), the number of $R'$ with $sum_j q_j <= d k$ is at most $2^k dot 2^(h(d) k N)$. Dividing by $|A| > 2^(0.49 k N)$ gives $PP_(A times A) [sum_j q_j <= 0.105 k] <= 2^k dot 2^(-0.005352 k N) < 2^(-0.1514 kappa_m k)$ (for $N >= 256$, $0.005352 N > 1.37 > 1 + 0.1514 kappa_m$). On the complement $sum q_j > 0.105 k$, $product |z_j| <= e^(-0.105 kappa_m k) < 2^(-0.1514 kappa_m k)$. Hence $(epsilon')^2 < 2 dot 2^(-0.1514 kappa_m k) = (epsilon')^2$, contradiction. #h(1fr) $square$

== Proof of Theorem 2

Let $C_0 = C_0 (gamma\/2)$ and $C_1 = C_1 (gamma\/2)$ be the constants of Theorem 2.2 for approximation error $gamma\/2$. Expand $h(z) - mu_phi = sum_(r=1)^(m-1) hat(phi)(r) product_(j=1)^k omega^(r z_j)$, where $sum_(r=1)^(m-1) |hat(phi)(r)| <= sqrt(m - 1) sqrt(sum |hat(phi)(r)|^2) <= sqrt(m)$ by Parseval/Cauchy–Schwarz (and $sum_(r=1)^(m-1) |hat(phi)(r)| = (m - 1)\/m < 1$ for $h = upright("MOD")_m$). Choose $c := min(0.003 \/ (C_0 log_2 C_1), space 1 \/ (81 C_0^2))$.

- *Clustered regime ($N \/ B >= 40 C_0^2 c kappa_m$):* Set $a := c kappa_m k$, $L := a dot k (N \/ B) = c kappa_m k^2 (N \/ B)$, $beta := 1 \/ (40 C_0^2 a)$, and $s := floor(beta k (N \/ B)) >= 1$. By Lemma 2.1 and Theorem 2.2, $M < 400 C_0^2 a^2$, $d dot s <= (1\/2) k (N \/ B)$, and $L_1 (P) <= C_1^(20 C_0 a) <= 2^(0.06 kappa_m k)$. The monomial family $calF$ has size $|calF| <= 2^(0.505 k N)$ for $u >= u_0$. By Lemma 3.1 and a union bound over $calF$ and $r in {1, dots, m - 1}$, with probability $1 - 4(m - 1) dot 2^(-0.005 k N)$, every $chi_T in calF$ and $r$ satisfy $|EE_x [chi_T (x) Z_r (R)(x)]| <= 2 dot 2^(-0.0757 kappa_m k)$. On this event, for every $Psi$ of leaf-size $<= L$,
  $ |EE_x [Psi(x)(h(R(x)) - mu_phi)]| <= norm(Psi - P)_infinity dot EE_x [|h(R(x)) - mu_phi|] + L_1 (P) dot (sum_(r=1)^(m-1) |hat(phi)(r)|) dot 2 dot 2^(-0.0757 kappa_m k). $
  The first term is $<= gamma\/2$ (as $|h - mu_phi| <= 1$). Under $kappa_m k >= K_0 log_2 (2 m)$ (with $K_0 >= 100$), $sqrt(m) <= 2^(0.005 kappa_m k)$ (and for $h = upright("MOD")_m$, $sum |hat(phi)(r)| < 1$ requires only $kappa_m k >= K_0$), so the second term is $<= 2 dot 2^(-0.0107 kappa_m k) <= gamma\/2$.
- *Unclustered regime ($L(Psi) <= c kappa_m^2 k^2$):* Apply Theorem 2.2 directly to $Psi$ (leaf-size $M <= c kappa_m^2 k^2$), obtaining a raw-bit polynomial $P(x)$ of degree $d <= C_0 sqrt(c) kappa_m k <= (1\/9) kappa_m k$ with $|Psi(x) - P(x)| <= gamma\/2$ (so $norm(P)_2 <= 1 + gamma\/2 <= 1.25$). On the event $calE_"mid"$ (at least $k\/2$ blocks have $|R_j^(-1)(1)| in [N\/3, 2 N\/3]$, failing w.p. $2^(-Omega(k N))$), each balanced block has $1 - |mu_j|^2 = 4 sin^2 (pi r \/ m) p_j (1 - p_j) >= (8\/9) kappa_m$ where $mu_j := EE_(x^((j))) [omega^(r R_j)]$. Expanding $Z_r (R)(x) = product_(j=1)^k (mu_j + tilde(f)_j (x^((j))))$ (Efron–Stein orthogonal decomposition across the $k$ independent blocks), every degree-$<= d$ raw polynomial $P(x)$ lies in the subspace of block-degree $<= d$, so by Cauchy–Schwarz and Parseval:
  $ |EE_x [P(x) Z_r (R)(x)]| <= norm(P)_2 dot sqrt(PP[sum_(j=1)^k Bern(1 - |mu_j|^2) <= d]). $
  Since $sum_j (1 - |mu_j|^2) >= (4\/9) kappa_m k >= 4 d$, Chernoff's bound gives $PP[<= d] <= exp(-(1\/4) kappa_m k)$, whence $|EE_x [P(x) Z_r (R)(x)]| <= 1.25 exp(-(1\/8) kappa_m k)$ simultaneously for all $r$ and all $Psi$ of leaf-size $<= c kappa_m^2 k^2$. Summing over $r$ gives $|EE_x [Psi(x)(h(R(x)) - mu_phi)]| <= gamma\/2 + 1.25 (sum |hat(phi)(r)|) exp(-(1\/8) kappa_m k) <= gamma$.

In both regimes, applying the bound also to $Psi equiv 1$ gives $|mu(h(R)) - mu_phi| <= gamma$, and the exact identity $PP[Psi = h(R)] = (1 - mu(h(R))) + (2 mu_phi - 1) mu(Psi) + 2 EE[Psi(h(R) - mu_phi)]$ yields $PP[Psi = h(R)] <= max(mu_phi, 1 - mu_phi) + 3 gamma$. #h(1fr) $square$

= Universal smooth dual-polynomial composition theorem (Proof of Theorem 3)

== Smooth dual-polynomial correlation tail and hypergeometric entropy

*Lemma 4.1 (Smooth Dual-Polynomial Correlation Tail Lemma).* _Under the hypotheses of Theorem 3, set $t := 2^(-2 C - 2) in (0, 1\/4]$, $f(t) := 1 - h((1 - t)\/2) > 0$, and $b := (1\/2) f(t) D$. Whenever $(1\/2) f(t) N >= log_2 (e k \/ D) + 2 log_2 (N + 1) + 2 C + 2$, for every fixed $g : [N]^k -> [-1, 1]$ with $norm(g)_2 <= 1$,_
$ PP_(R tilde calB_N^k) [|EE_(x in [N]^k) [g(x) psi(R(x))]| >= 2 dot 2^(-D)] <= 2 dot 2^(-b N). $

*Proof.* Let $A := {R in calB_N^k : EE_x [g(x) psi(R(x))] >= 2 dot 2^(-D)}$ and suppose $|A| > 2^(-b N) |calB_N|^k$. Cauchy–Schwarz over $x in [N]^k$ gives $4 dot 2^(-2 D) <= norm(g)_2^2 dot EE_(R, R' in A) [EE_x [psi(R(x)) psi(R'(x))]]$. Since every $R, R' in calB_N^k$ has balanced coordinates ($EE[(-1)^(R_j)] = EE[(-1)^(R'_j)] = 0$), distinct Fourier characters $chi_S (R)$ and $chi_T (R')$ ($S != T$) are orthogonal under $x tilde unif([N]^k)$. With $rho_j (R, R') := 1 - 2|R_j plus.o R'_j|\/N$ and $t_j := |rho_j (R, R')|$:
$ EE_x [psi(R(x)) psi(R'(x))] = sum_(|S| >= D) hat(psi)(S)^2 product_(j in S) rho_j (R, R') <= (max_(|S| = D) product_(j in S) t_j) dot norm(psi)_2^2. $
For each fixed $S subset.eq [k]$ of size $D$ and $R in calB_N^k$, concavity of $u |-> h((1 - e^u)\/2)$ implies any weight tuple $(w_j)_(j in S)$ with $product_(j in S) t_j > t^D$ has $product_(j in S) binom(N, w_j) <= 2^(D N (1 - f(t)))$. Summing over $(N + 1)^D$ weight tuples, $|calB_N|^(k - D)$ choices for $j in.not S$, and $binom(k, D)$ subsets $S$, and using $2^N \/ |calB_N| <= N + 1$:
$ PP_(R, R' in A) [max_(|S| = D) product_(j in S) t_j > t^D] <= binom(k, D) (N + 1)^(2 D) dot 2^(-(D f(t) - b) N) <= ((e k) / D (N + 1)^2 dot 2^(-(1\/2) f(t) N))^D <= t^D. $
Because $norm(psi)_2^2 <= 2^(2 C D)$, we get $4 dot 2^(-2 D) <= (t^D + t^D) dot 2^(2 C D) = 2 dot 2^(-2 D)$, contradiction. Symmetrically for $-psi$. #h(1fr) $square$

To lift Theorem 3 from balanced $R in calB_N^k$ to *unrestricted i.i.d. uniform* $R_1, dots, R_k : [N] -> {0, 1}$ whenever $D >= delta k$, we use an exact hypergeometric entropy bound.

*Lemma 4.2 (Exact Hypergeometric Entropy Inequality).* _For all $p in (0, 1)$ and all $rho in [-min(p\/(1 - p), (1 - p)\/p), 1]$,_
$ p dot h((1 - p)(1 - rho)) + (1 - p) dot h(p(1 - rho)) <= h((1 - |rho|) / 2). $

*Proof.* Fix $c := 1 - rho in (0, 2)$ and set $g(p) := p tilde(h)(c(1 - p)) + (1 - p) tilde(h)(c p)$ on $p in (max(0, 1 - 1\/c), min(1, 1\/c))$, where $tilde(h)(u) := -u ln u - (1 - u) ln(1 - u) = (ln 2) h(u)$. Note $g(p) = g(1 - p)$ and $g(1\/2) = tilde(h)(c\/2) = tilde(h)((1 - |rho|)\/2)$. Differentiating twice with $x := c p in (0, 1)$, $y := c(1 - p) in (0, 1)$ gives
$ (1) / c g''(p) = 2 ln((x) / (1 - x) dot (y) / (1 - y)) - (y) / (x(1 - x)) - (x) / (y(1 - y)). $
Putting $a := x\/(1 - x) > 0$ and $b := y\/(1 - y) > 0$, AM-GM yields
$ (y) / (x(1 - x)) + (x) / (y(1 - y)) = (b(1 + a)^2) / (a(1 + b)) + (a(1 + b)^2) / (b(1 + a)) >= 2 sqrt((1 + a)(1 + b)) > 2 sqrt(a b) > 4 ln sqrt(a b) = 2 ln(a b), $
since $u > 2 ln u$ for all $u > 0$. Thus $g''(p) < 0$ everywhere; strict concavity, symmetry $g(p) = g(1 - p)$, and continuity at the endpoints yield $g(p) <= g(1\/2)$. #h(1fr) $square$

== Proof of Theorem 3 (balanced and unrestricted uniform $R$)

Let $C_0 = C_0 (eta\/2)$ and $C_1 = C_1 (eta\/2)$ be the constants of Theorem 2.2 for error $eta\/2$ (for functions $H : {-1, +1}^M -> {-1, +1}$). Set $b_0 := (1\/2) f(t) > 0$ and choose $c := min(0.04 \/ (C_0 log_2 C_1), space 1 \/ (4 C_0^2))$.

*Balanced $R in calB_N^k$:*
- _Clustered regime ($N \/ B >= 40 C_0^2 c \/ b_0$):_ Set $a := c D$, $L := a dot b_0 D (N \/ B) = c b_0 D^2 (N \/ B)$, $beta := 1 \/ (40 C_0^2 a)$, and $s := floor(beta b_0 D (N \/ B)) >= 1$. By Lemma 2.1 and Theorem 2.2, $M < 400 C_0^2 a^2$, $d dot s <= (1\/2) b_0 D (N \/ B)$, and $L_1 (P) <= C_1^(20 C_0 a) <= 2^(0.8 D)$. The monomial family $calF$ has size $|calF| <= 2^(0.55 b_0 D N)$ for $u >= u_0$. By Lemma 4.1 and a union bound over $calF$, w.p. $1 - 2 dot 2^(-0.45 b_0 D N)$, every $chi_T in calF$ satisfies $|EE_x [chi_T (x) psi(R(x))]| <= 2 dot 2^(-D)$. On this event, since $R in calB_N^k$ gives $EE_x [|psi(R(x))|] = EE_z [|psi(z)|] = 1$:
  $ |EE_x [Psi(x) psi(R(x))]| <= norm(Psi - P)_infinity dot EE_x [|psi(R(x))|] + L_1 (P) dot 2 dot 2^(-D) <= eta / 2 + 2 dot 2^(-0.2 D) < eta $
  for all $D >= D_0 (C, eta)$.
- _Unclustered regime ($L(Psi) <= c D^2$):_ Apply Theorem 2.2 directly to $Psi$ (leaf-size $M <= c D^2$), obtaining a raw-bit polynomial $P(x)$ of degree $d <= C_0 sqrt(c) D <= D\/2 < D$ with $|Psi(x) - P(x)| <= eta\/2$. Every raw monomial in $P(x)$ touches at most $D - 1$ blocks; since $R in calB_N^k$ has uniform independent marginals on $\{0, 1\}^k$ and $psi$ has zero Fourier weight below degree $D$, $EE_x [P(x) psi(R(x))] = 0$ *identically*! Hence $|EE_x [Psi(x) psi(R(x))]| <= eta\/2 < eta$ deterministically for every $R in calB_N^k$.

In both regimes, $nu_R (x) := |psi(R(x))| \/ N^k$ is a probability distribution on $[N]^k$ and $gamma_0 - eta < EE_x [(h(R(x)) - Psi(x)) psi(R(x))] <= 2 PP_(x tilde nu_R) [Psi(x) != h(R(x))]$.

*Unrestricted uniform $R in {0, 1}^(k N)$ (when $D >= delta k$):* Let $overline(psi)_0 (z) := 2^(-k) psi(z)$, set $t := 2^(-2(C + 1) - 2)$, and pick $epsilon_0 = epsilon_0 (C, delta) in (0, 1\/4)$ with $(1 - 2 epsilon_0)^(-1\/delta) <= 4$ and $1 - h(1\/2 - epsilon_0) <= (1\/4) f(t)$. Condition on the weight vector $w = (w_1, dots, w_k)$ of $R$; by Chernoff, for all $k <= 2^(c_1 epsilon_0^2 N)$, the event $calE_"bal" := {forall j, |w_j \/ N - 1\/2| <= epsilon_0}$ holds w.p. $1 - 2^(-Omega_(C, delta)(N))$. For any $w in calE_"bal"$ with $p_j := w_j \/ N$, the law of $R(x)$ ($x tilde unif([N]^k)$) for every $R in calB_(N, w) := {R : |R_j| = w_j space forall j}$ is *exact* $mu_p = product_j Bern(p_j)$, and the reweighted dual $psi^((p))(z) := overline(psi)_0 (z) \/ mu_p (z)$ satisfies $EE_(mu_p) [|psi^((p))|] = 1$, $EE_(mu_p) [psi^((p)) h] >= gamma_0$, zero $p$-biased Fourier coefficients of degree $< D$, and $norm(psi^((p)))_(L_2 (mu_p))^2 <= (1 - 2 epsilon_0)^(-k) norm(psi)_2^2 <= 2^(2(C + 1) D)$. Working in the $p$-biased orthonormal basis gives $EE_x [psi^((p))(R) psi^((p))(R')] = sum_(|S| >= D) hat(psi^((p)))(S)^2 product_(j in S) rho_j^((p))(R, R')$ where $rho_j^((p)) = 1 - |R_j plus.o R'_j| \/ (2 N p_j (1 - p_j))$. By Lemma 4.2 and $|calB_(N, w_j)| = binom(N, w_j) >= (N + 1)^(-1) 2^(N h(p_j))$, for $ell = N p_j (1 - p_j)(1 - rho)$ and $t_j = |rho|$:
$ (binom(w_j, ell) binom(N - w_j, ell)) / (|calB_(N, w_j)|) <= (N + 1) dot 2^(N(1 - h(p_j))) dot 2^(-N f(t_j)). $
Taking products over $j in S$ ($|S| = D$), applying concavity of $u |-> h((1 - e^u)\/2)$, and using $1 - h(1\/2 - epsilon_0) <= (1\/4) f(t)$ yields $PP_(A times A) [max_(|S| = D) product_(j in S) t_j > t^D] <= binom(k, D)(N + 1)^(2 D) 2^(-(1\/4) f(t) D N) <= t^D$ for $u >= u_0 (C, delta)$. Thus Lemma 4.1 and the clustered/unclustered proof above hold on $calB_(N, w)$ w.p. $1 - 2^(-Omega_(C, delta)(D N))$ with hard distribution $nu_R^((p))(x) := |psi^((p))(R(x))| \/ N^k$; averaging over $w in calE_"bal"$ yields the unrestricted uniform bound w.p. $1 - 2^(-Omega_(C, delta)(N))$. #h(1fr) $square$

== Proofs of Corollaries 3.1 and 3.2

*Proof of Corollary 3.1 (Monotone $upright("MAJ")_k$, $upright("THR")_t$, $upright("EXACT")_t$).* For $upright("MAJ")_k$, set $t := ceil(k\/2)$ and $alpha := 1\/3$ (so $t in [alpha k, (1 - alpha) k]$ for all $k >= 3$). Let $m := floor((alpha\/2) k)$, $I := {w in {0, dots, k} : |w - t| <= m} subset.eq [(alpha\/2) k, (1 - alpha\/2) k]$, and $Z_I := {z in {0, 1}^k : |z| in I}$.
1. _Approximate degree on $Z_I$:_ Fixing $k - 2 m$ coordinates to have $t - m$ ones and $k - t - m$ zeros restricts $h$ on $Z_I$ to $upright("MAJ")_(2 m)$ or $upright("EXACT")_m$. By Paturi \[8\], both have $(1\/3)$-approximate degree $Omega(m) = Omega(alpha k)$. Composing any $(1 - gamma)$-approximating polynomial of degree $d$ with an $O(1\/gamma)$-degree sign-amplification polynomial yields a $(1\/3)$-approximant of degree $O(d\/gamma)$, forcing $tilde(deg)_(1 - gamma)(h|_(Z_I)) >= D := floor(c_1 alpha gamma k)$.
2. _LP duality and $S_k$-symmetrization:_ Strong LP duality on $Z_I$ gives $psi_0$ supported on $Z_I$ with $sum |psi_0| = 1$, $sum psi_0 h > 1 - gamma$, and $sum psi_0 q = 0$ for all $deg(q) < D$. Averaging over $pi in S_k$ and renormalizing gives a symmetric dual $overline(psi)_0$ supported on $Z_I$ with the same properties.
3. _$L_2$-smoothness:_ Setting $a_w := sum_(|z| = w) overline(psi)_0 (z)$ ($sum_(w in I) |a_w| = 1$) and $psi(z) := 2^k overline(psi)_0 (z)$:
   $ norm(psi)_2^2 = sum_(w in I) (2^k) / (binom(k, w)) a_w^2 <= max_(w in I) (2^k) / (binom(k, w)) <= (k + 1) dot 2^((1 - h(alpha\/2)) k) <= 2^(2 C D) $
   for $C = O((1 - h(alpha\/2)) \/ (alpha gamma))$.
4. _Conclusion:_ Apply Theorem 3 with $gamma_0 = 1 - gamma$ and $eta = gamma\/2$. Since $EE_(nu_R) [h(R) sgn(psi(R))] > 1 - gamma$ implies $PP_(nu_R) [h(R) != sgn(psi(R))] < gamma\/2$, and $|EE_(nu_R) [Psi dot sgn(psi(R))]| < gamma\/2$ implies $PP_(nu_R) [Psi = sgn(psi(R))] < 1\/2 + gamma\/4$, the triangle inequality gives $PP_(x tilde nu_R) [Psi(x) = h(R(x))] < 1\/2 + gamma$. #h(1fr) $square$

*Proof of Corollary 3.2 (Uniform random outer $h$ — uniform-$x$ average-case).* Set $epsilon_0 := 0.002$ (so $1 - h(1\/2 - epsilon_0) approx 1.15 times 10^(-5) < (1\/4) f(2^(-2))$). For any fixed $w in calE_"bal"$ with $p_j = w_j \/ N in [1\/2 - epsilon_0, 1\/2 + epsilon_0]$ ($p_j = 1\/2$ for balanced $R in calB_N^k$), decompose $h = h_(< 0.4 k)^((p)) + h_(>= 0.4 k)^((p))$ directly in the $p$-biased orthonormal basis of $L_2 ({0, 1}^k, mu_p)$ (with no $2^(-k)\/mu_p$ reweighting). Writing $norm(h_(< 0.4 k)^((p)))_(L_2 (mu_p))^2 = h^top M h$ where $M = D^(1\/2) P_(< 0.4 k) D^(1\/2)$, $D = diag(mu_p (z))$, and $rank(P_(< 0.4 k)) = r <= 2^(h(0.4) k)$: $mu_max := max_z mu_p (z) <= 2^(-0.994 k)$ ($2^(-k)$ for $p_j = 1\/2$), $EE_h [h^top M h] = tr(M) <= mu_max r <= 2^(-0.023 k)$, $norm(M)_"op" <= 2^(-0.994 k)$, and $norm(M)_F^2 <= mu_max tr(M) <= 2^(-1.017 k)$. By the Hanson–Wright inequality \[9\], $PP_h [norm(h_(< 0.4 k)^((p)))_(L_2 (mu_p)) > 2^(-0.01 k)] <= 2^(-Omega(2^(0.97 k)))$ (and $2^(-Omega(2^(0.98 k)))$ for $p_j = 1\/2$).

Condition on any $h$ with $norm(h_(< 0.4 k)^((p)))_(L_2 (mu_p)) <= 2^(-0.01 k)$ and set $psi := h_(>= 0.4 k)^((p))$: it has pure $p$-biased degree $>= 0.4 k$, $norm(psi)_(L_2 (mu_p)) <= 1$ ($C = 0$), and $EE_x [|psi(R(x))|] <= 1$. Applying the $p$-biased correlation-tail and clustered/unclustered proof of Section 4.2 to $psi$ gives, w.p. $1 - 2^(-Omega(k 2^u))$ over $R tilde calB_(N, w)$, for every $Psi$ of leaf-size $<= c(gamma) k^2 max{1, N \/ B}$ and its $(gamma\/2)$-approximant $P$:
$ |EE_(x in [N]^k) [Psi(x) h(R(x))]| <= norm(h_(< 0.4 k)^((p)))_(L_2 (mu_p)) + norm(Psi - P)_infinity dot EE_x [|psi(R(x))|] + |EE_x [P(x) psi(R(x))]| < gamma, $
giving $PP_(x tilde unif([N]^k)) [Psi(x) = h(R(x))] = 1\/2 + (1\/2) EE_x [Psi(x) h(R(x))] < 1\/2 + gamma$. By independence of $(h, R)$ (Fubini) and averaging over $w in calE_"bal"$, both claims follow. #h(1fr) $square$

== Sharp diagnosis of the $upright("OR")_k \/ upright("AND")_k$ smoothness barrier

Why does Theorem 3 require $L_2$-smoothness $norm(psi)_2 <= 2^(C D)$, and why does $upright("OR")_k$ fail it? For $upright("OR")_k : {0, 1}^k -> {-1, +1}$ ($upright("OR")_k (0^k) = -1$, $+1$ elsewhere), $tilde(deg)_(1\/3)(upright("OR")_k) = Theta(sqrt(k))$. Any dual polynomial $psi_0$ orthogonal to constants ($sum_z psi_0 (z) = 0$) with $sum_z psi_0 (z) upright("OR")_k (z) > 1\/3$ satisfies $-2 psi_0 (0^k) > 1\/3$, forcing $|psi(0^k)| = 2^k |psi_0 (0^k)| > (1\/6) 2^k$ and hence
$ norm(psi)_2^2 >= 2^(-k) psi(0^k)^2 > (1) / 36 dot 2^k = 2^(Theta(k)) >> 2^(O(sqrt(k))) = 2^(O(D)). $
Thus the correlation-tail product $t^D norm(psi)_2^2 = 2^(k - O(sqrt(k)))$ blows up exponentially. This obstruction is inherent and sharp: $upright("OR")_k (R_1, dots, R_k) = or.big_(j=1)^k R_j (x^((j)))$ has a linear De Morgan formula of size $O(k dot 2^u \/ log_2 u)$, cleanly separating linear $upright("OR")_k \/ upright("AND")_k$ from quadratic $upright("XOR")_k \/ upright("MOD")_m \/ upright("MAJ")_k$.

= Elementary $2 times$ Shannon counting for all $k >= 2$ (Proof of Theorem 5)

In this section we prove Theorem 5 by completely elementary combinatorial methods (zero external quantum or approximate-degree theorems).

== Sharpness and structural barriers at $2k - 1$ and $2k$

- *Exact 2-piece and 3-piece black-box ceiling ($2k - 1$):*
  - _2-piece:_ $Phi[square.stroked] = (R_1 and not G_(k-1)) or (not R_1 and square.stroked)$ has entropy $H(Phi) = k N$, and $Psi = G_(k-1)$ has entropy $H(Psi) = (k - 1) N$; total $(2k - 1) N$.
  - _3-piece ($C[Psi_L or Psi_R]$):_ $C[square.stroked] = square.stroked$, $Psi_L = bold(1)_(x_1 in H_L) and G_k$, $Psi_R = bold(1)_(x_1 in H_R) and G_k$ for a fixed half-partition $[N] = H_L union.sq H_R$; then $H(Psi_L) = H(Psi_R) = (k - 1\/2) N$, total $(2k - 1) N$.
- *Exact 4-piece black-box ceiling ($2k$):* A balanced split $G_k = (G_A and not G_B) or (not G_A and G_B)$ ($|A| = |B| = k\/2$) uses four pieces of entropy $(k\/2) N$ each, total $2k N$.
- *Case-1 corank barrier at $2k$:* For odd $k >= 3$, the context $C[square.stroked] = (and.big_(j=1)^k R_j) or ((or.big_(j=1)^k R_j) and square.stroked)$ satisfies $C[G_k] = G_k$: it passes the slot through unless all row values agree, in which case their XOR is the common value. The context uses two copies of each row formula. For fixed $k$, realizations of size $(1 + o(1)) N \/ log_2 u$ per row thus give $(2k + o(1)) N \/ log_2 (k u)$ leaves.
  Its determined set is the union, over bits $b$ attained by every row, of the boxes $product_(j=1)^k R_j^(-1)(b)$. On each such box a kernel vector is constant on each of its $k$ parts (vary one coordinate), and those constants sum to zero. Each box therefore contributes $k-1$ dimensions. Every column outside these boxes contributes one more, since it is zero. In particular, if all rows are nonconstant, the full $F2$-corank is $2k-2 << theta N$ for fixed $k, theta > 0$ as $N$ grows. This condition fails with probability at most $2k dot 2^(-N)$ for uniform random rows. Opposite constant rows, by contrast, give an empty determined set and corank $k N$.

== General robust corank-ball lemma and 2-piece bound

After pushing negations to leaves, every 1-hole context $C[square.stroked]$ over $[N]^k$ is monotone increasing in its slot ($C[0](x) <= C[1](x)$ pointwise). Let $G_D (C) := {x in [N]^k : C[0](x) = C[1](x)}$ be its *determined set* and $F_C (x) := C[0](x)$ its determined value on $G_D (C)$; outside $G_D (C)$, monotonicity forces $C[z](x) = z$. For any $E subset.eq [N]^m$, let $A_E in F2^(|E| times m N)$ be the incidence matrix whose row for $y = (y_1, dots, y_m) in E$ has $1$'s in positions $(j, y_j)$ ($j in [m]$), and let $d(E) := m N - rank_(F2)(A_E) = dim ker(A_E)$ be its $F2$-corank.

*Lemma 5.1 (Exact Hypergraph Corank-Ball Lemma).* _Let $m >= 2$, $N >= 1$, $theta in (0, m]$, and let $E subset.eq [N]^m$ have basis $V = [V^((1)) | dots | V^((m))] in F2^(d times m N)$ of $ker(A_E)$. If some coordinate $j^* in [m]$ satisfies $rank(V^((j^*))) > (theta\/m) N$, then there exists $z^* in [N]$ such that $|E inter {x_(j^*) = z^*}| < (m\/theta) N^(m-2)$. Consequently, for any $Psi : [N]^m -> {0, 1}$ agreeing with $G_m (R)$ outside $E$, the tuple $R^((-j^*))$ is determined by $(Psi, j^*, z^*, R_(j^*)(z^*))$ up to at most $2^(m-1) N^((m-1)(m-2)) (N + 1)^((m-1) floor(m\/theta))$ choices._

*Proof.* Let $r := rank(V^((j^*))) > (theta\/m) N$. Choose $r$ linearly independent columns of $V^((j^*))$, indexed by $z_1, dots, z_r in [N]$; they are pairwise distinct. For each $i in [r]$, every $y in E_i := {y in [N]^(m-1) : (y, z_i) in E}$ satisfies $plus.o.big_(j != j^*) v_j (y_j) = v_(j^*)(z_i)$. Hence $E_1, dots, E_r$ are pairwise disjoint subsets of $[N]^(m-1)$, so some $z^* = z_(i^*)$ has $|E_(i^*)| <= N^(m-1) \/ r < (m\/theta) N^(m-2)$. Averaging $|E_(i^*)|$ over $y^((-j)) in [N]^(m-2)$ for each $j != j^*$ yields a 1D fiber intersecting $E_(i^*)$ in at most $floor(m\/theta)$ points, pinning $R_j$. #h(1fr) $square$

We now state the error-resilient upgrade in general $(lambda, m, theta)$ form, serving Theorems 5, 7, 4, and 8.

*Lemma 5.2 (General Robust Corank-Ball Lemma).* _Let $m >= 2$, $E subset.eq [N]^m$, $lambda > 0$, and set $eta := 2 lambda$. Define the error-resilient kernel_
$ K_eta (E) := {v in F2^(m N) : |{y in E : plus.o.big_(j=1)^m v_j (y_j) = 1}| <= eta N^(m-1)}. $
1. _For any fixed $F : E -> {0, 1}$, if $R, R' in F2^(m N)$ satisfy $plus.o.big_(j=1)^m R_j (y_j) = F(y)$ on $E without Delta_R$ and $plus.o.big_(j=1)^m R'_j (y_j) = F(y)$ on $E without Delta_(R')$ for some (possibly distinct) sets $Delta_R, Delta_(R') subset.eq [N]^m$ with $|Delta_R|, |Delta_(R')| <= lambda N^(m-1)$, then $R plus.o R' in K_eta (E)$. Hence, for every $T subset.eq [m]$, fixing $(E, F)$ leaves at most $|proj_T (K_eta (E))|$ consistent tuples $R_T$._
2. _For any set $Delta subset.eq [N]^m$ with $|Delta| <= lambda N^(m-1)$ and any $theta in (0, m\/4]$, if some coordinate $j_1 in [m]$ satisfies $|proj_(j_1)(K_eta (E))| > 2^((theta\/m) N)$, then there exists $z_(i^*) in [N]$ such that_
   $ |(E union Delta) inter {y_(j_1) = z_(i^*)}| <= D(m, theta, lambda) dot N^(m-2), quad D(m, theta, lambda) := (2 m log_2 (2 e m \/ theta)) / theta dot (1 + 9 lambda). $

*Proof.*
1. Every $y in E$ with $plus.o.big_j (R_j plus.o R'_j)(y_j) = 1$ lies in $Delta_R union Delta_(R')$, which has size $<= 2 lambda N^(m-1) = eta N^(m-1)$. Fixing one consistent $R^((0))$, every consistent $R_T$ has the form $R_T^((0)) plus.o proj_T (v)$ with $v in K_eta (E)$.
2. Let $calF := proj_(j_1)(K_eta (E)) subset.eq {0, 1}^N$ and $r := VC(calF) >= 1$. By Sauer–Shelah \[7\], $2^((theta\/m) N) < |calF| <= (e N \/ r)^r$, forcing $r > theta N \/ (2 m log_2 (2 e m \/ theta))$. Let $Z = {z_1, dots, z_r} subset.eq [N]$ be shattered by $calF$. For each $p in {0, 1}^r$, pick $v^((p)) in K_eta (E)$ with $v_(j_1)^((p))|_Z = p$ ($M := 2^r$). Define orthogonal vectors $chi_i in {plus.minus 1}^M$ by $(chi_i)_p = (-1)^(p_i)$ ($langle chi_i, chi_(i') rangle = M delta_(i, i')$), and for each $y^((-j_1)) in [N]^(m-1)$ define $chi(y^((-j_1)))_p := (-1)^(plus.o.big_(j != j_1) v_j^((p))(y_j))$.
   Let $S(y^((-j_1))) := {i in [r] : (y^((-j_1)), z_i) in E}$ and $s := |S(y^((-j_1)))|$. By Bessel's inequality, $sum_(i in S) langle chi_i, chi(y^((-j_1))) rangle^2 <= M^2$, so Cauchy–Schwarz gives $sum_(i in S) langle chi_i, chi(y^((-j_1))) rangle <= sqrt(s) M$. Since $(s - sqrt(s))\/2 >= (s - 1)\/4$ for all $s >= 0$,
   $ sum_(i in S) (M - langle chi_i, chi(y^((-j_1))) rangle) / 2 >= (s - sqrt(s)) / 2 M >= (s - 1) / 4 M. $
   Summing over $y^((-j_1)) in [N]^(m-1)$ and using $v^((p)) in K_eta (E)$ gives $(M\/4) sum_(y^((-j_1))) (|S(y^((-j_1)))| - 1) <= M eta N^(m-1)$, so $sum_(i=1)^r |E inter {y_(j_1) = z_i}| <= (1 + 4 eta) N^(m-1)$. Adding $sum_(i=1)^r |Delta inter {y_(j_1) = z_i}| <= lambda N^(m-1)$ and averaging over $i in [r]$ yields $z_(i^*) in Z$ with $|(E union Delta) inter {y_(j_1) = z_(i^*)}| <= (1 + 9 lambda) N^(m-1) \/ r <= D(m, theta, lambda) N^(m-2)$. #h(1fr) $square$

*Lemma 5.3 (Elementary 2-Piece Counting Bound).* _Let $k >= 2$, $theta in (0, 1)$ with $k^2 u \/ theta = o(N)$ and $theta = o(1)$, and consider pairs $(tilde(C), tilde(Psi))$ of a 1-hole monotone context $tilde(C)$ (normalized weight $beta$) and subformula $tilde(Psi)$ (normalized weight $gamma$) with $tilde(C)[tilde(Psi)] = G_k (R)$. The number of tuples $R in F2^(k N)$ realized by such pairs is at most $2^((max(beta, gamma, (1 + beta + gamma)\/2) + theta + o(k)) N)$ (with $o(1)$ and $log_2 u$ for fixed $k$). In particular, pairs with $beta, gamma < k - epsilon\/4$ and $beta + gamma <= 2k - 1 - epsilon + o(1)$ realize at most $2^((k - epsilon\/4 + theta + o(1)) N)$ tuples $R$._

*Proof.* Let $V = [V^((1)) | dots | V^((k))]$ be a basis of $ker(A_(G_D (tilde(C))))$ of dimension $d$. Case 1 ($d <= theta N$) gives $<= 2^((beta + theta + o(k)) N)$. In Case 2 ($d > theta N$), pick $j^*$ with $rank(V^((j^*))) >= d\/k > (theta\/k) N$, so Lemma 5.1 pins $R^((-j^*))$ from $tilde(Psi)$ up to $2^(o(N))$ choices. If $d^((-j^*)) := rank(V^((-j^*))) > theta N$ (Subcase 2a), a second coordinate $j^(**)$ pins $R_(j^*)$ too, giving $<= 2^((gamma + o(k)) N)$. If $d^((-j^*)) <= theta N$ (Subcase 2b), Heavy/Light double-counting on $R^((-j^*))$ at threshold $delta = max(0, (1 + gamma - beta)\/2)$ yields $<= 2^((max((1 + beta + gamma)\/2, beta) + theta + o(k)) N)$. #h(1fr) $square$

== Complete proof of Theorem 5

For $k = 2$, $1\/3$–$2\/3$ separation on $L' <= (3 - epsilon) N \/ log_2 u$ gives $beta, gamma <= 2 - (2\/3) epsilon + o(1)$ and $beta + gamma <= 3 - epsilon + o(1)$, so Lemma 5.3 yields $<= 2^((2 - epsilon\/2 + o(1)) N)$.

Fix $k >= 3$ and push negations to leaves. We write the proof for fixed $k$; for growing $k$ with $k^3 u^2 = o(N)$, replace $epsilon$ by $epsilon k$ and $log_2 u$ by $log_2 (k u)$ throughout. Set $theta := (k^3 u^2 \/ N)^(1\/3) = o(1)$, so $D := D(k - 1, theta, k\/theta) <= (20 k^2 log_2 (2 e k \/ theta))\/theta^2$ satisfies $k D u = O(theta N) = o(N)$ and $k^2 u \/ theta = o(N)$.

*Step 1 (3-piece split).* Let $L' <= L := floor((2k - 1 - epsilon) N \/ log_2 u)$ and $T := floor((k - epsilon\/2) N \/ log_2 u)$. If $L' < T$, direct counting gives $<= 2^((k - epsilon\/2 + o(1)) N)$. Otherwise walk down to $v$ with $s(v) >= T$ and children $s_L, s_R < T$; by De Morgan duality, WLOG $Phi = C[Psi_L or Psi_R]$ with normalized weights $a, b < k - epsilon\/2$, $a + b >= k - epsilon\/2 - o(1)$, $a + b + c <= 2k - 1 - epsilon + o(1)$, forcing $c <= k - 1 - epsilon\/2 + o(1) < k - epsilon\/2$.

*Step 2 (Cuts 2 and 3).* Lemma 5.3 on Cut 2 ($C[square.stroked or Psi_R]$ vs. $Psi_L$) and Cut 3 ($C[Psi_L or square.stroked]$ vs. $Psi_R$) eliminates $b + c < k - epsilon\/4$ and $a + c < k - epsilon\/4$, forcing $a + b = 2(a + b + c) - (a + c) - (b + c) <= 2k - 2 - (3\/2) epsilon + o(1)$.

*Step 3 (Cut 1 and Subcase 2a via Lemma 5.2).* Apply Cut 1 ($C$ vs. $Psi_L or Psi_R$): Case 1 ($d <= theta N$) gives $<= 2^((c + theta + o(1)) N)$; Subcase 2b ($d > theta N, d^((-j^*)) <= theta N$) gives $<= 2^((max((1 + a + b + c)\/2, c) + theta + o(1)) N)$. In Subcase 2a ($d > theta N, d^((-j^*)) > theta N$), there exist $j^* != j^(**)$ with $rank(V^((j^*))), rank(V^((j^(**)))) > (theta\/k) N$, so Lemma 5.1 yields slices $z^*, z^(**) in [N]$ with $|Delta^*|, |Delta^(**)| < (k\/theta) N^(k-2)$. Set $E_L := {y : Psi_L (y, z^*) = 1}$, $E'_L := {y : Psi_L (y, z^(**)) = 1}$, and $eta := 2 k \/ theta$. For $|T| = k - 2$, let $calQ_D (R_T)$ be the set of $Psi_R in calP_(s_R)$ having a 1D fiber within Hamming distance $<= floor(D)$ of $R_j$ or $not R_j$ for every $j in T$ ($sum_(R_T) |calQ_D (R_T)| <= 2^((b + o(1)) N)$). Split exhaustively on $K_eta (E_L)$ and $K_eta (E'_L)$:
- _Case 2a-1 ($|K_eta (E_L)| <= 2^(theta N)$):_ $(Psi_L, z^*, b^*)$ pins $R^((-j^*))$ up to $2^(theta N)$ choices. If $|proj_(j^*)(K_eta (E'_L))| <= 2^(theta N)$ (i), all $k$ functions are pinned: count $<= 2^((a + 2 theta + o(1)) N)$. Otherwise (ii), Lemma 5.2(2) on $E'_L$ gives $Psi_R in calQ_D (R^((-j^*, -j^(**))))$; Heavy/Light on $R^((-j^*, -j^(**)))$ gives $<= 2^((max((2 + a + b)\/2, a) + theta + o(1)) N)$.
- _Case 2a-2 ($|K_eta (E_L)| > 2^(theta N)$, $exists j_1 != j^*$ with $|proj_(j_1)(K_eta (E_L))| > 2^((theta\/(k-1)) N)$, and $|proj_([k] without {j^*, j_1})(K_eta (E_L))| <= 2^(theta N)$):_ Lemma 5.2(2) at $j_1$ gives $Psi_R in calQ_D (R^((-j^*, -j_1)))$, while $(Psi_L, z^*, b^*)$ pins $R^((-j^*, -j_1))$ up to $2^(theta N)$; Heavy/Light gives $<= 2^((max((2 + a + b)\/2, a) + theta + o(1)) N)$.
- _Case 2a-3 ($|K_eta (E_L)| > 2^(theta N)$ and $|proj_([k] without {j^*, j_1})(K_eta (E_L))| > 2^(theta N)$):_ Some $j_2 in.not {j^*, j_1}$ has $|proj_(j_2)(K_eta (E_L))| > 2^((theta\/(k-2)) N)$, so Lemma 5.2(2) at $j_1, j_2$ shows $Psi_R$ pins $R^((-j^*))$ up to $2^(o(N))$. If $|proj_([k] without {j^*, j^(**)})(K_eta (E'_L))| > 2^(theta N)$ (i), Lemma 5.2(2) on Slice 2 pins $R_(j^*)$ from $Psi_R$ too: count $<= 2^((b + o(1)) N)$. Otherwise (ii), Heavy/Light on $R^((-j^*, -j^(**)))$ gives $<= 2^((max((2 + a + b)\/2, a) + theta + o(1)) N)$.

Since $a, b, c < k - epsilon\/2$ and $(2 + a + b)\/2 <= k - (3\/4) epsilon + o(1)$, union bounding over $(L', s_L, s_R)$ yields failure probability $<= 2^(-Omega(epsilon N))$ (and $2^(-Omega(epsilon k N))$ for growing $k$). #h(1fr) $square$

= Elementary bounds for general and random outer functions (Proof of Theorem 6)

Fix $h : {0, 1}^k -> {0, 1}$ ($k >= 3$). For $j^* in [k]$, define the *sensitivity set* $S_(j^*)(R_((-j^*))) := {y in [N]^(k-1) : h(R_((-j^*))(y), 0) != h(R_((-j^*))(y), 1)}$.

*Lemma 6.1 (Non-Linear Corank-Ball Lemma).* _Fix $C$ (determining $G_D (C)$ and $F_C$), $theta in (0, k\/4]$, $j^* in [k]$, and $M_0 := (4 k log_2 (2 e k \/ theta))\/theta dot N^(k-2)$. For $calR(C) := {R : h(R(x)) = F_C (x) space forall x in G_D (C)}$ and $calR_"bad"^((j^*))(C) := {R in calR(C) : forall z in [N], |{y in S_(j^*)(R_((-j^*))) : (y, z) in G_D (C)}| > M_0}$, we have $|proj_(j^*)(calR_"bad"^((j^*))(C))| <= 2^((theta\/k) N)$._

*Proof.* If $> 2^((theta\/k) N)$, Sauer–Shelah gives shattered $Z = {z_1, dots, z_r}$ with $r > theta N \/ (2 k log_2 (2 e k \/ theta))$ and witnesses $R^((p)) in calR_"bad"^((j^*))(C)$ ($p in {0, 1}^r$). Summing $Sigma := sum_p sum_(i=1)^r |{y in S_(j^*)(R_((-j^*))^((p))) : (y, z_i) in G_D (C)}|$ gives $Sigma > 2^r r M_0 > 2 dot 2^r N^(k-1)$. Yet for each $y in [N]^(k-1)$ with $S(y) := {i in [r] : (y, z_i) in G_D (C)}$ ($s = |S(y)|$), sensitivity forces $p|_(S(y)) in {F_C (y, dot)|_(S(y)), not F_C (y, dot)|_(S(y))}$, allowing at most $min(2^r, 2 dot 2^(r - s))$ values of $p$; since $s dot min(1, 2^(1 - s)) <= 1 < 2$, $Sigma <= 2 dot 2^r N^(k-1)$, contradiction. #h(1fr) $square$

*Lemma 6.2 (Robust Non-Linear Corank-Ball Lemma).* _Suppose $H_(plus.o, 3)(h) = binom([k], 3)$ with witnesses $rho^((j^*, j_1, j_2))$. Fix $j^* != j_1$, $E_L subset.eq [N]^(k-1)$, $b^* in {0, 1}$, $theta in (0, k\/4]$, and $D := (42 k^2 log_2^2 (2 e k \/ theta))\/theta^2$. Let $A_(j^*, j_1)(R_((-j^*))) := union.big_(j_2 in.not {j^*, j_1}) {y^((-j^*, -j_1)) : R_r (y_r) = rho_r^((j^*, j_1, j_2)) space forall r in.not {j^*, j_1, j_2}}$. Define $calR_(L, "bad")^((j^*, j_1))(E_L, b^*)$ as the set of $R_((-j^*))$ admitting $Delta^* subset.eq S_(j^*)(R_((-j^*)))$ of size $<= M_0$ such that (i) $h(R_((-j^*))(y), b^*) = 1$ on $(E_L inter S_(j^*)(R_((-j^*)))) without Delta^*$, and (ii) for all $z in [N]$, $|\{y^((-j^*, -j_1)) in A_(j^*, j_1)(R_((-j^*))) : (y^((-j^*, -j_1)), z) in E_L union Delta^*\}| > D N^(k-3)$. Then $|proj_(j_1)(calR_(L, "bad")^((j^*, j_1))(E_L, b^*))| <= 2^((theta\/k) N)$._

*Proof.* If $> 2^((theta\/k) N)$, Sauer–Shelah gives shattered $Z = {z_1, dots, z_r}$ ($r > theta N \/ (2 k log_2 (2 e k \/ theta))$) and witnesses $(R_((-j^*))^((p)), Delta^((p) *))$. For fixed $y^((-j^*, -j_1))$ with $S = {i in [r] : (y^((-j^*, -j_1)), z_i) in E_L}$ ($s = |S|$) and $P_y = {p : y^((-j^*, -j_1)) in A_(j^*, j_1)(R_((-j^*))^((p)))}$ (measure $alpha = |P_y|\/2^r$), every $p in P_y$ satisfies $|\{i in S : (y^((-j^*, -j_1)), z_i) in Delta^((p) *)\}| >= Y(p) := min(wt(p|_S), s - wt(p|_S))$. By Hoeffding ($PP[Y(p) < s\/4] <= 2 e^(-s\/8)$) and $max_(s >= 0) (s\/2) e^(-s\/8) = 4\/e < 1.5$, $(1\/2^r) sum_(p in P_y) Y(p) >= (1\/4) alpha s - 1.5$. Summing over $y^((-j^*, -j_1)) in [N]^(k-2)$ and adding $(1\/2^r) sum_p |Delta^((p) *)| <= M_0$ bounds the average count of $(E_L union Delta^((p) *))$ over $A_(j^*, j_1)$ by $5 M_0 + 6 N^(k-2)$, contradicting $> r dot D N^(k-3) > 5.25 M_0 > 5 M_0 + 6 N^(k-2)$. #h(1fr) $square$

*Proof of Theorem 6.*
1. For uniform random $h$, $PP[H_(plus.o, 3)(h) = binom([k], 3)] >= 1 - binom(k, 3)(127\/128)^(2^(k-3)) = 1 - 2^(-Omega(2^k))$. Fix $h$ with $H_(plus.o, 3)(h) = binom([k], 3)$, restrict to balanced tuples $|R_r^(-1)(b)| >= N\/3$ (failure prob $<= 2 k dot 2^(-Omega(N))$), and set $theta := (3^k k^3 u^2 \/ N)^(1\/3) = o(1)$ (so $3^(k-3) D u = o(N)$). Replacing Lemma 5.1 by Lemma 6.1 in the 2-piece bound and Lemma 5.2 by Lemma 6.2 in Subcase 2a (averaging over $Y_(rho^((j^*, j_1, j_2)))$ of size $>= (N\/3)^(k-3)$ to get $Psi_R in calQ_(3^(k-3) D)(R^((-j^*, -j_1)))$) reproduces Section 5.3 verbatim, yielding $(2k - 1 - epsilon) 2^u \/ log_2 u$ (fixed $k$, w.p. $1 - 2^(-Omega(epsilon 2^u))$) and $(1 - epsilon)(2k - 1) 2^u \/ log_2 (k u)$ (growing $k$ with $3^k k^3 u^2 = o(2^u)$, w.p. $1 - 2^(-Omega(2^u))$).
2. For fixed $k$ and essential $h$, any non-empty $J_"good" subset.eq [k]$ has either $N_(G_plus.o (h))(J_"good") = [k]$ or $|N_(G_plus.o (h))(J_"good") without J_"good"| >= kappa(G_plus.o (h))$, so Lemma 6.1 + $1\/3$–$2\/3$ separation gives $(min((3\/2)k, k + kappa(G_plus.o (h))) - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$. The fixed-arity hypothesis matters: at $k=2^N$ an all-zero table occurs with probability at least $1-e^(-1)$ and collapses the AND outer to a constant. For fixed $k$, all the needed table restrictions hold simultaneously by a finite union bound; nonconstant tables realize either exterior bit. Let $w_i$ count leaves on block $i$ in units of $N\/log_2 u$. For fractional matching, restricting $k - 1$ inputs gives $w_i >= 1 - o(1)$ and restricting $k - 2$ inputs on edges ${i, j} in E(G_plus.o (h))$ via Theorem 8 ($k = 2$, w.p. $1 - o(1)$) gives $w_i + w_j >= 3 + 4 times 10^(-25) - o(1)$; summing against an optimal fractional matching yields $sum_i w_i >= k + (1 + 4 times 10^(-25)) nu^*(G_plus.o (h)) - o(1)$. For $F_(K_d^((3)))$, slicing at $x = z^*$ leaves a 2D bipartite slice $[N]^2$, so Lemma 5.2 + Section 5.3 give $(2d - 1 - epsilon) 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega(epsilon 2^u))$. #h(1fr) $square$

= Noisy $G_m$ bounds, full $+1$ jump for $k >= 5$, and disjoint-block lifts (Proof of Theorem 7)

Say a De Morgan formula $Phi_m$ *$eta$-approximates* $G_m$ if $|Delta_"err"| := |{x in [N]^m : Phi_m (x) != G_m (x)}| <= eta N^(m-1)$.

*Lemma 7.1 (Noisy $G_m$ Lower Bound for $m >= 3$).* _For every fixed $m >= 3$, $epsilon in (0, 1)$, and $eta = (m + 1) N^(1\/10)$, for all sufficiently large $u$, w.p. $>= 1 - 2^(-(epsilon\/5) N)$, no De Morgan formula of leaf-size $<= (2m - 1 - epsilon) N \/ log_2 u$ $eta$-approximates $G_m$ or $not G_m$._

*Proof.* Run Section 5.3 with two nested applications of Lemma 5.2: Level 1 on $G_D (C) subset.eq [N]^m$ ($theta_m = N^(-1\/10)$, $lambda = eta = (m + 1) N^(1\/10)$) gives slice error $D_m = O(m^2 u N^(0.2))$ (majority vote in Subcase 2b recovers $R_(j^*)$ with $<= 4 eta = o(N\/u)$ errors); Level 2 on $E_L subset.eq [N]^(m-1)$ ($theta'_m = N^(-1\/10)$, $lambda' = D_m$) gives $D'_m = O(m^3 u^2 N^(0.3)) = o(N\/u)$. Every branch has slack $>= (epsilon\/4) N - o(N)$, giving failure probability $<= 2^(-(epsilon\/5) N)$. #h(1fr) $square$

*Proof of Theorem 7, Part 1 (Fixed $k >= 5$).* Fix $k >= 5$, $epsilon in (0, 1)$, and $eta_k := N^(1\/40)$. Set $theta_1 = theta_2 := N^(-1\/40)$, $T := floor((2k - 3 - epsilon\/4) N \/ log_2 u)$, and $T_2 := floor((2k - 5 - epsilon\/4) N \/ log_2 u)$. Restrict to $calE_"noisy"^((k-1)) inter calE_"noisy"^((k-2))$ (error budgets $k N^(1\/10)$ and $(k - 1) N^(1\/10)$); since $k - 2 >= 3$, Lemma 7.1 at $epsilon' = epsilon\/4$ gives failure prob $<= (k + binom(k, 2)) 2^(-(epsilon\/20) N)$. Suppose $Phi$ of size $L' <= (2k - epsilon) N \/ log_2 u$ $eta_k$-approximates $G_k$ or $not G_k$.
1. _$L' < T$:_ Averaging $|Delta_"err"| <= eta_k N^(k-1)$ over $x_k$ contradicts $calE_"noisy"^((k-1))$.
2. _Step 1 (3-piece split at $T$):_ WLOG $Phi = C[Psi_L or Psi_R]$ with $a, b < 2k - 3 - epsilon\/4$, $a + b >= 2k - 3 - epsilon\/4 - o(1)$, $a + b + c <= 2k - epsilon + o(1)$, forcing $c <= 3 - (3\/4) epsilon + o(1) < 4 <= k - 1$.
3. _Step 2 (Cuts 2 and 3):_ Case 2 ($|K_(2 eta_k)(G_D (tilde(C)))| > 2^(theta_1 N)$) gives $D_1 = O(k u N^(1\/20)) << k N^(1\/10)$, contradicting $calE_"noisy"^((k-1))$. Case 1 eliminates $b + c < k - epsilon\/4$ and $a + c < k - epsilon\/4$, forcing $a, b <= k - (3\/4) epsilon + o(1)$.
4. _Step 3 (Cut 1):_ Case 1 gives $c + theta_1 < k - 2$; Subcase 2b gives $c + 1 + theta_1 <= k - 1 - (3\/4) epsilon$. In Subcase 2a, Level-2 Lemma 5.2(2) has $D_2 = O(k^2 u^2 N^(3\/40)) << (k - 1) N^(1\/10)$, and $(2k - 5 - epsilon\/4) - (k - (3\/4) epsilon) = (k - 5) + epsilon\/2 > 0$ gives $s_R < T_2$, so every asymmetric branch contradicts $calE_"noisy"^((k-2))$. The remaining symmetric Case 2a-1(i) pins all $k$ functions from $Psi_L$ to $<= 2^(2 theta_2 N)$ choices: count $<= 2^((a + 2 theta_2 + o(1)) N) <= 2^((k - (3\/4) epsilon + o(1)) N)$.
Union bounding over $4 L^3 = 2^(o(N))$ buckets gives total failure prob $<= 2^(-(epsilon\/25) N)$. #h(1fr) $square$

*Lemma 7.2 (Disjoint-Block Partition Lift).* _Suppose for fixed $k_0 >= 2$ and $c_0, alpha_0 > 0$, $PP[L_DM (G_(k_0)) <= c_0 k_0 dot 2^u \/ log_2 u] <= 2^(-alpha_0 2^u)$ for all large $u$. Then for every $epsilon > 0$ and fixed $delta' in (0, 1)$, for all $k >= k_1 (epsilon, k_0, delta')$ and $u >= u_1 (epsilon, k_0, delta')$ (no upper bound on $k$): (1) $L_DM (G_k) > (c_0 - epsilon) k dot 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega_(epsilon, k_0)(k 2^u))$; and (2) for uniform random outer $h$ independent of $R$, $L_DM (h(R)) > (c_0 - epsilon) k dot 2^u \/ log_2 u$ w.p. $1 - 2^(-Omega_(epsilon, k_0, delta')(k 2^u)) - 2^(-Omega_(k_0)(2^((1 - delta') k)))$._

*Proof.* It suffices to take $0<epsilon<c_0$. Partition $[k]$ into $m := floor(k \/ k_0)$ disjoint blocks $B_1, dots, B_m$ of size $k_0$.
1. _For $G_k$:_ Any formula $Phi$ has leaf-size $L >= sum_(t=1)^m L_t$, and fixing variables outside $B_t$ to $0$ yields a size-$<= L_t$ formula for $G_(k_0)(R_(B_t))$ or its negation. With $eta := epsilon \/ (3 c_0)$, more than $eta m$ blocks fail with probability $<= binom(m, ceil(eta m)) 2^(-alpha_0 ceil(eta m) 2^u) = 2^(-Omega_(epsilon, k_0)(k 2^u))$ for $2^u >= 2\/(alpha_0 eta)$. Otherwise $L > (1 - eta) m dot c_0 k_0 2^u \/ log_2 u >= (c_0 - epsilon) k dot 2^u \/ log_2 u$.
2. _For random outer $h$:_ Let $S_"const" := {j in [k] : R_j "is constant"}$ (each $j$ independently w.p. $2^(1 - N)$) and $delta'' := min(delta'\/2, epsilon \/ (4 c_0 k_0))$. Then $|S_"const"| <= delta'' k$ w.p. $1 - 2^(-Omega(delta'' k N))$, leaving $>= m-delta'' k$ blocks disjoint from $S_"const"$. For each such block $B_t$, there are $2^(k - k_0 - |S_"const"|) >= 2^((1 - delta') k - k_0)$ exterior assignments $rho$ to non-constant coordinates, each making $h|_rho = plus.o.big_(j in B_t) z_j$ (or its negation) independently w.p. $2^(1 - 2^(k_0))$, so a compatible witness $rho^((t))$ exists for every such block simultaneously with probability at least $1 - m exp(-2^((1 - delta') k - k_0 + 1 - 2^(k_0))) = 1 - 2^(-Omega_(k_0)(2^((1 - delta') k)))$. The lost blocks cost at most $c_0 k_0 delta'' k <= epsilon k\/4$ in normalized units. The floor costs at most $c_0 k_0$, absorbed for large $k$. Combining with Part 1 gives $L > (c_0 - epsilon) k dot 2^u \/ log_2 u$. #h(1fr) $square$

Applying Lemma 7.2 at $k_0 = 5, c_0 = 2 - epsilon\/2$ completes Theorem 7.

= Breaking the $2k$ ceiling at moderate $k$ via pure union bound (Proof of Theorem 4)

We prove Theorem 4 using zero entropy and zero pigeonholing: only a pure union bound combining Lemma 2.3 (Correlation Tail), Lemma 7.1 (Noisy $G_m$), and the Rank-Density Lemma below.

*Lemma 8.1 (Exact 3-Piece Decomposition).* _Let $Psi$ be a De Morgan formula of leaf-size $L >= 6$ with negations pushed to leaves. Then $Psi = D[0] or (C[0] and P_3) or (P_1 and P_2 and P_3)$ pointwise, with $L(D[0]) <= (2\/3) L$, $L(P_1), L(P_2) <= (4\/9) L$, $L(P_3) <= (1\/2) L$, $L(P_1) + L(P_2) <= (2\/3) L$, and $max(L(C[0]), L(P_1), L(P_2)) + L(P_3) <= (5\/6) L$._

*Proof.* By the 1-separator theorem, pick $A$ with $L(A) in [(1\/3) L, (2\/3) L]$; monotonicity of $D[z]$ (since negations are at leaves) gives $Psi = D[A] = D[0] or (D[1] and A)$ with $L(D[0]), L(D[1]) <= (2\/3) L$. Let $B$ be the larger of $D[1], A$ and $P_3$ the smaller ($L(B) >= (1\/3) L >= 2$, $L(P_3) <= (1\/2) L$, $L(B) + L(P_3) <= L$). Applying the 1-separator theorem to $B = C[B_0] = C[0] or (C[1] and B_0)$ and setting $P_1 := C[1], P_2 := B_0$ gives all bounds (with $u' = L(B) <= (2\/3) L$ and $v' = L(P_3) <= min(u', L - u')$, $(2\/3) u' + min(u', L - u') <= (5\/6) L$). #h(1fr) $square$

*Lemma 8.2 (3-Line Conjunction Identity).* _For any Boolean $P_1, P_2, P_3, G_k$ with $PP_x [P_1 and P_2 and P_3 = 1, G_k = 0] <= Delta_0$ and $chi_S := product_(i in S) (-1)^(P_i)$, $mu(P_1 and P_2 and P_3) <= 1\/8 + (1\/8) sum_(S subset.neq [3]) |EE_x [chi_S (-1)^(G_k)]| + 2 Delta_0$._

*Proof.* Pointwise $bold(1)_(P_1 and P_2 and P_3 = 1) = (1\/8) sum_(S subset.eq [3]) (-1)^(|S|) chi_S$. Multiplying by $-(-1)^(G_k)$ and averaging gives $mu(P_1 and P_2 and P_3) - 2 PP[P_1 and P_2 and P_3 = 1, G_k = 0] = -(1\/8) sum_(S subset.eq [3]) (-1)^(|S|) EE_x [chi_S (-1)^(G_k)]$; the $S = [3]$ term has magnitude $<= 1\/8$. #h(1fr) $square$

*Proposition 8.3 (One-Sided Dense $G_k$ Lower Bound).* _Fix $k >= 36$ and $delta in (0, delta_max (k))$ ($delta_max (k) = 0.2 - o_k (1)$, Table 2). For all sufficiently large $u$, w.p. $1 - 2^(-Omega_k (N))$, no De Morgan formula $Psi$ of leaf-size $<= (1 + delta) k dot N \/ log_2 u$ satisfies both $PP_x [Psi = 1, G_k = 0] <= Delta_0 = (delta + o(1))^k$ and $mu(Psi) >= 1\/4 - epsilon_0 \/ 2$. (Purely elementary version: $k >= 50$ grid / $k >= 56$ four-cap.)_

*Proof.* Include constant formulas $0, 1$ in the union bound (at most $2^((b + o_u (1)) N)$ formulas or pairs of size $<= b N \/ log_2 u$). Apply Lemma 2.3 with fixed slack $b' = b + eta$ and strictly enlarged threshold $tau'_r := tau_r + eta'$ (so $epsilon_r = norm(g)_2 sqrt(tau'_r) > norm(g)_2 sqrt(tau_r)$ satisfies Lemma 2.3's strict inequality) across the four size caps $(4\/9) a, (1\/2) a, (2\/3) a, (5\/6) a$ ($a = (1 + delta) k$; or an $M times M$ top-right grid of $(L(B)\/L, L(B_0)\/L(B)) in [1\/3, 2\/3]^2$) and $S = emptyset$ (bias $<= theta$). All bounds hold simultaneously w.p. $1 - 2^(-Omega_k (N))$ (event $calE_"dense"$). On $calE_"dense"$, $D[0]$ and $C[0] and P_3$ satisfy $mu - 2 Delta_0 < sqrt(mu tau') => mu < tau' + 4 Delta_0$; summing with Lemma 8.2 gives
$ mu(Psi) <= tau'_(2\/3) + tau'_(5\/6) + 1 / 8 + 1 / 8 (theta + 2 sqrt(tau'_(4\/9)) + sqrt(tau'_(1\/2)) + sqrt(tau'_(2\/3)) + 2 sqrt(tau'_(5\/6))) + 10 Delta_0 < 1 / 4 - epsilon_0 / 2 $
for sufficiently small $eta, eta' > 0$ whenever $delta < delta_max (k)$ (Table 2). #h(1fr) $square$

#block(breakable: false)[
#align(center)[
#set text(size: 8.5pt)
#set par(justify: false)
#table(
  columns: (auto, auto, auto, auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 3.8pt,
  [*$k$*], [$36$], [$40$], [$50$], [$56$], [$100$], [$200$], [$500$ / $1000$],
  [*$delta_max (k)$ (Bonami–Beckner, grid)*], [$0.0032$], [$0.018$], [$0.046$], [$0.058$], [$0.110$], [$0.148$], [$0.175$ / $0.186$],
  [*$2 + delta_max (k)$*], [$2.0032$], [$2.018$], [$2.046$], [$2.058$], [$2.110$], [$2.148$], [$2.175$ / $2.186$],
)
#v(0.15em)
#text(size: 8.3pt)[*Table 2:* Explicit thresholds $delta_max (k) -> 0.2$ in Proposition 8.3 and Theorem 4 (purely elementary thresholds begin at $k >= 50$ grid / $k >= 56$ four-cap).]
]
]

*Lemma 8.4 (Rank-Density Lemma).* _For any $E subset.eq [N]^k$ of density $mu = |E| \/ N^k$, $rank_(F2)(E) >= k mu^(1\/k) N - k$._

*Proof.* Let $K_j := {w in ker(A_E) : w_1 = dots = w_(j-1) = 0}$ and $p_j := dim(proj_j (K_j))$, so $sum_(j=1)^k p_j = k N - rank_(F2)(E)$. For any fixed $(x^((j+1)), dots, x^((k)))$, every $w_j in proj_j (K_j)$ is constant on the valid fiber $S_j subset.eq [N]$ of $x^((j))$, forcing $p_j <= N - |S_j| + 1$, i.e., $|S_j| <= N - p_j + 1$. By induction and AM-GM,
$ |E| <= product_(j=1)^k (N - p_j + 1) <= ((rank_(F2)(E) + k) / k)^k. $
#h(1fr) $square$

*Proof of Theorem 4.*
_Part 1 (Fixed $k >= 36$)._ Fix $delta in (0, delta_max (k))$, small $epsilon > 0$, $theta_1 = theta_2 := N^(-1\/40)$, $T := floor((2k - 3 - epsilon) N \/ log_2 u)$, $T_2 := floor((2k - 5 - epsilon) N \/ log_2 u)$. Restrict to the simultaneous good event (failing w.p. $2^(-Omega_k (N))$): $calE_"bal"$ ($|mu(G_k) - 1\/2| <= epsilon\/4$), $calE_"noisy"^((k-1)) inter calE_"noisy"^((k-2))$ (Lemma 7.1), $calE_"rank"$ (no context $C$ of normalized size $c$ consistent with $G_k$ or $not G_k$ on $G_D (C)$ has $rank_(F2)(G_D (C)) > (c + epsilon) N$), and $calE_"dense"$ (Proposition 8.3 for $G_k$ and $not G_k$ at size cap $(1 + delta) k + epsilon$ and $Delta_0 = (delta + 4 epsilon)^k$).

Suppose $L_DM (G_k) <= (2 + delta) k N \/ log_2 u$; push negations to leaves so every 1-hole context $C[square.stroked]$ is monotone increasing in its slot ($C[z](x) = z$ outside $G_D (C)$). Splitting at $T$ gives WLOG $Phi = C[Psi_L or Psi_R]$ with $c <= delta k + 3 + epsilon + o(1) < k - 1$. Cuts 2 and 3 (via $calE_"noisy"^((k-1))$ and Case 1) force $a, b <= (1 + delta) k + epsilon < T_2 log_2 u \/ N$. Cut 1 eliminates Case 1, Subcase 2b, and all asymmetric Subcase 2a branches (via $calE_"noisy"^((k-2))$), leaving symmetric Case 2a-1(i), where direct counting forces $a, b >= k - epsilon$ and hence $c <= delta k + 2 epsilon$. By $calE_"rank"$ and Lemma 8.4, $mu(G_D (C)) <= ((delta k + 3 epsilon + k\/N)\/k)^k <= Delta_0$. Since $C$ is monotone in its slot, $Psi_L or Psi_R = G_k$ (or $not G_k$) identically outside $G_D (C)$; thus WLOG $mu(Psi_L) >= 1\/4 - epsilon\/8 - Delta_0 \/ 2$ with one-sided error $<= Delta_0$ and size $a <= (1 + delta) k + epsilon$, contradicting $calE_"dense"$.

_Part 2 (Growing $k -> infinity$)._ Choose $k_0 (epsilon) >= 36$ with $delta_max (k_0) > 0.2 - epsilon\/2$ and apply Lemma 7.2. #h(1fr) $square$

= Fixed-$k$ strict improvements past $2k - 1$ for $k = 2, 3, 4$ (Proof of Theorem 8)

The noisy two-block argument below follows the decomposition of \[5\], but uses a joint prediction estimate. We give the quantitative version used in the lift. All logarithms of cardinalities and all description lengths in this section are in bits, except where natural units are specified. A piece of $l$ leaves has price $l log_2(16(k u+1))\/N$. The syntax count, including a possible hole, is at most $(16(k u+1))^(l+1)$; thus a fixed price cap $r$ gives a range of size at most $2^(r N+O(log(k u)))$. A hole context acts pointwise either as a constant or as the identity. Write its forced values as a partial matrix $C$, leaving the identity positions blank. Complementing inputs to an AND gate and complementing the context output if needed reduces the middle gate to OR, with a fixed output sign.

*Lemma 9.1 (Noisy two-block bound).* _With $theta=(27 u^2\/N)^(1\/3)$ and $eta=3\/theta$, the probability of a formula with at most $(3+4 times 10^(-25))N\/log_2 u$ leaves and at most $eta N$ errors on either sign of $G_2$ is at most $2^(-10^(-15)N)$ for sufficiently large $u$._

We first specify the partition used to prove the lemma. Write $X,Y$ for the two tables, absorbing a fixed sign into $X$. We allow error fraction $10^(-500)$ in $C[A or B]=X plus.o Y$. A partial row label is a string in $\{0,1,?\}^N$ agreeing with $X$ wherever defined. To paint from a mask, successively overlay at most $n$ columns, each possibly complemented, ignoring blanks. A certificate may erase at most $N\/n$ positions of this painting. Its conditional description given the mask costs at most $n log_2(1+2N)$ bits plus a sparse erasure set.

Choose certified row and column labels $U,W$ from $C$ and its transpose with $n=10^220$, leaving at most $10^(-210)N^2$ forced entries on unlabelled rows, respectively columns. For a child use its ones as a mask, $n=10^95$, requiring at most $10^(-90)N^2$ uncovered ones on rows still unlabelled by this child and columns outside $W$. These choices exist by painting a column whenever the remaining mass exceeds the cutoff: a positive fraction of columns cover at least half the cutoff fraction of rows, so averaging also bounds the error count on the chosen column. Use the true column bit to orient each paint; erase the errors at the end. For children, on columns outside $W$ the extra errors from the context have density at most $10^(-210)$. See `Close.ground` and `Close.below` for the two budgets.

Record five bits: whether $W$ labels at most $N\/1000$ columns, whether each of the two values of $X$ occurs more than $10^(-34)N$ times outside $U$, and whether each child admits such a certificate missing at most $10^(-34)N$ rows. Record the same five bits after transposition with the *same* labels interchanged. The resulting oriented partition has at most $2^10=1024$ classes. No frequencies of the class itself enter this rule.

*Lemma 9.2 (One oriented class).* _Fix $K>=0$, $c_0<=10^(-12)$ and $zeta<=4 times 10^(-10)$. A set of distinct table pairs in one such class, with a fixed sign and fixed choices of pieces and labels for each pair, cannot have both size at least $2^((2-c_0)N-K(u+1))$ and each of $H(C),H(A),H(B)$ at most $(1+zeta)N$ bits under its uniform law, for sufficiently large $u$._

*Proof.* We spell out the entropy accounting; `Entropy.lemma92` gives the full finite argument. For this proof only, measure entropies in nats. Put $T=ln |calG_2|$ for the class. Then $T >= (2 ln 2-10^(-11))N$, and each piece has entropy at most $(ln 2+3 times 10^(-10))N$.

First, both context labels cover more than $N\/1000$ places. Both polarities survive on each residual side, and neither child can cover essentially an entire side by itself. The line-recovery argument is as follows. A row left uncovered by a certified mask can be chosen with few forced entries and few errors, so the remaining piece on that row, up to complementation, recovers the opposite table off its already labelled positions. A light opposite label would give recovery from the union alone; if a polarity is scarce, encode the residual side by its majority value and its sparse exceptions. A spanning child instead encodes that side from the child alone. The entropy contradictions for these three alternatives are `Band.heavy`, `Band.clean` and `Band.exclusive`. With the alternatives excluded, the same line argument in both directions gives
$ H(C,A), H(C,B) >= T-2 N\/10^30. $
Indeed the context supplies its labels and the other piece supplies an oriented line for each residual side. The two child labels together cover all but a sparse remainder: an omitted row of either polarity would force nearly constant opposite labels on the residual columns, which contain both polarities. Complete the remainder explicitly in one child. The cost of augmenting each piece by its labels, including this completion, is at most $N\/10^34$ nats (`balanced_triple`).

Write $C',A',B'$ for these augmented variables and $D=I(C';A')+I(C';B')$. The two joint entropy bounds give $D <= 1.3 times 10^(-9)N$. To see why this is impossible, let $L$ count the context row labels. The prediction inequality (`Predict.bound`) gives
$ EE L <= N\/2500 + 8(2N ln 2-T)+150000D. $
For its proof, split on a context prediction of bit $b$ at a coordinate if that event has probability above $1\/5000$ and the opposite true bit has probability above $1\/5$. At least one child predicts the opposite bit with probability above $1\/10$. The two predictions are disjoint, so the split spends at least $1\/50000$ nats of the mutual information budget (condition on the child event and use $-ln(1-x)>=x$). The entropy of the split is at most $ln 2$. Apply the chain rule and induct on the two smaller classes. At a terminal class each nearly unbiased position contributes at most $2\/5000$ in expectation; every other position has entropy deficit at least $ln 2-h(1\/5)>1\/8$ in nats, charged by subadditivity to $2N ln 2-T$. This proves the inequality. Its right side is below $N\/1000$, contradicting the coverage of $U$. #h(1fr) $square$

*Proof of Lemma 9.1.* In fact `Count.small_fits_two` allows $(3+10^(-19))N\/log_2 u$ leaves and error fraction $N^(-1\/2)$, which covers $eta\/N$. The noisy counting bound of Section 7 removes sizes up to $2.5 N\/log_2 u$ at exceptional probability at most $2^(-N\/8)$. For larger formulas the price lies between $2$ and $3+10^(-18)$ and one leaf costs less than $10^(-12)$. Split at a minimal subtree of price at least $2-10^(-10)$ whose children are below that threshold. If neither child exceeds $1+10^(-10)$, all three prices are at most $1+2 times 10^(-10)$. Pigeonhole the gate and sign, then the oriented class. The syntax ranges bound the three entropies even after this selection, so Lemma 9.2 applies.

Otherwise trim the larger child, writing the formula as $C[A[D]]$ with context prices $c,a$ and bottom price $d$. The cut in `Entropy.trim_cut` gives $c<=2-9 times 10^(-11)$, $a+d<=2-10^(-10)$, $d<=5 times 10^(-11)$, and $c+a<=3-2 times 10^(-11)$ even after rounding the context split on a $10^(-12)$ grid. The nested line argument (`way_cost`) has four exits. In bits, up to $10^(-28) N$ overhead, the log size $t$ of a fixed exit class obeys one of
$ t <= (a+d)N, quad t <= (d+1)N, quad t <= (c+d)N, quad 2t <= (c+a+1)N. $
These correspond to recovering both tables from the inner piece, one from the bottom with the other sent explicitly, both from context and bottom, or charging two copies of the source against the two contexts and one table. Each excludes $t >= (2-10^(-13))N$ for large $u$, including the logarithmic syntax overhead. The grid and all remaining case labels have constant cardinality. Adding the small-formula exception gives the stated probability. #h(1fr) $square$

*Proof of Theorem 8.* The exact two-block assertion follows from Lemma 9.1. For three blocks split at price $3+10^(-19)$. The stronger noisy bound just proved applies to every pair. Outside the exceptional sets for this bound and the two-piece count, a price below $5+10^(-21)$ forces a context of price at most $1+2 times 10^(-10)$ and two children of price at most $2+10^(-12)$, both decoding the same table $R_i$ with short advice (`middle_exists`). Indeed either child together with the context costs at least $3-10^(-21)$, or the remaining child would approximate a resistant pair after restriction. The shared-row cut leaves at most two common exceptions, and the two-child count charges at least $4-2 times 10^(-21)$, giving the context bound.

Fix the index and gate. A ticket is a possible child together with a decoding plan for $R_i$. There are at most $2^((2+3 times 10^(-12))N)$ tickets. For a row $z$ let $T_z$ count tickets decoding to $z$, and $S_z$ count source triples with $R_i=z$. If the source has size above $2^((3-10^(-13))N)$, a *single* $z$ satisfies
$ S_z > 2^((2-10^(-12))N), quad T_z <= 2^((1+10^(-10))N). $
Otherwise sum the small fibers over $2^N$ rows and bound the number of oversized ticket lists by the total ticket count divided by the cutoff, each contributing at most $2^(2N)$ triples. The sum is too small. Fix the input of block $i$ to zero. Both children now range over images of this same ticket list, and the context retains its syntax cap. These range bounds survive the 1024-way refinement, which costs at most ten bits. Lemma 9.2 excludes the resulting class (use its available exponential slack). The pair, counting and fiber exceptions together cost at most $2^(-10^(-24)N)$ by `Count.theorem8_three`. No marginal entropy bound is passed through conditioning.

For fixed $k>=4$ the stronger noisy bound `Count.theorem8_noisy` uses price threshold $2k-3-1\/8$ for the split, with $e=1\/40$. Except with probability $2^(-N\/100)$ the two-piece count holds and every $(k-1)$-block restriction resists this threshold at the required error. If the total price were below $2k-5\/8$, each child together with the context would cost at least $k-e$, so each child costs less than $k-3\/5$. The context costs less than $k-1-e$. As above the children share at most two exceptions, so their combined price is at least $2k-2-2e$. Now the context costs less than $k-2-e$ even at $k=4$. It therefore misses a row outside any prescribed pair. Passing that row through the two cuts leaves at most one common exception (`shared_single`), raising the combined price to at least $2k-1-2e$, a contradiction. For large $u$ this excludes even $(2k-3\/4)N\/log_2 u$ leaves with $N^(1\/40)N^(k-1)$ errors. #h(1fr) $square$

= Explicit near-cubic worst-case and average-case lower bounds in $sans("P")$ (Proof of Theorem 9)

The read-once cluster decomposition (Lemma 2.1) and Wang's simultaneous degree-and-$ell_1$ approximant (Theorem 2.2) also yield an explicit near-cubic De Morgan formula lower bound in $sans("P")$—both worst-case and strong average-case—by replacing Andreev's truth table with a Dual-BCH codeword on $q = 5 ceil(log_2 n)$ bits and lifting via plain i.i.d. $calR_p$ shrinkage \[12\].

== Construction of $F_n in sans("P")$, subcube bias, and correlation tail

For sufficiently large $n$, set $q := 5 ceil(log_2 n)$, $t := floor(n \/ (2 q)) >= 1$, $n_1 := t q = n\/2 - O(log n)$, and $m := floor((n - n_1)\/q) = n\/(2 q) - O(1)$, so $n_1 + q m <= n$ (any $n - n_1 - q m in [0, q - 1]$ unused bits are ignored). Fix the canonical representation $FF_(2^q) tilde.equiv F2 [theta]\/(P_q (theta))$, where $P_q$ is the lexicographically first monic irreducible polynomial of degree $q$ over $F2$ (found deterministically in $tilde(O)(n^5)$ time by enumerating all $2^q <= 32 n^5$ monic degree-$q$ polynomials and testing irreducibility in $op("poly")(q)$ time), and identify ${0, 1}^q tilde.equiv FF_(2^q)$ via the $F2$-linear basis ${1, theta, dots, theta^(q-1)}$. Parse the input as $(R, X_1, dots, X_q)$ (plus unused bits), where $R = (a_1, a_3, dots, a_(2 t - 1)) in (FF_(2^q))^t tilde.equiv {0, 1}^(n_1)$ and $X_1, dots, X_q in {0, 1}^m$ are disjoint blocks. Setting $y := (plus.o.big X_1, dots, plus.o.big X_q) in {0, 1}^q tilde.equiv FF_(2^q)$, define
$ g_R (y) := op("Tr")_(FF_(2^q)\/F2) (sum_(j=0)^(t-1) a_(2 j + 1) y^(2 j + 1)), quad F_n (R, X) := g_R (y). $
Given $P_q$, evaluating $F_n (R, X)$ takes $O(t dot op("poly")(q)) = tilde(O)(n)$ time, so $F_n in sans("P")$.

*Lemma 10.1 (Subcube Bias and Johnson-Bound Correlation Tail).* _For every coordinate subcube $V = y_0 + W subset {0, 1}^q tilde.equiv FF_(2^q)$ of codimension $r_V <= floor(0.1 q)$ and every function $chi : V -> {-1, +1}$:_
1. _There is a bad key set $calB_V := {(alpha, 0, dots, 0) : alpha in W^perp}$ of size $2^(r_V)$ such that every $R in.not calB_V$ satisfies $|EE_(y in V) [(-1)^(g_R (y))]| <= 1\/n$._
2. _For all $n >= 32$, $PP_(R tilde {0, 1}^(n_1)) [|EE_(y in V) [chi(y)(-1)^(g_R (y))]| >= sqrt(2\/n)] <= 2 n^(1.6) dot 2^(-n_1)$._

*Proof.*
1. For every nonzero $R != 0$, $p_R (y) := sum_(j=0)^(t-1) a_(2 j + 1) y^(2 j + 1) in FF_(2^q)[y]$ has odd degree $d in {1, 3, dots, 2 t - 1}$, whereas any $h(y)^2 + h(y) + c in overline(F2)[y]$ is constant or has even degree. By the Carlitz–Uchiyama Weil bound \[11\], $|EE_(y in FF_(2^q)) [(-1)^(g_R (y))]| <= (d - 1) 2^(-q\/2) <= n \/ (q dot 2^(q\/2)) =: delta$. Since $V$ is an $F2$-affine subspace with indicator $bold(1)_V (y) = 2^(-r_V) sum_(alpha in W^perp) (-1)^(op("Tr")(alpha(y - y_0)))$ and $g_R (y) + op("Tr")(alpha y) = g_(R^((alpha)))(y)$ (shifting $a_1 |-> a_1 + alpha$), every $R in.not calB_V$ has all $R^((alpha)) != 0$, giving $|EE_(y in V) [(-1)^(g_R (y))]| <= 2^(r_V) delta <= n \/ (q dot 2^(0.4 q)) <= 1\/n$ (as $2^(0.4 q) >= n^2$).
2. Let $A := {R in {0, 1}^(n_1) : EE_(y in V) [chi(y)(-1)^(g_R (y))] >= sqrt(2\/n)}$. By Cauchy–Schwarz over $y in V$ and $F2$-linearity $g_R + g_(R') = g_(R plus.o R')$:
   $ (2) / n <= EE_(y in V) [(EE_(R in A) [(-1)^(g_R (y))])^2] = EE_(R, R' in A) [EE_(y in V) [(-1)^(g_(R plus.o R')(y))]] <= (|calB_V|) / (|A|) + (1) / n = (2^(r_V)) / (|A|) + (1) / n. $
   Hence $|A| <= n dot 2^(r_V) <= n dot 2^(0.1 q) <= sqrt(2) n^(1.5) <= n^(1.6)$ for $n >= 32$. Applying the same bound to $-chi$ yields (2). #h(1fr) $square$

== Simultaneous subcube lower bound and worst-case lift

Let $C_0, C_1 > 1$ be the absolute constants of Theorem 2.2 for uniform approximation error $1\/4$ (for formulas $H : {0, 1}^M -> {0, 1}$ viewed as $(-1)^H in {-1, +1}$). Set $M_0 := ((log_2 n) \/ (4 log_2 C_1))^2 = Theta(log^2 n)$, $c_0 := C_0 \/ (4 log_2 C_1)$, $s := floor((0.5 n_1) \/ (c_0 log_2 n dot (log_2 (2 q) + 3))) = Theta(n \/ (log n dot log log n))$, and $L_0 := (1\/10) M_0 (s + 1) = Omega(n log n \/ log log n)$.

Fix any coordinate subcube $V$ of codimension $r_V <= floor(0.1 q)$ (dimension $q' = q - r_V <= q$). By Lemma 2.1, every De Morgan formula $Psi$ on $q'$ variables of leaf-size $<= L_0$ decomposes as $Psi(y) = H(v_1 (y), dots, v_M (y))$ with $M < M_0$ (both when $L(Psi) > s$, giving $M < 10 L_0 \/ (s + 1) = M_0$, and when $L(Psi) <= s$, giving $M = 1 < M_0$ since $M_0 >= 4$ for large $n$), where each $v_j$ is constant or a pure De Morgan formula on $q'$ variables of leaf-size $<= s$. By Theorem 2.2, $H$ has a multilinear approximator $P$ with $|P((-1)^v) - (-1)^(H(v))| <= 1\/4$, degree $d <= C_0 sqrt(M) < c_0 log_2 n$, and $L_1 (P) <= C_1^(sqrt(M)) < n^(1\/4)$ (so $L_1 (P) sqrt(2\/n) < sqrt(2) n^(-1\/4) < 1\/4$ for large $n$). Expanding $P((-1)^v) = sum_(|T| <= d) hat(P)(T) chi_T$ with $chi_T := product_(j in T) (-1)^(v_j)$, up to an overall $plus.minus 1$ sign each $chi_T$ is determined by an ordered tuple of $<= d$ pure formulas of leaf-size $<= s$ on $q' <= q$ variables. The family $calF_V$ of all such functions satisfies
$ |calF_V| <= (1 + sum_(j=1)^s (1) / 8 (16 q)^j)^d <= (16 q)^(d s) = 2^(d s (log_2 (2 q) + 3)) <= 2^(0.5 n_1) $
for large $n$. Union bounding Lemma 10.1(2) over all $<= 3^q = op("poly")(n)$ subcubes $V$ of codimension $<= floor(0.1 q)$ and all $chi_T in calF_V$ gives failure probability $<= 3^q dot 2^(0.5 n_1) dot 2 n^(1.6) dot 2^(-n_1) = 2^(-Omega(n))$. Thus there exists a key set $calG subset.eq {0, 1}^(n_1)$ of density $1 - 2^(-Omega(n))$ (in particular non-empty: pick $R^* in calG$) on which every $R in calG$, every subcube $V$ of codimension $<= floor(0.1 q)$, and every $Psi$ of leaf-size $<= L_0$ satisfy $|EE_(y in V) [(-1)^(Psi(y))(-1)^(g_R (y))]| < 1\/4 + 1\/4 = 1\/2 < 1$, whence $L_DM (g_(R^*)|_V) > L_0$.

*Worst-case lift via i.i.d. $calR_p$ shrinkage.* Let $Phi(R, X)$ compute $F_n$ with leaf-size $L$. Fix $R = R^*$ (and unused bits to $0$) to obtain $Phi_(R^*)(X)$ of leaf-size $<= L$, and draw $rho tilde calR_p$ on $X = (X_1, dots, X_q)$ with $p := 4\/m = Theta(log n \/ n)$. Each block $X_i$ is completely fixed w.p. $(1 - p)^m <= e^(-4) < 0.0184$, so by Markov the number $Z$ of killed blocks satisfies $PP[Z > floor(0.1 q)] <= 0.0184 q \/ (floor(0.1 q) + 1) < 1\/4$. By Tal's shrinkage theorem \[12\] (Theorem 1.1), $EE_(rho tilde calR_p) [L_DM (Phi_(R^*)|_rho)] <= C_"Tal" (p^2 L + p sqrt(L))$, so by Markov $PP[L_DM (Phi_(R^*)|_rho) > 4 C_"Tal" (p^2 L + p sqrt(L))] <= 1\/4$. Hence there exists $rho$ killing $<= floor(0.1 q)$ blocks with $L_DM (Phi_(R^*)|_rho) <= 4 C_"Tal" (p^2 L + p sqrt(L))$. Fixing all but one surviving variable per live block to $0$ (absorbing parity shifts into literal signs without increasing leaf-size) yields a De Morgan formula for $g_(R^*)|_V$ on a subcube $V$ of codimension $<= floor(0.1 q)$, forcing $4 C_"Tal" (p^2 L + p sqrt(L)) > L_0$ and therefore $L = Omega(L_0 \/ p^2) = Omega(n^3 \/ (log n dot log log n))$. This proves Part 1 of Theorem 9.

_(Reichardt-2011 fallback without Wang \[3\]: using Reichardt \[4\] + Parseval gives $L_1 (P) <= 2^(O(sqrt(M) log M))$, setting $M_0 = Theta(log^2 n \/ (log log n)^2)$, $s = Theta(n \/ log n)$, and $L_0 = Theta(n log n \/ (log log n)^2)$, which matches Tal (STOC 2017 \[13\])'s $Omega(n^3 \/ (log n (log log n)^2))$ using plain i.i.d. $calR_p$ shrinkage and no extractors.)_

== Strong average-case upgrade via rescaled binomial-majority amplification

We now prove Part 2 of Theorem 9. Set $c_1 := min(1\/5, 1\/(50 log_2 (2 C_1))) > 0$, let $epsilon in [n^(-c_1), 1\/2)$, and set $gamma := 2 epsilon in (0, 1)$. Condition on any assignment $W$ to the $n - n_1 - q m$ unused bits (which $F_n$ ignores); it suffices to bound correlation for $Phi_W (R, X)$ of leaf-size $<= L$.

1. *Rescaled $r$-fold binomial-majority polynomial $B_r (z)$:* Starting from Theorem 2.2's approximator $P$ ($M >= 1$, error $<= 1\/4$, degree $<= C_0 sqrt(M)$, $L_1 (P) <= C_1^(sqrt(M))$), rescale $Q := (4\/5) P$ so that $Q((-1)^v) in [3\/5, 1]$ when $(-1)^(H(v)) = +1$ and $Q((-1)^v) in [-1, -3\/5]$ when $(-1)^(H(v)) = -1$, with $L_1 (Q) <= (4\/5) C_1^(sqrt(M)) <= C_1^(sqrt(M))$. For an odd integer $r = 2 m' + 1$, define
   $ B_r (z) := sum_(j = m' + 1)^r binom(r, j) ((1 + z) / 2)^j ((1 - z) / 2)^(r - j) - sum_(j = 0)^(m') binom(r, j) ((1 + z) / 2)^j ((1 - z) / 2)^(r - j). $
   For $z in [3\/5, 1]$, $p := (1 + z)\/2 >= 4\/5$, so Hoeffding's inequality for $op("Bin")(r, p)$ gives $PP[op("Bin")(r, p) <= r\/2] <= exp(-2 r (p - 1\/2)^2) <= e^(-0.18 r)$, whence $|B_r (z) - 1| = 2 PP[op("Bin")(r, p) <= r\/2] <= 2 e^(-0.18 r)$; by oddness of $B_r$, $|B_r (z) + 1| <= 2 e^(-0.18 r)$ on $[-1, -3\/5]$. Choosing
   $ r := 2 ceil(3 ln(12\/gamma)) + 1 = Theta(log(2\/epsilon)) $
   ensures $2 e^(-0.18 r) <= 2 e^(-1.08 ln(12\/gamma)) <= gamma\/6$. Let $P_r := op("ml")(B_r (Q))$ be the multilinearization over ${-1, +1}^M$. Then $deg(P_r) <= r dot C_0 sqrt(M)$, and using $L_1 (op("ml")((1 plus.minus Q)\/2)) <= (1 + L_1 (Q))\/2$ and $sum_(j=0)^r binom(r, j) = 2^r$:
   $ L_1 (P_r) <= sum_(j=0)^r binom(r, j) ((1 + L_1 (Q)) / 2)^r = (1 + L_1 (Q))^r <= (2 C_1)^(r sqrt(M)) quad (M >= 1). $
2. *Simultaneous subcube average-case hardness and $r$-cancellation:* Set
   $ M_0 (epsilon) := ((log_2 n) / (4 r log_2 (2 C_1)))^2 = Theta((log^2 n) / (log^2 (2\/epsilon))). $
   For all $epsilon in [n^(-c_1), 1\/2)$ and sufficiently large $n$, we have $r <= (log_2 n)\/(8 log_2 (2 C_1))$, guaranteeing $M_0 (epsilon) >= 4$ (for smaller $epsilon$ where $M_0 (epsilon) < 4$, this parameter regime does not apply). For every $1 <= M < M_0 (epsilon)$:
   - $L_1 (P_r) <= (2 C_1)^(r sqrt(M)) < n^(1\/4)$, so $L_1 (P_r) sqrt(2\/n) < sqrt(2) n^(-1\/4) < gamma\/6$ (since $c_1 <= 1\/5 < 1\/4$);
   - $deg(P_r) <= r C_0 sqrt(M) < (C_0 \/ (4 log_2 (2 C_1))) log_2 n < c_0 log_2 n$, where $r$ *cancels identically*.

   Hence $s$ and the forest bound $|calF_V| <= 2^(0.5 n_1)$ from Section 10.2 are completely unchanged. Setting $L_0 (epsilon) := (1\/10) M_0 (epsilon)(s + 1) = Omega((1\/log^2 (2\/epsilon)) dot n log n \/ log log n)$, the union bound of Section 10.2 produces a good key set $calG subset.eq {0, 1}^(n_1)$ of density $1 - 2^(-Omega(n))$ on which every $R in calG$, every subcube $V$ of codimension $<= floor(0.1 q)$, and every formula $Psi$ of leaf-size $<= L_0 (epsilon)$ (including constant formulas via $chi_emptyset equiv 1 in calF_V$) satisfy $|EE_(y in V) [(-1)^(Psi(y))(-1)^(g_R (y))]| < gamma\/6 + gamma\/6 = gamma\/3$.
3. *Distribution-preserving $calR_p$ lift and tail bounds:* Sample $X = rho(U)$ with independent $rho tilde calR_p$ ($p = 4\/m$) and $U tilde {0, 1}^(q m)$. Conditional on $rho$ and on the values $Z$ of all but the first surviving coordinate in each live block $i in I(rho)$, the remaining single surviving coordinate $u_i$ per live block maps bijectively and uniformly onto a coordinate subcube $V(rho)$ of codimension $r(rho) = q - |I(rho)|$, while $Phi_(W, R)(rho(U)) = Psi_(R, rho, Z)(y)$ has leaf-size $<= L_DM (Phi_(W, R)|_rho)$.
   Each block is independently killed w.p. $<= e^(-4)$, so for $k := floor(0.1 q) + 1$, $PP_rho [r(rho) >= k] <= binom(q, k) e^(-4 k) <= (10 e^(-3))^(0.1 q) < 2^(-0.1 q) <= n^(-0.5)$. Set $L_max := (gamma \/ (6 C_"Tal")) L_0 (epsilon) \/ p^2 = Omega((epsilon \/ log^2 (2\/epsilon)) dot n^3 \/ (log n dot log log n))$. For every $L <= L_max$, by monotonicity of $t |-> p^2 t + p sqrt(t)$ and since $p^2 L_max = (gamma \/ (6 C_"Tal")) L_0 (epsilon) -> infinity$ uniformly for $epsilon in [n^(-c_1), 1\/2)$ (so $p sqrt(L_max) <= p^2 L_max$ for all sufficiently large $n$), Tal \[12\] + Markov gives $PP_rho [L_DM (Phi_(W, R)|_rho) > L_0 (epsilon)] <= C_"Tal" (p^2 L_max + p sqrt(L_max)) \/ L_0 (epsilon) <= (2 C_"Tal" p^2 L_max) \/ L_0 (epsilon) = gamma\/3$. Therefore
   $ |EE_(R, X) [(-1)^(Phi_W (R, X))(-1)^(F_n (R, X))]| <= 2^(-Omega(n)) + n^(-0.5) + (gamma) / 3 + (gamma) / 3 < gamma = 2 epsilon, $
   i.e., $PP_(R, X) [Phi_W (R, X) = F_n (R, X)] < 1\/2 + epsilon$, completing Theorem 9. #h(1fr) $square$

_(Remark on parameter ceilings.)_ In the sub-exponentially small correlation regime $1\/2 + 2^(-r)$ with $r = omega(log n)$, plain i.i.d. $calR_p$ + Markov loses linearly in $epsilon$ and pointwise error $2^(-r)$ forces $M_0 = O(1)$, so this method targets constant and inverse-polynomial $epsilon >= n^(-c_1)$ rather than $r = omega(log n)$. Likewise, for any key-indexed family ${g_R : {0, 1}^q -> {0, 1}}$, the shrinkage ($Gamma = 2$) + cluster + Wang \[3\] framework is tight at $Theta(n^3 \/ (q log q)) = Theta(n^3 \/ (log n dot log log n))$ at $q = Theta(log n)$.

= Provenance and Lean 4.36 formalization

The entry point `Headline.lean` imports `FormulaComposition` and reports the axioms of 95 declarations. The library proves the main lower bounds, sometimes by different arguments or with stronger constants. Table 3 lists endpoints rather than asserting that every intermediate lemma in the exposition has a line-by-line translation.

#block(breakable: false)[
#align(center)[
#set text(size: 8.4pt)
#set par(justify: false)
#table(
  columns: (1.5in, 4.85in), align: (left, left), stroke: 0.4pt, inset: 3.8pt,
  [*Result*], [*Lean 4.36 endpoint and assumptions*],
  [Theorems 1–2], [`uniform_random_xor` and `Periodic.periodic_predicates` use Wang's simultaneous approximant. The cluster decomposition, counting and correlation tails are proved in the library.],
  [Theorem 3 and corollaries], [`Smooth.smooth_composition`, `Smooth.threshold_outer` and `Smooth.RandomOuter.random_outer` use Wang. The dual witness construction, change of measure and random-outer estimates are proved, with the smooth-dual and uniform laws kept separate.],
  [Theorems 4 and 7], [`Count.theorem4_fixed`, `Count.table_bounds`, `Count.deltaMax_limit`, `Count.theorem7_fixed` and both growing lifts. The random-outer rate depends on $delta'$; `Blocks.random_rate_le_delta` proves the limitation.],
  [Theorems 5–6], [`Count.theorem5_growing` covers every $k>=2$; `Count.theorem6_range` covers the stated triple range. The `Selector` theorems give fixed-arity connectivity, fractional matching and the complete hypergraph bound.],
  [Theorem 8], [`Count.lemma91_noisy`, `Entropy.lemma92`, `Count.theorem8_two`, `Count.theorem8_three` and `Count.theorem8_noisy` prove the small-block results without a companion-note assumption.],
  [Theorem 9], [`explicit_near_cubic` assumes Wang, Carlitz–Uchiyama and Tal's shrinkage estimate. `Explicit.polynomial_evaluation` supplies the evaluation identity and operation bound.],
)
#v(0.15em)
#text(size: 8.3pt)[*Table 3:* Public declarations in the `FormulaComposition` namespace.]
]
]

The named inputs are hypotheses, not new axioms. The counts, probability bounds and lifts in Theorems 4–8 have no such external hypotheses. For Theorem 9, the operation count is for the specified evaluator, not a formalization of a general machine model. The comparisons with earlier upper bounds and the attribution of published results are separate from the Lean claims.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] O. B. Lupanov. _On the synthesis of contact networks._ Dokl. Akad. Nauk SSSR 119(1), 1958, pp. 23–26; and _On a method of circuit synthesis._ Izv. VUZ Radiofizika 1(1), 1958, pp. 120–140. \
\[2\] V. M. Khrapchenko. _A method of determining lower bounds for the complexity of $Pi$-schemes._ Mat. Zametki 10(1), 1971, pp. 83–92. \
\[3\] Y. Wang. _Approximating polynomials for De Morgan formulas with optimal coefficient $ell_1$-norm bounds._ Electronic Colloquium on Computational Complexity (ECCC), TR26-127, 2026. \
\[4\] B. W. Reichardt. _Reflections for quantum query algorithms._ Proceedings of the 22nd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA), 2011, pp. 560–569. \
\[5\] D. Berlin. _Breaking the $3 times$ Shannon Counting Barrier for $R_1 (x) plus.o R_2 (y)$._ Companion technical note (`SuperCounting-Past3-R1XORR2`), December 2026. \
\[6\] A. Bonami. _Étude des coefficients de Fourier des fonctions de $L^p (G)$._ Ann. Inst. Fourier 20(2), 1970, pp. 335–402; W. Beckner. _Inequalities in Fourier analysis._ Annals of Mathematics 102(1), 1975, pp. 159–182. \
\[7\] N. Sauer. _On the density of families of sets._ J. Combinatorial Theory, Series A 13(1), 1972, pp. 145–147; S. Shelah. _A combinatorial problem; stability and order for models and theories in infinitary languages._ Pacific J. Math. 41(1), 1972, pp. 247–261. \
\[8\] R. Paturi. _On the degree of polynomials that approximate symmetric Boolean functions._ Proceedings of the 24th Annual ACM Symposium on Theory of Computing (STOC), 1992, pp. 468–474. \
\[9\] M. Rudelson and R. Vershynin. _Hanson–Wright inequality and sub-Gaussian concentration._ Electronic Communications in Probability 18(82), 2013, pp. 1–9. \
\[10\] R. Beals, H. Buhrman, R. Cleve, M. Mosca and R. de Wolf. _Quantum lower bounds by polynomials._ Journal of the ACM 48(4), 2001, pp. 778–797. \
\[11\] L. Carlitz and S. Uchiyama. _Bounds for exponential sums._ Duke Mathematical Journal 24(1), 1957, pp. 37–41. \
\[12\] A. Tal. _Shrinkage of De Morgan formulae by spectral techniques._ Proceedings of the 55th Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2014, pp. 551–560. \
\[13\] A. Tal. _Formula lower bounds via the quantum method._ Proceedings of the 49th Annual ACM SIGACT Symposium on Theory of Computing (STOC), 2017, pp. 1256–1268.
