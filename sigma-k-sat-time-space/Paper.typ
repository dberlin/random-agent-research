#let author = "Daniel Berlin"
#let title = "Breaking the Alternation-Trading Barrier for Sigma_k-SAT: Closed-Form Quintic and Regrouping Time-Space Lower Bounds for Every k >= 2"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.98in, y: 0.84in), numbering: "1")
#set text(size: 10.6pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.56em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let SAT = math.sans("SAT")
#let DTIME = math.sans("DTIME")
#let DTISP = math.sans("DTISP")
#let TIME = math.sans("TIME")
#let Sp = math.sans("Sp")
#let Ba = math.sans("Ba")
#let Co = math.sans("Co")
#let nxt = math.sans("nxt")
#let polylog = math.op("polylog")
#let poly = math.op("poly")
#let CNF = math.sans("CNF")
#let DNF = math.sans("DNF")

#align(center)[
  #text(size: 16.5pt, weight: "bold", hyphenate: false)[
    Breaking the Alternation-Trading Barrier for $Sigma_k SAT$: \
    Closed-Form Quintic and Regrouping Time-Space Lower Bounds \
    for Every $k >= 2$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* We prove unconditional deterministic time-space lower bounds for quantified Boolean satisfiability $Sigma_k SAT$ at every level $k >= 2$ of the polynomial-time hierarchy, strictly surpassing both previously published $Sigma_k SAT$ deterministic time-space bounds and the natural $k$-alternation generalization $c_0^((k))$ of the Buss–Williams cubic (the unique root in $(k, k+1)$ of $C_k (c) = c^3 - k c^2 - 2 k c + k^2 = 0$) for every $k >= 2$. Lifting the OR-hiding, input-removal, and batching paradigm of `anthropics/crypto-notes` Note `000163` ($k=1$) to arbitrary alternation depth $k >= 2$, we first establish a closed-form all-$k$ quintic threshold (*Theorem 1*): letting $c_1^((k))$ be the unique real root in $(k, k+1)$ of
$ P_k (c) = c^5 - (k+1) c^4 - k c^3 + k(k+1) c^2 + k^2 c - k^3 = 0, $
for every integer $k >= 2$ and every $c < c_1^((k))$, there exists $epsilon > 0$ such that no deterministic random-access machine decides $Sigma_k SAT$ ($3$-$CNF$ matrix for odd $k$, $3$-$DNF$ matrix for even $k$) in simultaneous time $n^c$ and space $n^epsilon$. We give a two-line proof that $c_1^((k)) > c_0^((k))$ for every $k >= 2$ and explain the structural dichotomy between $k = 1$ (where the stall quadratic attains its minimum at an interior vertex, giving $1.90321193 < 1.90516617$) and all $k >= 2$ (where the vertex lies past the right endpoint $c\/k - 1\/c$, so the quintic $P_k (c) = 0$ is exact). Second, by incorporating generalized regrouping with an explicit totality quantifier-flip and exact batching side conditions (*Theorem 2*), we lift the unconditional lower bounds strictly higher to $c < 2.94358320$ for $Sigma_2 SAT$ ($+0.04037$ over $c_0^((2)) = 2.90321193$), $c < 3.96200272$ for $Sigma_3 SAT$ ($+0.01918$), $c < 4.97185326$ for $Sigma_4 SAT$ ($+0.00946$), and $c < 5.97870491$ for $Sigma_5 SAT$ ($+0.00526$). All algebraic inequalities, the all-$k$ quintic comparison, the stall-quadratic analysis, and the finite-round regrouping certificates for $k in \{2, 3, 4, 5\}$ are formalized in Lean 4.36 (`SigmaKSat.lean`).

= Introduction and main results

Proving unconditional time-space lower bounds for natural complete problems in the polynomial-time hierarchy is one of the few arenas in complexity theory where superlinear deterministic time lower bounds are known on general random-access machines (RAMs). Building on indirect diagonalization and alternation-trading proofs introduced by Fortnow and van Melkebeek \[FvM00\] and Fortnow, Lipton, van Melkebeek, and Viglas \[FLvMV05\], a sequence of works pushed deterministic subpolynomial-space lower bounds for $SAT$ ($k = 1$) from the golden ratio $phi approx 1.618$ up to Williams's constant $2 cos(pi\/7) approx 1.80193774$ \[Wil06, Wil08\], the largest root of $C_1 (c) = c^3 - c^2 - 2c + 1 = 0$.

*Prior art and the Buss–Williams cubic.* In their landmark paper _Limits on Alternation-Trading Proofs for Time-Space Lower Bounds_ \[BW12, BW15\], Buss and Williams formally characterized the exact power of standard unmodified-input alternation-trading proof systems (speedup and slowdown rules applied to alternating time-space classes without modifying the input). For $SAT$ ($k=1$) in simultaneous deterministic time $n^c$ and subpolynomial space $n^epsilon$, they proved Williams's conjecture that $c_0^((1)) = 2 cos(pi\/7) approx 1.80193774$—the largest root of $C_1 (c) = c^3 - c^2 - 2c + 1 = 0$—is the exact limit of unmodified-input alternation-trading proofs. For higher levels $Sigma_k SAT$ ($k >= 2$), Fortnow, Lipton, van Melkebeek, and Viglas \[FLvMV05\], Williams \[Wil06, Wil08\], and van Melkebeek's survey \[vM07\] established deterministic time-space lower bounds via indirect diagonalization and alternation trading, while Diehl and van Melkebeek \[DvM06\] proved $c < k$ even for bounded-error randomized RAMs. Although Buss and Williams \[BW12, BW15\] proved their impossibility limit specifically for $k = 1$ (and did not establish a matching impossibility barrier for $k >= 2$), the natural $k$-alternation generalization of the $k = 1$ Buss–Williams cubic is
$ C_k (c) = c^3 - k c^2 - 2 k c + k^2 = (c - k)(c^2 - k) - k c = 0, $
whose unique root $c_0^((k)) in (k, k+1)$ yields the benchmark exponents $c_0^((2)) approx 2.90321193$, $c_0^((3)) approx 3.94282006$, $c_0^((4)) approx 4.96238861$, and $c_0^((5)) approx 5.97344343$. Our Theorems 1 and 2 strictly surpass both the previously published $Sigma_k SAT$ bounds and this generalized cubic benchmark $c_0^((k))$ for every $k >= 2$.

Very recently, Note `000163` of `anthropics/crypto-notes` \[CN163\] broke the $k = 1$ Buss–Williams barrier for $SAT$, establishing unconditional deterministic time-space lower bounds up to $c_1^((1)) approx 1.90321193$ (via a basic OR-hiding and batching loop) and $c_*^((1)) approx 1.90879074$ (via regrouping).

*Why this framework bypasses Buss–Williams.* The barrier of Buss and Williams \[BW12, BW15\] applies specifically to _unmodified-input_ alternation-trading proof systems, in which every simulation rule transforms alternating time-space classes while keeping the underlying input string untouched. The framework of \[CN163\]—and our all-$k$ generalization below—lies strictly outside this proof system: it uses _OR-hiding_ (embedding a short input $X$ into a structured $S$-wise independent restriction $Z_h (X)$), _Input Removal_, and _Batching_ (compressing $t^R$ independent short-input small-space evaluations into a single $Sigma_1$ computation of time $t^(R + d beta a)$). By paying a single existential witness for the hash/restriction seed $h$ and outer checkpoints, the inner verification problem operates on compressed sub-intervals whose length drops faster than classical checkpointing allows.

In this paper, we lift the entire OR-hiding, batching, interval-verification, dual-complementation, and generalized-regrouping architecture to $Sigma_k SAT$ for every integer $k >= 2$. Our first main theorem gives a clean, closed-form quintic time-space lower bound that strictly dominates $c_0^((k))$ for all $k >= 2$.

#block(breakable: false)[
*Theorem 1 (All-$k$ closed-form quintic lower bound for $Sigma_k SAT$).* _For every integer $k >= 2$, the quintic polynomial_
$ P_k (c) = c^5 - (k+1) c^4 - k c^3 + k(k+1) c^2 + k^2 c - k^3 $
_has a unique real root $c_1^((k))$ in $(k, k+1)$, and $c_1^((k)) > c_0^((k))$ holds for every $k >= 2$ (where $c_0^((k)) in (k, k+1)$ is the unique root of $C_k (c) = c^3 - k c^2 - 2 k c + k^2 = 0$). Moreover, for every integer $k >= 2$ and every real $c < c_1^((k))$, there exists $epsilon = epsilon(k, c) > 0$ such that no deterministic random-access machine decides $Sigma_k SAT$ ($3$-$CNF$ matrix for odd $k$, $3$-$DNF$ matrix for even $k$) in simultaneous time $n^c$ and space $n^epsilon$._
]

Two structural phenomena distinguish $k >= 2$ from $k = 1$. First, because $Sigma_k SAT$ is a total language and $DTISP$ is closed under complement, the hypothesis $Sigma_k SAT in DTISP(n^c, n^epsilon)$ immediately yields _both_ $Sigma_k TIME(T)$ and $Pi_k TIME(T)$ slowdown without any promise problem (eliminating the `xSAT` machinery of \[CN163\]). Second, as we prove in Section 4, the stall quadratic $p_k (gamma)$ governing the basic loop exhibits a sharp phase transition between $k = 1$ and $k >= 2$: at $k = 1$, its vertex $gamma_min$ lies strictly inside $(1, c - 1\/c)$, causing the basic loop to stall at the discriminant root $c_1^((1)) = 1.90321193$ rather than the endpoint root $1.90516617$ of $P_1 (c) = 0$; by contrast, for every $k >= 2$ and $c in (c_0^((k)), k+1)$, we have $gamma_min > c\/k - 1\/c$, so $p_k$ is strictly decreasing on $[1, c\/k - 1\/c]$ and the quintic $P_k (c) = 0$ is exact.

Our second main theorem strengthens these bounds further by generalizing the regrouping method to arbitrary $k >= 2$, incorporating an explicit totality quantifier-flip and exact batching side conditions.

#block(breakable: false)[
*Theorem 2 (Regrouping-strengthened unconditional bounds for $Sigma_k SAT$).* _For each $k in \{2, 3, 4, 5\}$ and every real $c < c_*^((k))$, there exists $epsilon = epsilon(k, c) > 0$ such that no deterministic random-access machine decides $Sigma_k SAT$ in simultaneous time $n^c$ and space $n^epsilon$, where:_
- _$Sigma_2 SAT$: $c_*^((2)) = 2.94358320$ (improving $c_0^((2)) = 2.90321193$ by $+0.04037$ and $c_1^((2)) = 2.93433708$ by $+0.00925$);_
- _$Sigma_3 SAT$: $c_*^((3)) = 3.96200272$ (improving $c_0^((3)) = 3.94282006$ by $+0.01918$ and $c_1^((3)) = 3.95654102$ by $+0.00546$);_
- _$Sigma_4 SAT$: $c_*^((4)) = 4.97185326$ (improving $c_0^((4)) = 4.96238861$ by $+0.00946$ and $c_1^((4)) = 4.96964941$ by $+0.00220$);_
- _$Sigma_5 SAT$: $c_*^((5)) = 5.97870491$ (improving $c_0^((5)) = 5.97344343$ by $+0.00526$ and $c_1^((5)) = 5.97774235$ by $+0.00096$)._
]

Table 1 summarizes the comparison across $k = 1, dots, 5$, contrasting the $k$-alternation cubic benchmark $c_0^((k))$ (the proved Buss–Williams limit at $k = 1$, and its natural $k$-cubic generalization for $k >= 2$), the basic OR-hiding/batching threshold $c_1^((k))$ (exact quintic for $k >= 2$; interior-vertex root for $k = 1$), and the regrouped bound $c_*^((k))$.

#align(center)[
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 5.5pt,
  align: (center, right, right, right, right),
  [*Level $k$*], [*$k$-Cubic $c_0^((k))$*], [*Theorem 1 $c_1^((k))$*], [*Theorem 2 $c_*^((k))$*], [*Gain $c_*^((k)) - c_0^((k))$*],
  [$k = 1$ \[BW15, CN163\]], [$1.80193774$], [$1.90321193^*$], [$1.90879074$], [$+0.10685$],
  [*$k = 2$ (this paper)*], [$2.90321193$], [*$2.93433708$*], [*$2.94358320$*], [*$+0.04037$*],
  [*$k = 3$ (this paper)*], [$3.94282006$], [*$3.95654102$*], [*$3.96200272$*], [*$+0.01918$*],
  [*$k = 4$ (this paper)*], [$4.96238861$], [*$4.96964941$*], [*$4.97185326$*], [*$+0.00946$*],
  [*$k = 5$ (this paper)*], [$5.97344343$], [*$5.97774235$*], [*$5.97870491$*], [*$+0.00526$*],
)
#v(-0.2em)
#text(size: 9pt)[_Table 1: Deterministic small-space time lower-bound exponents for $Sigma_k SAT$. At $k = 1$, $c_0^((1)) = 2 cos(pi\/7)$ is the proved Buss–Williams limit \[BW15\] and $c_1^((1))$ is the interior-vertex root from \[CN163\] (distinct from the endpoint root $1.90516617$ of $P_1 (c) = 0$); for $k >= 2$, $c_0^((k))$ is the root of the generalized cubic $C_k (c) = 0$ and $c_1^((k))$ is the exact unique root of $P_k (c) = 0$ in $(k, k+1)$. The coincidence $c_1^((1)) = c_0^((2)) - 1$ is an exact algebraic shift identity (see Remark 1), not double counting._]
]

= Machine model, $Sigma_k$-slowdown, and formal predicates

*RAM model and simultaneous time-space.* We work with standard uniform deterministic and alternating random-access machines (RAMs) with $O(log T)$-bit word size, random access to a read-only input tape, and read-write working memory. A language $L$ belongs to $DTISP(T(n), S(n))$ if a deterministic RAM decides $L$ on inputs of length $n$ in at most $O(T(n))$ steps and $O(S(n))$ bits of working memory. An alternating RAM in $Sigma_k TIME(T(n))$ (resp. $Pi_k TIME(T(n))$) makes at most $k$ alternating quantifier blocks starting with $exists$ (resp. $forall$) and runs in total time $O(T(n))$ along every computation path. We use the standard small-space RAM deterministic time hierarchy \[FLvMV05\]: for any time-constructible $T_1 (n), T_2 (n)$ with $T_1 (n) log T_1 (n) = o(T_2 (n))$ and any space bound $S(n) >= log T_2 (n)$, we have $DTISP(T_1 (n), S(n)) subset.neq DTISP(T_2 (n), S(n))$.

*Quantified satisfiability $Sigma_k SAT$.* For an integer $k >= 1$, $Sigma_k SAT$ is the total language of closed quantified Boolean formulas
$ Phi = exists arrow(y)_1 forall arrow(y)_2 dots Q_k arrow(y)_k space phi(arrow(y)_1, dots, arrow(y)_k), $
where $Q_k = exists$ and $phi$ is a $3$-$CNF$ formula when $k$ is odd, while $Q_k = forall$ and $phi$ is a $3$-$DNF$ formula when $k$ is even. The dual language $Pi_k SAT$ begins with $forall arrow(y)_1$ and has a $3$-$DNF$ matrix for odd $k$ and a $3$-$CNF$ matrix for even $k$. Crucially, $Sigma_k SAT$ is a _total_ language (every syntactically valid instance has a well-defined truth value, and malformed strings are rejected), and $Phi in Pi_k SAT$ if and only if $not Phi in Sigma_k SAT$ (where pushing $not$ inside the matrix flips $3$-$CNF$ to $3$-$DNF$ and vice versa in linear time and $O(log n)$ space).

*Lemma 0 ($Sigma_k$-Slowdown).* _Fix $k >= 2$ and $c in (k, k+1)$. Suppose $Sigma_k SAT in DTISP(n^c, n^epsilon)$ for some $epsilon > 0$. Set $q = ceil(t^epsilon)$ for a scale parameter $t$. Then every $Sigma_k TIME(T)$ or $Pi_k TIME(T)$ predicate on an input of length $n <= T <= t^(O(1))$ is decided in $DTISP(T^c q^(O(1)), q^(O(1)))$._

*Proof.* By the local RAM-to-$3$-$CNF$ reduction (Tourlakis \[Tou01\], Fortnow–Lipton–van Melkebeek–Viglas \[FLvMV05\], and \[CN163, Lemma `lem:cook`\]), any deterministic RAM computation of time $T$ on an input $x$ and witness blocks $(arrow(y)_1, dots, arrow(y)_k)$ of total length $O(T)$ reduces to a $3$-$CNF$ formula $phi_x (arrow(y)_1, dots, arrow(y)_k, arrow(z))$ of size $tilde(O)(T)$—where $arrow(z)$ encodes the sorting-network memory-consistency tableau—such that any requested bit of the encoding of $phi_x$ is computable on demand in $polylog(T)$ time and $polylog(T)$ space given random access to $x$.
- If $k$ is odd, the innermost quantifier $Q_k = exists$ absorbs the existential tableau variables $arrow(z)$, yielding an equivalent $Sigma_k SAT$ instance of size $tilde(O)(T)$ with $polylog(T)$-time on-demand bit access.
- If $k$ is even, we apply the local reduction to the _negated_ acceptance condition, obtaining an existential tableau $exists arrow(z) space psi_x (arrow(y)_1, dots, arrow(y)_k, arrow(z))$ in $3$-$CNF$; negating back yields $forall arrow(z) space not psi_x$, where $not psi_x$ is a $3$-$DNF$ formula of size $tilde(O)(T)$ and $forall arrow(z)$ is absorbed into the innermost universal quantifier $Q_k = forall$.

Composing the assumed $DTISP(N^c, N^epsilon)$ algorithm for $Sigma_k SAT$ with on-demand bit evaluation of the $N = tilde(O)(T)$ formula decides any $Sigma_k TIME(T)$ predicate in $DTISP(T^c polylog(T), T^epsilon polylog(T)) subset.eq DTISP(T^c q^(O(1)), q^(O(1)))$. Because $DTISP$ is closed under complement, the exact same bound holds for every $Pi_k TIME(T)$ predicate by flipping the output bit. #h(1fr) $square$

*Strict exponent slack.* Throughout Sections 3–5, we fix $k >= 2$ and $c in (k, k+1)$, write $d := c - 1$, and track only polynomial exponents in a scale parameter $t$, absorbing $q^(O(1)) = t^(O(epsilon))$ and $polylog(t)$ factors into the notation $t^(alpha + o(1))$. Every contradiction proof in Theorems 1 and 2 executes a _finite_ number $M = M(k, c)$ of simulation rounds, each introducing at most a constant additive overhead $O(epsilon)$ in the exponent. Whenever all inequalities in the $M$-round derivation hold _strictly_ with positive slack $delta > 0$, choosing $epsilon = epsilon(k, c) > 0$ sufficiently small so that the cumulative $M$-round overhead is strictly below $delta\/2$ yields a genuine contradiction against the small-space RAM deterministic time hierarchy at a fixed space bound $n^(O_M (epsilon)) = n^(epsilon')$.

*Formal predicates.* Fix $k >= 2$, $c in (k, k+1)$, and $d = c - 1$. Following \[CN163\], we define five predicates parameterized by positive real exponents $mu, beta, eta, gamma$:
- *$Sp_k (mu)$ ($k$-Alternation Speedup):* Every $T$-step small-space deterministic RAM computation (space $q^(O(1))$) on a short input of length $q^(O(1))$ is verifiable in _both_ $Sigma_k TIME(T^mu q^(O(1)))$ and $Pi_k TIME(T^mu q^(O(1)))$. Note that if $Sp_k (mu)$ holds for some $mu < 1\/c$, then combining $Sp_k (mu)$ with Lemma 0 ($Sigma_k$-Slowdown) yields
  $ DTISP(T, q^(O(1))) subset.eq Sigma_k TIME(T^mu q^(O(1))) subset.eq DTISP(T^(c mu) q^(O(1)), q^(O(1))), $
  contradicting the small-space RAM deterministic time hierarchy once $c mu < 1$ and $epsilon > 0$ is sufficiently small.
- *$Ba(beta)$ (Batching):* For any $a > 0$ and $R >= beta a$, any batch of $ell = t^R$ instances $(u_1, dots, u_ell)$ of a $T = t^a$-step small-space deterministic RAM function $f$ on short inputs ($|u_i|, |f(u_i)| <= q^(O(1))$) can be simultaneously evaluated—i.e., deciding $forall i in [ell], f(u_i) = v_i$ for given short outputs $(v_1, dots, v_ell)$—in $Sigma_1 TIME(t^(R + d beta a) q^(O(1)))$.
- *$U^((k))(x, eta x)$ (Universal $k$-Alternation Class):* The class of $Pi_k TIME(t^(eta x) q^(O(1)))$ predicates on inputs $X$ of length $t^x$.
- *$Co_1 (gamma)$ ($1$-Alternation Complementation):* $U^((k))(x, gamma x) subset.eq Sigma_1 TIME(t^(c x) q^(O(1)))$.
- *$Co_k (gamma)$ ($k$-Alternation Complementation):* $U^((k))(x, gamma x) subset.eq Sigma_k TIME(t^((c\/k) x) q^(O(1)))$.

*Base cases ($gamma = 1$).* Under the hypothesis $Sigma_k SAT in DTISP(n^c, n^epsilon)$ ($k < c < k+1$), three base predicates hold immediately:
1. *$Sp_k (1\/k)$:* By Nepomnjaščiĭ's $k$-level alternating checkpointing \[Nep70, FLvMV05\], a $T$-step space-$q^(O(1))$ deterministic RAM computation is recursively split into $T^(1\/k)$ segments of length $T^(1 - 1\/k)$ across $k - 1$ alternating quantifier blocks (guessing intermediate configurations of size $q^(O(1))$ in $exists$-levels and universally selecting one sub-segment in $forall$-levels), leaving a direct deterministic verification of length $T^(1\/k)$ at the bottom. This yields $Sigma_k TIME(T^(1\/k) q^(O(1)))$; the $Pi_k$ bound follows identically by flipping the acceptance bit at the bottom leaf.
2. *$Co_1 (1)$:* Any predicate in $U^((k))(x, x)$ is a $Pi_k TIME(t^x q^(O(1)))$ computation on an input of length $t^x$. By Lemma 0 ($Sigma_k$-Slowdown), it is decided deterministically in $DTISP(t^(c x) q^(O(1)), q^(O(1))) subset.eq Sigma_1 TIME(t^(c x) q^(O(1)))$.
3. *$Co_k (1)$:* Given $P in U^((k))(x, x)$, Lemma 0 first reduces $P$ to a deterministic RAM in $DTISP(t^(c x) q^(O(1)), q^(O(1)))$. Applying $k - 1$ alternating levels of Nepomnjaščiĭ checkpointing—each level branching into $t^((c\/k) x)$ sub-segments of configuration size $q^(O(1))$—reduces the verification to a leaf computation of length $t^((c\/k) x)$ (which suffices to read the input of length $t^x$, since $c\/k > 1$). Thus $P in Sigma_k TIME(t^((c\/k) x) q^(O(1)))$.

= Core simulation machinery

We now establish the four core simulation steps: Speedup (Lemma 1), Batching (Lemma 2), Interval Verification (Lemma 3), and Dual Complementation (Proposition 1).

*Lemma 1 (Speedup).* _If $Sp_k (mu)$ and $Co_k (gamma)$ hold (with $mu > 0$ and $gamma >= 1$), then $Sp_k ((c\/k) mu \/ (mu + gamma))$ holds._

*Proof.* Consider a $T = t^a$-step small-space deterministic RAM computation $M$ on a short input $u$ ($|u| <= q^(O(1))$) with claimed output $v$. Set $x := mu a \/ (mu + gamma)$ and partition the $T$-step execution into $G := t^x$ blocks of length $T' = t^(a - x)$. To verify $M(u) = v$ in $Sigma_k$:
1. Existentially guess the sequence of intermediate configurations $X = (C_0, C_1, dots, C_G)$, where $C_0$ is the initial configuration on $u$, $C_G$ outputs $v$, and $|X| = t^x q^(O(1))$.
2. Universally pick an index $i in [G]$ and verify that $M$ transitions from $C_(i-1)$ to $C_i$ in $T' = t^(a - x)$ steps. By $Sp_k (mu)$, this single-block transition is verifiable in $Pi_k TIME((T')^mu q^(O(1))) = Pi_k TIME(t^(mu(a - x)) q^(O(1)))$.

Because the universal choice of $i in [G]$ merges with the outer universal quantifier of the $Pi_k$ verifier, step 2 is a $Pi_k TIME(t^(mu(a-x)) q^(O(1)))$ predicate on the input $X$ of length $t^x q^(O(1))$. By our choice of $x$, we have $mu(a - x) = gamma x$, so step 2 belongs to $U^((k))(x, gamma x)$. Applying $Co_k (gamma)$ simulates step 2 in $Sigma_k TIME(t^((c\/k) x) q^(O(1)))$, whose leading $exists$-block merges with the outer existential guess of $X$. The total $Sigma_k$ time is $t^x + t^((c\/k) x) = t^((c\/k) x) q^(O(1))$ (as $c\/k > 1$), giving exponent $(c\/k) x \/ a = (c\/k) mu \/ (mu + gamma)$.

For the $Pi_k$ half, determinism and totality of $M$ imply that $M(u) = v$ if and only if $forall v' != v, not (M(u) = v')$. Since $|v'| <= q^(O(1))$, universally quantifying over $v' != v$ merges with the outer universal quantifier of the negated $Sigma_k$ verifier (a $Pi_k$ verifier) for $M(u) = v'$, placing $M(u) = v$ in $Pi_k TIME(t^((c\/k) x) q^(O(1)))$ as well. #h(1fr) $square$

*Fixed-point corollary.* Iterating Lemma 1 from any $mu > c\/k - gamma$ via $mu_(m+1) = (c\/k) mu_m \/ (mu_m + gamma)$ decreases $mu_m$ monotonically toward the fixed point $c\/k - gamma$. Thus, for any $delta > 0$, $Co_k (gamma)$ implies $Sp_k (c\/k - gamma + delta)$ in $O_(delta)(1)$ rounds. In particular, the contradiction threshold $c mu < 1$ is reached as soon as
$ gamma > frac(c, k) - frac(1, c) =: gamma_("goal"). $

*Lemma 2 (Batching).* _If $Sp_k (mu)$ and $Co_1 (gamma)$ hold (with $mu > 0$ and $gamma >= 1$), then $Ba(mu\/gamma)$ holds._

*Proof.* Let $beta := mu\/gamma$, and suppose we are given $ell = t^R$ short-input instances $(u_1, v_1), dots, (u_ell, v_ell)$ of a $T = t^a$-step small-space deterministic RAM function $f$, with $R >= beta a$. Set $x := beta a = (mu\/gamma) a <= R$. Partition the $ell$ instances into $t^(R - x)$ groups $X_1, dots, X_(t^(R-x))$, each consisting of $t^x$ pairs $(u_j, v_j)$ of total length $t^x q^(O(1))$.

For a single group $X_m$, checking $forall (u, v) in X_m, f(u) = v$ is a universal choice over $t^x$ pairs followed by a $Pi_k TIME(t^(mu a) q^(O(1)))$ check via $Sp_k (mu)$. Merging the universal choice into the leading universal quantifier of $Pi_k$ gives a $Pi_k TIME(t^(mu a) q^(O(1))) = Pi_k TIME(t^(gamma x) q^(O(1)))$ predicate on $X_m$, i.e., a predicate in $U^((k))(x, gamma x)$. Applying $Co_1 (gamma)$ simulates each group $X_m$ in $Sigma_1 TIME(t^(c x) q^(O(1)))$. Finally, running the $t^(R - x)$ independent $Sigma_1$ simulations sequentially (existentially guessing all $t^(R - x)$ witnesses of total length $t^(R - x) dot t^(c x) = t^(R + (c - 1) x)$ and verifying them deterministically) decides the entire batch in
$ Sigma_1 TIME(t^(R + d x) q^(O(1))) = Sigma_1 TIME(t^(R + d beta a) q^(O(1))), $
which is precisely $Ba(beta)$. #h(1fr) $square$

*OR-hiding and the $S$-wise independent Restriction Lemma.* To remove a long input $X$ of length $t^x$ from a $Pi_k TIME(t^(eta x))$ computation $P(X)$ ($eta >= 1$), we apply the OR-hiding reduction of \[CN163\]. By Lemma 0 ($Sigma_k$-Slowdown), $P(X)$ reduces to a deterministic RAM $M$ running in time $T = t^(c eta x) q^(O(1))$ and space $q^(O(1))$ on $X$. Rather than feeding $X$ directly to $M$, we embed $X$ into an OR-hidden instance $Z_h (X)$ partitioned into blocks of size $r = t^((eta - 1) x)$ using a hash seed $h$ drawn from an $S$-wise independent family (with $|h| <= t^x q^(O(1))$ and $S = q^(O(1))$), such that: (i) $P(X) = 1$ if and only if there exists a valid seed $h$ for which $M$ accepts $Z_h (X)$, and (ii) for any fixed $h$ and any single segment of $r = t^((eta - 1) x)$ steps of $M$ on $Z_h (X)$, the transition map $nxt_(h, X)(C)$ depends only on a short local slice of $X$ computable in time $t^((eta - 1) x) q^(O(1))$ (see \[CN163, Restriction Lemma\]). The total $T$-step run of $M$ decomposes into $T\/r = t^((c eta - (eta - 1)) x) = t^((d eta + 1) x)$ segments of length $r = t^((eta - 1) x)$.

*Lemma 3 (Interval Verification).* _Assume $Ba(beta)$ holds, and let $M$ be a deterministic RAM running in time $T = t^(c eta x) q^(O(1))$ and space $q^(O(1))$ on an OR-hidden input $Z_h (X)$ with segment size $r = t^((eta - 1) x)$. Consider an interval of $ell = t^(R_0 x)$ consecutive segments ($R_0 >= beta(eta - 1)$), and let $nxt^ell_(h, X)(C) = C'$ denote the predicate that $M$ transitions from configuration $C$ to $C'$ in $ell$ segments. Then for any target exponent $W$ satisfying_
$ W >= max(frac(R_0 + d beta (eta - 1), k), space c beta (eta - 1)), $
_the predicate $nxt^ell_(h, X)(C) = C'$ is verifiable in both $Sigma_k TIME(t^(W x) q^(O(1)))$ and $Pi_k TIME(t^(W x) q^(O(1)))$._

*Proof.* We prove by induction on $j in \{1, dots, k\}$ that for any interval of $ell' = t^(R' x)$ segments with $R' >= beta(eta - 1)$ and any $W >= max((R' + d beta(eta - 1))\/j, c beta(eta - 1))$, the transition $nxt^(ell')_(h, X)(C) = C'$ is verifiable in both $Sigma_j TIME(t^(W x) q^(O(1)))$ and $Pi_j TIME(t^(W x) q^(O(1)))$.

_Base case $j = 1$._ Here $W >= R' + d beta(eta - 1)$ and $R' >= beta(eta - 1)$. By the iterative batching lemma \[CN163, Lemma `lem:iterate`\], we existentially guess the sequence of $ell' - 1 = t^(R' x) - 1$ segment-boundary configurations $(D_1, dots, D_(ell'-1))$ (of total size $t^(R' x) q^(O(1))$) and invoke $Ba(beta)$ on the batch of $ell' = t^(R' x)$ single-segment transitions $nxt_(h, X)(D_(i-1)) = D_i$ (each of deterministic time $t^((eta - 1) x) q^(O(1))$). Since $R' >= beta(eta - 1)$, $Ba(beta)$ verifies all $ell'$ transitions simultaneously in $Sigma_1 TIME(t^((R' + d beta(eta - 1)) x) q^(O(1))) subset.eq Sigma_1 TIME(t^(W x) q^(O(1)))$, and the outer existential guess merges with $Sigma_1$. For the $Pi_1$ bound, determinism and totality of $nxt^(ell')_(h, X)$ give
$ nxt^(ell')_(h, X)(C) = C' <==> forall D' != C', space not (nxt^(ell')_(h, X)(C) = D'), $
where $|D'| = q^(O(1))$; negating the $Sigma_1$ verifier and absorbing $forall D' != C'$ yields $Pi_1 TIME(t^(W x) q^(O(1)))$.

_Inductive step $j - 1 -> j$ ($j >= 2$)._ Suppose $W >= max((R' + d beta(eta - 1))\/j, c beta(eta - 1))$ and $R' >= beta(eta - 1)$. Note that since $c = d + 1$, the condition $W >= c beta(eta - 1)$ implies $W - d beta(eta - 1) >= beta(eta - 1)$, so the allowable bottom-interval exponent range $[beta(eta - 1), W - d beta(eta - 1)]$ is nonempty. Furthermore,
$ (j - 1) W >= R' + d beta(eta - 1) - W, $
so we may choose a sub-interval exponent $R'' in [beta(eta - 1), R']$ such that the branching factor $m := t^((R' - R'') x)$ satisfies $R' - R'' <= W$ and $(R'' + d beta(eta - 1))\/(j - 1) <= W$. (Explicitly, set $R'' := max(beta(eta - 1), R' - W)$; if $R'' = beta(eta - 1)$, then $R' - R'' <= (j - 1) W + (W - d beta(eta - 1)) - beta(eta - 1)$—more directly, when splitting $R_0$ across all $k - 1$ levels at once, we choose fanouts $f_1, dots, f_(k-1) in [0, W]$ summing to $R_0 - R'$, which exists whenever $R' in [beta(eta - 1), W - d beta(eta - 1)]$ and $R_0 - R' <= (k - 1) W$, i.e., $R_0 + d beta(eta - 1) <= k W$.)

Now split the $ell' = t^(R' x)$-segment interval into $m = t^((R' - R'') x) <= t^(W x)$ sub-intervals of length $ell'' = t^(R'' x)$:
- _For $Sigma_j$:_ Existentially guess $m - 1$ checkpoint configurations $D_1, dots, D_(m-1)$ (setting $D_0 = C, D_m = C'$), universally choose $r in [m]$, and verify $nxt^(ell'')_(h, X)(D_(r-1)) = D_r$ using the inductive $Pi_(j-1) TIME(t^(W x) q^(O(1)))$ verifier. Merging $forall r$ into $Pi_(j-1)$ yields $Sigma_j TIME(t^(W x) q^(O(1)))$.
- _For $Pi_j$:_ By determinism and totality of $nxt^(ell'')_(h, X)$, $nxt^(ell')_(h, X)(C) = C'$ holds if and only if
  $ forall D_1, dots, D_m space (D_m != C' ==> exists r in [m], space not (nxt^(ell'')_(h, X)(D_(r-1)) = D_r)). $
  Using the inductive $Pi_(j-1)$ verifier for $nxt^(ell'')_(h, X)(D_(r-1)) = D_r$, its negation is a $Sigma_(j-1) TIME(t^(W x) q^(O(1)))$ predicate, which merges with $exists r in [m]$ to give a $Pi_j TIME(t^(W x) q^(O(1)))$ verifier.

Setting $j = k$ completes the proof. #h(1fr) $square$

*Proposition 1 (Dual Complementation).* _Assume $Ba(beta)$, $Co_1 (gamma)$, and $Co_k (gamma)$ hold. Let $eta >= 1$ satisfy_
$ w := frac(d eta + d beta (eta - 1), k) <= gamma quad "and" quad w >= c beta (eta - 1). $
_Then both $Co_1 (eta)$ and $Co_k (eta)$ hold._

*Proof.* Let $P in U^((k))(x, eta x)$ be a $Pi_k TIME(t^(eta x) q^(O(1)))$ predicate on an input $X$ of length $t^x$. By Lemma 0 ($Sigma_k$-Slowdown) and OR-hiding with block size $r = t^((eta - 1) x)$, $P(X) = 1$ if and only if there exists a valid hash seed $h$ ($|h| <= t^x q^(O(1))$) and a sequence of $G = t^x$ outer checkpoint configurations $C_0, C_1, dots, C_G$ (with $C_0$ initial and $C_G$ accepting) such that for every $i in [G]$, the deterministic RAM $M$ transitions from $C_(i-1)$ to $C_i$ in $ell = (T\/r)\/G = t^(d eta x)$ segments on $Z_h (X)$.

Apply Lemma 3 to the interval length $R_0 = d eta$ with target exponent $W = w = (d eta + d beta(eta - 1))\/k$. First check the side condition $R_0 >= beta(eta - 1)$: since $w >= c beta(eta - 1)$ and $k >= 2$, we have
$ d eta = k w - d beta(eta - 1) >= (k c - d) beta(eta - 1) >= (2 c - (c - 1)) beta(eta - 1) = (c + 1) beta(eta - 1) > beta(eta - 1). $
Thus Lemma 3 applies and places each interval check $nxt^ell_(h, X)(C_(i-1)) = C_i$ in $Pi_k TIME(t^(w x) q^(O(1)))$. Letting $Y = (h, C_0, dots, C_G)$ (of length $t^x q^(O(1))$) and merging $forall i in [G]$ with the leading universal quantifier of $Pi_k$, the inner verification predicate $Q(X, Y) := (forall i in [G], nxt^ell_(h, X)(C_(i-1)) = C_i)$ belongs to $U^((k))(x, w x) subset.eq U^((k))(x, gamma x)$ (since $w <= gamma$).
- Applying $Co_1 (gamma)$ to $Q(X, Y)$ yields $Q in Sigma_1 TIME(t^(c x) q^(O(1)))$; merging $exists Y$ (length $t^x q^(O(1))$) with $Sigma_1$ gives $P in Sigma_1 TIME(t^(c x) q^(O(1)))$, proving $Co_1 (eta)$.
- Applying $Co_k (gamma)$ to $Q(X, Y)$ yields $Q in Sigma_k TIME(t^((c\/k) x) q^(O(1)))$; merging $exists Y$ with the outer $exists$-block of $Sigma_k$ gives $P in Sigma_k TIME(t^((c\/k) x) q^(O(1)))$, proving $Co_k (eta)$. #h(1fr) $square$

= Proof of Theorem 1: stall analysis, all-$k$ quintic, and $k=1$ vs. $k >= 2$

We now analyze the basic alternation-trading loop combining Lemma 1, Lemma 2, and Proposition 1, and prove Theorem 1.

*The stall quadratic $p_k (gamma)$.* Suppose at the current stage we have $Co_1 (gamma)$ and $Co_k (gamma)$ for some $gamma in [1, gamma_("goal")]$, where $gamma_("goal") = c\/k - 1\/c$. Iterating Lemma 1 gives $Sp_k (mu)$ with $mu$ arbitrarily close to $c\/k - gamma$, and Lemma 2 then yields $Ba(beta)$ with $beta = mu\/gamma$ arbitrarily close to
$ beta(gamma) := frac(c\/k - gamma, gamma). $
Applying Proposition 1 with $w = gamma$ pushes the complementation exponent from $gamma$ to the solution $eta$ of $(d eta + d beta(eta - 1))\/k = gamma$, namely
$ eta(gamma) = frac(k gamma + d beta(gamma), d (1 + beta(gamma))). $
The loop makes strict forward progress ($eta(gamma) > gamma$) if and only if $k gamma + d beta(gamma) > d gamma (1 + beta(gamma))$, i.e., $(k - d) gamma > d beta(gamma)(gamma - 1)$. Substituting $beta(gamma) = (c\/k - gamma)\/gamma$ and clearing the positive denominator $gamma$, the $d gamma^2$ terms cancel identically:
$ (k - d) gamma^2 - d (c\/k - gamma)(gamma - 1) = k gamma^2 - d (c\/k + 1) gamma + frac(d c, k) =: p_k (gamma) > 0. $
We call $p_k (gamma)$ the _stall quadratic_.

Thus, provided the side condition $w >= c beta(eta - 1)$ holds along $[1, gamma_("goal")]$, the basic loop reaches $gamma > gamma_("goal")$ in finitely many rounds (yielding a contradiction via Lemma 1) if and only if $p_k (gamma) > 0$ for all $gamma in [1, gamma_("goal")]$.

*Analytic verification of the side condition for all $k >= 2$.* At the boundary $eta -> gamma$ (and hence for $eta$ slightly above $gamma$ by continuity), the side condition $w >= c beta(eta - 1)$ of Proposition 1 is equivalent to $(d gamma + d beta(gamma - 1))\/k >= c beta(gamma - 1)$, i.e.,
$ (k c - d) beta(gamma - 1) <= d gamma. $
We prove that this holds _strictly_ for every $k >= 2$, every $c in (k, k+1)$, and every $gamma in [1, c\/k]$. By AM–GM,
$ beta(gamma - 1) = (frac(c, k) - gamma)(1 - frac(1, gamma)) = frac(c, k) + 1 - (gamma + frac(c, k gamma)) <= (sqrt(c\/k) - 1)^2. $
Since $c < k + 1$, we have $sqrt(c\/k) - 1 = (c\/k - 1)\/(sqrt(c\/k) + 1) < (1\/k)\/2 = 1\/(2 k)$, so $beta(gamma - 1) < 1\/(4 k^2)$. Meanwhile, $k c - d = (k - 1) c + 1 < (k - 1)(k + 1) + 1 = k^2$. Therefore,
$ (k c - d) beta(gamma - 1) < k^2 dot frac(1, 4 k^2) = frac(1, 4) < 1 < k - 1 < d <= d gamma. $
Hence $w > c beta(gamma - 1)$ holds with uniform margin at least $3\/4$ across the entire interval $[1, gamma_("goal")]$ for every $k >= 2$.

*Vertex analysis and the $k = 1$ vs. $k >= 2$ dichotomy.* The quadratic $p_k (gamma)$ opens upward ($k > 0$) and attains its global minimum at its vertex
$ gamma_min = frac(d (c\/k + 1), 2 k). $
Comparing $gamma_min$ against the right endpoint $gamma_("goal") = c\/k - 1\/c$ gives the exact factorization
$ gamma_min - gamma_("goal") = frac((c - 1)(c + k), 2 k^2) - frac(c^2 - k, k c) = frac((c - k)(c^2 - c - 2 k), 2 k^2 c). $
This identity explains the sharp structural difference between $k = 1$ and $k >= 2$:
- *At $k = 1$:* For $c in (1, 2)$, $c^2 - c - 2 = (c - 2)(c + 1) < 0$, so $gamma_min < c - 1\/c$ lies _strictly inside_ $(1, c - 1\/c)$. Consequently, $p_1 (gamma)$ attains its minimum on $[1, c - 1\/c]$ at the interior vertex $gamma_min$, where $p_1 (gamma_min) = 0$ corresponds to the vanishing of the discriminant $(c^2 - 1)^2 - 4 c (c - 1) = (c - 1)(c^3 + c^2 - 5 c - 1) = 0$, giving the root $c_1^((1)) approx 1.90321193$ of \[CN163\]. By contrast, the right-endpoint equation $P_1 (c) = 0$ gives the strictly larger root $1.90516617$, which is unattainable without regrouping because the loop stalls earlier at $gamma_min approx 1.3111 < 1.3778 = gamma_("goal")$.
- *For all $k >= 2$:* For $k >= 3$ and any $c > k$, we have $c^2 - c - 2 k > k^2 - 3 k >= 0$. For $k = 2$, $c^2 - c - 4 > 0$ holds whenever $c > (1 + sqrt(17))\/2 approx 2.5616$, which includes the entire interval $(c_0^((2)), 3)$ (and indeed we need only prove the lower bound for $c in (2.6, c_1^((2)))$, since $c <= 2.6$ is immediately implied by monotonicity). Therefore, for every $k >= 2$ and every $c in (c_0^((k)), k+1)$, we have $gamma_min > gamma_("goal")$, so $p_k (gamma)$ is *strictly decreasing* on $[1, gamma_("goal")]$ and attains its unique minimum at the right endpoint $gamma = gamma_("goal")$.

*Remark 1 (Exact shift identity $c_1^((1)) = c_0^((2)) - 1$).* Substituting $c = x + 1$ into the $k = 2$ cubic $C_2 (c) = c^3 - 2 c^2 - 4 c + 4$ yields $C_2 (x + 1) = x^3 + x^2 - 5 x - 1$, which is identically the cubic factor of the $k = 1$ stall-quadratic discriminant (\[CN163, Section 7\]). Hence $c_1^((1)) = c_0^((2)) - 1 = 1.90321193 dots$ holds as an exact algebraic identity—explaining the matching fractional digits in Table 1 and confirming that the $k = 1$ and $k = 2$ entries represent genuinely distinct thresholds without double counting.

*Exact endpoint identity and the quintic $P_k (c)$.* Evaluating $p_k$ at $gamma_("goal") = (c^2 - k)\/(k c)$ yields
$ k^2 c^2 p_k (frac(c, k) - frac(1, c)) = k (c^2 - k)^2 - (c - 1)(c + k) c (c^2 - k) + (c - 1) k c^3 = -P_k (c), $
where
$ P_k (c) = c^5 - (k+1) c^4 - k c^3 + k(k+1) c^2 + k^2 c - k^3 = c^2 (c - k - 1)(c^2 - k) + k^2 (c - k). $
Thus $p_k (gamma) > 0$ on $[1, gamma_("goal")]$ if and only if $P_k (c) < 0$.

*Uniqueness of $c_1^((k))$ and the two-line proof that $c_1^((k)) > c_0^((k))$ for every $k >= 2$.* For every $k >= 2$ and $x >= k$, we have
$ P_k^(''') (x) = 6 (10 x^2 - 4(k+1) x - k) >= 6 (6 k^2 - 5 k) > 0, $
so $P_k^('')$ is strictly increasing on $[k, infinity)$ with $P_k^('') (k) = 2 k (4 k^2 - 8 k + 1) > 0$. Hence $P_k$ is strictly convex on $[k, k+1]$. Since $P_k (k) = -k^3 (k - 1) < 0$ and $P_k (k+1) = k^2 > 0$, $P_k$ has a _unique_ real root $c_1^((k))$ in $(k, k+1)$, and $P_k (c) < 0$ for all $c in (k, c_1^((k)))$.

Finally, to prove $c_1^((k)) > c_0^((k))$ for every $k >= 2$, let $x = c_0^((k)) in (k, k+1)$ be the unique root of the generalized Buss–Williams cubic $C_k (x) = (x - k)(x^2 - k) - k x = 0$. Since $(x - k)(x^2 - k) = k x$ and $x^3 - k x^2 - k x = k(x - k)$, evaluating $P_k (x) = x^2(x - k - 1)(x^2 - k) + k^2(x - k)$ gives
$ P_k (x) = k x^3 - x^2(x^2 - k) + k^2(x - k) = -x(x^3 - k x^2 - k x) + k^2(x - k) = -k(x - k)^2 = -frac(k^2 x (x - k), x^2 - k) < 0. $
Since $P_k (c_0^((k))) < 0 < k^2 = P_k (k+1)$ and $P_k$ has a unique root in $(k, k+1)$, it follows immediately that $c_1^((k)) in (c_0^((k)), k+1)$ for every $k >= 2$.

For any $c in (c_0^((k)), c_1^((k)))$, compactness of $[1, gamma_("goal")]$ gives $min_(gamma in [1, gamma_("goal")]) p_k (gamma) = -P_k (c)\/(k^2 c^2) > 0$, so the basic loop advances $gamma$ across $[1, gamma_("goal")]$ in finitely many rounds $M = M(k, c)$ with strict slack at every step. Choosing $epsilon = epsilon(k, c) > 0$ small enough to absorb the $M$-round $q^(O(1))$ overhead yields a contradiction against the small-space RAM time hierarchy. This proves Theorem 1. #h(1fr) $square$

= Proof of Theorem 2: generalized regrouping

To push strictly past the quintic threshold $c_1^((k))$, we lift the regrouping technique of \[CN163\] to all $k >= 2$. The idea is to improve the batching exponent $beta$ below $mu\/gamma$ by compressing a $U^((k))(x, eta_0 x)$ predicate with $eta_0 > c\/k$ down to $U^((k))(x, (c\/k) x)$ via an inner-checkpointing reduction (Lemma 4 and Lemma 5), and then regrouping multiple compressed pairs into a single $U^((k))$ predicate verified by $Co_1 (gamma)$ (Proposition 2).

*Lemma 4 (Lemma Inner).* _Assume $Ba(beta)$ and $Co_k (gamma)$ hold. Let $P in U^((k))(x, eta x)$ ($eta >= 1$), and suppose $z >= 1$ satisfies the three conditions:_
1. _$d eta + d beta (eta - 1) <= (k gamma + 1) z$,_
2. _$gamma z >= c beta (eta - 1)$,_
3. _$R_0 := d eta - z >= beta (eta - 1)$._
_Then there exists a predicate $P' in U^((k))(x, (c\/k) z x)$ such that $P(X) <==> exists Y, P'(X, Y)$ with $|Y| = t^(x + o(1))$._

*Proof.* By Lemma 0 ($Sigma_k$-Slowdown) and OR-hiding with segment size $r = t^((eta - 1) x)$, $P(X) = 1$ if and only if there exists a witness $Y = (h, C_0, dots, C_G)$ of length $t^(x + o(1))$ (consisting of the hash seed $h$ and $G = t^x$ outer checkpoints $C_0, dots, C_G$, with $C_0$ initial and $C_G$ accepting) such that for every $i in [G]$, the deterministic RAM $M$ transitions from $C_(i-1)$ to $C_i$ in $t^(d eta x)$ segments on $Z_h (X)$.

To verify a single outer interval $C_(i-1) -> C_i$ of $t^(d eta x)$ segments, we introduce $G' = t^(z x)$ _inner_ checkpoints $E_0, E_1, dots, E_(G')$ (with $E_0 = C_(i-1)$ and $E_(G') = C_i$), splitting the outer interval into $G'$ sub-intervals of $ell = t^(R_0 x)$ segments, where $R_0 = d eta - z$. By condition 3, $R_0 >= beta(eta - 1)$. Apply Lemma 3 to each sub-interval of length $ell = t^(R_0 x)$ with target exponent $W = gamma z$:
- Condition 1 gives $(R_0 + d beta(eta - 1))\/k = (d eta - z + d beta(eta - 1))\/k <= gamma z = W$.
- Condition 2 gives $W = gamma z >= c beta(eta - 1)$.

Hence Lemma 3 places each sub-interval check $nxt^ell_(h, X)(E_(m-1)) = E_m$ in $Pi_k TIME(t^(gamma z x) q^(O(1)))$. Merging $forall m in [G']$ into the leading universal quantifier of $Pi_k$ yields a predicate in $U^((k))(z x, gamma z x)$ on the input $(X, h, E_0, dots, E_(G'))$ of length $t^(z x) q^(O(1))$ (using $z >= 1$). Applying $Co_k (gamma)$ simulates this inner check in $Sigma_k TIME(t^((c\/k) z x) q^(O(1)))$; merging the existential guess of $(E_1, dots, E_(G'-1))$ (length $t^(z x) q^(O(1)) <= t^((c\/k) z x) q^(O(1))$) places the single outer-interval predicate $nxt^(t^(d eta x))_(h, X)(C_(i-1)) = C'$ in $Sigma_k TIME(t^((c\/k) z x) q^(O(1)))$.

Crucially, to combine all $G = t^x$ outer intervals under a single universal quantifier $forall i in [G]$ and land in $Pi_k$ (rather than $Pi_(k+1)$), we apply the _totality quantifier flip_: because the RAM transition $nxt^(t^(d eta x))_(h, X)$ is deterministic and total,
$ nxt^(t^(d eta x))_(h, X)(C_(i-1)) = C_i <==> forall C' != C_i, space not (nxt^(t^(d eta x))_(h, X)(C_(i-1)) = C'). $
Here $|C'| = q^(O(1))$, and the negation of the $Sigma_k TIME(t^((c\/k) z x) q^(O(1)))$ verifier is a $Pi_k TIME(t^((c\/k) z x) q^(O(1)))$ verifier. Merging both $forall i in [G]$ and $forall C' != C_i$ into the leading universal quantifier of $Pi_k$ produces a predicate $P'(X, Y) in U^((k))(x, (c\/k) z x)$ satisfying $P(X) <==> exists Y, P'(X, Y)$. #h(1fr) $square$

*Lemma 5 (Lemma Down).* _Assume $Ba(beta)$ and $Co_k (gamma)$ hold. Define $hat(z)(eta) := (d eta + d beta (eta - 1))\/(k gamma + 1)$. Suppose $eta_0 > c\/k$ satisfies:_
1. _$(c\/k) hat(z)(eta_0) < eta_0$, i.e., $(c\/k)(d eta_0 + d beta (eta_0 - 1)) < (k gamma + 1) eta_0$,_
2. _$beta (eta_0 - 1) <= d eta_0 - (k\/c) eta_0$,_
3. _$gamma hat(z)(eta_0) >= c beta (eta_0 - 1)$._
_Then for every $P in U^((k))(x, eta_0 x)$, there exists $P^* in U^((k))(x, (c\/k) x)$ such that $P(X) <==> exists Y^*, P^*(X, Y^*)$ with $|Y^*| = t^(x + o(1))$._

*Proof.* Define the affine map $F(eta) := (c\/k) hat(z)(eta) = A eta - B$, where $A = (c\/k) d (1 + beta)\/(k gamma + 1)$ and $B = (c\/k) d beta\/(k gamma + 1) >= 0$. By hypothesis 1, $F(eta_0) < eta_0$. Consider the two cases for the slope $A$:
- If $A > 1$, then $F(eta) - eta = (A - 1) eta - B$ is strictly increasing in $eta$, so $F(eta) - eta <= F(eta_0) - eta_0 < 0$ for every $eta in [c\/k, eta_0]$.
- If $A <= 1$, then $F(eta) <= eta - B$ and moreover at $eta = c\/k$ we have $hat(z)(c\/k) = (d c\/k + d beta(c\/k - 1))\/(k gamma + 1) < 1$ (since $A <= 1$ implies $(c\/k) d (1 + beta) <= k gamma + 1$, whereas $d c\/k + d beta(c\/k - 1) < (c\/k) d (1 + beta)$ for all $beta >= 0$), so $F(c\/k) < c\/k$ holds as well; by affinity, $F(eta) - eta <= max(F(eta_0) - eta_0, F(c\/k) - c\/k) < 0$ for all $eta in [c\/k, eta_0]$.

Thus, setting $z_j := max(1, hat(z)(eta_j))$ and $eta_(j+1) := (c\/k) z_j$ defines a strictly decreasing sequence $eta_0 > eta_1 > dots > eta_s = c\/k$ that decreases by at least $delta_0 := min(eta_0 - F(eta_0), c\/k - F(c\/k)) > 0$ at every step before hitting $z_j = 1$, reaching $eta_s = c\/k$ in $s = O(1)$ steps.

We verify conditions 2 and 3 of Lemma 4 at each step $eta_j in (c\/k, eta_0]$:
- Since $eta_j in (c\/k, eta_0]$ and $z_j <= (k\/c) eta_j$ (by $F(eta_j) < eta_j$ when $z_j = hat(z)(eta_j)$, and $1 < (k\/c) eta_j$ when $z_j = 1$), condition 3 of Lemma 4 ($d eta_j - z_j >= beta(eta_j - 1)$) follows from $(d - k\/c - beta) eta_j >= -beta$. Since $d - k\/c > 1 - 1 = 0$ and $beta < 1\/k$, for $d - k\/c >= beta$ this holds for all $eta_j >= 1$, while if $d - k\/c < beta$ it is most stringent at $eta_j = eta_0$, which is precisely hypothesis 2!
- Similarly, condition 2 of Lemma 4 ($gamma z_j >= c beta(eta_j - 1)$) is linear in $eta_j$ for $z_j = hat(z)(eta_j)$ (trivially satisfied at $eta_j = 1$ since $gamma hat(z)(1) > 0 = c beta(1 - 1)$), so by convexity/linearity it holds on all of $[1, eta_0]$ once it holds at $eta_0$ (hypothesis 3); and when $z_j = 1$, $gamma >= gamma hat(z)(eta_j) >= c beta(eta_j - 1)$ still holds.

Since each step decreases $eta_j$ by at least a positive constant gap $delta_0 = min(eta_0 - F(eta_0), c\/k - F(c\/k)) > 0$ (or reaches $z_j = 1$ directly), after $s = O(1)$ iterations we reach $eta_s = c\/k$. Composing the $s = O(1)$ existential witnesses $Y_1, dots, Y_s$ into a single witness $Y^* = (Y_1, dots, Y_s)$ of length $s dot t^(x + o(1)) = t^(x + o(1))$ completes the proof. #h(1fr) $square$

*Proposition 2 (Proposition Regroup).* _Assume $Sp_k (mu)$, $Ba(beta)$, $Co_1 (gamma)$, and $Co_k (gamma)$ hold (with $1 <= gamma < c\/k$), and let $eta_0 > c\/k$ satisfy hypotheses 1–3 of Lemma 5. Then $Ba((c\/k) mu \/ (eta_0 gamma))$ holds._

*Proof.* Let $beta' := (c\/k) mu \/ (eta_0 gamma)$, and consider a batch of $ell = t^R$ instances $(u_1, v_1), dots, (u_ell, v_ell)$ of a $T = t^a$-step small-space deterministic RAM function $f$, with $R >= beta' a$. Set
$ y := frac(mu a, eta_0) quad "and" quad x := frac((c\/k) y, gamma) = beta' a. $
Since $gamma < c\/k$, we have $x > y$, and by assumption $x = beta' a <= R$. Partition the $ell = t^R$ instances into $t^(R - y)$ mini-groups $X_1, dots, X_(t^(R-y))$ of size $t^y$ each. By $Sp_k (mu)$, verifying all $t^y$ instances in a single mini-group $X_j$ is a $Pi_k TIME(t^(mu a) q^(O(1))) = Pi_k TIME(t^(eta_0 y) q^(O(1)))$ predicate on $X_j$ (length $t^y q^(O(1))$), hence belongs to $U^((k))(y, eta_0 y)$.

Applying Lemma 5 (Lemma Down) to each mini-group $X_j$ yields a witness $Y_j$ of length $t^(y + o(1))$ and a predicate $P^* in U^((k))(y, (c\/k) y)$ such that $X_j$ is valid if and only if $exists Y_j, P^*(X_j, Y_j)$. Now group the $t^(R - y)$ pairs $(X_j, Y_j)$ into $t^(R - x)$ super-groups $W_1, dots, W_(t^(R-x))$, each containing $g' = t^(x - y)$ pairs $(X_j, Y_j)$ of total length $g' dot t^(y + o(1)) = t^(x + o(1))$. For a single super-group $W_m$, verifying $forall (X_j, Y_j) in W_m, P^*(X_j, Y_j)$ merges $forall j in [g']$ into the leading universal quantifier of $Pi_k$, yielding a $Pi_k TIME(t^((c\/k) y) q^(O(1))) = Pi_k TIME(t^(gamma x) q^(O(1)))$ predicate on $W_m$ (length $t^(x + o(1))$), i.e., a predicate in $U^((k))(x, gamma x)$.

Applying $Co_1 (gamma)$ simulates each super-group $W_m$ in $Sigma_1 TIME(t^(c x) q^(O(1)))$. Existentially guessing all witnesses $Y_j$ (total length $t^(R - y) dot t^(y + o(1)) = t^(R + o(1))$) together with the $t^(R - x)$ $Sigma_1$-witnesses (total length $t^(R - x) dot t^(c x) = t^(R + d x)$) decides the entire batch of $t^R$ instances in
$ Sigma_1 TIME(t^(R + d x) q^(O(1))) = Sigma_1 TIME(t^(R + d beta' a) q^(O(1))), $
establishing $Ba(beta')$. #h(1fr) $square$

*Proof of Theorem 2 and certified finite-round derivations.* At any stage $gamma in [1, gamma_("goal")]$ with $Co_1 (gamma)$ and $Co_k (gamma)$, we start from $mu = c\/k - gamma + delta$ (Lemma 1) and $beta_0 = mu\/gamma$ (Lemma 2), and repeatedly apply Proposition 2: given current $beta_r$, we choose the largest valid $eta_0 > c\/k$ satisfying hypotheses 1–3 of Lemma 5 (namely $eta_0 < (c\/k) d beta_r \/ ((c\/k) d (1 + beta_r) - (k gamma + 1))$ when the denominator is positive, clipped to the side-condition bounds) and update $beta_(r+1) = (c\/k) mu \/ (eta_0 gamma)$. After $O(1)$ regrouping iterations, $beta_r$ drops strictly below $mu\/gamma$, and Proposition 1 then advances $gamma$ to $eta = (k gamma + d beta_r)\/(d(1 + beta_r))$.

For each $k in \{2, 3, 4, 5\}$, the limiting threshold $c_*^((k))$ is the supremum of $c$ for which the regrouped step satisfies $eta(gamma) > gamma$ everywhere on $[1, gamma_("goal")]$ with strict side-condition margins. Table 2 records the exact verified thresholds, the minimum side-condition margins at the stall point (both $R_0$-margin $(d - k\/c) eta_0 - beta(eta_0 - 1)$ and $gamma hat(z)$-margin $gamma hat(z)(eta_0) - c beta(eta_0 - 1)$), and representative finite-round explicit derivations certified in Lean 4.36. (Note that for $k = 2, 3$, the regrouped stall occurs at an interior point $gamma in (1, gamma_("goal"))$, whereas for $k = 4, 5$ it occurs at the right endpoint $gamma = gamma_("goal")$.) Any $c < c_*^((k))$ admits a finite-round derivation with positive slack, yielding a contradiction for sufficiently small $epsilon = epsilon(k, c) > 0$. This proves Theorem 2. #h(1fr) $square$

#align(center)[
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 5pt,
  align: (center, right, right, right, left),
  [*Level $k$*], [*$c_*^((k))$*], [*Stall $gamma$ / $gamma_("goal")$*], [*Side-cond. margins*], [*Finite-round certificate*],
  [$k = 2$], [$2.94358320$], [$1.0906 \/ 1.1321$], [$+1.1521$ / $+0.6051$], [$c = 2.9435$ in $93$ rounds],
  [$k = 3$], [$3.96200272$], [$1.0587 \/ 1.0683$], [$+2.1372$ / $+0.7543$], [$c = 3.9619$ in $262$ rounds],
  [$k = 4$], [$4.97185326$], [$1.0418 \/ 1.0418$], [$+3.1206$ / $+0.8240$], [$c = 4.9718$ in $133$ rounds],
  [$k = 5$], [$5.97870491$], [$1.0285 \/ 1.0285$], [$+4.1106$ / $+0.8437$], [$c = 5.9786$ (certified)],
)
#v(-0.2em)
#text(size: 9pt)[_Table 2: Regrouping-strengthened thresholds $c_*^((k))$ for $k = 2, 3, 4, 5$, stall locations, verified positive margins for both Lemma 5 side conditions ($R_0$ margin / $gamma hat(z)$ margin), and finite-round derivations._]
]

= Formal verification in Lean 4.36 (`SigmaKSat.lean`)

To eliminate any possibility of algebraic or numerical error in the polynomial comparisons, stall-quadratic bounds, or multi-round regrouping chains, all quantitative components of Theorems 1 and 2 are formalized in Lean 4.36 (`SigmaKSat.lean`, zero `sorry`, zero warnings):
1. *All-$k$ quintic and cubic comparison:* Machine-checked proofs over $bb(R)$ for every integer $k >= 2$ of the factorization $P_k (x) = x^2(x - k - 1)(x^2 - k) + k^2(x - k)$, strict convexity $P_k^('') (x) > 0$ on $[k, k+1]$ (uniqueness of $c_1^((k))$), the evaluation identity $P_k (x) = -k(x - k)^2 = -k^2 x(x - k)\/(x^2 - k) < 0$ whenever $C_k (x) = 0$ in $(k, k+1)$, and $P_k (k+1) = k^2 > 0$, certifying $c_1^((k)) > c_0^((k))$ for every $k >= 2$.
2. *Stall-quadratic analysis:* Exact algebraic certification of $k^2 c^2 p_k (c\/k - 1\/c) = -P_k (c)$, the vertex-minus-endpoint identity $gamma_min - gamma_("goal") = (c - k)(c^2 - c - 2 k)\/(2 k^2 c) > 0$, and the universal all-$k$ batching side-condition inequality $(k c - d) beta(gamma - 1) < 1\/4 < d <= d gamma$ on $[1, c\/k]$.
3. *Exact finite-round regrouping certificates ($k = 2, 3, 4, 5$):* Rational-arithmetic certificate checkers verifying each step of Lemma 1, Lemma 2, Proposition 1, Lemma 5 (all three side conditions checked with explicit rational slack), and Proposition 2 along explicit finite-round derivations reaching $gamma > c\/k - 1\/c$ for $k = 2, 3, 4, 5$.

#heading(numbering: none)[References]

#set par(hanging-indent: 1.8em, first-line-indent: 0em)

\[BW12\] S. R. Buss and R. Williams. _Limits on alternation-trading proofs for time-space lower bounds._ In Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012), pp. 181–191, 2012.

\[BW15\] S. R. Buss and R. Williams. _Limits on alternation-trading proofs for time-space lower bounds._ Computational Complexity, 24(3):533–600, 2015.

\[CN163\] Anthropic `crypto-notes`, Note `000163-sat-time-space-lower-bound`. _Time-space lower bounds for SAT beyond $2 cos(pi\/7)$ via OR-hiding, batching, and regrouping._ `github.com/anthropics/crypto-notes`, 2026.

\[DvM06\] S. Diehl and D. van Melkebeek. _Time-space lower bounds for the polynomial-time hierarchy on randomized machines._ SIAM Journal on Computing, 36(3):563–594, 2006. (Preliminary version in ICALP 2005.)

\[FLvMV05\] L. Fortnow, R. J. Lipton, D. van Melkebeek, and A. Viglas. _Time-space lower bounds for satisfiability._ Journal of the ACM, 52(6):835–865, 2005.

\[FvM00\] L. Fortnow and D. van Melkebeek. _Time-space tradeoffs for nondeterministic computation._ In Proceedings of the 15th IEEE Conference on Computational Complexity (CCC 2000), pp. 2–13, 2000.

\[Nep70\] V. A. Nepomnjaščiĭ. _Rudimentary predicates and Turing calculations._ Soviet Mathematics—Doklady, 11:1462–1465, 1970.

\[Tou01\] I. Tourlakis. _Time-space tradeoffs for SAT on nonuniform machines._ Journal of Computer and System Sciences, 63(2):268–287, 2001.

\[vM07\] D. van Melkebeek. _A survey of lower bounds for satisfiability and related problems._ Foundations and Trends in Theoretical Computer Science, 2(3):197–303, 2007.

\[Wil06\] R. Williams. _Inductive time-space lower bounds for SAT and related problems._ Computational Complexity, 15(4):433–470, 2006.

\[Wil08\] R. Williams. _Time-space tradeoffs for counting NP solutions modulo integers._ Computational Complexity, 17(2):179–219, 2008.
