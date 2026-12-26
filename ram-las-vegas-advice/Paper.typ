#let author = "Daniel Berlin"
#let title = "Las Vegas and Non-Uniform Advice Separations for Nondeterministic Linear-Time Word RAMs"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.0in, y: 0.9in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 2): set text(size: 12pt)

#let RAM = math.upright("RAM")
#let NTIME = $sans("NTIME")_RAM$
#let coNTIME = $sans("coNTIME")_RAM$
#let DTIME = $sans("DTIME")_RAM$
#let ZPTIME = $sans("ZPTIME")$
#let RTIME = $sans("RTIME")$
#let coRTIME = $sans("coRTIME")$
#let BPTIME = $sans("BPTIME")$
#let S2TIME = $Sigma_2 sans("TIME")_RAM$
#let NLIN = math.sans("NLIN")
#let DLIN = math.sans("DLIN")
#let ZPLIN = $sans("ZPLIN")^(upright("bit"))$
#let bit = math.upright("bit")
#let word = math.upright("word")
#let rw = math.upright("rw")
#let lin = math.upright("lin")
#let logop = math.upright("log")
#let logstar = math.op($log^*$)
#let EALIN = $exists^lin forall^logop sans("TIME")_RAM$
#let words = math.upright("words")
#let bits = math.upright("bits")
#let pad = math.op("pad")
#let poly = math.op("poly")

#align(center)[#text(size: 17pt, weight: "bold", hyphenate: false)[Las Vegas and Non-Uniform Advice Separations for \ Nondeterministic Linear-Time Word RAMs]

#author \ 26 December 2026]

*Abstract.* Recent work separating nondeterministic linear time from deterministic linear time on unlimited-memory word RAMs ($NTIME(n) != DTIME(n)$) explicitly restricted attention to deterministic machines and left open extensions to *randomized* word RAMs, while the non-uniform *advice* regime on unlimited-memory word RAMs also remained open. We establish unconditional separations in both regimes for standard unit-cost word RAMs with word width $c (floor(log_2 n) + 1)$ and unrestricted memory. First, we prove that nondeterministic linear time is not contained in Las Vegas randomized time $o(n sqrt(logstar n))$ with bit-randomness (one uniform random bit per `coin` instruction):
$ NTIME(n) subset.not ZPTIME^bit_RAM (o(n sqrt(logstar n))), quad ZPLIN != NLIN, $
and more generally for any Las Vegas word RAM using $O(t \/ logstar t)$ random words per $t$-step run (in worst-case or expected random-word count). As immediate consequences, $EALIN(n) subset.not RTIME^bit_RAM (o(n sqrt(logstar n)))$ (and hence $S2TIME(n) subset.not RTIME^bit_RAM (o(n sqrt(logstar n)))$), and no language that is $NLIN$-hard under linear-time deterministic (or bit-randomized Las Vegas, $O(n)$-output-length) many-one reductions—including Grandjean's reduction of incompletely specified automata—lies in $ZPTIME^bit_RAM (o(n sqrt(logstar n)))$. Second, we establish an iterated-logarithmic-gap alternating separation with sublinear-word non-uniform advice:
$ EALIN(n) subset.not DTIME(o(n logstar n)) \/ o(n words), $
ruling out $o(n log n)$ bits of advice on unlimited-memory word RAMs via direct input-prefix diagonalization (almost everywhere for each fixed machine and admissible advice sequence). Third, combining this alternating separation with a uniform advice-passing reduction equipped with a hard step cutoff—using *zero* uniform recovery of non-uniform advice—we prove
$ NTIME(n) subset.not DTIME(o(n sqrt(logstar n))) \/ O(n / sqrt(logstar n) words), quad NTIME(n) subset.not DTIME(n) \/ o(n words). $
We also delineate the limitations of these proof techniques relative to two-sided error ($BPTIME$), one-sided error ($RTIME$ against $NTIME$), full-word randomness ($ZPTIME^word_RAM$), linear-length advice, and improvements beyond $logstar t$. Finally, we report a partial formalization in Lean 4.36 (`RamLasVegasAdvice.lean`, 16 machine-checked conditional and arithmetic lemmas, standard axioms only) verifying abstract finite-tape Markov/zero-error equivalences, finite-interval Žák diagonalization, an abstract 3-step collapse, and supporting packing/trie/advice inequalities.

= Introduction and main results

Determining whether nondeterminism strictly speeds up linear-time computation is one of the foundational questions in complexity theory. On multitape Turing machines, the celebrated theorem of Paul, Pippenger, Szemerédi, and Trotter \[1\] established $sans("DTIME")(n) subset.neq sans("NTIME")(n)$ by simulating deterministic time $t$ in alternating time $O(t \/ logstar t)$ (building on Hopcroft, Paul, and Valiant \[2\]) and invoking a nondeterministic time hierarchy (Žák \[3\]). On *random-access machines* (word RAMs), however, indirect addressing destroys the locality of Turing-machine tapes and allows arbitrary memory-access graphs, making $DLIN != NLIN$ substantially harder. Following Grandjean's \[4, 5\] systematic study of $NLIN$ on word RAMs and Santhanam's \[6\] Turing-machine refinements, recent work \[7\] lifted the Paul–Pippenger–Szemerédi–Trotter paradigm to *unlimited-memory word RAMs*, establishing a deterministic-to-$Sigma_2$ speedup of factor $logstar t$ and separating $NTIME(n)$ from $DTIME(o(n sqrt(logstar n)))$ via deterministic input-prefix diagonalization.

The analysis in \[7\] explicitly excluded randomized word RAMs (and distinguished Ajtai's non-uniform lower bounds as restricted to limited memory). Whether the separation extends to *randomized* unlimited-memory word RAMs, and whether it survives *non-uniform advice* without memory restrictions, remained open. In this paper we establish three unconditional separations addressing both regimes.

== Statement of main results

Throughout, we work in the standard unit-cost word-RAM model of \[7\] (detailed in Section 2): an input $x = (x_1, dots, x_n)$ consists of $n$ integers with $0 <= x_i < n$; the base word width is $lambda(n) := floor(log_2 n) + 1$; and each fixed machine $M$ has a constant $c >= 2$ such that all registers and memory cells hold $c lambda(n)$-bit integers in $[0, 2^(c lambda(n)))$.

A crucial distinction for randomized word RAMs—absent on binary Turing machines—is the granularity of the randomness primitive. We distinguish:
- *Bit-randomness* ($ZPTIME^bit_RAM$): a `coin` instruction returns a single uniform random bit in ${0,1}$ in $O(1)$ time. A $t$-step run reads at most $t$ random bits, which pack into $r_0 = ceil(t \/ floor(log_2 n)) = O(t \/ log t) << O(t \/ logstar t)$ words.
- *Bounded random-word rate* ($ZPTIME^(rw(r))_RAM$): a `coin` instruction returns a uniform $c lambda(n)$-bit word, and a $t$-step run uses at most $O(r(t))$ random words (either in the worst case or in expectation).
- *Full-word randomness* ($ZPTIME^word_RAM$): a `coin` instruction returns a uniform $c lambda(n)$-bit word at every step, allowing $Theta(t)$ random words in a $t$-step run.

Our first main theorem closes the randomized gap of \[7\] for Las Vegas word RAMs with bit-randomness, and more generally for any random-word rate $O(t \/ logstar t)$.

*Theorem 1 (Las Vegas randomized word-RAM separation).* _For standard unlimited-memory word RAMs,_
$ NTIME(n) subset.not ZPTIME^bit_RAM (o(n sqrt(logstar n))), quad "and in particular" quad ZPLIN != NLIN. $
_More generally, for Las Vegas word RAMs running in expected time $t = o(n sqrt(logstar n))$ and using at most $O(t \/ logstar t)$ random words per $t$-step run (either in the worst case or in expectation),_
$ NTIME(n) subset.not ZPTIME^(rw(O(t \/ logstar t)))_RAM (o(n sqrt(logstar n))). $

Theorem 1's proof method immediately yields two corollaries: a one-sided-error separation for $EALIN(n)$ (and hence $S2TIME(n)$), and a Las Vegas lower bound for every $NLIN$-hard problem.

*Corollary 1.1 (One-sided error separation for $EALIN(n)$ and $S2TIME(n)$).* _For unlimited-memory word RAMs,_
$ EALIN(n) subset.not RTIME^bit_RAM (o(n sqrt(logstar n))), quad "and hence" quad S2TIME(n) subset.not RTIME^bit_RAM (o(n sqrt(logstar n))), $
_and the same holds for $RTIME^(rw(O(t \/ logstar t)))_RAM (o(n sqrt(logstar n)))$._

*Corollary 1.2 (Hardness of $NLIN$-complete problems).* _No language that is $NLIN$-hard under linear-time deterministic (or bit-randomized Las Vegas with $O(n)$ worst-case output length) many-one word-RAM reductions—in particular, Grandjean's \[4\] problem of reduction of incompletely specified automata (see \[7, §8\] for the model bridge)—belongs to $ZPTIME^bit_RAM (o(n sqrt(logstar n)))$._

Our second main theorem separates linear-time alternating word RAMs with linear existential guesses and logarithmic universal bits from deterministic word RAMs running in time $o(n logstar n)$ with $o(n)$ words (i.e., $o(n log n)$ bits) of non-uniform advice.

*Theorem 2 (Iterated-logarithmic-gap alternating separation with sublinear-word advice).* _Let $EALIN(n)$ denote the class of languages decided by alternating word RAMs that existentially guess $O(n)$ words, universally guess $O(log n)$ bits, and deterministically verify in $O(n)$ steps. Then_
$ EALIN(n) subset.not DTIME(o(n logstar n)) \/ o(n words), $
_that is, $EALIN(n)$ is not contained in $DTIME(o(n logstar n))$ even with $o(n log n)$ bits of non-uniform advice. Moreover, the witnessing diagonal language $D in EALIN(n)$ disagrees with every fixed $DTIME(o(n logstar n))$ machine and admissible $o(n)$-word advice sequence at every sufficiently large input length (almost-everywhere hardness)._

Our third main theorem lifts the non-uniform advice separation to $NTIME(n)$ itself.

*Theorem 3 (Non-uniform advice separation for $NTIME(n)$).* _For unlimited-memory word RAMs,_
$ NTIME(n) subset.not DTIME(o(n sqrt(logstar n))) \/ O(n / sqrt(logstar n) words), $
_and at linear time,_
$ NTIME(n) subset.not DTIME(n) \/ o(n words). $

Table 1 summarizes our separations alongside the deterministic baseline of \[7\].

#align(center)[
#set text(size: 8.8pt)
#set par(justify: false)
#table(
  columns: (0.9in, 1.35in, 2.55in, 1.65in),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Result*], [*Hard class*], [*Ruled-out class*], [*Key technique*],
  [Baseline \[7\]], [$NTIME(n)$], [$DTIME(o(n sqrt(logstar n)))$], [Input-prefix diag. + $logstar$ speedup],
  [*Theorem 1*], [$NTIME(n)$], [$ZPTIME^bit_RAM (o(n sqrt(logstar n)))$ \ (up to $O(t \/ logstar t)$ rand. words)], [Markov + zero-error truncation \ + Žák + $logstar$ collapse],
  [*Corollary 1.1*], [$EALIN(n) subset.eq S2TIME(n)$], [$RTIME^bit_RAM (o(n sqrt(logstar n)))$], [One-sided $L_(pad)$ and $overline(W_1)$ in $EALIN$],
  [*Theorem 2*], [$EALIN(n)$], [$DTIME(o(n logstar n)) \/ o(n words)$], [Input-prefix $(M, alpha)$ diag. \ + $logstar$ speedup],
  [*Theorem 3*], [$NTIME(n)$], [$DTIME(o(n sqrt(logstar n))) \/ O(n \/ sqrt(logstar n) words)$ \ and $DTIME(n) \/ o(n words)$], [Thm. 2 at $T(n) = n logstar n$ \ + uniform $W_2$ with cutoff $m_2$],
)
]

== Overview of techniques and precision guarantees

Three technical subtleties govern the rigor of Theorems 1–3, and we address each explicitly:

1. *Zero-error Markov truncation and computable budgets (Theorem 1).* A Las Vegas machine $M_0$ has *expected* running time $F_0(n^2) = o(n^2 sqrt(logstar n))$ (and possibly expected random-word count $R_0(n^2) = o(n^2 \/ sqrt(logstar n))$). Truncating $M_0$ at *explicitly computable* integer budgets $t(n) = 2^(floor(log_2(n^2 floor(sqrt(logstar n)))))$ and $r_w (n) = ceil(n^2 \/ floor(sqrt(logstar n)))$—which eventually satisfy $t(n) > 4 F_0(n^2)$ and $r_w (n) > 4 R_0(n^2)$—yields by Markov's inequality and a union bound that on every YES input, a strictly positive fraction of random tapes halt with output `1` within the budgets, guaranteeing that a finite accepting tape $R$ exists, while zero-error soundness guarantees that *no* tape $R$ ever outputs `1` on a NO input. The same Markov + zero-error check is applied in Step 3 to certify non-membership in the intermediate $NLIN$ language $W_1$ via an accepting `0`-tape $R_1$ within $floor(n^2 \/ K_epsilon)$ steps.
2. *Strict non-circularity of word width $c_2$ and step-cutoff constant $K_epsilon$ (Theorem 1).* In the Žák diagonalization contradiction, the final nondeterministic machine $W_2^((K_epsilon))$ must beat $n^2 \/ (2 C(c_2))$, where $C(c_2) = O(c_2^2)$ is the universal simulator's per-step overhead for word-size constant $c_2$. If $c_2$ depended on $K_epsilon$, the choice $K_epsilon = 4 A_1 C(c_2)$ would be circular. We verify explicitly that $M'_0$, the deterministic verifier $V$, the intermediate language $W_1$, and its Las Vegas decider $M_1$ (word-size constant $c_1$) are all fixed *before* $K_epsilon$ is chosen, so $c_2 = O(c_1)$ and the per-step simulation constant $A_1$ of $W_2^((K_epsilon))$ are strictly independent of $K_epsilon$.
3. *Zero uniform recovery of non-uniform advice (Theorems 2 and 3).* Any proof with advice must never assume that a uniform machine can compute or guess an unverified non-uniform advice string. In Theorem 2, we diagonalize directly against $(M, alpha)$ read from the *input prefix* of $x$ (encoding each $c_M lambda(n)$-bit word of $alpha$ as $2 c_M$ digits in base $2^(floor(log_2 n))$). In Theorem 3, we diagonalize at $T(n) = n logstar n$ (not $n^2$, which would lose the advice budget), pass $alpha_1$ into a completely *uniform* $NLIN$ language $W_2(n, x, z)$ via the prefix of $z$ with a *hard $m_2$-step cutoff* so $W_2$ halts in $O(m_2)$ steps on arbitrary $z$, and supply the combined non-uniform advice $(alpha_1, alpha_2)$ of length $o(n)$ words directly to the final deterministic machine for $D$.

= Word-RAM model, randomness models, and universal simulation

== The word-RAM model

We adopt the unit-cost word-RAM model of \[7, Definition 4.1\] (following Grandjean \[4, 5\]).

*Definition 1 (Word RAM).* For an input length $n >= 1$, define the base bit-width
$ lambda(n) := floor(log_2 n) + 1 quad (n >= 2), quad lambda(1) := 1. $
Observe that $2^(lambda(n) - 1) <= n < 2^(lambda(n))$ for all $n >= 1$, and $lambda(n + 1) <= lambda(n) + 1$ for all $n >= 1$. We write $logstar n$ for the iterated binary logarithm (the smallest integer $k >= 0$ with $log_2^((k)) n <= 1$, so $logstar n >= 1$ for all $n >= 2$). An input of length $n$ is a sequence $x = (x_1, dots, x_n) in {0, 1, dots, n - 1}^n$. Each word RAM $M$ has a fixed integer constant $c = c_M >= 2$ (independent of $n$) determining its *word size* $w_M(n) := c lambda(n)$ bits: every register (a fixed finite set $R_0, dots, R_k$) and every memory cell $A[a]$ for address $a in [0, 2^(c lambda(n)))$ stores an integer in $[0, 2^(c lambda(n)))$. Initially, $A[0] = n$, $A[i] = x_i$ for $1 <= i <= n$, and all other registers and memory cells are $0$; all memory cells (including the initial input segment $A[0..n]$) are writable during execution.

In unit time (one step), $M$ executes a standard word-RAM instruction from \[7, Definition 4.1\]: indirect load/store (`R_i <- A[R_j]`, `A[R_i] <- R_j`), register copy, small constant load, addition and subtraction modulo $2^(c lambda(n))$, integer multiplication modulo $2^(c lambda(n))$, integer division (quotient and remainder, with division by $0$ returning $0$), bitwise Boolean operations (`AND`, `OR`, `XOR`, `NOT` on $c lambda(n)$ bits), bit shifts, comparison and conditional jump, and halt with output `0` or `1`.

- A *deterministic word RAM* decides $L$ in time $T(n)$ ($L in DTIME(T(n))$) if it halts with $L(x)$ within $O(T(n))$ steps on every input $x$ of length $n$.
- A *nondeterministic word RAM* adds a `guess` instruction returning an arbitrary integer in $[0, 2^(c lambda(n)))$; it accepts $x$ iff some sequence of guesses leads to output `1` within the time bound. We write $NTIME(T(n))$ for the resulting class and $NLIN := NTIME(n)$.
- An *alternating word RAM* in $EALIN(n)$ runs in $O(n)$ steps by first making an existential phase of $O(n)$ `guess` instructions, then a universal phase of $O(log n)$ binary guesses (equivalently $O(1)$ words of $O(log n)$ bits), and finally a deterministic verification phase.
- A *non-uniform advice* class $DTIME(T(n)) \/ a(n) words$ equips a deterministic word RAM $M$ (with word-size constant $c_M$) with a sequence of advice arrays $alpha_n = (alpha_(n, 1), dots, alpha_(n, a(n)))$ depending only on $n$, where each $alpha_(n, j) in [0, 2^(c_M lambda(n)))$ is a $c_M lambda(n)$-bit word preloaded into a dedicated read-only advice array (or memory segment). Thus $a(n)$ words correspond to $Theta(a(n) log n)$ bits of advice.

== Las Vegas and one-sided-error randomness models

A *randomized word RAM* adds a `coin` instruction and may halt with output `0`, `1`, or `?` (for Las Vegas machines). We explicitly separate three randomness models:
1. *Bit-randomness* ($ZPTIME^bit_RAM$, $RTIME^bit_RAM$): each `coin` instruction returns an independent uniform bit in ${0, 1}$ in $1$ step. On any $t$-step run, at most $t$ random bits are drawn; these pack into
   $ r_0(n, t) := ceil(t / floor(log_2 n)) = O(t / log n) $
   integers in ${0, dots, 2^(floor(log_2 n)) - 1} subset.eq {0, dots, n - 1}$.
2. *Bounded random-word rate* ($ZPTIME^(rw(r))_RAM$, $RTIME^(rw(r))_RAM$): each `coin` instruction returns an independent uniform $c lambda(n)$-bit word in $[0, 2^(c lambda(n)))$, and the number of `coin` instructions executed on any input of length $n$ is at most $O(r(T(n)))$ (either worst-case or in expectation).
3. *Full-word randomness* ($ZPTIME^word_RAM$): each `coin` instruction returns an independent uniform $c lambda(n)$-bit word with no restriction beyond the running time $t$, allowing $Theta(t)$ random words per $t$-step run.

A randomized word RAM $M$ is *Las Vegas* (zero-error) for $L$ in expected time $F(n)$ if on every input $x$ of length $n$: (i) $M(x, rho)$ *never* outputs $1 - L(x)$ for any random tape $rho$ (zero-error soundness); (ii) $Pr_rho [M(x, rho) = L(x)] >= 1\/2$ (note that abstentions `?` are permitted with probability $<= 1\/2$); and (iii) the expected running time $EE_rho [T_M (x, rho)] <= F(n)$. (We define $ZPLIN := ZPTIME^bit_RAM (n)$.) A machine is *one-sided error* ($RTIME$) in expected (or worst-case) time $F(n)$ if it never outputs `1` when $x in.not L$, outputs `1` with probability $>= 1\/2$ when $x in L$, and has $EE_rho [T_M (x, rho)] <= F(n)$.

*Lemma 1 (Markov + union-bound truncation with zero-error soundness).* _Let $M$ be a Las Vegas word RAM deciding $L$ in expected time $F(n)$ and expected random-word usage $R(n)$. For any integer budgets $t > 4 F(n)$ and $r > 4 R(n)$, let $M_("trunc")(x, rho)$ simulate $M(x, rho)$ for at most $t$ steps and at most $r$ random words, outputting `?` if either budget is exceeded. Then on every input $x$ of length $n$:_
1. _$M_("trunc")(x, rho)$ halts in $<= t$ steps using $<= r$ random words on every tape $rho$, and never outputs $1 - L(x)$;_
2. _$Pr_rho [M_("trunc")(x, rho) = L(x)] > 0$; in particular, there exists a finite tape $rho$ of at most $r$ words such that $M_("trunc")(x, rho) = L(x)$ within $t$ steps._

_Hence, for every input $x$ of length $n$:_
$ x in L <==> exists rho "of" <= r "words": M_("trunc")(x, rho) = 1 "in" <= t "steps", $
$ x in.not L <==> exists rho "of" <= r "words": M_("trunc")(x, rho) = 0 "in" <= t "steps". $
_In the bit-randomness model, packing the deterministic cutoff of $t > 2 F(n)$ random bits into $r_0 = ceil(t \/ floor(log_2 n))$ base-$2^(floor(log_2 n))$ digits requires no separate random-word Markov bound and yields the same positive-probability conclusion. Moreover, for a one-sided error ($RTIME$) machine with expected time $F(n)$ and expected random-word count $R(n)$, the first equivalence holds identically for all $t > 4 F(n)$ and $r > 4 R(n)$ (and $t > 2 F(n)$ for bit-randomness)._

*Proof.* Let $T_x (rho)$ and $W_x (rho)$ be the running time and random-word count of $M$ on $(x, rho)$. By Markov's inequality, $t > 4 F(n)$ implies $Pr[T_x > t] < 1\/4$ (trivially $0 < 1\/4$ if $F(n) = 0$, since $t >= 1$), and $r > 4 R(n)$ implies $Pr[W_x > r] < 1\/4$. By hypothesis, $Pr[M(x, rho) != L(x)] <= 1\/2$ (allowing abstentions `?`). By a union bound,
$ Pr[M(x, rho) = L(x) "and" T_x <= t "and" W_x <= r] >= 1 - Pr[M(x, rho) != L(x)] - Pr[T_x > t] - Pr[W_x > r] > 1 - 1 / 2 - 1 / 4 - 1 / 4 = 0. $
Whenever all three events hold, $M_("trunc")(x, rho) = M(x, rho) = L(x)$ within $t$ steps and $r$ random words. Conversely, zero-error soundness of $M$ ensures that no tape $rho$ ever causes $M_("trunc")(x, rho)$ to output $1 - L(x)$. Thus both equivalences hold. In the bit-randomness case, $t$ steps draw at most $t$ bits deterministically, so $t > 2 F(n)$ gives $Pr[T_x > t] < 1\/2$ and $Pr[M(x, rho) = L(x) "and" T_x <= t] > 1 - 1\/2 - 1\/2 = 0$. The $RTIME$ case uses the same union bound on YES inputs ($Pr[M(x, rho) != 1] <= 1\/2$) and zero false positives on NO inputs. #h(1fr) $square$

== Universal word-RAM simulation and adapted Žák diagonalization

A key requirement of our proofs is a universal word RAM whose per-step simulation overhead depends *only* on the simulated machine's word-size constant $c$, and *not* on the description length $|M|$ or any external cutoff constant $K_epsilon$.

*Lemma 2 (Universal word RAMs $U_("nd")$ and $U_("det")$ \[7, Lemma 7.1\]).* _There exist a fixed nondeterministic universal word RAM $U_("nd")$ and a fixed deterministic universal word RAM $U_("det")$, each with fixed word-size constant $c_U = 6$ (i.e., word width $6 lambda(n)$ bits on inputs of length $n$), an absolute constant $C_0 >= 1$, and an effectively computable function $C(c) = O(c^2)$ with $C(c) >= c$ depending *only* on $c$, such that for every word RAM $M$ with word-size constant $c >= 2$ and every input length $n$ satisfying the machine-size guards $n >= max(|M|, 4 c, 4)$ (for simulating $M$ on an input of length $n$, or on an input of length $n + 1$ while running on an input of length $n$):_
1. _*Host-step clocking.* Given a host-step budget $S <= n^2$, $U_("nd")$ (resp. $U_("det")$) clocks the entire interpreter—including parsing $M$, building its dispatch table, initializing memory, and simulating instructions—within at most $S$ host steps, and completes $T$ simulated steps of $M$ whenever $S >= C(c) dot T + C_0 (|M| + n)$;_
2. _*Digit representation.* Every $c lambda(n)$-bit word of $M$ (resp. $c lambda(n+1)$-bit word when simulating length $n + 1$) is represented as exactly $c$ digits in base $B = 2^(lambda(n))$ (resp. $B' = 2^(lambda(n+1)) <= 4 n$). Products and two-digit-by-one-digit quotients of base-$B'$ digits fit strictly inside $2 lambda(n+1) <= 4 lambda(n) < 6 lambda(n)$ bits, so all arithmetic (including modular subtraction, multiplication, and integer division), bitwise, and shift operations take $O(c^2)$ host steps;_
3. _*Lazy trie storage.* Memory accesses of $M$ over $[0, 2^(c lambda(n)))$ (resp. $[0, 2^(c lambda(n+1)))$) are simulated by a lazily allocated depth-$c$ trie with branching factor $B <= 2 n$ (resp. $B' <= 4 n$). Each newly accessed address creates at most $c$ trie nodes, so in $T$ simulated steps at most $c T$ trie nodes are created, occupying at most $4 c T n$ cells of $U$'s memory. In particular, for any $T <= n^2$ (with $n >= 4 c$) this uses at most $4 c n^3 <= n^4 < 2^(4 lambda(n)) < 2^(6 lambda(n))$ cells; and at the hierarchy cutoff $T <= (n+1)^2 \/ (2 C(c))$ (since $C(c) >= c$), at most $c T <= (n+1)^2 \/ 2 <= n^2$ nodes occupy at most $4 n^3 < 2^(5 lambda(n)) < 2^(6 lambda(n))$ cells._

*Proof sketch.* Represent each register of $M$ as an array of $c$ digits in base $B' = 2^(lambda(n+1))$ (or $B = 2^(lambda(n))$ when simulating length $n$). Because $n >= 4$ implies $lambda(n) >= 3$ and $lambda(n+1) <= lambda(n) + 1$, every two-digit intermediate value satisfies $(B')^2 = 2^(2 lambda(n+1)) <= 2^(2 lambda(n) + 2) < 2^(4 lambda(n)) < 2^(6 lambda(n))$, so addition, modular subtraction, bitwise operations, shifts, and comparisons take $O(c)$ host steps, while schoolbook multiplication and Knuth's multi-precision division take $O(c^2)$ host steps using the host's unit-cost multiplication and division instructions. Indirect memory is maintained as a lazily allocated $B'$-ary trie of depth $c$: since host memory begins zeroed, allocating a fresh node bumps an allocation pointer by $B'$ in $O(1)$ time, and each load/store traverses $c$ levels in $O(c)$ steps, creating at most $c$ new nodes per step. Recording written cells on an undo log also enables resetting the simulated memory to its initial state between repeated runs in $O(c T)$ steps. Loading $M$'s instruction-dispatch table into an array indexed by program counter takes $O(|M|)$ preprocessing steps, and copying the initial input takes $O(n)$ steps, so each simulated step incurs overhead $C(c) = O(c^2)$ (with $C(c) >= c$) strictly independent of $|M|$. #h(1fr) $square$

Using Lemma 2, we obtain the adapted Žák \[3\] delayed-diagonalization hierarchy for tally languages on unlimited-memory word RAMs.

*Proposition 3 (Adapted Žák delayed diagonalization on word RAMs \[3, 7\]).* _There exists a tally language $L subset.eq {0}^*$ such that $L in NTIME(n^2)$ and, for every nondeterministic word RAM $M$ with word-size constant $c >= 2$, $M$ does not decide $L$ in time $<= n^2 \/ (2 C(c))$ for all sufficiently large $n$ (where $C(c) = O(c^2)$ with $C(c) >= c$ is the universal-simulation constant of Lemma 2)._

*Proof.* Fix a length-ordered repeated enumeration $M_1, M_2, dots$ of all nondeterministic word RAMs via a standard pairing $i = chevron.l d, k chevron.r$ where $d$ is a binary encoding of a machine $M$ with its word-size constant $c_M$ encoded in *unary* (defaulting to a trivial always-rejecting machine with $c_i = 2$ if $d$ is malformed) and $k >= 0$ is a repetition counter. Then every machine appears infinitely often, $c_i <= |M_i| = O(log i)$, and decoding $M_i$ from $i$ takes $O(log i)$ deterministic steps. Let $T_i (n) := floor(n^2 \/ (2 C(c_i)))$, and define disjoint intervals $[n_i, N_i]$ inductively by
$ n_1 := 2, quad N_i := 2^(n_i^4), quad n_(i+1) := N_i + 1. $
Define the nondeterministic word RAM $M_L$ (with word-size constant $c_U = 6$) on input $0^n$ as follows:
1. *Overflow-free interval lookup.* Deterministically find the unique index $i$ with $n in [n_i, N_i]$ and determine whether $n < N_i$ or $n = N_i$ without ever overflowing $6 lambda(n)$ bits: initialize $i <- 1$ and $a <- 2$. In each iteration, check whether $a < n$ and $a^4 <= lambda(n) - 1$ (evaluating $a^4$ with a guard $a <= lambda(n)$ so $a^4$ never overflows). If $a^4 > lambda(n) - 1$, then $N_i = 2^(a^4) >= 2^(lambda(n)) > n$, so stop in Case $n < N_i$ without computing $2^(a^4)$. Otherwise $a^4 <= lambda(n) - 1$, so $N_i = 2^(a^4) <= 2^(lambda(n) - 1) <= n$ fits in a single $lambda(n)$-bit word: compute $N_i$ by a bit shift `1 << a^4`. If $n = N_i$ (equivalently $a^4 = lambda(n) - 1$ and $n$ is a power of two), stop in Case $n = N_i$; otherwise set $a <- N_i + 1$, $i <- i + 1$, and continue. Because $n_i$ grows as a tower of exponentials, this runs for $i = O(logstar n)$ iterations in $O(logstar n)$ deterministic steps, and decoding $M_i$ takes $O(log i) = O(log logstar n)$ steps.
2. *Case $n_i <= n < N_i$:* Check the Lemma 2 machine-size guards $n >= max(|M_i|, 4 c_i, 4)$ and $C(c_i) T_i (n+1) + C_0(|M_i| + n) <= n^2$; if either fails (which happens only for finitely many small $i$, since $c_i <= |M_i| = O(log i)$ while $n >= n_i$ grows as a tower of exponentials), reject (`0`). Otherwise, simulate $M_i (0^(n+1))$ using $U_("nd")$ with host-step budget $n^2$ for $T_i (n+1)$ simulated steps, and accept iff $M_i (0^(n+1))$ accepts within $T_i (n+1)$ steps. Since
   $ C(c_i) dot T_i (n+1) + C_0 (|M_i| + n) <= 1 / 2 (n + 1)^2 + C_0 (|M_i| + n) <= n^2 $
   for all sufficiently large $i$, $U_("nd")$ completes all $T_i (n+1)$ simulated steps within $n^2$ host steps.
3. *Case $n = N_i$:* Check $n_i >= max(|M_i|, 4 c_i, 4)$ (otherwise reject). Deterministically enumerate *all* possible guess transcripts of $M_i (0^(n_i))$ running for $T_i (n_i)$ steps, simulate each via $U_("det")$ (resetting modified trie cells via an undo log in $O(c_i T_i (n_i))$ steps between transcripts) under an overall $N_i^2$ host-step cutoff, and accept iff the enumeration completes and *no* guess transcript causes $M_i (0^(n_i))$ to accept within $T_i (n_i)$ steps.

   Let us verify the bit-length and running time at $n = N_i$. In $T_i (n_i)$ steps, $M_i (0^(n_i))$ makes at most $T_i (n_i)$ guesses, each of $c_i lambda(n_i)$ bits. Thus the total bit-length of a guess transcript is
   $ B_i := c_i lambda(n_i) T_i (n_i) <= c_i lambda(n_i) dot n_i^2 / (2 C(c_i)) <= 1 / 2 n_i^2 lambda(n_i) <= 1 / 2 n_i^3 < n_i^4 < lambda(N_i), $
   using $C(c_i) >= c_i$ and $lambda(n_i) = floor(log_2 n_i) + 1 <= n_i$ for all $n_i >= 2$. Consequently, the *entire* guess transcript fits inside a single register of $M_L$ at input length $N_i$. Enumerating all $2^(B_i) <= 2^(n_i^3 \/ 2)$ transcripts and simulating + resetting each in $O(C(c_i) n_i^2 + |M_i|)$ steps takes total deterministic time
   $ O((C(c_i) n_i^2 + |M_i|) dot 2^(n_i^3 \/ 2)) << 2^(n_i^4) = N_i < N_i^2 $
   for all sufficiently large $i$.

Hence $L := L(M_L) in NTIME(n^2)$. Finally, suppose for contradiction that some nondeterministic word RAM $M$ with word-size constant $c$ decides $L$ in time $<= n^2 \/ (2 C(c))$ for all sufficiently large $n$. Pick a sufficiently large index $i$ with $M_i = M$ so that $M$ is correct on $[n_i, N_i]$ and all guards and time bounds above hold. Then
$ 0^(n_i) in L <==> M_i (0^(n_i + 1)) = 1 <==> 0^(n_i + 1) in L <==> dots <==> 0^(N_i) in L <==> M_i (0^(n_i)) = 0 <==> 0^(n_i) in.not L, $
a contradiction. #h(1fr) $square$

== Deterministic-to-$Sigma_2$ speedup on unlimited-memory word RAMs

We invoke the deterministic-to-$Sigma_2$ simulation theorem of \[7, Theorem 1.3\], which lifts the Paul–Pippenger–Szemerédi–Trotter \[1\] speedup to unlimited-memory word RAMs.

*Fact 4 (Word-RAM deterministic-to-$exists forall$ speedup \[7, Theorem 1.3\]).* _Let $V$ be any fixed deterministic word RAM with word-size constant $c_V$. There exists a fixed deterministic verifier word RAM $V_(Sigma_2)$ and a constant $K_V >= 1$ such that for every input $u$ of length $m >= 2$ and every power-of-two time bound $t'$ satisfying $m <= t' <= m^2$,_
$ V(u) = 1 "in" <= t' "steps" <==> exists y in [0, 2^(c_V lambda(m)))^(m_1) forall z in {0, 1}^(K_V ceil(log_2 t')): V_(Sigma_2)(u, t', y, z) = 1, $
_where $m_1 = ceil(K_V t' \/ logstar t')$, each entry of $y$ is a verifier-width ($c_V lambda(m)$-bit) word, and $V_(Sigma_2)(u, t', y, z)$ runs in deterministic time $O(t' \/ logstar t')$ on valid arguments. In particular, for every efficiently clockable bound $T(n)$ (computable to a power-of-two upper bound in $O(T(n) \/ logstar T(n))$ steps) satisfying $n <= T(n) <= n^2$,_
$ DTIME(T(n)) subset.eq exists^(O(T(n) \/ logstar T(n))) forall^(O(log T(n))) sans("TIME")_RAM (O(T(n) \/ logstar T(n))), $
_and hence $DTIME(O(n logstar n)) subset.eq EALIN(n)$._

Note two encoding details for passing $(t', y, z)$ as word-RAM inputs. First, $t' <= m^2$ is encoded as $3$ digits in base $B_m := 2^(floor(log_2 m))$ (each digit $< B_m <= m$), since $B_m^3 >= (m \/ 2)^3 >= m^2 >= t'$ for all $m >= 8$. Second, because $2 floor(log_2 m) >= floor(log_2 m) + 1 = lambda(m)$ for all $m >= 2$, we have $B_m^(2 c_V) >= 2^(c_V lambda(m))$, so each $c_V lambda(m)$-bit certificate word of $y$ is uniquely recoded as $2 c_V$ base-$B_m$ digits (each $< m$), giving an input-alphabet witness $tilde(y) in {0, dots, B_m - 1}^(2 c_V m_1)$ at only a constant factor $2 c_V$ increase in length; when decoded back, each word is masked to $c_V lambda(m)$ bits, and $z$ is masked to its low $K_V ceil(log_2 t')$ bits.

= Proof of Theorem 1 (Las Vegas word-RAM separation)

We now prove Theorem 1 in full detail, handling both bit-randomness and the general bounded random-word rate $O(t \/ logstar t)$ simultaneously, and tracking every constant and dependency explicitly.

*Proof of Theorem 1.* Assume for contradiction that
$ NTIME(n) subset.eq ZPTIME^(rw(O(t \/ logstar t)))_RAM (o(n sqrt(logstar n))). $
(For bit-randomness, a $t$-step run reads at most $t$ bits, which pack into $O(t \/ log t) = o(t \/ logstar t)$ words, so the hypothesis for bit-randomness is a special case.)

*Step 0 (Hard tally language).* Let $L subset.eq {0}^*$ be the tally language of Proposition 3: $L in NTIME(n^2)$, and no nondeterministic word RAM with word-size constant $c$ decides $L$ in time $<= n^2 \/ (2 C(c))$ for all sufficiently large $n$.

*Step 1 (Padding and first Markov + zero-error truncation).* Define the padded tally language
$ L_(pad) := {0^(n^2) : 0^n in L}. $
Clearly $L_(pad) in NTIME(n)$: on input $0^m$, check whether $m = n^2$ for an integer $n$ in $O(m)$ deterministic steps (e.g., via binary search for $floor(sqrt(m))$), and if so run the $O(n^2) = O(m)$-time nondeterministic machine for $L$ on $0^n$ (noting $lambda(n^2) >= lambda(n)$).

By our contradiction hypothesis, $L_(pad)$ is decided by a fixed Las Vegas word RAM $M_0$ (with fixed word-size constant $c_0$) running in expected time $F_0(m) = o(m sqrt(logstar m))$ and expected random-word count $R_0(m) = O(F_0(m) \/ logstar m)$ (for bit-randomness, $M_0$ draws at most $1$ bit per step). On input $0^(n^2)$ ($m = n^2$), we have $F_0(n^2) = o(n^2 sqrt(logstar n))$ and $R_0(n^2) = O(F_0(n^2) \/ logstar n)$.

Let $g := logstar n >= 1$ (for $n >= 2$) and $s(n) := floor(sqrt(g)) >= 1$, both computable in $O(logstar n)$ steps by integer arithmetic. Set the explicitly computable power-of-two time cutoff
$ t(n) := 2^(floor(log_2 (n^2 dot s(n)))) = Theta(n^2 sqrt(logstar n)). $
Because $F_0(n^2) = o(n^2 sqrt(logstar n))$, for all sufficiently large $n$ we have $t(n) > 4 F_0(n^2)$ (and in the bit-randomness case, $t(n) > 2 F_0(n^2)$ already suffices). Set the explicitly computable random-tape encoding length $r_0(n)$ (in entries $< n$):
- *Bit-randomness:* pack the at most $t(n)$ random bits into $r_0(n) := ceil(t(n) \/ floor(log_2 n)) = Theta(n^2 sqrt(g) \/ log n)$ entries, each in ${0, dots, 2^(floor(log_2 n)) - 1} subset.eq {0, dots, n - 1}$.
- *General $O(t \/ logstar t)$ random words:* set the computable random-word budget
  $ r_w (n) := ceil(n^2 / s(n)) = Theta(n^2 / sqrt(g)). $
  Because $R_0(n^2) = O(F_0(n^2) \/ logstar n) = o(n^2 \/ sqrt(g))$, for all sufficiently large $n$ we have $r_w (n) > 4 R_0(n^2)$. Each $c_0 lambda(n^2)$-bit random word of $M_0$ (noting $lambda(n^2) <= 2 lambda(n) <= 4 floor(log_2 n)$ for $n >= 4$) is encoded as $4 c_0$ digits in base $2^(floor(log_2 n))$, giving $r_0(n) := 4 c_0 r_w (n) = Theta(n^2 \/ sqrt(g))$ entries, each $< n$.

In both cases, $r_0(n)$ is computable in $O(log n)$ deterministic steps by integer arithmetic and satisfies $r_0(n) = O(t(n) \/ logstar t(n))$. Applying Lemma 1 to $M_0$ on input $0^(n^2)$ with budgets $t(n)$ and $r_w (n)$ (or $t(n)$ bits), define the deterministic truncated predicate $M'_0(0^(n^2), R)$ to output `1` iff $M_0(0^(n^2), R)$ halts with output `1` within $t(n)$ steps and $r_w (n)$ random words, and to output `0` otherwise (including on output `0`, abstention `?`, or timeout). Then for all sufficiently large $n$:
- If $0^n in L$, then $Pr_R [M'_0(0^(n^2), R) = 1] > 0$, so *there exists* a finite tape $R in {0, dots, n - 1}^(r_0(n))$ with $M'_0(0^(n^2), R) = 1$.
- If $0^n in.not L$, then by zero-error soundness of $M_0$, *no* tape $R$ ever causes $M_0(0^(n^2), R)$ to output `1`, so $M'_0(0^(n^2), R) = 0$ for all $R$.

Now define the fixed deterministic word RAM $V(n, R)$ (with word-size constant $c_V := 2 c_0 + 2$) on input $u = (n, R)$ of length $n'' := 1 + r_0(n)$ (every entry is $<= n < n''$ for $n >= 4$). To preserve $M_0$'s writable input memory without materializing $0^(n^2)$, $V$ allocates a separate zero-filled simulated memory bank at host addresses $[2^(c_0 lambda(n^2)), 2^(c_0 lambda(n^2) + 1))$: because $n'' >= n$ implies $lambda(n^2) <= 2 lambda(n) <= 2 lambda(n'')$, we have $c_0 lambda(n^2) + 1 <= (2 c_0 + 1) lambda(n'') < c_V lambda(n'')$, and the bank is strictly disjoint from $V$'s own input segment $[0, n'']$ and workspace. Before starting the simulation, $V$ writes $n^2$ into simulated cell $0$ (host address $2^(c_0 lambda(n^2))$) in $O(1)$ time; every subsequent simulated load or store at address $a in [0, 2^(c_0 lambda(n^2)))$ accesses host address $2^(c_0 lambda(n^2)) + a$ in $O(1)$ time. On each `coin` instruction, $V$ unpacks the next random bit or $4 c_0$-digit word from $R$ on demand and masks it to the exact simulated width ($1$ bit or $c_0 lambda(n^2)$ bits). Thus $V$ runs in deterministic time at most $A_0 dot t(n)$ for a constant $A_0 >= 1$ depending *only* on $M_0$. Set
$ t'(n) := 2^(ceil(log_2 (A_0 t(n)))) = Theta(n^2 sqrt(g)). $
Let us verify $n'' <= t'(n) <= (n'')^2$: in both randomness models, $n'' = O(n^2 \/ sqrt(g)) = o(t'(n))$ (for bit-randomness, $n'' = Theta(n^2 sqrt(g) \/ log n) = o(t'(n))$), while $t'(n) \/ (n'')^2 = O(g^(3\/2) \/ n^2) = o(1)$ (and $O((log n)^2 \/ (n^2 sqrt(g))) = o(1)$ for bit-randomness). Hence $n'' <= t'(n) <= (n'')^2$ holds unconditionally for all sufficiently large $n$. Crucially, $M'_0$ and $V$ depend *only* on $M_0$.

*Step 2 (Applying Fact 4 and defining the total uniform $NLIN$ language $W_1$).* Apply Fact 4 to the fixed deterministic word RAM $V$ on input $u = (n, R)$ of length $n''$ with power-of-two time bound $t' = t'(n)$ (satisfying $n'' <= t' <= (n'')^2$). We obtain a fixed deterministic verifier $V_(Sigma_2)$ and constant $K_V >= 1$ such that
$ V(n, R) = 1 "in" <= t'(n) "steps" <==> exists y in [0, 2^(c_V lambda(n'')))^(m_1) forall z in {0, 1}^(K_V ceil(log_2 t'(n))): V_(Sigma_2)(n, R, t'(n), y, z) = 1, $
where
$ m_1 := ceil((K_V t'(n)) / (logstar t'(n))) = Theta((n^2 sqrt(g)) / g) = Theta(n^2 / sqrt(g)). $
As in Fact 4, each $c_V lambda(n'')$-bit word of $y$ is recoded as $2 c_V$ digits in base $B_(n'') := 2^(floor(log_2 n''))$, yielding an encoded witness $tilde(y) in {0, dots, B_(n'') - 1}^(2 c_V m_1)$ of length $2 c_V m_1 = Theta(n^2 \/ sqrt(g))$.

We now define the total uniform language $W_1$ on *arbitrary* inputs $w$ of length $n_1$ by the following nondeterministic word RAM:
1. Reject if $n_1 < 5$. Parse the *five* header entries $(n, r_0, t'_1, t'_2, t'_3) := (w_1, dots, w_5)$.
2. Validate all structural and range equations: verify $n >= 2$, $n'' := 1 + r_0 < n_1$, and $t'_1, t'_2, t'_3 < B_(n'')$; reconstruct $t'$ in base $B_(n'')$ and verify that $t'$ is a power of two satisfying $n'' <= t' <= (n'')^2$; compute $m_1 := ceil(K_V t' \/ logstar t')$ and verify $n_1 = 5 + r_0 + 2 c_V m_1$; verify that the next $r_0$ entries $R$ are all $< n$ and the remaining $2 c_V m_1$ entries $tilde(y)$ are all $< B_(n'')$. If any check fails, reject (`0`).
3. Decode $tilde(y)$ into $m_1$ verifier-width words $y in [0, 2^(c_V lambda(n'')))^(m_1)$ (masking each word to $c_V lambda(n'')$ bits).
4. Nondeterministically guess $z in {0, 1}^(K_V ceil(log_2 t'))$ (masking the guessed word(s) to the exact bit-length $K_V ceil(log_2 t')$).
5. Simulate $V_(Sigma_2)((n, R), t', y, z)$ with a hard linear host-step cutoff $C_V n_1$ (where $C_V$ covers $V_(Sigma_2)$'s $O(t' \/ logstar t') = O(m_1) = O(n_1)$ runtime on valid arguments), and accept iff $V_(Sigma_2)$ halts with output `0` within $C_V n_1$ steps.

Because of the structural validation and hard $C_V n_1$ cutoff, $W_1$ is total and unconditionally in $NTIME(n_1) = NLIN$ on *every* input string $w$. On valid tuples of length $n_1 = 5 + r_0(n) + 2 c_V m_1 = Theta(n^2 \/ sqrt(g))$, for all sufficiently large $n$:
$ 0^n in L <==> exists (R, tilde(y)): (n, r_0(n), t'_1, t'_2, t'_3, R, tilde(y)) in.not W_1. $
Observe that $W_1$ depends *only* on $M_0$ and Fact 4.

*Step 3 (Second application of the $ZPTIME$ hypothesis to $W_1$).* Since $W_1 in NTIME(n_1)$, our contradiction hypothesis yields a fixed Las Vegas word RAM $M_1$ (with fixed word-size constant $c_1$, completely independent of any future cutoff constant $K_epsilon$) deciding $W_1$ in expected time
$ F_1(n_1) = o(n_1 sqrt(logstar n_1)) = o(n^2 / sqrt(logstar n) dot sqrt(logstar n)) = o(n^2), $
and expected random-word count $R_1(n_1) = O(F_1(n_1) \/ logstar n_1) = o(n^2 \/ logstar n)$ (for bit-randomness, at most $1$ bit per step).

For *any* fixed constant $K_epsilon >= 1$ (to be chosen in Step 4 independently of $c_1$ and $M_1$), because $F_1(n_1) = o(n^2)$, we have $floor(n^2 \/ K_epsilon) > 4 F_1(n_1)$ and $floor(n^2 \/ K_epsilon) > 4 R_1(n_1)$ for all sufficiently large $n$. By Lemma 1 applied to $M_1$ on input $w = (n, r_0(n), t'_1, t'_2, t'_3, R, tilde(y))$ of length $n_1$ with budgets $floor(n^2 \/ K_epsilon)$:
- If $w in.not W_1$, then $Pr_(R_1) [M_1(w, R_1) = 0 "in" <= floor(n^2 \/ K_epsilon) "steps"] > 0$, so *there exists* a finite random tape $R_1$ making $M_1(w, R_1)$ halt and output `0` within $floor(n^2 \/ K_epsilon)$ steps.
- If $w in W_1$, then by zero-error soundness of $M_1$, *no* random tape $R_1$ ever makes $M_1(w, R_1)$ output `0`.

Therefore, for all sufficiently large $n$:
$ 0^n in L <==> exists (R, tilde(y), R_1): M_1((n, r_0(n), t'_1, t'_2, t'_3, R, tilde(y)), R_1) = 0 "in" <= floor(n^2 / K_epsilon) "steps". $

*Step 4 (Constructing $W_2^((K_epsilon))$ with $c_2, A_1$ strictly independent of $K_epsilon$).* For any power-of-two constant $K_epsilon = 2^k$, define the nondeterministic word RAM $W_2^((K_epsilon))$ on input $0^n$ as follows:
1. Deterministically compute $g = logstar n$, $s(n) = floor(sqrt(g))$, $t(n)$, $r_w (n)$ (if applicable), $r_0(n)$, $n'' = 1 + r_0(n)$, $t'(n)$, $m_1$, $n_1 = 5 + r_0(n) + 2 c_V m_1$, and the $3$-digit base-$B_(n'')$ representation $(t'_1, t'_2, t'_3)$ in $O(log n)$ steps by integer arithmetic.
2. Nondeterministically guess $R in {0, dots, n - 1}^(r_0(n))$ (reducing each guessed entry modulo $n$) and $tilde(y) in {0, dots, B_(n'') - 1}^(2 c_V m_1)$ (masking each guessed entry to $floor(log_2 n'')$ bits), and write $w = (n, r_0(n), t'_1, t'_2, t'_3, R, tilde(y))$ of length $n_1 = Theta(n^2 \/ sqrt(g))$ into memory.
3. Compute the step budget $B := floor(n^2 \/ K_epsilon)$ (by shifting $n^2$ right by $k$ bits).
4. Simulate $M_1$ on input $w$ (in a separate zero-filled simulated memory bank initialized with $w$) for at most $B$ steps, answering each `coin` instruction of $M_1$ with a nondeterministic `guess` instruction *explicitly masked* to $1$ bit (in the bit-randomness model) or $c_1 lambda(n_1)$ bits (in the bounded random-word model), so every simulated transcript is a valid random tape of $M_1$.
5. Accept iff $M_1$ halts and outputs `0` within $B$ steps (rejecting on output `1`, abstention `?`, or timeout). (Handle the finitely many small $n$ via a constant-size lookup table.)

Let us verify the word-size constant $c_2$ and per-step simulation overhead $A_1$ of $W_2^((K_epsilon))$:
- Since $n_1 = Theta(n^2 \/ sqrt(logstar n)) <= n^2$ for all sufficiently large $n$, we have $lambda(n_1) <= 2 lambda(n)$.
- Every $c_1 lambda(n_1)$-bit word of $M_1$ therefore fits inside a single $2 c_1 lambda(n)$-bit word of $W_2^((K_epsilon))$ (and the simulated memory bank fits using $c_2 := max(2 c_1 + 2, 6)$).
- Thus $W_2^((K_epsilon))$ operates with fixed word-size constant $c_2 := max(2 c_1 + 2, 6)$, which depends *only* on $c_1$ and is *strictly independent of $K_epsilon$*!
- Each step of $M_1$ is simulated by $W_2^((K_epsilon))$ in at most $A_1 = O(1)$ steps (a constant depending *only* on $M_1$, and *strictly independent of $K_epsilon$*).
- The total running time of $W_2^((K_epsilon))$ on input $0^n$ is therefore
  $ T_(W_2)(n) <= A_1 dot floor(n^2 / K_epsilon) + O(n_1) = A_1 / K_epsilon n^2 + O(n^2 / sqrt(logstar n)). $

Now choose $K_epsilon$ to be the smallest power of $2$ satisfying $K_epsilon >= 4 A_1 C(c_2)$, where $C(c_2) = O(c_2^2)$ is the universal-simulation constant of Lemma 2. Because neither $c_2$ nor $A_1$ depends on $K_epsilon$, this choice is completely non-circular! For all sufficiently large $n$,
$ T_(W_2)(n) <= A_1 / (4 A_1 C(c_2)) n^2 + o(n^2) = n^2 / (4 C(c_2)) + o(n^2) < n^2 / (2 C(c_2)). $
Thus $W_2^((K_epsilon))$ is a nondeterministic word RAM with word-size constant $c_2$ deciding $L$ in time $< n^2 \/ (2 C(c_2))$ for all sufficiently large $n$, contradicting Proposition 3. #h(1fr) $square$

*Proof of Corollary 1.1.* Assume for contradiction that $EALIN(n) subset.eq RTIME^(rw(O(t \/ logstar t)))_RAM (o(n sqrt(logstar n)))$ (which includes the bit-randomness case). We run the exact proof of Theorem 1 with two observations:
1. In Step 1, $L_(pad) in NTIME(n) subset.eq EALIN(n)$ is decided by a one-sided-error machine $M_0$ (zero false positives) in expected time $F_0(m) = o(m sqrt(logstar m))$ and expected random-word count $R_0(m) = O(F_0(m) \/ logstar m)$. By the $RTIME$ case of Lemma 1, $0^n in L <==> exists R: M'_0(0^(n^2), R) = 1$, giving the same deterministic verifier $V(n, R)$ and Fact 4 characterization.
2. In Step 2, consider the complement language $overline(W_1)$ accepting an input $w$ of length $n_1$ iff $w$ passes the $O(n_1)$ structural checks of $W_1$ and $forall z in {0, 1}^(K_V ceil(log_2 t')): V_(Sigma_2)((n, R), t', y, z) = 1$ within the hard $C_V n_1$ cutoff. Because $overline(W_1)$ uses zero existential guesses, $O(log n_1)$ universal bits, and $O(n_1)$ deterministic verification, we have $overline(W_1) in EALIN(n_1)$. Applying the hypothesis to $overline(W_1)$ yields a one-sided-error machine $M_1$ (zero false positives; in fact $M_1$ needs no randomness-rate restriction, as its coins are guessed on the fly in Step 4) with expected time $F_1(n_1) = o(n^2)$. By the $RTIME$ case of Lemma 1, for all sufficiently large $n$,
   $ w in overline(W_1) <==> exists R_1: M_1(w, R_1) = 1 "in" <= floor(n^2 / K_epsilon) "steps". $
   Step 4 now simulates $M_1$ for $B = floor(n^2 \/ K_epsilon)$ steps and accepts iff $M_1$ halts with output `1`, yielding the same contradiction with Proposition 3. Since $EALIN(n) subset.eq S2TIME(n)$, the separation for $S2TIME(n)$ follows immediately. (Alternatively, for $S2TIME(n)$ alone, one-sided machines $M_+$ for $L in NTIME(n)$ and $M_-$ for $overline(L) in coNTIME(n)$ combine into a Las Vegas machine by repeated rounds with undo-log memory resets taking time linear in executed work per round, contradicting Theorem 1.) #h(1fr) $square$

*Proof of Corollary 1.2.* Let $H$ be $NLIN$-hard under linear-time deterministic (or bit-randomized Las Vegas with $O(n)$ worst-case output length) many-one word-RAM reductions, and suppose $H in ZPTIME^bit_RAM (o(n sqrt(logstar n)))$. Given any $L in NTIME(n)$ and input $x$ of length $n$, run the reduction $f$ on $x$ (in expected time $O(n)$ using bit-randomness, producing an output $f(x)$ of length $m = |f(x)| <= c_f n$ deterministically, and aborting with `?` if $f$ abstains) and then run the Las Vegas decider for $H$ on $f(x)$ (with a fresh simulated memory bank). The composed machine is zero-error, uses only bit-randomness, and has expected running time $O(n) + o(c_f n sqrt(logstar(c_f n))) = o(n sqrt(logstar n))$, contradicting Theorem 1. By Grandjean \[4\] (and the word-RAM model bridge in \[7, §8\]), reduction of incompletely specified automata is $NLIN$-complete under linear-time deterministic word-RAM reductions. #h(1fr) $square$

= Proof of Theorem 2 (Alternating separation with $o(n)$-word advice)

We now prove Theorem 2 directly by diagonalizing against pairs $(M, alpha)$ read straight from the input prefix—with zero uniform recovery of advice—and applying Fact 4.

*Proof of Theorem 2.* Fix a self-delimiting binary-to-integer encoding of every deterministic word RAM $M$ (including its word-size constant $c_M >= 2$) as a sequence of $|M| = O(1)$ entries in ${0, 1}$ (terminated by a delimiter entry `2`). For any input length $n >= 2$, define the base $B_n := 2^(floor(log_2 n)) <= n$. Observe that for every $n >= 2$ we have $floor(log_2 n) >= 1$, hence
$ 2 floor(log_2 n) >= floor(log_2 n) + 1 = lambda(n), $
and therefore
$ B_n^(2 c_M) = 2^(2 c_M floor(log_2 n)) >= 2^(c_M lambda(n)). $
Consequently, every $c_M lambda(n)$-bit advice word $alpha_j in [0, 2^(c_M lambda(n)))$ can be uniquely encoded as $2 c_M$ digits in base $B_n$, each digit strictly less than $B_n <= n$!

Define the diagonal language $D$ on inputs $x = (x_1, dots, x_n) in {0, dots, n - 1}^n$ by the following deterministic word RAM $M_D$ (with word-size constant $c_U = 6$), which clocks the *entire* interpreter—including parsing, setup, and simulation—within a host-step budget $t_U (n) := n logstar n$:
1. Parse the prefix of $x$ as: (i) a self-delimiting encoding of a deterministic word RAM $M$ (with word-size constant $c_M$) of length $|M|$ entries; (ii) an advice-word count $a = x_(|M| + 1) in [0, n)$; and (iii) $2 c_M a$ base-$B_n$ digits representing an advice array $alpha = (alpha_1, dots, alpha_a)$ of $a$ words, each of $c_M lambda(n)$ bits. If the prefix is malformed, $|M| + 1 + 2 c_M a > n$, or the Lemma 2 guard $n >= max(|M|, 4 c_M, 4)$ fails, reject (`0`).
2. Reconstruct $M$ and $alpha$ and run the deterministic universal word RAM $U_("det")$ of Lemma 2 to simulate $M(x, alpha)$, clocking the entire execution (Steps 1–2) in at most $t_U (n) = n logstar n$ host steps.
3. If $U_("det")$ halts within the $t_U (n)$ host-step budget with output $b in {0, 1}$, output $1 - b$; otherwise output `0`.

*Upper bound ($D in EALIN(n)$).* By construction, $M_D$ is a deterministic word RAM running in at most $C_D n logstar n$ steps for an absolute constant $C_D >= 1$. Rounding up to the power-of-two clock $T(n) := 2^(ceil(log_2(C_D n logstar n))) = Theta(n logstar n)$ (computable in $O(log n)$ steps, with $n <= T(n) <= n^2$ for all sufficiently large $n$), Fact 4 immediately gives
$ D in exists^(O(T(n) \/ logstar T(n))) forall^(O(log T(n))) sans("TIME")_RAM (O(T(n) \/ logstar T(n))) = EALIN(n). $

*Lower bound ($D in.not DTIME(o(n logstar n)) \/ o(n words)$, almost everywhere).* Suppose $M$ is any fixed deterministic word RAM (with word-size constant $c_M$) running in time $t_M (n) = o(n logstar n)$ with an advice sequence ${alpha_n}$ of length $a(n) = o(n)$ words. Because $|M| = O(1)$ and $2 c_M a(n) = o(n)$, for *every* sufficiently large $n >= n_0(M, {alpha_n})$ we have $n >= max(|M|, 4 c_M, 4)$,
$ |M| + 1 + 2 c_M a(n) <= n, quad "and" quad C(c_M) dot t_M (n) + C_0 (|M| + n) <= n logstar n = t_U (n), $
where $C(c_M) = O(c_M^2)$ and $C_0$ are the universal-simulation constants of Lemma 2. For any such $n$, let $x^((n)) in {0, dots, n - 1}^n$ be the valid input whose prefix encodes $(M, a(n), alpha_n)$ (using $2 c_M$ base-$B_n$ digits per word of $alpha_n$) padded with zeros to total length $n$. On input $x^((n))$:
- $M_D$ decodes $(M, alpha_n)$ directly from the prefix of $x^((n))$;
- $U_("det")$ completes the simulation of $M(x^((n)), alpha_n)$ within $C(c_M) t_M (n) + C_0 (|M| + n) <= t_U (n)$ host steps;
- Hence $M_D (x^((n))) = 1 - M(x^((n)), alpha_n)$, showing that $M$ with advice $alpha_n$ fails to decide $D$ at *every* sufficiently large input length $n$. #h(1fr) $square$

= Proof of Theorem 3 (Non-uniform advice separation for $NTIME(n)$)

To separate $NTIME(n)$ from $DTIME$ with non-uniform advice, we *cannot* diagonalize on a tally language at $n^2$ (as in Theorem 1), because every tally language is in $DTIME(O(n)) \/ 1 bit$. Instead, we anchor the contradiction in Theorem 2's non-tally diagonal language $D$ at time scale $T(n) = n logstar n$, pass the first advice string $alpha_1$ into a completely *uniform* $NLIN$ language $W_2(n, x, z)$ with a *hard $m_2$-step cutoff*, and supply the combined advice $(alpha_1, alpha_2)$ directly to the final deterministic machine—with zero uniform recovery of advice.

*Proof of Theorem 3.* Let $D in EALIN(n)$ be the diagonal language of Theorem 2, so that
$ D in.not DTIME(o(n logstar n)) \/ o(n words). $
Because $D in EALIN(n)$ (using the $2 c_V$-digit witness recoding of Fact 4), there exist constants $c_y, c_z >= 1$ and a fixed deterministic word RAM $V_D (x, y, z)$ running in time $O(n)$ such that for every input $x$ of length $n >= 2$,
$ x in D <==> exists y in {0, dots, n - 1}^(c_y n) forall z in {0, 1}^(c_z ceil(log_2 n)): V_D (x, y, z) = 1. $

Define the uniform language $W_1$ on inputs $(x, y)$ of length $m_1(n) := n + c_y n = (c_y + 1) n = Theta(n)$ (rejecting malformed lengths not divisible by $c_y + 1$) by
$ (x, y) in W_1 <==> exists z in {0, 1}^(c_z ceil(log_2 n)): V_D (x, y, z) = 0. $
Since $V_D$ runs in time $O(n) = O(m_1)$ and $|z| = O(log n)$ fits in $O(1)$ words, we have $W_1 in NTIME(m_1) = NLIN$.

Now assume for contradiction that either:
- *Regime (a):* $NTIME(m) subset.eq DTIME(o(m sqrt(logstar m))) \/ O(m \/ sqrt(logstar m) words)$; or
- *Regime (b):* $NTIME(m) subset.eq DTIME(m) \/ o(m words)$.

(Each application of the hypothesis below yields its own machine-dependent time and advice bounds.)

*Step 1 (Eliminating the universal quantifier via $W_1$).* Applying the hypothesis to $W_1 in NLIN$, there exist a deterministic word RAM $M_1$ (with word-size constant $c_1$) and a non-uniform advice sequence ${alpha_(1, m_1)}$ of length $a_1(n) := |alpha_(1, m_1(n))|$ words (each of $c_1 lambda(m_1(n))$ bits) such that $M_1$ decides $W_1$ on inputs $(x, y)$ of length $m_1(n)$ in time $t_1(n)$, where:
- in Regime (a), $t_1(n) = o(m_1(n) sqrt(logstar m_1(n))) = o(n sqrt(logstar n))$ and $a_1(n) = O(m_1(n) \/ sqrt(logstar m_1(n))) = O(n \/ sqrt(logstar n)) = o(n)$;
- in Regime (b), $t_1(n) = O(m_1(n)) = O(n)$ and $a_1(n) = o(m_1(n)) = o(n)$.

Thus, for every $x$ of length $n$:
$ x in D <==> exists y in {0, dots, n - 1}^(c_y n): M_1((x, y), alpha_(1, m_1(n))) = 0 "in" <= t_1(n) "steps". $

*Step 2 (Uniform advice-passing language $W_2$ with hard $m_2$-step cutoff).* Define the *uniform* language $W_2$ on arbitrary inputs of the form $u = (n, x, z)$ of total length $m_2$ (so $m_2 = A[0]$ is the input length itself) as follows:
1. Read $n = u_1$ and check $2 <= n < m_2$ and $n + 2 <= m_2$ (otherwise reject). Extract $x = (u_2, dots, u_(n+1))$ and the suffix $z = (u_(n+2), dots, u_(m_2))$.
2. Parse the prefix of $z$ as: an integer $a_1 = z_1 < m_2$, followed by $2 c_1 a_1$ digits in base $B_(m_2) := 2^(floor(log_2 m_2))$ encoding a candidate advice array $alpha = (alpha_1, dots, alpha_(a_1))$ of $a_1$ words of width $c_1 lambda(m_1(n))$ bits (checking $n + 2 + 2 c_1 a_1 <= m_2$ and $m_1(n) <= m_2$, and masking each decoded word to $c_1 lambda(m_1(n))$ bits; otherwise reject). Because $m_1(n) <= m_2$ implies $2 floor(log_2 m_2) >= lambda(m_2) >= lambda(m_1(n))$, every $c_1 lambda(m_1(n))$-bit word fits in $2 c_1$ base-$B_(m_2)$ digits.
3. Nondeterministically guess $y in {0, dots, n - 1}^(c_y n)$ (reducing each entry modulo $n$, taking $O(n) = O(m_2)$ steps).
4. Simulate $M_1((x, y), alpha)$ in a fresh zero-filled simulated memory bank with a *hard $m_2$-step cutoff*, and accept iff $M_1$ halts and outputs `0` within $m_2$ steps.

Crucially, $W_2$ is *100% uniform* (it never attempts to compute $alpha_1$ or $t_1$), and because of the hard $m_2$-step cutoff, $W_2$ *always* halts in $O(m_2)$ nondeterministic steps on *every* input $(n, x, z)$—even for arbitrary or malformed $z$. Hence $W_2 in NTIME(m_2) = NLIN$.

Now choose the padded length $m_2 = m_2(n)$ (depending only on $n$) to be
$ m_2(n) := max(m_1(n), t_1(n), n + 2 + 2 c_1 a_1(n)) = cases(o(n sqrt(logstar n)) & "in Regime (a)", O(n) & "in Regime (b)".) $
Note that $m_2(n) >= m_1(n) >= n$, so $logstar m_2(n) >= logstar n$ (and for sufficiently large $n$, $m_2(n) <= n^2$, so $logstar m_2(n) = Theta(logstar n)$). Let $z^((n))$ be the encoding of $(a_1(n), alpha_(1, m_1(n)))$ padded with zeros so that $(n, x, z^((n)))$ has exact total length $m_2(n)$. Because $m_2(n) >= t_1(n)$, the hard $m_2(n)$-step cutoff never prematurely truncates $M_1((x, y), alpha_(1, m_1(n)))$, so for every $x$ of length $n$:
$ x in D <==> (n, x, z^((n))) in W_2. $

*Step 3 (Second application of the hypothesis to $W_2$ and combined advice).* Since $W_2 in NLIN$, applying the hypothesis a second time yields a deterministic word RAM $M_2$ (with word-size constant $c_2$) and non-uniform advice ${alpha_(2, m_2)}$ of length $a_2(n) := |alpha_(2, m_2(n))|$ words deciding $W_2$ on inputs of length $m_2(n)$ in deterministic time $t_2(n)$, where:
- in Regime (a), $t_2(n) = o(m_2(n) sqrt(logstar m_2(n))) = o(n logstar n)$ and $a_2(n) = O(m_2(n) \/ sqrt(logstar m_2(n))) = O(o(n sqrt(logstar n)) \/ sqrt(logstar n)) = o(n)$;
- in Regime (b), $t_2(n) = O(m_2(n)) = O(n)$ and $a_2(n) = o(m_2(n)) = o(n)$.

We now construct a deterministic word RAM $M^*$ deciding $D$ on inputs $x$ of length $n$ using the *combined non-uniform advice*
$ alpha^*_n := (m_2(n), a_1(n), alpha_(1, m_1(n)), alpha_(2, m_2(n))). $
On input $x$ of length $n$:
1. $M^*$ reads $m_2(n)$, $a_1(n)$, and $alpha_(1, m_1(n))$ directly from its non-uniform advice $alpha^*_n$, and constructs the length-$m_2(n)$ input $u = (n, x, z^((n)))$ in $O(m_2(n))$ deterministic steps.
2. $M^*$ simulates $M_2(u, alpha_(2, m_2(n)))$ (reading $alpha_(2, m_2(n))$ directly from $alpha^*_n$) in $O(t_2(n))$ deterministic steps, and outputs the result.

Since $m_1(n) = Theta(n)$ and $m_2(n) = O(n sqrt(logstar n)) <= n^2$, we have $lambda(m_1(n)) <= 2 lambda(n)$ and $lambda(m_2(n)) <= 2 lambda(n)$, so $M^*$ operates with fixed word-size constant $c^* := max(2 c_1, 2 c_2, 6)$. Let us verify both the running time and the advice budget of $M^*$:

- *In Regime (a):*
  $ "Time"(M^*) = O(m_2(n)) + O(t_2(n)) = o(n sqrt(logstar n)) + o(n logstar n) = o(n logstar n), $
  and the total number of $c^* lambda(n)$-bit advice words in $alpha^*_n$ is
  $ 2 + a_1(n) + a_2(n) = 2 + O(n / sqrt(logstar n)) + o(n) = o(n) words. $
- *In Regime (b):*
  $ "Time"(M^*) = O(m_2(n)) + O(t_2(n)) = O(n) = o(n logstar n), $
  and the total number of advice words in $alpha^*_n$ is
  $ 2 + a_1(n) + a_2(n) = 2 + o(n) + o(n) = o(n) words. $

In both regimes, $M^*$ decides $D$ in $DTIME(o(n logstar n)) \/ o(n words)$, contradicting Theorem 2! #h(1fr) $square$

= Barriers and limitations of these techniques

Our theorems sit against five structural limitations of these proof techniques; understanding them clarifies both the tightness of our hypotheses and what new ideas would be needed to push further.

1. *Two-sided error ($BPTIME^bit_RAM$).* Both Step 1 and Step 3 of Theorem 1 rely critically on *zero-error soundness*: $x in L <==> exists R: M_0(0^(n^2), R) = 1$, and $w in.not W_1 <==> exists R_1: M_1(w, R_1) = 0$. For a bounded-error ($BPTIME$) machine, even on NO inputs there exist bad random tapes causing output `1` (and on YES inputs, bad tapes causing output `0`). Consequently, acceptance is governed by a *majority* quantifier ($Pr_R [M(x, R) = 1] >= 2\/3$) rather than an existential quantifier $exists R$. Without zero-error soundness, Step 4 fails to collapse the alternating quantifiers into a single nondeterministic $NTIME(n^2)$ machine.
2. *One-sided error ($RTIME^bit_RAM$ against $NTIME(n)$).* An $RTIME$ machine has zero false positives, so Step 1 of Theorem 1 still yields $0^n in L <==> exists R: M'_0(0^(n^2), R) = 1$. However, Step 3 must certify *non-membership* $w in.not W_1$ (equivalently, membership in $overline(W_1) in EALIN(n_1)$) existentially. An $RTIME$ machine for $W_1 in NLIN$ allows false negatives on YES inputs ($w in W_1$), so $exists R_1: M_1(w, R_1) = 0$ is trivially satisfied on YES inputs and cannot certify $w in.not W_1$. This exact asymmetry explains why Corollary 1.1 separates $EALIN(n)$ (and $S2TIME(n)$) from $RTIME^bit_RAM (o(n sqrt(logstar n)))$, while separating $NTIME(n)$ from $RTIME^bit_RAM (o(n sqrt(logstar n)))$ remains open.
3. *Full random words ($ZPTIME^word_RAM$).* Suppose a Las Vegas word RAM can draw a fresh uniform $c lambda(n)$-bit word at *every* step of a $t(n)$-step run. Then the random tape $R$ has length $Theta(t(n))$ words. In Step 2 of Theorem 1, Fact 4 compresses the deterministic computation $V(n, R)$ into a witness $y$ of length $O(t' \/ logstar t')$ words—but the uncompressed random tape $R$ must still be passed as part of the input to $W_1$. This inflates $W_1$'s input length from $n_1 = Theta(t' \/ logstar t') = Theta(n^2 \/ sqrt(logstar n))$ to $n_1 = Theta(t(n)) = Theta(n^2 sqrt(logstar n))$, erasing the $logstar$ compression and making Step 3's guaranteed time bound only $o(n_1 sqrt(logstar n_1)) = o(n^2 logstar n)$, which no longer guarantees $o(n^2)$ time and therefore loses the contradiction with Proposition 3. Thus $O(t \/ logstar t)$ random words per $t$-step run is the threshold of this proof technique.
4. *Advice-prefix length and simultaneous randomness.* Two complementary proof-technique limitations arise with advice. First, Žák delayed diagonalization on a tally language (Proposition 3) cannot accommodate even $1$ bit of advice, since every tally language lies in $DTIME(O(n)) \/ 1 bit$; this forces Theorem 3 to switch to Theorem 2's non-tally diagonalization at $T(n) = n logstar n$. Second, non-tally input-prefix diagonalization—a method dating back to Fortnow–Santhanam–Trevisan \[8, Lemma 5\] (see also \[9\])—requires the encoded advice $(M, alpha_n)$ to fit inside an input $x^((n))$ of length $n$. While a fixed machine with constant $c_M$ can still be diagonalized at $a(n) = floor(n \/ (4 c_M)) = Theta(n)$, our proof requires $|M| + 1 + 2 c_M a(n) <= n$ uniformly for all $c_M$, which is guaranteed for $a(n) = o(n)$ and loses its guarantee once $2 c_M a(n)$ exceeds $n$. This is a limitation of prefix-diagonalization proofs rather than a universal impossibility theorem for linear advice. Likewise, combining $ZPTIME^word_RAM$ or $BPTIME$ with non-uniform advice hits both the random-tape compression limitation (item 3) and the majority-quantifier limitation (item 1).
5. *Beating $logstar t$ (and $sqrt(logstar n)$).* The $sqrt(logstar n)$ factor in Theorems 1 and 3 comes from balancing two applications of the hypothetical $o(n sqrt(logstar n))$ upper bound against a single $logstar t$ speedup from Fact 4; Theorem 2 achieves the full $logstar n$ gap directly. Improving any of these asymptotic factors on unlimited-memory word RAMs would require a deterministic-to-$Sigma_2$ simulation beating $O(t \/ logstar t)$, a longstanding open problem tied to Hopcroft–Paul–Valiant \[2\] pebbling bounds and Valiant's superconcentrator/graph-separability barriers on unrestricted memory-access graphs.

= Partial formal verification in Lean 4.36

To provide machine-checked assurance for several supporting combinatorial, diagonalization, and resource-accounting lemmas used in the proofs of Theorems 1–3, we formalized 16 conditional and arithmetic lemmas in Lean 4.36 (`RamLasVegasAdvice.lean`, `namespace RamLasVegasAdvice`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard axioms only. Table 2 lists all 16 verified lemmas and accurately states their exact formalized scope.

#block(breakable: false)[
#align(center)[
#set text(size: 9.2pt)
#set par(justify: false)
#table(
  columns: (2.0in, 3.7in, 0.55in),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper component*], [*Verified Lean 4.36 lemmas (`RamLasVegasAdvice.lean`)*], [*Count*],
  [Finite-tape Markov/zero-error model (cf. Lemma 1)], [`zptime_markov_exists_tape`, `zptime_markov_exists_tape_exact`, `zptime_yes_exists_tape`, `zptime_no_all_tapes`, `zptime_iff_exists_trunc` \ (finite tape space, always-Boolean `out r = ans`, single time budget)], [5],
  [Bit-packing & $t$-range arithmetic (cf. Thm. 1, Step 1)], [`bit_packing_word_count`, `speedup_input_range` \ (packing $t$ bits into $ceil(t\/b)$ words; $n'' <= t <= (n'')^2$ for $n'' = 1 + ceil(t\/b)$)], [2],
  [Finite-interval Žák logic & exponent (cf. Prop. 3)], [`zak_delayed_diag_contradiction`, `zak_transcript_fits_word` \ (abstract shift-and-flip contradiction; $c lambda T < a^4 ==> 2^(c lambda T) < 2^(a^4)$)], [2],
  [Conditional 3-step collapse (cf. Thm. 1)], [`zptime_collapse_exists_witness`, `zptime_collapse_contradiction` \ (assuming speedup, simulation, and diagonal relations as hypotheses)], [2],
  [Conditional advice arithmetic (cf. Thms. 2–3)], [`advice_prefix_fit`, `advice_two_stage_sum`, `advice_sublinear_two_stage_sum` \ (base-$2^b$ prefix bit capacity and two-stage sum inequalities)], [3],
  [Trie cell-count arithmetic (cf. Lemma 2)], [`trie_cells_fit_4lambda`, `trie_nodes_times_width_fit` \ (arithmetic inequality $n^2 dot 2^lambda < 2^(4 lambda)$)], [2],
)
]
]

_Scope of formalization._ None of the 16 Lean declarations proves a headline complexity separation. Rather, this is a *partial formalization* of supporting conditional and arithmetic lemmas: the Markov lemmas assume a finite tape space with always-Boolean `out r = ans` and a single time budget (they do not formalize abstentions `?`, unbounded runs, or the two-budget time + random-word union bound); `speedup_input_range` bounds $t$ rather than the inflated $t'$ or the general $r_w = ceil(n^2 \/ floor(sqrt(logstar n)))$ budget; the collapse lemmas assume the speedup, simulation, and diagonal relations as hypotheses; the trie lemmas establish the arithmetic bound $n^2 dot 2^lambda < 2^(4 lambda)$ without formalizing trie node creation; and word-RAM machine semantics, Lemma 2's universal simulator, and Fact 4 (\[7, Theorem 1.3\]) are established or cited in the paper text.

= Conclusion

We have established unconditional separations in both the randomized and non-uniform advice regimes on unlimited-memory word RAMs, extending the deterministic separation of \[7\]. By combining zero-error Markov + union-bound truncation with explicitly computable budgets, a strictly non-circular universal-simulation Žák hierarchy, and the $logstar t$ deterministic-to-$Sigma_2$ speedup, we separated $NTIME(n)$ from $ZPTIME^bit_RAM (o(n sqrt(logstar n)))$—and more generally from Las Vegas word RAMs using $O(t \/ logstar t)$ random words per $t$-step run—while obtaining $EALIN(n) subset.not RTIME^bit_RAM (o(n sqrt(logstar n)))$ (and hence $S2TIME(n) subset.not RTIME^bit_RAM (o(n sqrt(logstar n)))$) and Las Vegas lower bounds for $NLIN$-hard problems under linear-time deterministic or bit-randomized Las Vegas ($O(n)$-output-length) many-one reductions. On the non-uniform side, direct input-prefix diagonalization separates $EALIN(n)$ from $DTIME(o(n logstar n)) \/ o(n words)$ almost everywhere, and a uniform advice-passing reduction with a hard step cutoff lifts this to $NTIME(n) subset.not DTIME(o(n sqrt(logstar n))) \/ O(n \/ sqrt(logstar n) words)$ and $NTIME(n) subset.not DTIME(n) \/ o(n words)$ with zero uniform advice recovery. Extending these separations to $BPTIME^bit_RAM$, $RTIME^bit_RAM$ (against $NTIME(n)$), or full-word $ZPTIME^word_RAM$ remains an inviting frontier.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] W. J. Paul, N. Pippenger, E. Szemerédi and W. T. Trotter. _On determinism versus non-determinism and related problems._ FOCS, 1983, pp. 429–438. \
\[2\] J. Hopcroft, W. Paul and L. Valiant. _On time versus space._ Journal of the ACM 24(2), 1977, pp. 332–337. \
\[3\] S. Žák. _A Turing machine time hierarchy._ Theoretical Computer Science 26(3), 1983, pp. 327–333. \
\[4\] E. Grandjean. _Linear time algorithms and NP-complete problems._ SIAM Journal on Computing 23(3), 1994, pp. 573–597. \
\[5\] E. Grandjean and T. Schwentick. _Machine-independent characterizations and complete problems for deterministic linear time._ SIAM Journal on Computing 32(1), 2002, pp. 196–230. \
\[6\] R. Santhanam. _On separators, segregators and time versus space._ IEEE Conference on Computational Complexity (CCC), 2001, pp. 286–294. \
\[7\] _RAM Nondeterministic Linear Time (`000165-ram-nondeterministic-linear-time`)._ Technical note, `anthropics/crypto-notes`, 2026. \
\[8\] L. Fortnow, R. Santhanam and L. Trevisan. _Hierarchies for semantic classes._ STOC, 2005, pp. 348–355. \
\[9\] R. Santhanam. _Circuit lower bounds for Merlin–Arthur classes._ STOC, 2007, pp. 275–283 (SIAM J. Comput. 39(3), 2009, pp. 1038–1052).
