#let author = "Daniel Berlin"
#let title = "Superquadratic De Morgan Frege Lower Bounds of Ω(n^(2 + 1/32 − ε)) via Meet-in-the-Middle Bitonic Sorting"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 1.0in, y: 0.9in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let FF = $bb(F)$
#let NN = $bb(N)$
#let RR = $bb(R)$
#let QQ = $bb(Q)$
#let Pr = math.op("Pr")
#let EE = $bb(E)$
#let PARITY = math.sans("PARITY")

#align(center)[
  #text(size: 16pt, weight: "bold", hyphenate: false)[
    Superquadratic De Morgan Frege Lower Bounds of $Omega(n^(2 + 1\/32 - epsilon))$ \
    via Meet-in-the-Middle Bitonic Sorting
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* For every $epsilon > 0$, every fixed finite sound Frege system over the De Morgan basis ${not, and, or, ->}$ (with unrestricted depth and unrestricted line reuse), and all sufficiently large $n$, we construct an explicit 3-DNF tautology of size at most $n$ (the negation of an unsatisfiable 3-CNF) whose shortest Frege proof has symbol size $Omega(n^(2 + 1\/32 - epsilon)) = Omega(n^(2.03125 - epsilon))$. This improves the superquadratic lower bound of $Omega(n^(2 + 1\/56 - epsilon)) = Omega(n^(2.01785 dots - epsilon))$ from `anthropics/crypto-notes` note `000169`, increasing the superquadratic excess by $+75\%$ and raising the hypothetical ceiling of the 7-table parameterization (if the message-gluing exponent were tightened to $1$) from $2 + 1\/7$ to $2 + 1\/4$. The sole bottleneck forcing `000169` to set $N = m^7$ was its explicit enumeration of all $m^7$ zero-sum 7-tuples in the `(Tables)` constraint. We replace `(Tables)` with a meet-in-the-middle constraint `(Tables')` over $G = FF_2^(12 mu)$ ($|G| = m^12 = N^3$ with $N = m^4$): form all $m^4$ tagged left 4-sums $(L(j_0, j_2, j_4, j_6), 0)$ and $m^3$ tagged right 3-sums $(R(j_8, j_10, j_12), 1)$, pad to exact power-of-two length $M = 2 m^4$ with copies of $(L(0,0,0,0), 0)$, sort lexicographically by `(word, tag)` via a deterministic Batcher bitonic sorting network, and assert that no adjacent output pair has equal word and distinct tags. Crucially, to preserve `balance.tex` without unrolling the $Theta(mu^2)$-depth sorting network into $2^(Theta(mu^2))$ formulas, every wire of the sums, sorting network, and adjacent-pair checks is declared an *original table variable* governed by its own $O(1)$-size 3-CNF constraint. Because table variables never flip under decoy perturbations and only contribute base values when present among the $<= u$ atoms of a local neighborhood $Gamma(L)$, the entire `000169` framework transfers end-to-end with $N = m^4$, `(Tables')` size $O(N mu^3)$, and complete encoding size $N mu^(O(1)) <= N r$. We also document the structural barriers of the method—the second-moment scale of `notice.tex` and the occupancy-parity obstruction for XOR/IFF connectives—and summarize a partial Lean 4.36 formalization (`FregeSuperquadratic.lean`, 18 theorems).

= Introduction and main result

Proving superquadratic lower bounds on the size of proofs in propositional Frege systems is one of the central problems of proof complexity. For Frege systems \[5\] over the De Morgan basis ${not, and, or, ->}$ (where proof size is measured by the total number of symbol occurrences across all proof lines, with unrestricted formula depth and unrestricted line reuse), Krajíček \[1\] established an $Omega(n^2)$ lower bound three decades ago via a syntactic subformula and depth-counting argument. Recently, `anthropics/crypto-notes` note `000169` \[3\] broke the quadratic barrier for De Morgan Frege, establishing an explicit lower bound of $Omega(n^(2 + 1\/56 - epsilon))$ for 3-DNF tautologies of size at most $n$ by combining a 7-table zero-sum hiding construction with a Khrapchenko-based \[2\] second-moment decoy-noticing bound, local restriction, and communication-style message gluing.

Inspecting `000169` (`formula.tex`, `number.tex`, `limits.tex`) reveals a sharp structural bottleneck: the hiding, balancing, noticing, locality, and message-gluing machinery yields a proof-size lower bound of the form $S > N^2 m^(1\/8) u^(-10)$ in terms of the address-space size $N$ and the individual table size $m = 2^mu$. The *only* reason `000169` was forced to take $N = m^7$—converting $m^(1\/8)$ into $N^(1\/56)$—was that its `(Tables)` axiom explicitly enumerated all $m^7$ 7-tuples $(j_0, j_2, j_4, j_6, j_8, j_10, j_12) in [m]^7$ to forbid $T_0[j_0] + T_2[j_2] + dots + T_12[j_12] = 0$.

In this paper we remove that enumeration bottleneck via a meet-in-the-middle padded Batcher bitonic sorting network encoded using original table variables, reducing $N$ from $m^7$ to $m^4$ while preserving every analytic invariant of `000169`.

#block(breakable: false)[
*Theorem 1 (Superquadratic De Morgan Frege lower bound).* _Fix any finite sound Frege system $cal(F)$ over the De Morgan basis ${not, and, or, ->}$ (with unrestricted depth and unrestricted line reuse) and any real $epsilon > 0$. For all sufficiently large $n$, there is an explicit 3-DNF tautology $tau_n$ of size at most $n$ (the De Morgan negation of an explicit unsatisfiable 3-CNF) whose shortest $cal(F)$-proof has total symbol size_
$ Omega(n^(2 + 1\/32 - epsilon)) = Omega(n^(2.03125 - epsilon)). $
]

Compared with `000169`'s $Omega(n^(2 + 1\/56 - epsilon)) = Omega(n^(2.01785 dots - epsilon))$, Theorem 1 increases the superquadratic excess from $1\/56$ to $1\/32 = (7\/4) dot (1\/56)$, an exact $+75\%$ improvement. Moreover, it raises the hypothetical ceiling of this parameterization—the exponent that would result if the $m^(1\/8)$ factor in `messages.tex` and `glue.tex` were tightened to $m^1$ while keeping the address space at $N = m^4$—from $2 + 1\/7$ (at $N = m^7$) to $2 + 1\/4$ (at $N = m^4$). Table 1 summarizes the comparison.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Result*], [*Table parameter $N$*], [*`(Tables)` encoding*], [*De Morgan Frege bound*], [*Param. ceiling ($beta = 1$)*],
  [Krajíček 95 \[1\]], [---], [Syntactic subformula/depth], [$Omega(n^2)$], [---],
  [`000169` \[3\]], [$N = m^7$], [Explicit $m^7$ 7-tuples], [$Omega(n^(2 + 1\/56 - epsilon)) approx Omega(n^(2.01785 - epsilon))$], [$2 + 1\/7$],
  [*This paper (Thm. 1)*], [*$N = m^4$*], [*Meet-in-the-middle Batcher network ($O(N mu^3)$ table vars)*], [*$Omega(n^(2 + 1\/32 - epsilon)) = Omega(n^(2.03125 - epsilon))$*], [*$2 + 1\/4$*],
)
]
]

== Technical overview

Two interlocking ideas make the reduction from $N = m^7$ to $N = m^4$ completely lossless:

1. *Meet-in-the-middle padded Batcher sorting (`(Tables')`).* Work over the characteristic-2 group $G = FF_2^(12 mu)$, of order $|G| = 2^(12 mu) = m^12 = N^3$. Because every element of $G$ is its own additive inverse, a 7-tuple sums to $0$ if and only if a left 4-sum $L(j_0, j_2, j_4, j_6)$ equals a right 3-sum $R(j_8, j_10, j_12)$. Tagging left sums with $0$ and right sums with $1$, padding the $m^4 + m^3$ tagged words with $m^4 - m^3$ copies of $(L(0,0,0,0), 0)$ to exact power-of-two length $M = 2 m^4 = 2^(4 mu + 1)$, and sorting lexicographically by `(word, tag)` via Batcher's bitonic sorting network \[4\] places all $(w, 0)$ contiguously immediately before all $(w, 1)$. Hence a zero-sum 7-tuple exists if and only if some adjacent pair in the sorted output has equal word and distinct tags; left--left and right--right collisions have equal tags and never trigger.
2. *Original table variables for every wire (the `balance.tex` fix).* A naive encoding that unrolls the $Theta(mu^2)$-depth Batcher network into De Morgan formulas over the base table entries $T_0, dots, T_12$ would blow up formula size to $2^(Theta(mu^2))$, breaking `prop:reduce` in `balance.tex`. Instead, we introduce an *original table variable* for every wire of the left 4-sums, right 3-sums, padded Batcher comparators, and $M - 1$ adjacent-pair checks, and encode each constant-fan-in gate as its own $O(1)$-size 3-CNF constraint in `(Tables')`. Because every auxiliary wire is a deterministic function of the base tables $T$ and belongs to the table-variable partition, it *never flips* under `def:flip`, becomes a fixed constant once $T$ is fixed in `lem:khrapchenko` and `prop:notice`, and has empty instance-variable support $Z_I (E) = emptyset$ in `lem:local(c)`. In `glue.tex`, any table-wire atom occurring in a local neighborhood $Gamma(L)$ has its base value recorded in the profile (while its flip indicators vanish), preserving the $O(u r)$-bit profile and $O(q u^2 r)$-bit message bounds with zero dependence on the total wire population.

= Meet-in-the-middle padded Batcher bitonic sorting `(Tables')`

Let $mu >= 1$ be a sufficiently large integer parameter, set $m = 2^mu$ and $N = m^4 = 2^(4 mu)$, and let $G = FF_2^(12 mu)$ be the additive group of $12 mu$-bit vectors under bitwise XOR ($plus.o$). Thus $|G| = 2^(12 mu) = m^12 = N^3$. We consider 7 tables
$ T_0, T_2, T_4, T_6, T_8, T_10, T_12 : [m] -> G, $
following the even-index convention of `000169`, where $[m] = {0, 1, dots, m - 1}$.

For $(j_0, j_2, j_4, j_6) in [m]^4$ and $(j_8, j_10, j_12) in [m]^3$, define the $m^4$ left 4-sums and $m^3$ right 3-sums in $G$:
$ L(j_0, j_2, j_4, j_6) := T_0[j_0] plus.o T_2[j_2] plus.o T_4[j_4] plus.o T_6[j_6], $
$ R(j_8, j_10, j_12) := T_8[j_8] plus.o T_10[j_10] plus.o T_12[j_12]. $

*Lemma 1 (Meet-in-the-middle equivalence in characteristic 2).* _For all $T_0, T_2, dots, T_12 : [m] -> G$ and all $(j_0, j_2, j_4, j_6, j_8, j_10, j_12) in [m]^7$,_
$ T_0[j_0] plus.o T_2[j_2] plus.o T_4[j_4] plus.o T_6[j_6] plus.o T_8[j_8] plus.o T_10[j_10] plus.o T_12[j_12] = 0 quad <==> quad L(j_0, j_2, j_4, j_6) = R(j_8, j_10, j_12). $

*Proof.* Every $x in G = FF_2^(12 mu)$ satisfies $x plus.o x = 0$, so $-x = x$. Adding $R(j_8, j_10, j_12)$ to both sides of $L plus.o R = 0$ yields $L = R$, and conversely $L = R$ yields $L plus.o R = L plus.o L = 0$. #h(1fr) $square$

== Tagged list, power-of-two padding, and lexicographic adjacency

Identify each $w in G = {0,1}^(12 mu)$ with a $12 mu$-bit unsigned integer (comparing MSB-first under the standard linear order $<$ on ${0,1}^(12 mu)$), and define the *lexicographical order* $scripts(<=)_("lex")$ on tagged $(12 mu + 1)$-bit words $(w, t) in {0,1}^(12 mu) times {0,1}$ by
$ (w, t) scripts(<=)_("lex") (w', t') quad :<==> quad w < w' or (w = w' and t <= t'). $

Form the raw list $cal(L)_("raw")$ of length $m^4 + m^3$ consisting of:
- all $m^4$ tagged left 4-sums $(L(j_0, j_2, j_4, j_6), 0)$ for $(j_0, j_2, j_4, j_6) in [m]^4$; and
- all $m^3$ tagged right 3-sums $(R(j_8, j_10, j_12), 1)$ for $(j_8, j_10, j_12) in [m]^3$.

Since $m >= 1$, we have $m^4 + m^3 <= 2 m^4 = 2^(4 mu + 1) =: M$. Form the *padded list* $cal(L)_("pad")$ of exact power-of-two length $M = 2 m^4$ by appending $m^4 - m^3$ duplicate copies of $(L(0,0,0,0), 0)$ to $cal(L)_("raw")$. Let $cal(L)_("sort") = [(W_0, t_0), dots, (W_(M-1), t_(M-1))]$ be the permutation of $cal(L)_("pad")$ sorted in nondecreasing order with respect to $scripts(<=)_("lex")$.

*Lemma 2 (Padding safety and lexicographic collision-adjacency equivalence).* _The following three conditions are equivalent:_
1. _There exists a zero-sum 7-tuple $(j_0, j_2, dots, j_12) in [m]^7$ with $T_0[j_0] plus.o dots plus.o T_12[j_12] = 0$._
2. _There exists $w in G$ such that both $(w, 0)$ and $(w, 1)$ appear in $cal(L)_("pad")$._
3. _There exists an adjacent index $p in {0, 1, dots, M - 2}$ such that $W_p = W_(p+1)$, $t_p = 0$, and $t_(p+1) = 1$ (equivalently, $W_p = W_(p+1)$ and $t_p != t_(p+1)$)._

_In particular, neither the $m^4 - m^3$ padding duplicates nor any left--left or right--right collisions can create false positives._

*Proof.* *(1) $<==>$ (2):* By Lemma 1, condition (1) holds if and only if some $w in G$ appears as both $(w, 0)$ and $(w, 1)$ in $cal(L)_("raw")$. Every padding entry equals $(L(0,0,0,0), 0)$, which already occurs in $cal(L)_("raw")$ with tag $0$. Thus appending $m^4 - m^3$ copies of $(L(0,0,0,0), 0)$ neither introduces any new word with tag $0$ nor adds any entry with tag $1$, leaving the set of colliding words unchanged.

*(2) $<==>$ (3):* Because $cal(L)_("sort")$ is a permutation of $cal(L)_("pad")$, condition (2) holds if and only if some $w in G$ occurs in $cal(L)_("sort")$ with both tag $0$ and tag $1$. Clearly (3) implies this. Conversely, suppose $(w, 0)$ and $(w, 1)$ both occur in $cal(L)_("sort")$. Because $cal(L)_("sort")$ is sorted by $scripts(<=)_("lex")$, all occurrences of $(w, 0)$ precede all occurrences of $(w, 1)$, and every entry strictly between the last occurrence of $(w, 0)$ (say at index $p$) and the first occurrence of $(w, 1)$ (say at index $q > p$) must have word equal to $w$ and tag in ${0, 1}$; by maximality of $p$ and minimality of $q$, there can be no such intermediate index, so $q = p + 1$, giving $W_p = W_(p+1) = w$, $t_p = 0$, and $t_(p+1) = 1$. Finally, in a lexicographically sorted list, any adjacent pair with $W_p = W_(p+1)$ satisfies $t_p <= t_(p+1)$, so $t_p != t_(p+1)$ is equivalent to $(t_p, t_(p+1)) = (0, 1)$; left--left pairs $(0,0)$ and right--right pairs $(1,1)$ never trigger. #h(1fr) $square$

== Explicit Batcher bitonic sorting network and 3-CNF encoding

Because $M = 2^(4 mu + 1)$ is an exact power of two, Batcher's deterministic bitonic sorting network \[4\] sorts $M$ items using
$ D_("net") = ((4 mu + 1)(4 mu + 2)) / 2 = (4 mu + 1)(2 mu + 1) = O(mu^2) $
comparator layers and $(M \/ 2) dot D_("net") = m^4 (4 mu + 1)(2 mu + 1) = O(m^4 mu^2)$ compare-and-swap units.

We realize the entire computation—from base tables $T_0, dots, T_12$ through the left/right sums, the padded Batcher network, and the $M - 1$ adjacent-pair checks—as a Boolean circuit of constant-fan-in gates, and encode each gate via standard 3-CNF clauses to form `(Tables')`:

- *Left 4-sums and right 3-sums:* Each of the $12 mu$ bits of $L(j_0, j_2, j_4, j_6)$ is computed by a 3-gate binary XOR tree from the corresponding bits of $T_0[j_0], T_2[j_2], T_4[j_4], T_6[j_6]$, and each bit of $R(j_8, j_10, j_12)$ by a 2-gate XOR tree. Total: $O((m^4 + m^3) mu) = O(m^4 mu)$ auxiliary wires and $O(m^4 mu)$ 3-CNF clauses.
- *Padding:* Each of the $m^4 - m^3$ padded inputs reuses (or copies via unary equality clauses) the wire tuple $(L(0,0,0,0), 0)$, adding at most $O(m^4 mu)$ wires and clauses.
- *Compare-and-swap units:* Each comparator receives two $(12 mu + 1)$-bit tagged words $A = (A_0, dots, A_(12 mu))$ and $B = (B_0, dots, B_(12 mu))$ (index $0$ most significant, index $12 mu$ the tag bit). We compute the lexicographical comparison bit $c = bold(1)[A scripts(>)_("lex") B]$ via a linear ripple chain of $12 mu + 1$ steps tracking $(g_k, e_k)$ ("strictly greater on prefix $0..k$" and "equal on prefix $0..k$"):
  $ e_(-1) = 1, quad g_(-1) = 0, quad e_k <-> e_(k-1) and (A_k <-> B_k), quad g_k <-> g_(k-1) or (e_(k-1) and A_k and not B_k), $
  with $c := g_(12 mu)$. Each output bit is then multiplexed by
  $ "min"_k <-> (not c and A_k) or (c and B_k), quad "max"_k <-> (c and A_k) or (not c and B_k). $
  Each step uses $O(1)$ auxiliary wires and $O(1)$ 3-CNF clauses, so each comparator costs $O(mu)$ wires and $O(mu)$ 3-CNF clauses. Across all $O(m^4 mu^2)$ comparators, the sorting network uses $O(m^4 mu^3)$ auxiliary wires and $O(m^4 mu^3)$ 3-CNF clauses.
- *Adjacent-pair checks:* For each $p in {0, dots, M - 2}$, we introduce bitwise equality wires $d_(p, k) <-> (W_(p, k) <-> W_(p+1, k))$ for $0 <= k < 12 mu$, a prefix-conjunction chain $a_(p, 0) <-> d_(p, 0)$ and $a_(p, k) <-> a_(p, k-1) and d_(p, k)$, and assert the single 3-clause
  $ not a_(p, 12 mu - 1) or t_p or not t_(p+1), $
  which forbids $W_p = W_(p+1) and t_p = 0 and t_(p+1) = 1$. Across all $M - 1$ pairs, this uses $O(M mu) = O(m^4 mu)$ wires and 3-CNF clauses.

*Lemma 3 (Explicit wire and 3-CNF size bound for `(Tables')`).* _`(Tables')` is a 3-CNF formula over the base table variables $T_0, dots, T_12$ and $O(m^4 mu^3) = O(N mu^3)$ auxiliary wire variables, consisting of $O(N mu^3)$ clauses of size at most $3$. Moreover:_
1. _For every assignment to the base tables $T = (T_0, dots, T_12)$, the gate-definition clauses of `(Tables')` uniquely determine the Boolean value of every auxiliary wire variable as a deterministic function of $T$._
2. _Under that unique extension, the adjacent-pair clauses of `(Tables')` are all satisfied if and only if no 7-tuple $(j_0, j_2, dots, j_12) in [m]^7$ satisfies $T_0[j_0] plus.o dots plus.o T_12[j_12] = 0$._

*Proof.* Every wire in the sums, Batcher sorting network, and adjacent-pair checks is the output of an acyclic Boolean circuit fed solely by the base table variables $T_0, dots, T_12$ and constants $0, 1$, so the gate clauses uniquely force every wire value in topological order. The total wire and clause counts sum to $O(m^4 mu) + O(m^4 mu^2 dot mu) + O(m^4 mu) = O(m^4 mu^3) = O(N mu^3)$. Equivalence with the absence of a zero-sum 7-tuple follows from Batcher's correctness theorem \[4\] and Lemma 2. #h(1fr) $square$

= End-to-end parameter and section transfer of `000169`

Fix any $epsilon > 0$ and choose a constant integer $kappa > max(88, 4 \/ epsilon)$ divisible by $8$ (i.e., $8 divides kappa$; in particular $kappa >= 96$). Let $b >= 1$ be a sufficiently large integer, set $mu := 2 kappa b$, and define all parameters as in Table 2. Note that because $8 divides kappa$, both $m^(1\/8) = 2^((kappa\/4) b)$ and $Q = m^(1\/8) \/ u = 2^((kappa\/4 - 2) b)$, $q = Q \/ u^3 = 2^((kappa\/4 - 8) b)$ are *exact positive integers* (since $kappa \/ 4 - 8 >= 16 > 0$).

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Parameter*], [*Definition (in $b, kappa$ with $8 divides kappa$, $mu = 2 kappa b$)*], [*Expression in $N = m^4$*],
  [Table size $m$], [$m = 2^mu = 2^(2 kappa b)$], [$N^(1\/4)$],
  [Address space $N$], [$N = m^4 = 2^(4 mu) = 2^(8 kappa b)$], [$N$ ($4 mu$-bit addresses)],
  [Group $G$], [$G = FF_2^(12 mu)$, $|G| = m^12$], [$|G| = N^3$],
  [Padded sort size $M$], [$M = 2 m^4 = 2^(4 mu + 1)$], [$2 N$],
  [Base / slack $r$], [$r = 2^b = m^(1\/(2 kappa))$], [$N^(1\/(8 kappa))$],
  [Atom budget $u$], [$u = r^2 = 2^(2 b) = m^(1\/kappa)$], [$N^(1\/(4 kappa))$],
  [Balance exponent $s$], [$s = 30 kappa$], [$r^s = r^(30 kappa) > r dot N^2 m^(1\/8)$],
  [Word digits & block $H$], [$24 kappa$ base-$r$ digits; $H = (24 kappa + 1) w$], [$|G| = r^(24 kappa)$],
  [Query parameters $q, Q$], [$Q = q u^3 = m^(1\/8) \/ u = 2^((kappa\/4 - 2) b) in NN$], [$N^(1\/32 - 1\/(4 kappa))$],
  [Complete encoding size], [$N mu^(O(1)) <= N r = 2^((8 kappa + 1) b)$], [$<= N^(1 + 1\/(8 kappa))$],
)
]
]

We now verify step-by-step that replacing `(Tables)` by `(Tables')` with $N = m^4$ and $G = FF_2^(12 mu)$ satisfies every hypothesis of every module in `000169` \[3\].

== `formula.tex` and `hide.tex`

In `formula.tex` and `hide.tex`, addresses range over $[N] = {0,1}^(4 mu)$ ($4 mu$-bit addresses), the level parameter ranges over $0 <= ell <= 2 log_2 N = 8 mu$, and there are $N (8 mu + 1)$ *buckets per site* (indexed by level and address), each with *capacity $12 mu + 1$ positions*. Words in $G = FF_2^(12 mu)$ have $12 mu$ bits, and since $|G| = m^12 = (r^(2 kappa))^12 = r^(24 kappa)$, each group element is represented by $24 kappa$ digits in base $r$, giving block height $H = (24 kappa + 1) w$.

*Complete 3-CNF and 3-DNF tautology size.* By Lemma 3, the `(Tables')` gadget has size $O(N mu^3)$. The unchanged routing and hiding constraints of `formula.tex` have size $N mu^(O(1))$ (comparing $O(mu)$ source positions against $O(mu)$ candidate positions via $O(mu)$-bit tile comparisons across $O(mu)$ levels per address). Combining both parts, the complete unsatisfiable 3-CNF—and hence its De Morgan negation, the explicit 3-DNF tautology $tau$—has total symbol size
$ |tau| = N mu^(O(1)) + O(N mu^3) = N mu^(O(1)) <= N r = 2^((8 kappa + 1) b) $
for all sufficiently large $b$, since $r = 2^b$ grows exponentially in $b$ while $mu = 2 kappa b$ grows linearly.

*Regularity (`lem:regular`).* We verify all three irregularity failure modes for a uniformly random instance and base tables $T_0, T_2, dots, T_12 : [m] -> G$:
1. *Table zero-sum failure:* Each fixed 7-tuple $(j_0, j_2, dots, j_12) in [m]^7$ sums to $0 in G$ with probability $1 \/ |G| = 1 \/ m^12$. By a union bound over all $m^7$ 7-tuples, the probability that `(Tables')` fails on a uniformly random $T$ is at most
   $ m^7 / m^12 = 1 / m^5 = N^(-5\/4) = o(1 / N). $
   Whenever $T$ has no zero-sum 7-tuple, Lemma 3 guarantees that all auxiliary wire variables of `(Tables')` take their unique deterministic values and satisfy every clause of `(Tables')`.
2. *Bucket overflow:* Each of the $N (8 mu + 1)$ buckets per site has capacity $12 mu + 1$, so its overflow probability is at most $1 \/ (12 mu + 1)!$, yielding a negligible union bound across all buckets.
3. *Identifier collisions:* Across the $O(N^2)$ identifier comparisons, each pair collides with probability $|G|^(-1) = N^(-3)$, contributing total collision probability $O(N^2 dot N^(-3)) = O(1\/N)$.

Summing all three bounds yields the $O(1\/N)$ total irregularity probability required by `lem:regular`.

== `balance.tex` and the original-table-variable fix

This is the critical point where a naive sorting-network substitution would fail. In `balance.tex`, `prop:reduce` transforms a Frege proof of the 3-DNF tautology into a balanced proof whose lines respect the constraint structure, requiring every axiom constraint to have formula size at most $mu^(O(1)) <= r$. If the Batcher sorting network were *expanded* into De Morgan formulas over the base tables $T_0, dots, T_12$, its $Theta(mu^2)$ comparator depth would produce formulas of size $2^(Theta(mu^2)) >> r$, breaking `prop:reduce`.

*The original-table-variable fix.* By declaring *every* wire of the left 4-sums, right 3-sums, padded Batcher bitonic sorting network, and $M - 1$ adjacent-pair checks to be an *original table variable* of the tautology (rather than an auxiliary variable eliminated by `prop:reduce`), and making each gate / comparator step / adjacent-pair check its own $O(1)$-size 3-CNF clause in `(Tables')`, `prop:reduce` *never* unrolls the sorting network: every constraint in `(Tables')` has size $O(1) <= mu^(O(1)) <= r$.

We also verify the balance size inequalities of `balance.tex` for a putative proof of size $S <= N^2 m^(1\/8) u^(-10)$:
- *Upper bound $r S <= r^s$:* Using $N = m^4 = r^(8 kappa)$ and $m^(1\/8) = r^(kappa\/4)$, we have
  $ r S <= r dot N^2 m^(1\/8) = r^(16 kappa + kappa\/4 + 1) < r^(30 kappa) = r^s, $
  holding with ample slack (and in particular $N^2 m^(1\/8) < r^s$).
- *Quadratic floor:* Since $u = r^2$, we have $(N r)^2 = N^2 u <= S$ without loss of generality (any shorter proof may be padded to size $N^2 u$, which still lies below $N^2 m^(1\/8) u^(-10)$ since $m^(1\/8) u^(-11) = m^(1\/8 - 11\/kappa) -> infinity$ for $kappa > 88$).

== `notice.tex` and `local.tex`

Because every Batcher wire variable (and every sum and adjacent-pair check wire variable) is placed in the *table-variable* partition rather than the instance/pointer-variable partition:

1. *Zero flips (`def:flip`):* The decoy-flip operator `def:flip` flips only non-table (instance/pointer) variables. Hence *none* of the $O(N mu^3)$ auxiliary wire variables of `(Tables')` ever flips.
2. *Constant substitution (`lem:khrapchenko` and `prop:notice`):* In `lem:khrapchenko` and `prop:notice`, the base tables $T$ are fixed first, and noticing is evaluated with respect to decoy perturbations on the remaining instance variables. By Lemma 3(1), fixing $T$ uniquely determines every auxiliary wire variable of `(Tables')`, so all Batcher wire variables collapse to fixed Boolean constants $0$ or $1$ before Khrapchenko's bound is invoked.
3. *Empty instance support (`lem:local(c)`):* Every gate and adjacent-pair clause $E$ in `(Tables')` depends exclusively on table variables. Consequently, its set of instance variables satisfies $Z_I (E) = emptyset$, adding no zones to local support, so `lem:local(c)` holds vacuously for every constraint of `(Tables')`.

== `messages.tex` and `glue.tex`

In `glue.tex`, the initial message $M_0$ records reference table entries and a falsifying pair, and each subsequent message $M_(pi, c)$ encodes proof line numbers together with the local profile of *every* atom in the active neighborhood $Gamma(L)$ (which has size $|Gamma(L)| <= u$). Because the deterministic Batcher wires can take different values on outcomes with different base tables $T$, any table-wire atom appearing in $Gamma(L)$ *must* have its base value included in the profile of $Gamma(L)$ (just like any other atom in $Gamma(L)$), while all of its decoy-flip indicators vanish identically by Section 3.3.

Crucially, this preserves the exact communication bounds of `messages.tex` and `glue.tex`: each listed inference has at most $u$ atoms in $Gamma(L)$, so each profile still costs $O(u r)$ bits and each message still costs $O(q u^2 r)$ bits, with *zero dependence* on the total population $O(N mu^3)$ of table wires.

Finally, we verify the parameter requirements of `messages.tex` and `glue.tex` for the integer $Q = q u^3 = m^(1\/8) \/ u = 2^((kappa\/4 - 2) b)$:
- *Lower bound on $Q$:* Since $kappa >= 96$, $Q = 2^((kappa\/4 - 2) b) >= 2^(22 b) >= 7 dot 12 (2 kappa b) = 84 mu$ for all sufficiently large $b$.
- *Relation between $m$ and $Q$:* Raising $Q = m^(1\/8) \/ u$ to the 8th power yields
  $ m = u^8 Q^8 >= C Q^8 $
  for any fixed constant $C > 0$, since $u = 2^(2 b) -> infinity$ as $b -> infinity$.

== Proof of Theorem 1 (with size interpolation)

*Proof of Theorem 1.* Fix a finite sound Frege system $cal(F)$ over ${not, and, or, ->}$ and any $epsilon > 0$. Choose an integer $kappa > max(88, 4 \/ epsilon)$ with $8 divides kappa$. For any sufficiently large target size $n$, let $b >= 1$ be the *largest* integer such that
$ N r = 2^((8 kappa + 1) b) <= n, $
and set $mu = 2 kappa b$, $m = 2^mu$, $N = m^4 = 2^(8 kappa b)$, $r = 2^b$, $u = r^2 = 2^(2 b)$, and $G = FF_2^(12 mu)$. Construct the explicit 3-DNF tautology $tau_n$ obtained by negating the unsatisfiable 3-CNF of `000169` with `(Tables)` replaced by `(Tables')` (whose sum, Batcher network, and adjacent-pair wires are original table variables). By Section 3.1, for all sufficiently large $n$ (hence sufficiently large $b$), $|tau_n| = N mu^(O(1)) <= N r <= n$. Moreover, by maximality of $b$, successive budgets $2^((8 kappa + 1) b)$ differ by the constant factor $2^(8 kappa + 1)$, so
$ N r > n / 2^(8 kappa + 1) = Omega_kappa (n), quad text("and hence") quad N = (N r)^(8 kappa \/ (8 kappa + 1)) = Omega_kappa (n^(1 \/ (1 + 1\/(8 kappa)))). $

By Sections 3.1--3.4, every hypothesis of `formula.tex`, `hide.tex`, `balance.tex`, `notice.tex`, `local.tex`, `messages.tex`, and `glue.tex` in `000169` \[3\] holds verbatim (including integrality of $q, Q$ from $8 divides kappa$). Therefore, any $cal(F)$-proof of $tau_n$ has total symbol size
$ S > N^2 m^(1\/8) u^(-10) = N^2 dot N^(1\/32) dot (N^(1\/(4 kappa)))^(-10) = N^(2 + 1\/32 - 5\/(2 kappa)). $
Substituting $N = Omega_kappa (n^(1 \/ (1 + 1\/(8 kappa))))$ yields
$ S = Omega(n^((65\/32 - 5\/(2 kappa)) / (1 + 1\/(8 kappa)))). $
Direct algebra gives the exact identity
$ (65\/32 - 5\/(2 kappa)) / (1 + 1\/(8 kappa)) = 65 / 32 - 705 / (256 kappa + 32) > 2 + 1 / 32 - 3 / kappa > 2 + 1 / 32 - epsilon, $
since $kappa > 4 \/ epsilon > 3 \/ epsilon$. This proves Theorem 1. #h(1fr) $square$

*Remark 1 (Hypothetical ceiling of the $N = m^4$ parameterization).* Our reduction from $N = m^7$ to $N = m^4$ is orthogonal to the $m^(1\/8)$ exponent in `messages.tex` and `glue.tex`. Any improvement of that factor from $m^(1\/8)$ to $m^beta$ ($beta in (0, 1]$) within the same $N = m^4$ parameterization yields $Omega(n^(2 + beta\/4 - epsilon))$, giving a hypothetical ceiling of $2 + 1\/4$ at $beta = 1$ (compared with $2 + 1\/7$ at $N = m^7$). We do not claim that $2 + 1\/4$ is a universal limitation on all 7-table constructions, as we establish neither optimality of the sorting encoding nor impossibility of a smaller address space.

= Structural barriers

We record two structural barriers that delimit the `000169` decoy-noticing method and our meet-in-the-middle refinement.

1. *The second-moment scale of `notice.tex`.* In `000169` \[3\], `notice.tex` does *not* bound the single-decoy noticing probability by $O(ell \/ N^2)$—indeed, a single first-position occupancy atom ($ell = 1$) already changes under a random decoy with probability at least $(1 - 1\/N)^(N-1) \/ N = Theta(1\/N)$. Instead, `notice.tex` proves a probabilistic *two-place second-moment bound* $EE[eta^2] = O(mu ell \/ N^2)$ via Khrapchenko's method \[2\]. Because this second-moment penalty scales quadratically with $N$ rather than superquadratically, the noticing/gluing tradeoff operates at the $N^2$ base scale; pushing past the $2 + 1\/4$ ceiling of the $N = m^4$ parameterization without shrinking $N$ further would require moving beyond the two-place Khrapchenko second-moment estimate.
2. *Occupancy-parity obstruction for XOR/IFF connectives.* Extending the proof to Frege systems augmented with parity ($plus.o$) or biconditional ($<->$) connectives fails at `lem:khrapchenko` due to the occupancy-parity obstruction noted in `000169` \[3\]: over ${not, and, or, ->, plus.o}$ (or with $<->$), the parity $PARITY_N$ of the occupancy bits across all $N$ buckets at a level has *linear* formula size $ell = O(N)$ (and ordinary sensitivity $N$ to single-bit flips, toggling deterministically whenever a decoy flips the occupancy parity of a bucket). A single linear-size $O(N)$ occupancy-parity formula therefore achieves $EE[eta^2] = Theta(1)$ at $ell = O(N)$ rather than $ell = Omega(N^2 \/ mu)$, collapsing the quadratic Khrapchenko scale $O(mu ell \/ N^2)$ to the linear regime $O(ell \/ N)$ and destroying the quadratic base of the lower bound.

= Partial formal verification in Lean 4.36

To machine-check the core combinatorial, algebraic, and arithmetic components of our improvement, we formalized 18 theorems in Lean 4.36 (`FregeSuperquadratic.lean`, `namespace FregeSuperquadratic`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Table 3 maps the formalized theorems to the exact components they certify.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Certified component*], [*Verified Lean 4.36 theorems (`FregeSuperquadratic.lean`)*], [*Count*],
  [Lemma 2 (Lexicographic sorted tagged-list collision-adjacency, padding safety, permutation invariance)], [`sorted_tagged_adj_imp_collision`, `sorted_tagged_collision_imp_adj`, `sorted_tagged_collision_iff_adj`, `pad_preserves_collision`, `perm_preserves_collision`, `sorted_padded_perm_collision_iff_adj`], [6],
  [Lemma 1 (7-table meet-in-the-middle over characteristic-2 groups & $FF_2^d$)], [`mitm_seven_sum_iff_collision`, `zmod2_vec_exp_two`, `mitm_seven_sum_zmod2`], [3],
  [Section 3.1 & Theorem 1 (Arithmetic identities/inequalities for $m^7\/m^12 = 1\/m^5 = N^(-5\/4) <= 1\/N$, exact exponent $2 + 1\/32 = 65\/32$, $+75\%$ gain, real-$kappa$ limit)], [`regular_collision_prob_eq`, `regular_collision_prob_le`, `m_pow_five_eq_N_rpow`, `frege_exponent_identity`, `frege_exponent_gt_two_plus_1_32`, `excess_gain_75_percent`, `kappa_exponent_approaches_65_32`], [7],
  [Lemma 3 & Section 3.1 (Arithmetic size-budget inequalities: $log(2 m^4) <= 5 log m$ and $c M L^2 mu <= N r$ under $2 c a^2 mu^3 <= r$)], [`log_M_le_five_log_m`, `batcher_size_le_Nr`], [2],
)
]
]

_Scope of formalization._ This is a *partial formalization* verifying the 18 combinatorial, algebraic, and arithmetic theorems listed in Table 3. In particular: `regular_collision_prob_eq` and `regular_collision_prob_le` certify the arithmetic ratios rather than a random-table probability space or union bound; `batcher_size_le_Nr` takes the threshold $2 c a^2 mu^3 <= r$ as a hypothesis rather than formalizing Batcher's network or eventual exponential dominance; and `kappa_exponent_approaches_65_32` proves existence of a positive real $kappa$ (while the integer divisibility $8 divides kappa$ and size interpolation are established in Section 3.5). Moreover, the Lean formalization in `000169` (`Statements.lean`) is specialized to the original $N = m^7$ parameters and constraints and does not automatically certify our modified `(Tables')` construction; the full propositional Frege transfer is proved in Sections 2--3 and \[3\].

= Conclusion

By replacing explicit 7-tuple enumeration in `(Tables)` with a meet-in-the-middle padded Batcher bitonic sorting network `(Tables')` whose wires are declared original table variables with $O(1)$-size 3-CNF constraints, we have reduced the address-space parameter from $N = m^7$ to $N = m^4$ and improved the De Morgan Frege lower bound from $Omega(n^(2 + 1\/56 - epsilon))$ to $Omega(n^(2 + 1\/32 - epsilon))$—an exact $+75\%$ gain in superquadratic excess—while raising the hypothetical ceiling of the parameterization to $2 + 1\/4$. Tightening the $m^(1\/8)$ factor in `messages.tex`/`glue.tex`, shrinking the address space below $m^4$, or overcoming the two-place Khrapchenko second-moment barrier remain compelling open directions.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] J. Krajíček. _Bounded Arithmetic, Propositional Logic, and Complexity Theory._ Encyclopedia of Mathematics and Its Applications, Vol. 60, Cambridge University Press, 1995. \
\[2\] V. M. Khrapchenko. _A method of determining lower bounds for the complexity of $Pi$-schemes._ Matematicheskie Zametki 10(1), 1971, pp. 83–92. \
\[3\] Anthropic Cryptography & Complexity Notes. _Note `000169`: Superquadratic lower bounds for De Morgan Frege proofs_ (`intro.tex`, `formula.tex`, `hide.tex`, `balance.tex`, `notice.tex`, `local.tex`, `messages.tex`, `glue.tex`, `number.tex`, `limits.tex`), `anthropics/crypto-notes`, 2026. \
\[4\] K. E. Batcher. _Sorting networks and their applications._ Proceedings of the AFIPS Spring Joint Computer Conference, Vol. 32, 1968, pp. 307–314. \
\[5\] R. A. Reckhow. _On the lengths of proofs in the propositional calculus._ Ph.D. thesis, University of Toronto, 1976.
